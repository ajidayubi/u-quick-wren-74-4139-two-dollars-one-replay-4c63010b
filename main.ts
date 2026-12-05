// Two Dollars, One Replay: early-momentum paper bot for the pump.fun replay.
// Buys young coins only on confirmed early buy pressure, sells the whole
// position on take-profit, stop-loss, trailing stop or a time stop. Fully
// deterministic: every decision comes from the replayed events, using exact
// integer arithmetic on reserve pairs. No clock, no environment, no randomness.
//
// Protocol: the harness sends hello, then one batch per slot, then done.
// A batch carries that slot's events (CreateEvent, TradeEvent, CompleteEvent),
// marks, fills and the account. Orders decided on slot s fill at slot s + 2.

import { runBot, LAMPORTS_PER_SOL } from "./vendor/makefun-bot.ts";
import type {
  Batch,
  BotState,
  ChainEvent,
  OrderInput,
} from "./vendor/makefun-bot.ts";

// --- tunables (all in whole units; bps = basis points, 10000 = 100%) --------
const BUY_TARGET_LAMPORTS = (LAMPORTS_PER_SOL * 15n) / 100n; // 0.15 SOL
const BUY_MIN_LAMPORTS = (LAMPORTS_PER_SOL * 3n) / 100n; // 0.03 SOL
const MAX_AGE_SLOTS = 3000;
const MIN_TRADES = 5;
const MAX_TRADES_SEEN = 30;
const MIN_BUYERS = 4;
const MIN_BUY_SHARE_NUM = 4; // buys >= 4/5 of trades
const MIN_BUY_SHARE_DEN = 5;
const MIN_RISE_BPS = 1500; // +15% vs creation price
const MAX_RISE_BPS = 8000; // +80% vs creation price: too late
const MIN_REAL_RESERVE_LAMPORTS = LAMPORTS_PER_SOL / 2n; // 0.5 SOL of real money in
// The first trade sets the tone: a launch whose first trade is over 1 SOL
// is usually an insider or whale who sells into the crowd, so skip those.
const MAX_FIRST_TRADE_LAMPORTS = LAMPORTS_PER_SOL; // 1 SOL
const BUY_SLIPPAGE_BPS = 300;
const SELL_SLIPPAGE_BPS = 500;
const TAKE_PROFIT_BPS = 2000; // +20% over cost
const STOP_LOSS_BPS = -800; // -8% from cost
const TRAILING_DROP_BPS = 1000; // fall 10pp below the best gain since entry
const TRAILING_ARM_BPS = 1000; // trailing stop arms once +10% up
const MAX_HOLD_SLOTS = 3000;

// --- per-coin tracking -------------------------------------------------------
interface Price {
  q: bigint; // virtual SOL (quote) reserves
  t: bigint; // virtual token reserves
}

interface CoinStat {
  createdSlot: number | null;
  createPrice: Price | null;
  trades: number;
  buys: number;
  buyers: Set<string>;
  lastPrices: Price[]; // last three trade prices, oldest first
  realQuote: bigint;
  firstTradeLamports: bigint | null;
  complete: boolean;
}

interface Held {
  entrySlot: number;
  peak: Price; // highest price seen since entry
}

const coins = new Map<string, CoinStat>();
const held = new Map<string, Held>();
const bought = new Set<string>();
// Mints with a buy sent but not yet resolved (client_id -> mint), so a buy
// that the harness rejects or that fails on chain can be tried again later
// instead of being lost forever.
const awaiting = new Map<string, string>();

function newCoin(): CoinStat {
  return {
    createdSlot: null,
    createPrice: null,
    trades: 0,
    buys: 0,
    buyers: new Set<string>(),
    lastPrices: [],
    realQuote: 0n,
    firstTradeLamports: null,
    complete: false,
  };
}

function coinFor(mint: string): CoinStat {
  let c = coins.get(mint);
  if (c === undefined) {
    c = newCoin();
    coins.set(mint, c);
  }
  return c;
}

// Compare two prices a and b: returns 1 if a > b, -1 if a < b, 0 if equal.
// Prices are q/t fractions; cross-multiply with bigints (exact, no floats).
function cmpPrice(a: Price, b: Price): number {
  const left = a.q * b.t;
  const right = b.q * a.t;
  if (left > right) return 1;
  if (left < right) return -1;
  return 0;
}

// Is price a at least `bps` basis points above price b? (a >= b * (10000+bps)/10000)
function atLeastBpsAbove(a: Price, b: Price, bps: number): boolean {
  return a.q * b.t * 10000n >= b.q * a.t * BigInt(10000 + bps);
}

// Gain of price a over cost price b, in basis points (may be negative).
function gainBps(a: Price, b: Price): bigint {
  const num = a.q * b.t - b.q * a.t;
  const den = b.q * a.t;
  if (den === 0n) return 0n;
  return (num * 10000n) / den;
}

function priceOf(state: BotState, mint: string): Price | null {
  const curve = state.curves.get(mint);
  if (curve === undefined) return null;
  if (curve.virtual_token_reserves === 0n) return null;
  return { q: curve.virtual_quote_reserves, t: curve.virtual_token_reserves };
}

function applyEvent(ev: ChainEvent): void {
  if (ev.event === "CreateEvent") {
    const c = coinFor(ev.mint);
    c.createdSlot = ev.slot;
    c.createPrice = {
      q: BigInt(ev.virtual_quote_reserves),
      t: BigInt(ev.virtual_token_reserves),
    };
    c.realQuote = 0n;
  } else if (ev.event === "TradeEvent") {
    const c = coinFor(ev.mint);
    if (c.createdSlot === null) {
      c.createdSlot = ev.slot;
      c.createPrice = {
        q: BigInt(ev.virtual_quote_reserves),
        t: BigInt(ev.virtual_token_reserves),
      };
    }
    c.trades += 1;
    if (c.firstTradeLamports === null) {
      c.firstTradeLamports = BigInt(ev.sol_amount);
    }
    if (ev.is_buy) {
      c.buys += 1;
      if (c.buyers.size < 8) c.buyers.add(ev.user);
    }
    c.lastPrices.push({
      q: BigInt(ev.virtual_quote_reserves),
      t: BigInt(ev.virtual_token_reserves),
    });
    if (c.lastPrices.length > 3) c.lastPrices.shift();
    c.realQuote = BigInt(ev.real_quote_reserves);
  } else {
    // CompleteEvent: the curve migrated; never buy it again.
    coinFor(ev.mint).complete = true;
  }
}

function entryOk(state: BotState, mint: string, stat: CoinStat): boolean {
  if (stat.complete) return false;
  if (stat.createdSlot === null || stat.createPrice === null) return false;
  if (state.slot - stat.createdSlot > MAX_AGE_SLOTS) return false;
  if (stat.trades < MIN_TRADES) return false;
  if (stat.trades > MAX_TRADES_SEEN) return false;
  if (stat.buyers.size < MIN_BUYERS) return false;
  if (stat.buys * MIN_BUY_SHARE_DEN < stat.trades * MIN_BUY_SHARE_NUM) return false;
  if (
    stat.firstTradeLamports !== null &&
    stat.firstTradeLamports > MAX_FIRST_TRADE_LAMPORTS
  )
    return false;
  if (stat.realQuote < MIN_REAL_RESERVE_LAMPORTS) return false;
  if (stat.lastPrices.length < 3) return false;
  const [p1, , p3] = stat.lastPrices;
  // Net rising over the last three trades (not necessarily every step).
  if (cmpPrice(p3, p1) <= 0) return false;
  const now = priceOf(state, mint);
  if (now === null) return false;
  if (!atLeastBpsAbove(now, stat.createPrice, MIN_RISE_BPS)) return false;
  if (atLeastBpsAbove(now, stat.createPrice, MAX_RISE_BPS)) return false;
  return true;
}

await runBot({
  onBatch(state: BotState, batch: Batch) {
    // Resolve sent buys: a buy that did not fill frees its coin for a retry.
    for (const fill of batch.fills) {
      if (fill.side !== "buy") continue;
      const mint = awaiting.get(fill.client_id);
      if (mint === undefined) continue;
      awaiting.delete(fill.client_id);
      if (fill.status !== "filled") bought.delete(mint);
    }

    // Fold this batch's events into per-coin stats; remember which mints moved.
    const touched = new Set<string>();
    for (const ev of batch.events) {
      applyEvent(ev);
      touched.add(ev.mint);
    }

    // Sync held-position tracking with the account: start tracking new fills,
    // drop positions the harness closed, refresh each peak price.
    const live = new Set<string>();
    for (const [mint] of state.positions) {
      live.add(mint);
      const now = priceOf(state, mint);
      if (now === null) continue;
      const h = held.get(mint);
      if (h === undefined) {
        held.set(mint, { entrySlot: state.slot, peak: now });
      } else if (cmpPrice(now, h.peak) > 0) {
        h.peak = now;
      }
    }
    for (const mint of [...held.keys()]) {
      if (!live.has(mint)) held.delete(mint);
    }

    const orders: OrderInput[] = [];

    // --- exits first: sell the whole position when any exit fires --------
    for (const [mint, pos] of state.positions) {
      const h = held.get(mint);
      const now = priceOf(state, mint);
      if (h === undefined || now === null) continue;
      const tokens = pos.token_amount;
      if (tokens === 0n) continue;
      const cost: Price = { q: pos.cost_lamports, t: tokens };
      const gain = gainBps(now, cost);
      const peakGain = gainBps(h.peak, cost);
      const heldSlots = state.slot - h.entrySlot;
      const takeProfit = gain >= BigInt(TAKE_PROFIT_BPS);
      const stopLoss = gain <= BigInt(STOP_LOSS_BPS);
      const trailing =
        peakGain >= BigInt(TRAILING_ARM_BPS) &&
        gain <= peakGain - BigInt(TRAILING_DROP_BPS);
      const timedOut = heldSlots >= MAX_HOLD_SLOTS;
      if (takeProfit || stopLoss || trailing || timedOut) {
        orders.push({
          side: "sell",
          mint,
          token_amount: tokens,
          max_slippage_bps: SELL_SLIPPAGE_BPS,
        });
      }
    }

    // --- entries: only coins that moved in this batch ---------------------
    const txFee = state.txFeeLamports();
    let openCount = state.committedPositionCount();
    // Cash already spoken for by buys decided earlier in this same batch
    // (freeCashLamports only subtracts orders already pending).
    let plannedSpend = 0n;
    for (const mint of touched) {
      if (orders.length >= 16) break;
      if (openCount >= 5) break;
      if (bought.has(mint)) continue;
      if (state.positions.has(mint)) continue;
      if ([...awaiting.values()].includes(mint)) continue;
      const stat = coins.get(mint);
      if (stat === undefined) continue;
      if (!entryOk(state, mint, stat)) continue;
      const cap = state.maxBuyLamports(mint);
      let size = BUY_TARGET_LAMPORTS;
      if (size > cap) size = cap;
      if (size < BUY_MIN_LAMPORTS) continue;
      if (state.freeCashLamports() - plannedSpend < size + txFee) continue;
      // One buy per coin ever, and count it against the open-position cap.
      const clientId = state.clientId();
      bought.add(mint);
      awaiting.set(clientId, mint);
      openCount += 1;
      plannedSpend += size + txFee;
      orders.push({
        side: "buy",
        client_id: clientId,
        mint,
        quote_lamports: size,
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
    }

    return orders;
  },
});
