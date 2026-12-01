// What the page knows of tokens: names, icons and prices from Jupiter's public token API (which also says
// whether a token is verified), the user's balances from the chain, and whether the program can pool a
// mint at all: the same checks it makes on chain (Token-2022 extensions that would let the vault drift
// from the pool's count are refused).

import { PublicKey } from "@solana/web3.js";
import * as amm from "./amm.js";

const API = "https://lite-api.jup.ag";
const SOL = "So11111111111111111111111111111111111111112";
export const LEAN = "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111";

/** Mints this page vouches for: shown by name alone, first in the picker. */
export const TRUSTED = {
  [SOL]: "SOL",
  EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC",
  Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB: "USDT",
  [LEAN]: "LEAN",
  JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN: "JUP",
  DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263: "BONK",
  J1toso1uCk3RLmjorhTtrVwY9HJ7X8V9yYac6Y7kGCPn: "JitoSOL",
  mSoLzYCxHdYgdzU16g5QSh3i5K3z3KZK7ytfqcJm7So: "mSOL",
  "2b1kV6DkPAnxd5ixfnxCpjxmKwqjjaYmCZfHsFu24GXo": "PYUSD",
};
export const POPULAR = Object.keys(TRUSTED);
/** More mints to show by name alone: those `config.js` names (`tokens: { <mint>: <symbol> }`), which
 * Jupiter may not list. Not added to the popular ones. */
export function vouch(named) { Object.assign(TRUSTED, named || {}); }

const cache = new Map(); // mint → info
const unknown = new Set(); // mints Jupiter does not list: not asked about again
const pricedAt = new Map(); // mint → when its price was last fetched (ms)

function fromJupiter(t) {
  return {
    mint: t.id, symbol: TRUSTED[t.id] || t.symbol || "", name: t.name || "", icon: t.icon || "",
    decimals: t.decimals, verified: !!t.isVerified || !!TRUSTED[t.id], trusted: !!TRUSTED[t.id],
    token2022: t.tokenProgram === amm.TOKEN_2022.toBase58(), freezable: !!t.freezeAuthority,
    usd: typeof t.usdPrice === "number" ? t.usdPrice : null, organic: t.organicScoreLabel || "",
    liquidity: t.liquidity || 0,
  };
}

/** What is known of a mint (a stub if nothing yet). */
export function info(mint) {
  const k = typeof mint === "string" ? mint : mint.toBase58();
  return cache.get(k) || { mint: k, symbol: TRUSTED[k] || "", name: "", icon: "", decimals: null, verified: !!TRUSTED[k], trusted: !!TRUSTED[k], usd: null };
}

export const short = (k) => { const s = typeof k === "string" ? k : k.toBase58(); return s.slice(0, 4) + "…" + s.slice(-4); };

/** A token's label: the trusted by name; others by symbol and the start of their mint, which anyone's
 * fake "USDC" cannot copy. */
export function label(mint) {
  const t = info(mint);
  if (t.trusted) return t.symbol;
  return t.symbol ? `${t.symbol} (${t.mint.slice(0, 4)})` : short(t.mint);
}

async function getJson(url) {
  const r = await fetch(url, { signal: AbortSignal.timeout(8000) });
  if (!r.ok) throw new Error(`${r.status}`);
  return r.json();
}

/** Fills in what Jupiter knows of these mints (100 at a time). */
export async function lookup(mints) {
  const want = [...new Set(mints.map((m) => (typeof m === "string" ? m : m.toBase58())))].filter((m) => !cache.has(m) && !unknown.has(m));
  for (let i = 0; i < want.length; i += 100) {
    const part = want.slice(i, i + 100);
    try {
      for (const t of await getJson(`${API}/tokens/v2/search?query=${part.join(",")}`)) cache.set(t.id, fromJupiter(t));
      for (const m of part) if (!cache.has(m)) unknown.add(m);
    } catch { /* names are a nicety: the page works without them */ }
  }
}

/** Tokens matching a search: by symbol, name or mint. */
export async function search(query) {
  const q = query.trim();
  if (!q) return [];
  try {
    const found = (await getJson(`${API}/tokens/v2/search?query=${encodeURIComponent(q)}`)).map(fromJupiter);
    for (const t of found) cache.set(t.mint, t);
    // the verified first, then by liquidity
    return found.sort((a, b) => Number(b.trusted) - Number(a.trusted) || Number(b.verified) - Number(a.verified) || b.liquidity - a.liquidity);
  } catch {
    return [];
  }
}

/** Fresh USD prices for these mints (into the cache too). */
export async function prices(mints) {
  // (at most once a minute for each token, and none for tokens Jupiter does not list)
  const now = Date.now();
  const ids = [...new Set(mints.map((m) => (typeof m === "string" ? m : m.toBase58())))]
    .filter((m) => !unknown.has(m) && now - (pricedAt.get(m) || 0) > 60000);
  const out = {};
  if (!ids.length) return out;
  for (const m of ids) pricedAt.set(m, now);
  try {
    const d = await getJson(`${API}/price/v3?ids=${ids.join(",")}`);
    for (const [k, v] of Object.entries(d)) {
      out[k] = v.usdPrice;
      if (cache.has(k)) cache.get(k).usd = v.usdPrice;
    }
  } catch { /* no market price: the page says so */ }
  return out;
}

/** The user's lean-token balances. An RPC node does not parse lean-token's accounts, so they are read
 * as bytes: the layouts are SPL Token's. */
async function leanTokens(connection, owner) {
  if (!amm.lean.program) return [];
  const accounts = await connection.getProgramAccounts(amm.lean.program, {
    filters: [{ dataSize: 165 }, { memcmp: { offset: 32, bytes: owner.toBase58() } }],
  });
  const held = new Map();
  for (const { account } of accounts) {
    const mint = new PublicKey(account.data.subarray(0, 32)).toBase58();
    const amount = account.data.readBigUInt64LE(64);
    if (amount > 0n) held.set(mint, (held.get(mint) || 0n) + amount);
  }
  const mints = [...held.keys()];
  const infos = mints.length ? await connection.getMultipleAccountsInfo(mints.map((m) => new PublicKey(m))) : [];
  return mints.map((mint, k) => ({ mint, amount: held.get(mint), decimals: infos[k]?.data[44] ?? 0 }));
}

/** The user's tokens: SOL and every token account with a balance, largest value first. */
export async function walletTokens(connection, owner) {
  const [sol, classic, t22, leanHeld] = await Promise.all([
    connection.getBalance(owner),
    connection.getParsedTokenAccountsByOwner(owner, { programId: amm.TOKEN }),
    connection.getParsedTokenAccountsByOwner(owner, { programId: amm.TOKEN_2022 }),
    leanTokens(connection, owner),
  ]);
  const held = new Map([[SOL, { mint: SOL, amount: BigInt(sol), decimals: 9 }]]);
  for (const a of [...classic.value, ...t22.value]) {
    const i = a.account.data.parsed?.info;
    if (!i || i.tokenAmount.amount === "0" || i.mint === SOL) continue;
    const prev = held.get(i.mint);
    held.set(i.mint, { mint: i.mint, amount: (prev?.amount || 0n) + BigInt(i.tokenAmount.amount), decimals: i.tokenAmount.decimals });
  }
  for (const t of leanHeld) held.set(t.mint, t);
  const list = [...held.values()];
  await lookup(list.map((t) => t.mint));
  const value = (t) => (Number(t.amount) / 10 ** t.decimals) * (info(t.mint).usd || 0);
  return list.sort((a, b) => value(b) - value(a));
}

// Token-2022 extensions the program takes (its `harmless`): mint close authority, confidential
// transfers, interest-bearing and scaled amounts, metadata and groups.
const HARMLESS = new Set([3, 4, 10, 25, 18, 19, 20, 21, 22, 23]);
const NAMES = { 1: "a transfer fee", 6: "frozen-by-default accounts", 9: "non-transferable tokens", 12: "a permanent delegate",
  14: "a transfer hook", 16: "confidential transfer fees", 24: "confidential minting", 26: "pausing" };

/** Can the program pool this mint? `{ ok, why }`, from the mint account, as the program checks it. */
export function poolable(account) {
  if (!account) return { ok: false, why: "no such mint on this network" };
  const owner = account.owner.toBase58();
  if (owner !== amm.TOKEN.toBase58() && owner !== amm.TOKEN_2022.toBase58() && !amm.isLean(account.owner)) return { ok: false, why: "not a token mint" };
  const d = account.data;
  if (d.length < 82 || d[45] !== 1) return { ok: false, why: "not an initialized mint" };
  if (d.length > 82) {
    if (amm.isLean(account.owner)) return { ok: false, why: "not a mint" };
    if (d.length < 166 || d[165] !== 1) return { ok: false, why: "not a mint" };
    for (let o = 166; o + 4 <= d.length;) {
      const t = d.readUInt16LE(o);
      if (t === 0) break;
      if (!HARMLESS.has(t)) return { ok: false, why: `it has ${NAMES[t] || `an unsupported extension (${t})`}, which would let the vault drift from the pool's count` };
      o += 4 + d.readUInt16LE(o + 2);
    }
  }
  return { ok: true, decimals: d[44], token2022: owner === amm.TOKEN_2022.toBase58() };
}

export const isAddress = (s) => { try { return new PublicKey(s.trim()).toBase58() === s.trim(); } catch { return false; } };
