// The market page: reads the program's pools from an RPC node, quotes with the program's own formulas
// (amm.js), and hands every transaction to the user's wallet to sign. No key, no fee, no server.

import { Buffer } from "buffer";
import { Connection, PublicKey } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as amm from "./amm.js";
import * as tokens from "./tokens.js";
import { pickToken, setUpPicker, icon, guardIcons } from "./picker.js";

globalThis.Buffer = globalThis.Buffer || Buffer;
const cfg = window.LEAN_AMM || {};
const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

// ------------------------------------------------------------------ settings

// the default is this site's own relay (/api/rpc): mainnet's public RPC refuses browsers
const absolute = (u) => (u.startsWith("/") ? location.origin + u : u);
const settings = {
  rpc: localStorage.getItem("amm.rpc") || absolute(cfg.rpc || "/api/rpc"),
  slip: Number(localStorage.getItem("amm.slip") || 50), // hundredths of a percent
  prio: Number(localStorage.getItem("amm.prio") || 20000),
};
let connection = new Connection(settings.rpc, "confirmed");
const program = cfg.program ? new PublicKey(cfg.program) : null;
amm.useLeanToken(cfg.leanToken);
tokens.vouch(cfg.tokens);
const cluster = cfg.cluster || "mainnet-beta";
const chain = cluster === "mainnet-beta" ? "solana:mainnet" : `solana:${cluster}`;
const explorer = (kind, id) => cluster === "mainnet-beta" ? `https://solscan.io/${kind}/${id}` : `https://explorer.solana.com/${kind}/${id}?cluster=${cluster === "localnet" ? "custom&customUrl=" + encodeURIComponent(settings.rpc) : cluster}`;
const SOL = amm.WSOL.toBase58();
const key = (m) => (typeof m === "string" ? m : m.toBase58());
const sym = (m) => tokens.label(m);

// ------------------------------------------------------------------ amounts

function parseUnits(text, decimals) {
  const t = String(text).trim().replace(/,/g, "");
  if (decimals === null || decimals === undefined || !/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
  const [w, f = ""] = t.split(".");
  if (f.length > decimals) return null;
  return BigInt(w || "0") * 10n ** BigInt(decimals) + BigInt((f + "0".repeat(decimals)).slice(0, decimals) || "0");
}
function fmt(units, decimals, digits = 6) {
  const neg = units < 0n; const u = neg ? -units : units;
  const base = 10n ** BigInt(decimals);
  const frac = (u % base).toString().padStart(decimals, "0").slice(0, Math.min(decimals, digits)).replace(/0+$/, "");
  return (neg ? "-" : "") + (u / base).toLocaleString("en-US") + (frac ? "." + frac : "");
}
const plain = (units, decimals) => fmt(units, decimals, decimals).replace(/,/g, "");
const ratio = (a, decA, b, decB) => Number(a) / 10 ** decA / (Number(b) / 10 ** decB);
const num = (x) => (!isFinite(x) ? "—" : x >= 1000 ? x.toLocaleString("en-US", { maximumFractionDigits: 2 }) : x >= 1 ? x.toPrecision(6) : x.toPrecision(4));
const usd = (units, decimals, mint) => {
  const p = tokens.info(mint).usd;
  if (!p || units === null) return "";
  const v = (Number(units) / 10 ** decimals) * p;
  return "≈ $" + v.toLocaleString("en-US", { maximumFractionDigits: v < 1 ? 4 : 2 });
};

/** A token button: icon and label, or a prompt. */
function tokenButton(el, mint, prompt = "Select") {
  if (!mint) { el.className = el.className.replace(/\bempty\b/, "") + " empty"; el.innerHTML = `<span class="sym">${prompt}</span>`; return; }
  el.className = el.className.replace(/\s*\bempty\b/, "");
  el.innerHTML = icon(tokens.info(mint)) + `<span class="sym">${esc(sym(mint))}</span>`;
  guardIcons(el);
}

// ------------------------------------------------------------------ the wallet

let wallet = null, account = null, user = null;
const wallets = getWallets();
const usable = () => wallets.get().filter((w) => w.chains?.some((c) => c.startsWith("solana:")) && w.features["standard:connect"] && w.features["solana:signTransaction"]);

function showWallets() {
  const list = $("walletList"); list.innerHTML = "";
  const ws = usable();
  $("noWallet").hidden = ws.length > 0;
  for (const w of ws) {
    const b = document.createElement("button");
    b.className = "w";
    b.innerHTML = `<img alt="" src="${w.icon}"><span></span>`;
    b.querySelector("span").textContent = w.name;
    b.onclick = async () => {
      try {
        const r = await w.features["standard:connect"].connect();
        const acc = (r.accounts || w.accounts)[0];
        if (!acc) throw new Error("the wallet gave no account");
        wallet = w; account = acc; user = new PublicKey(acc.address);
        localStorage.setItem("amm.wallet", w.name);
        $("walletDialog").close();
        onWallet();
      } catch (e) { toast(`Could not connect: ${e.message || e}`, "bad"); }
    };
    list.append(b);
  }
}
wallets.on("register", showWallets);

function onWallet() {
  $("connect").innerHTML = user ? tokens.short(user) : '<span>Connect<span class="wide"> wallet</span></span>';
  held = null;
  refreshBalances().then(render);
}

async function walletSign(tx) {
  const bytes = tx.serialize({ requireAllSignatures: false, verifySignatures: false });
  const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: bytes, account, chain });
  return connection.sendRawTransaction(out.signedTransaction, { maxRetries: 5 });
}

/** The user's tokens, for the picker (fetched once per connection). */
let held = null;
const heldTokens = async () => {
  if (!user) return null;
  if (!held) held = await tokens.walletTokens(connection, user);
  return held;
};

// ------------------------------------------------------------------ the state

let pools = [];
let balances = { sol: 0n, tokens: new Map() }; // token account address → amount
const sel = { from: SOL, to: null, liq: 0, tab: "dep" };
const open = { a: SOL, b: null, fee: 30, infoA: null, infoB: null, opened: null };

const deep = (p) => p.resA >= 10n ** BigInt(Math.max(0, p.decA - 4)) && p.resB >= 10n ** BigInt(Math.max(0, p.decB - 4));

async function loadPools() {
  if (!program) { pools = []; render(); return; }
  try {
    const found = await amm.fetchPools(connection, program);
    const mints = found.flatMap((p) => [p.mintA, p.mintB]);
    const infos = [];
    for (let i = 0; i < mints.length; i += 100) infos.push(...(await connection.getMultipleAccountsInfo(mints.slice(i, i + 100))));
    pools = found.map((p, k) => ({ ...p, progA: infos[2 * k]?.owner || amm.TOKEN, progB: infos[2 * k + 1]?.owner || amm.TOKEN }))
      .sort((x, y) => Number(deep(y)) - Number(deep(x)) || (y.shares > x.shares ? 1 : y.shares < x.shares ? -1 : 0));
    await tokens.lookup(mints);
    await tokens.prices([...new Set(mints.map(key)), open.a, open.b].filter(Boolean));
    // a first pair to show: the deepest pool's
    if (!sel.to && pools.length) { sel.from = key(pools[0].mintA); sel.to = key(pools[0].mintB); }
    $("poolsSub").textContent = `${pools.length} pool${pools.length === 1 ? "" : "s"} of the program, read from the chain.`;
    $("h-pools").textContent = pools.length.toLocaleString("en-US");
    status("live", "live");
  } catch (e) {
    $("poolsSub").textContent = `Could not read the pools from ${settings.rpc}: ${e.message || e}. Try another RPC in Settings.`;
    status("down", "unreachable");
  }
  await refreshBalances();
  render();
}

async function refreshBalances() {
  if (!user) return;
  const accs = new Set();
  for (const p of pools) {
    const u = amm.userAccounts(p, user);
    accs.add(u.a.toBase58()); accs.add(u.b.toBase58()); accs.add(u.lp.toBase58());
  }
  for (const m of [open.a, open.b]) {
    if (m && open[m === open.a ? "infoA" : "infoB"]) accs.add(amm.tokenAccountOf(user, new PublicKey(m), open[m === open.a ? "infoA" : "infoB"].owner).toBase58());
  }
  const keys = [...accs].map((a) => new PublicKey(a));
  const map = new Map();
  for (let i = 0; i < keys.length; i += 100) {
    const infos = await connection.getMultipleAccountsInfo(keys.slice(i, i + 100));
    amm.notePresent(keys.slice(i, i + 100), infos);
    infos.forEach((x, k) => map.set(keys[i + k].toBase58(), x && x.data.length >= 72 ? x.data.readBigUInt64LE(64) : 0n));
  }
  balances = { sol: BigInt(await connection.getBalance(user)), tokens: map };
}

/** What the user can spend of `mint` held in its associated account of `program`; for SOL, the wallet's
 * SOL less a little for fees and rent. */
function spendableOf(mint, tokenProgram) {
  if (!user) return 0n;
  if (key(mint) === SOL) { const s = balances.sol - 20_000_000n; return s > 0n ? s : 0n; }
  return balances.tokens.get(amm.tokenAccountOf(user, new PublicKey(key(mint)), tokenProgram).toBase58()) || 0n;
}
const spendable = (p, side) => spendableOf(side === "A" ? p.mintA : p.mintB, side === "A" ? p.progA : p.progB);
const lpHeld = (p) => (user ? balances.tokens.get(amm.userAccounts(p, user).lp.toBase58()) || 0n : 0n);

// ------------------------------------------------------------------ rendering

function poolOptions(selectId, selected) {
  const s = $(selectId); s.innerHTML = "";
  if (!pools.length) { s.innerHTML = `<option>No pools yet</option>`; return; }
  pools.forEach((p, k) => {
    const o = document.createElement("option");
    o.value = k; o.selected = k === selected;
    o.textContent = `${sym(p.mintA)} / ${sym(p.mintB)} · ${p.fee / 100}% · ${tokens.short(p.address)}`;
    s.append(o);
  });
}

function fact(label, value, warn = false) { return `<div class="${warn ? "warn" : ""}"><span>${label}</span><b>${value}</b></div>`; }

/** The pools of a pair, and for an amount the one that pays the most (else the deepest). */
function route(from, to, amount) {
  const cands = pools.filter((p) => (key(p.mintA) === from && key(p.mintB) === to) || (key(p.mintA) === to && key(p.mintB) === from));
  let best = null;
  for (const p of cands) {
    const aToB = key(p.mintA) === from;
    const [ri, ro] = aToB ? [p.resA, p.resB] : [p.resB, p.resA];
    if (ri === 0n || ro === 0n) continue;
    const out = amount ? amm.swapOut(ri, ro, amount, p.fee) : ro;
    if (!best || out > best.out) best = { p, aToB, out: amount ? out : 0n, depth: ro };
  }
  return { best, count: cands.length };
}

function renderSwap() {
  const go = $("swapGo");
  tokenButton($("swapInBtn"), sel.from);
  tokenButton($("swapOutBtn"), sel.to);
  const fi = tokens.info(sel.from), ti = sel.to ? tokens.info(sel.to) : null;
  const r = sel.to ? route(sel.from, sel.to, null) : { best: null, count: 0 };
  const p = r.best?.p;
  const decIn = p ? (r.best.aToB ? p.decA : p.decB) : fi.decimals;
  const decOut = p ? (r.best.aToB ? p.decB : p.decA) : ti?.decimals;
  const progIn = p ? (r.best.aToB ? p.progA : p.progB) : amm.TOKEN;
  const bal = spendableOf(sel.from, progIn);
  $("swapBal").textContent = user && decIn != null ? fmt(bal, decIn) : "—";
  const amount = parseUnits($("swapIn").value, decIn);
  const rr = amount && sel.to ? route(sel.from, sel.to, amount) : r;
  const chosen = rr.best;
  const out = chosen && amount ? chosen.out : 0n;
  const min = amm.atLeast(out, settings.slip);
  $("swapOut").value = out ? fmt(out, decOut, decOut) : "";
  $("swapMin").textContent = out ? `${fmt(min, decOut)} ${sym(sel.to)}` : "—";
  $("swapInUsd").textContent = amount ? usd(amount, decIn, sel.from) : "";
  $("swapOutUsd").textContent = out ? usd(out, decOut, sel.to) : "";
  let facts = "";
  if (chosen) {
    const cp = chosen.p;
    const [ri, ro] = chosen.aToB ? [cp.resA, cp.resB] : [cp.resB, cp.resA];
    const spot = ratio(ro, decOut, ri, decIn);
    facts += fact("Price", `1 ${sym(sel.from)} = ${num(spot)} ${sym(sel.to)}`);
    if (amount && out) {
      const impact = Math.max(0, 1 - ratio(out, decOut, amount, decIn) / (spot * (1 - cp.fee / 10000)));
      facts += fact("Price impact", `${(impact * 100).toFixed(2)}%`, impact > 0.05);
      facts += fact("Pool fee, to liquidity providers", `${fmt((amount * BigInt(cp.fee)) / 10000n, decIn)} ${sym(sel.from)}`);
    }
    facts += fact("Platform fee", "0");
    $("swapRoute").innerHTML = `Through the <b>${esc(sym(cp.mintA))} / ${esc(sym(cp.mintB))} ${cp.fee / 100}%</b> pool <a href="${explorer("account", cp.address.toBase58())}" target="_blank" rel="noopener">${tokens.short(cp.address)}</a>${rr.count > 1 ? `, the best of ${rr.count} for this pair` : ""}`;
  } else {
    $("swapRoute").innerHTML = sel.to ? `No pool for ${esc(sym(sel.from))} and ${esc(sym(sel.to))} yet. <a href="#open" id="openThis">Open one</a>` : "";
    const link = $("openThis");
    if (link) link.onclick = () => { open.a = sel.from; open.b = sel.to; refreshOpenMints().then(renderOpen); };
  }
  $("swapFacts").innerHTML = facts;
  go.disabled = !(user && amount && out > 0n && amount <= bal && program && chosen);
  go.textContent = !user ? "Connect a wallet" : !sel.to ? "Select a token" : !chosen ? "No pool for this pair" : !amount ? "Enter an amount" : amount > bal ? `Not enough ${sym(sel.from)}` : !out ? "Too small to swap" : "Swap";
  if (!user) go.disabled = false;
}

function renderPools() {
  const q = $("poolSearch").value.trim().toLowerCase();
  const rows = pools.map((p, k) => ({ p, k })).filter(({ p }) => !q ||
    [sym(p.mintA), sym(p.mintB), tokens.info(p.mintA).name, tokens.info(p.mintB).name, p.mintA.toBase58(), p.mintB.toBase58(), p.address.toBase58()]
      .some((s) => (s || "").toLowerCase().includes(q)));
  if (!rows.length) {
    $("poolRows").innerHTML = `<tr><td colspan="6" class="empty">${!program ? "The program is not deployed yet." : pools.length ? "No pool matches." : "No pools yet. Open the first one below."}</td></tr>`;
    return;
  }
  $("poolRows").innerHTML = rows.map(({ p, k }) => {
    const price = deep(p) ? `1 ${esc(sym(p.mintA))} = ${num(ratio(p.resB, p.decB, p.resA, p.decA))} ${esc(sym(p.mintB))}` : "empty";
    const h = lpHeld(p);
    const share = h > 0n && p.shares > 0n ? `${((Number(h) / Number(p.shares)) * 100).toPrecision(3)}%` : "—";
    const ia = tokens.info(p.mintA), ib = tokens.info(p.mintB);
    return `<tr><td class="pair"><span class="pairicons">${icon(ia)}${icon(ib)}</span>${esc(sym(p.mintA))} / ${esc(sym(p.mintB))}<small><a href="${explorer("account", p.address.toBase58())}" target="_blank" rel="noopener">${tokens.short(p.address)}</a></small></td>
      <td><span class="chip">${p.fee / 100}%</span></td>
      <td class="num">${fmt(p.resA, p.decA, 2)} ${esc(sym(p.mintA))}<br>${fmt(p.resB, p.decB, 2)} ${esc(sym(p.mintB))}</td>
      <td class="num">${price}</td><td class="num">${share}</td>
      <td><button class="act" data-swap="${k}">Swap</button><button class="act" data-liq="${k}">Provide</button></td></tr>`;
  }).join("");
  guardIcons($("poolRows"));
}

function renderLiquidity() {
  const p = pools[sel.liq];
  const dep = $("depGo"), wd = $("wdGo");
  $("tabDep").setAttribute("aria-selected", sel.tab === "dep"); $("tabWd").setAttribute("aria-selected", sel.tab === "wd");
  $("depPane").hidden = sel.tab !== "dep"; $("wdPane").hidden = sel.tab !== "wd";
  if (!p) { dep.disabled = wd.disabled = true; return; }
  $("depALab").textContent = sym(p.mintA); $("depBLab").textContent = sym(p.mintB);
  const balA = spendable(p, "A"), balB = spendable(p, "B");
  $("depABal").textContent = user ? fmt(balA, p.decA) : "—"; $("depBBal").textContent = user ? fmt(balB, p.decB) : "—";
  const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
  let facts = "";
  if (a && b) {
    const q = amm.depositQuote(p, a, b);
    facts += fact("LP tokens", fmt(q.shares, 9)) + fact("You pay", `${fmt(q.payA, p.decA)} ${esc(sym(p.mintA))} + ${fmt(q.payB, p.decB)} ${esc(sym(p.mintB))}`);
    if (p.shares > 0n) facts += fact("Share of the pool", `${((Number(q.shares) / Number(p.shares + q.shares)) * 100).toPrecision(3)}%`);
    else facts += fact("First deposit", "sets the price; 1,000 LP units stay with the pool for ever", true);
    dep.disabled = !(user && q.shares > 0n && q.payA <= balA && q.payB <= balB && program);
    dep.textContent = !user ? "Connect a wallet" : q.payA > balA ? `Not enough ${sym(p.mintA)}` : q.payB > balB ? `Not enough ${sym(p.mintB)}` : q.shares === 0n ? "Too small" : "Deposit";
  } else { dep.disabled = !!user; dep.textContent = user ? "Enter amounts" : "Connect a wallet"; }
  $("depFacts").innerHTML = facts;
  const h = lpHeld(p);
  $("wdBal").textContent = user ? fmt(h, 9) : "—";
  const s = parseUnits($("wdAmt").value, 9);
  if (s) {
    const q = amm.withdrawQuote(p, s);
    $("wdFacts").innerHTML = fact("You receive", `${fmt(q.outA, p.decA)} ${esc(sym(p.mintA))} + ${fmt(q.outB, p.decB)} ${esc(sym(p.mintB))}`)
      + fact("At least", `${fmt(amm.atLeast(q.outA, settings.slip), p.decA)} + ${fmt(amm.atLeast(q.outB, settings.slip), p.decB)}`);
    wd.disabled = !(user && s <= h && program);
    wd.textContent = !user ? "Connect a wallet" : s > h ? "More than you hold" : "Withdraw";
  } else { $("wdFacts").innerHTML = ""; wd.disabled = !!user; wd.textContent = user ? "Enter an amount" : "Connect a wallet"; }
  if (!user) { dep.disabled = false; wd.disabled = false; }
}

// ------------------------------------------------------------------ opening a pool

/** The chosen mints' accounts, whether the program can pool them, their names and prices. */
async function refreshOpenMints() {
  const ms = [open.a, open.b].filter(Boolean);
  const infos = ms.length ? await connection.getMultipleAccountsInfo(ms.map((m) => new PublicKey(m))).catch(() => ms.map(() => null)) : [];
  open.infoA = open.a ? infos[0] : null;
  open.infoB = open.b ? infos[open.a ? 1 : 0] : null;
  await tokens.lookup(ms);
  await tokens.prices(ms);
  await refreshBalances().catch(() => {});
}

function renderOpen() {
  const go = $("openGo");
  tokenButton($("openABtn"), open.a, "Token A");
  tokenButton($("openBBtn"), open.b, "Token B");
  for (const b of $("openTiers").querySelectorAll("button")) b.setAttribute("aria-pressed", Number(b.dataset.fee) === open.fee);
  const ca = open.a ? tokens.poolable(open.infoA) : null, cb = open.b ? tokens.poolable(open.infoB) : null;
  const checks = [];
  for (const [m, c] of [[open.a, ca], [open.b, cb]]) {
    if (!m || !c) continue;
    const t = tokens.info(m);
    if (!c.ok) checks.push(`<div class="bad">${esc(sym(m))} can't be pooled: ${esc(c.why)}.</div>`);
    else if (!t.verified) checks.push(`<div class="warn">${esc(sym(m))} isn't verified by Jupiter. Check its mint address, <a href="${explorer("token", m)}" target="_blank" rel="noopener">${tokens.short(m)}</a>, is the token you mean.</div>`);
  }
  const existing = open.a && open.b ? pools.filter((p) => [key(p.mintA), key(p.mintB)].sort().join() === [open.a, open.b].sort().join()) : [];
  if (existing.length) {
    const same = existing.find((p) => p.fee === open.fee);
    checks.push(`<div>${existing.length === 1 ? "A pool" : `${existing.length} pools`} of this pair already exist${existing.length === 1 ? "s" : ""}${same ? `, one with this fee` : ""}. <button type="button" id="provideInstead">Provide liquidity to ${same ? "it" : "one"} instead</button></div>`);
  }
  $("openChecks").innerHTML = checks.join("");
  const pi = $("provideInstead");
  if (pi) pi.onclick = () => { const p = existing.find((x) => x.fee === open.fee) || existing[0]; sel.liq = pools.indexOf(p); sel.tab = "dep"; render(); $("provide").scrollIntoView({ behavior: "smooth" }); };

  const decA = ca?.ok ? ca.decimals : null, decB = cb?.ok ? cb.decimals : null;
  $("openALab").textContent = open.a ? sym(open.a) : "A";
  $("openBLab").textContent = open.b ? sym(open.b) : "B";
  const balA = open.a && open.infoA ? spendableOf(open.a, open.infoA.owner) : 0n;
  const balB = open.b && open.infoB ? spendableOf(open.b, open.infoB.owner) : 0n;
  $("openABal").textContent = user && decA != null ? fmt(balA, decA) : "—";
  $("openBBal").textContent = user && decB != null ? fmt(balB, decB) : "—";
  const x = parseUnits($("openAmtA").value, decA), y = parseUnits($("openAmtB").value, decB);
  $("openAUsd").textContent = x ? usd(x, decA, open.a) : "";
  $("openBUsd").textContent = y ? usd(y, decB, open.b) : "";

  // the opening price, against the market's
  const pa = open.a ? tokens.info(open.a).usd : null, pb = open.b ? tokens.info(open.b).usd : null;
  const market = pa && pb ? pa / pb : null;
  let box = "";
  if (decA != null && decB != null) {
    if (x && y) {
      const p = ratio(y, decB, x, decA);
      box += `<div class="line"><span>Opening price</span><b>1 ${esc(sym(open.a))} = ${num(p)} ${esc(sym(open.b))}</b></div>`;
      box += `<div class="line"><span></span><span>1 ${esc(sym(open.b))} = ${num(1 / p)} ${esc(sym(open.a))}</span></div>`;
      if (market) {
        const off = p / market - 1;
        box += `<div class="line"><span>Market price (Jupiter)</span><b>1 ${esc(sym(open.a))} = ${num(market)} ${esc(sym(open.b))}</b></div>`;
        box += `<div class="line ${Math.abs(off) > 0.02 ? "off" : "close"}">${Math.abs(off) > 0.02
          ? `Your price is ${(Math.abs(off) * 100).toFixed(1)}% ${off > 0 ? "above" : "below"} the market's: anyone can trade it back to the market price at your deposit's expense.`
          : "Within 2% of the market price."}</div>`;
      }
    } else if (market) {
      box += `<div class="line"><span>Market price (Jupiter)</span><b>1 ${esc(sym(open.a))} = ${num(market)} ${esc(sym(open.b))}</b></div>`;
    }
    if (market && x) box += `<button type="button" id="matchMarket">Set ${esc(sym(open.b))} to the market price</button>`;
    if (!market && x && y) box += `<div class="line">No market price is known for ${pa ? esc(sym(open.b)) : esc(sym(open.a))}: make sure your price is the one you mean.</div>`;
  }
  $("openPrice").innerHTML = box;
  $("openPrice").hidden = !box;
  const mm = $("matchMarket");
  if (mm) mm.onclick = () => {
    const units = Math.round((Number(x) / 10 ** decA) * market * 10 ** decB);
    $("openAmtB").value = plain(BigInt(units), decB);
    renderOpen();
  };

  let facts = "";
  if (x && y) {
    const s = amm.firstShares(x, y);
    facts += fact("LP tokens for you", fmt(s > amm.LOCKED ? s - amm.LOCKED : 0n, 9));
    if (pa || pb) {
      const v = (pa ? (Number(x) / 10 ** decA) * pa : 0) + (pb ? (Number(y) / 10 ** decB) * pb : 0);
      if (pa && pb) facts += fact("Deposit value", "≈ $" + v.toLocaleString("en-US", { maximumFractionDigits: 2 }));
    }
  }
  facts += fact("Rent, kept in the pool's accounts", "≈ 0.009 SOL");
  $("openFacts").innerHTML = facts;

  // the two steps
  for (const li of $("openSteps").children) li.className = open.opened ? (li.dataset.s === "1" ? "done" : "now") : (li.dataset.s === "1" ? "now" : "");
  const ready = open.a && open.b && ca?.ok && cb?.ok && x && y && amm.firstShares(x, y) > amm.LOCKED;
  const enough = x <= balA && y <= balB;
  go.disabled = !(user && program && ready && enough);
  go.textContent = !user ? "Connect a wallet" : !open.a || !open.b ? "Select two tokens" : !(ca?.ok && cb?.ok) ? "Can't pool this token"
    : !(x && y) ? "Enter both first deposits" : !enough ? `Not enough ${x > balA ? sym(open.a) : sym(open.b)}`
    : amm.firstShares(x, y) <= amm.LOCKED ? "First deposit too small" : open.opened ? "Make the first deposit" : "Open the pool";
  if (!user) go.disabled = false;
}

function render() {
  if (sel.liq >= pools.length) sel.liq = 0;
  poolOptions("liqPool", sel.liq);
  renderSwap(); renderPools(); renderLiquidity(); renderOpen();
}

// ------------------------------------------------------------------ actions

function toast(text, kind = "", link = null) {
  const t = document.createElement("div");
  t.className = `toast px ${kind}`;
  t.textContent = text;
  if (link) { const a = document.createElement("a"); a.href = link; a.target = "_blank"; a.rel = "noopener"; a.textContent = " View ↗"; t.append(a); }
  $("toasts").append(t);
  setTimeout(() => t.remove(), kind === "bad" ? 12000 : 8000);
}

async function run(button, label, build, after) {
  if (!user) { showWallets(); $("walletDialog").showModal(); return false; }
  const was = button.textContent;
  button.disabled = true; button.textContent = "Waiting for the wallet…";
  let ok = false;
  try {
    const built = await build();
    button.textContent = "Sending…";
    const sig = await amm.send(connection, user, built, walletSign);
    toast(`${label}: done.`, "ok", explorer("tx", sig));
    ok = true;
    if (after) await after(built);
  } catch (e) {
    toast(`${label}: ${amm.explain(e)}`, "bad");
  } finally {
    button.textContent = was;
    held = null;
    await loadPools();
  }
  return ok;
}

$("swapGo").onclick = () => {
  const amountText = $("swapIn").value;
  run($("swapGo"), "Swap", () => {
    const fi = tokens.info(sel.from);
    const first = route(sel.from, sel.to, null).best;
    const decIn = first ? (first.aToB ? first.p.decA : first.p.decB) : fi.decimals;
    const amount = parseUnits(amountText, decIn);
    const { best } = route(sel.from, sel.to, amount);
    return amm.swapTx(program, best.p, user, best.aToB, amount, amm.atLeast(best.out, settings.slip), settings.prio);
  }, () => { $("swapIn").value = ""; });
};
$("depGo").onclick = () => {
  const p = pools[sel.liq]; if (!p && user) return;
  run($("depGo"), "Deposit", () => {
    const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
    const q = amm.depositQuote(p, a, b);
    return amm.depositTx(program, p, user, a, b, amm.atLeast(q.shares, settings.slip), settings.prio);
  }, () => { $("depA").value = $("depB").value = ""; });
};
$("wdGo").onclick = () => {
  const p = pools[sel.liq]; if (!p && user) return;
  run($("wdGo"), "Withdraw", () => {
    const s = parseUnits($("wdAmt").value, 9);
    const q = amm.withdrawQuote(p, s);
    return amm.withdrawTx(program, p, user, s, amm.atLeast(q.outA, settings.slip), amm.atLeast(q.outB, settings.slip), settings.prio);
  }, () => { $("wdAmt").value = ""; });
};
$("openGo").onclick = async () => {
  const ca = tokens.poolable(open.infoA), cb = tokens.poolable(open.infoB);
  const x = parseUnits($("openAmtA").value, ca.decimals), y = parseUnits($("openAmtB").value, cb.decimals);
  if (!open.opened) {
    const ok = await run($("openGo"), "Open the pool", async () => {
      const built = await amm.openPoolTx(connection, program, user, new PublicKey(open.a), new PublicKey(open.b), open.fee, settings.prio);
      open.pending = built.pool;
      return built;
    }, async () => { open.opened = open.pending; });
    if (!ok) return;
    toast("The pool is open. Now its first deposit, which sets its price.");
  }
  const done = await run($("openGo"), "First deposit", () => amm.depositTx(program, open.opened, user, x, y, 0n, settings.prio));
  if (done) {
    open.opened = null;
    $("openAmtA").value = $("openAmtB").value = "";
    renderOpen();
  }
};

// ------------------------------------------------------------------ inputs

setUpPicker();
async function choose(title, not) { return pickToken({ title, wallet: user ? heldTokens : null, not }); }

$("swapInBtn").onclick = async () => {
  const m = await choose("You pay", "");
  if (!m) return;
  if (m === sel.to) sel.to = sel.from;
  sel.from = m; await tokens.prices([m]); renderSwap();
};
$("swapOutBtn").onclick = async () => {
  const m = await choose("You receive", "");
  if (!m) return;
  if (m === sel.from) sel.from = sel.to || SOL;
  sel.to = m; await tokens.prices([m]); renderSwap();
};
$("swapFlip").onclick = () => { if (!sel.to) return; [sel.from, sel.to] = [sel.to, sel.from]; $("swapIn").value = ""; renderSwap(); };
$("swapIn").oninput = renderSwap;
$("swapMax").onclick = () => {
  if (!user) return;
  const r = route(sel.from, sel.to, null).best;
  const dec = r ? (r.aToB ? r.p.decA : r.p.decB) : tokens.info(sel.from).decimals;
  const prog = r ? (r.aToB ? r.p.progA : r.p.progB) : amm.TOKEN;
  if (dec != null) { $("swapIn").value = plain(spendableOf(sel.from, prog), dec); renderSwap(); }
};

$("openABtn").onclick = async () => {
  const m = await choose("First token", open.b || ""); if (!m) return;
  open.a = m; open.opened = null; await refreshOpenMints(); renderOpen();
};
$("openBBtn").onclick = async () => {
  const m = await choose("Second token", open.a || ""); if (!m) return;
  open.b = m; open.opened = null; await refreshOpenMints(); renderOpen();
};
$("openFlip").onclick = async () => {
  [open.a, open.b] = [open.b, open.a];
  [open.infoA, open.infoB] = [open.infoB, open.infoA];
  const xa = $("openAmtA").value; $("openAmtA").value = $("openAmtB").value; $("openAmtB").value = xa;
  open.opened = null; renderOpen();
};
$("openTiers").onclick = (e) => { const b = e.target.closest("button"); if (b) { open.fee = Number(b.dataset.fee); open.opened = null; renderOpen(); } };
for (const id of ["openAmtA", "openAmtB"]) $(id).oninput = () => renderOpen();
$("openAMax").onclick = () => { const c = tokens.poolable(open.infoA); if (user && c.ok) { $("openAmtA").value = plain(spendableOf(open.a, open.infoA.owner), c.decimals); renderOpen(); } };
$("openBMax").onclick = () => { const c = tokens.poolable(open.infoB); if (user && c.ok) { $("openAmtB").value = plain(spendableOf(open.b, open.infoB.owner), c.decimals); renderOpen(); } };

$("liqPool").onchange = (e) => { sel.liq = Number(e.target.value); renderLiquidity(); };
$("poolSearch").oninput = renderPools;
$("poolRows").onclick = (e) => {
  const b = e.target.closest("button"); if (!b) return;
  if (b.dataset.swap) { const p = pools[Number(b.dataset.swap)]; sel.from = key(p.mintA); sel.to = key(p.mintB); render(); $("swap").scrollIntoView({ behavior: "smooth" }); }
  if (b.dataset.liq) { sel.liq = Number(b.dataset.liq); render(); $("provide").scrollIntoView({ behavior: "smooth" }); }
};
// a deposit follows the pool's price: the amount typed sets the other
function follow(side) {
  const p = pools[sel.liq]; if (!p || p.shares === 0n) { renderLiquidity(); return; }
  if (side === "A") { const a = parseUnits($("depA").value, p.decA); $("depB").value = a ? plain((a * p.resB + p.resA - 1n) / p.resA, p.decB) : ""; }
  else { const b = parseUnits($("depB").value, p.decB); $("depA").value = b ? plain((b * p.resA + p.resB - 1n) / p.resB, p.decA) : ""; }
  renderLiquidity();
}
$("depA").oninput = () => follow("A");
$("depB").oninput = () => follow("B");
$("depAMax").onclick = () => { const p = pools[sel.liq]; if (p && user) { $("depA").value = plain(spendable(p, "A"), p.decA); follow("A"); } };
$("depBMax").onclick = () => { const p = pools[sel.liq]; if (p && user) { $("depB").value = plain(spendable(p, "B"), p.decB); follow("B"); } };
$("wdAmt").oninput = renderLiquidity;
document.querySelectorAll(".pcts button").forEach((b) => b.onclick = () => {
  const p = pools[sel.liq]; if (!p) return;
  $("wdAmt").value = plain((lpHeld(p) * BigInt(b.dataset.p)) / 100n, 9); renderLiquidity();
});
$("tabDep").onclick = () => { sel.tab = "dep"; renderLiquidity(); };
$("tabWd").onclick = () => { sel.tab = "wd"; renderLiquidity(); };

$("connect").onclick = async () => {
  if (user) { try { await wallet.features["standard:disconnect"]?.disconnect(); } catch {} wallet = account = user = null; localStorage.removeItem("amm.wallet"); onWallet(); return; }
  showWallets(); $("walletDialog").showModal();
};
$("walletDialog").onclick = (e) => { if (e.target === $("walletDialog")) $("walletDialog").close(); };
$("settings").onclick = () => {
  $("setRpc").value = settings.rpc; $("setSlip").value = settings.slip / 100; $("setPrio").value = settings.prio;
  $("settingsDialog").showModal();
};
$("settingsDialog").onclick = (e) => { if (e.target === $("settingsDialog")) $("settingsDialog").close(); };
$("setSave").onclick = () => {
  settings.rpc = $("setRpc").value.trim() || settings.rpc;
  settings.slip = Math.max(1, Math.min(5000, Math.round(Number($("setSlip").value) * 100) || 50));
  settings.prio = Math.max(0, Math.round(Number($("setPrio").value) || 0));
  localStorage.setItem("amm.rpc", settings.rpc); localStorage.setItem("amm.slip", settings.slip); localStorage.setItem("amm.prio", settings.prio);
  connection = new Connection(settings.rpc, "confirmed");
  $("settingsDialog").close();
  loadPools();
};

// ------------------------------------------------------------------ start

function status(kind, text) {
  $("state").className = `state tag ${kind}`;
  $("state-text").textContent = text;
}
for (const id of ["source", "sourceBtn", "footSource"]) $(id).href = cfg.source || "#";
if (!program) {
  $("notice").textContent = "The program has not been deployed yet: this page will trade once its address is set in config.js.";
  status("down", "not deployed");
} else {
  const link = explorer("account", program.toBase58());
  $("h-program").innerHTML = `<a href="${link}" target="_blank" rel="noopener">${tokens.short(program)}</a>`;
  $("footProgram").href = link;
}
// blue and night, as on leanclient.app
const root = document.documentElement;
const showTheme = () => { $("theme-name").textContent = root.dataset.theme === "night" ? "Blue" : "Night"; };
$("theme").onclick = () => {
  root.dataset.theme = root.dataset.theme === "night" ? "blue" : "night";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
  showTheme();
};
showTheme();
addEventListener("scroll", () => $("nav").classList.toggle("scrolled", scrollY > 8), { passive: true });

render();
tokens.lookup(tokens.POPULAR).then(() => tokens.prices([SOL])).then(() => refreshOpenMints()).then(renderOpen).catch(() => {});
loadPools();
setInterval(() => { if (document.visibilityState === "visible") loadPools(); }, 20000);
// reconnect the wallet used last, once it has registered
setTimeout(async () => {
  const last = localStorage.getItem("amm.wallet");
  const w = usable().find((x) => x.name === last);
  if (!w) return;
  try {
    const r = await w.features["standard:connect"].connect({ silent: true });
    const acc = (r.accounts || w.accounts)[0];
    if (acc) { wallet = w; account = acc; user = new PublicKey(acc.address); onWallet(); }
  } catch {}
}, 400);
