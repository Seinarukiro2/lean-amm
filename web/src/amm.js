// Lean AMM, as a client sees it: the program's accounts and instructions, the pool's arithmetic (the
// same formulas the program computes and LeanAmm.Math proves things about), and the transactions the
// market page sends. Nothing here holds a key: transactions are built and handed to a wallet to sign.

import {
  ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
} from "@solana/web3.js";
import { sha256 } from "@noble/hashes/sha256";
import { Buffer } from "buffer";

export const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
export const TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
export const ATA = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const WSOL = new PublicKey("So11111111111111111111111111111111111111112");
export const POOL_SIZE = 256;
export const MAGIC = Buffer.from("LEANAMM1");
export const LOCKED = 1000n;
export const FEES = [1, 5, 30, 100]; // hundredths of a percent: 0.01%, 0.05%, 0.3%, 1%

// ------------------------------------------------------------------ lean-token

// lean-token is SPL Token written in Lean: the same instructions and account layouts under its own
// address, which `config.js` gives (the program is built for one deployment of it). The associated
// token account program serves SPL Token and Token-2022 only, so a lean-token account is an account
// derived from its owner and a seed instead: found without a search, and made by its owner.
export const lean = {
  program: null, // lean-token's address, if this market trades its tokens
  present: new Set(), // the lean-token accounts known to exist: unlike an associated account, one is made only once
};
export const useLeanToken = (address) => { lean.program = address ? new PublicKey(address) : null; };
export const isLean = (tokenProgram) => !!lean.program && lean.program.equals(tokenProgram);
/** Notes which of these accounts exist (`infos` as `getMultipleAccountsInfo` gives them). */
export function notePresent(addresses, infos) {
  addresses.forEach((a, k) => { if (infos[k]) lean.present.add(a.toBase58()); else lean.present.delete(a.toBase58()); });
}
/** Rent for a token account's 165 bytes. */
export const TOKEN_ACCOUNT_RENT = 2_039_280;

const withSeed = (base, seed, owner) => new PublicKey(sha256(Buffer.concat([base.toBuffer(), Buffer.from(seed), owner.toBuffer()])));
const seedFor = (address, tag = "") => address.toBase58().slice(0, 32 - tag.length) + tag;

// ------------------------------------------------------------------ addresses

export const authority = (program, pool) => PublicKey.findProgramAddressSync([Buffer.from("auth"), pool.toBuffer()], program);
export const ataOf = (owner, mint, tokenProgram) =>
  PublicKey.findProgramAddressSync([owner.toBuffer(), tokenProgram.toBuffer(), mint.toBuffer()], ATA)[0];
/** The token account of `owner` for `mint`: the associated one, or for lean-token the one derived from
 * the owner with the mint as the seed. */
export const tokenAccountOf = (owner, mint, tokenProgram) =>
  isLean(tokenProgram) ? withSeed(owner, seedFor(mint), tokenProgram) : ataOf(owner, mint, tokenProgram);

// ------------------------------------------------------------------ the pool account

const u64 = (b, o) => b.readBigUInt64LE(o);
const key = (b, o) => new PublicKey(b.subarray(o, o + 32));

export function parsePool(address, data) {
  const b = Buffer.from(data);
  if (b.length !== POOL_SIZE || !b.subarray(0, 8).equals(MAGIC)) return null;
  return {
    address, bump: b[8], decA: b[9], decB: b[10], fee: b.readUInt16LE(12),
    mintA: key(b, 16), mintB: key(b, 48), vaultA: key(b, 80), vaultB: key(b, 112),
    lpMint: key(b, 144), auth: key(b, 176),
    resA: u64(b, 208), resB: u64(b, 216), shares: u64(b, 224),
  };
}

export async function fetchPools(connection, program) {
  const accounts = await connection.getProgramAccounts(program, {
    filters: [{ dataSize: POOL_SIZE }, { memcmp: { offset: 0, bytes: "DkvLjahoKdr" /* "LEANAMM1" in base58 */ } }],
  });
  return accounts.map((a) => parsePool(a.pubkey, a.account.data)).filter(Boolean);
}

// ------------------------------------------------------------------ the arithmetic (LeanAmm.Math)

const isqrt = (x) => {
  if (x < 2n) return x;
  let y = BigInt(Math.floor(Math.sqrt(Number(x))));
  while (y * y > x) y -= 1n;
  while ((y + 1n) * (y + 1n) <= x) y += 1n;
  return y;
};
const MAX64 = (1n << 64n) - 1n;

/** What a swap of `amountIn` pays out: the fee stays in the pool. */
export function swapOut(resIn, resOut, amountIn, fee) {
  const after = (amountIn * BigInt(10000 - fee)) / 10000n;
  if (resIn + after === 0n) return 0n;
  return (after * resOut) / (resIn + after);
}

/** Shares a first deposit gets (before the 1,000 locked): √(a·b), or √a·√b where a·b does not fit. */
export const firstShares = (a, b) => (a * b <= MAX64 ? isqrt(a * b) : isqrt(a) * isqrt(b));

/** A later deposit of up to maxA and maxB: its shares, and what it pays for them, rounded up. */
export function depositQuote(pool, maxA, maxB) {
  if (pool.shares === 0n) {
    const s = firstShares(maxA, maxB);
    return { shares: s > LOCKED ? s - LOCKED : 0n, payA: maxA, payB: maxB };
  }
  const sA = (maxA * pool.shares) / pool.resA;
  const sB = (maxB * pool.shares) / pool.resB;
  const shares = sA < sB ? sA : sB;
  const ceil = (x, r) => (x * r + pool.shares - 1n) / pool.shares;
  return { shares, payA: ceil(shares, pool.resA), payB: ceil(shares, pool.resB) };
}

/** What withdrawing `shares` pays, rounded down. */
export const withdrawQuote = (pool, shares) => ({
  outA: pool.shares === 0n ? 0n : (shares * pool.resA) / pool.shares,
  outB: pool.shares === 0n ? 0n : (shares * pool.resB) / pool.shares,
});

/** Least acceptable amount for a slippage tolerance in hundredths of a percent. */
export const atLeast = (amount, slipBps) => (amount * BigInt(10000 - slipBps)) / 10000n;

// ------------------------------------------------------------------ instructions

const le64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
const meta = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner });

export function openPoolIx(program, p) {
  const data = Buffer.alloc(4);
  data[0] = 0; data[1] = p.bump; data.writeUInt16LE(p.fee, 2);
  return new TransactionInstruction({
    programId: program, data,
    keys: [meta(p.address, true, true), meta(p.auth, true), meta(p.mintA, false), meta(p.mintB, false),
      meta(p.vaultA, false), meta(p.vaultB, false), meta(p.lpMint, false), meta(SystemProgram.programId, false),
      meta(TOKEN, false), meta(p.progA, false), meta(p.progB, false)],
  });
}

function liquidityIx(program, p, user, accs, op, x, y, z) {
  return new TransactionInstruction({
    programId: program, data: Buffer.concat([Buffer.from([op]), le64(x), le64(y), le64(z)]),
    keys: [meta(user, false, true), meta(p.address, true), meta(p.auth, false), meta(p.mintA, false), meta(p.mintB, false),
      meta(p.vaultA, true), meta(p.vaultB, true), meta(accs.a, true), meta(accs.b, true), meta(p.lpMint, true), meta(accs.lp, true),
      meta(TOKEN, false), meta(p.progA, false), meta(p.progB, false)],
  });
}

export const depositIx = (program, p, user, accs, maxA, maxB, minShares) => liquidityIx(program, p, user, accs, 1, maxA, maxB, minShares);
export const withdrawIx = (program, p, user, accs, shares, minA, minB) => liquidityIx(program, p, user, accs, 3, shares, minA, minB);

export function swapIx(program, p, user, accs, aToB, amountIn, minOut) {
  const [mi, mo, vi, vo, ui, uo, pi, po] = aToB
    ? [p.mintA, p.mintB, p.vaultA, p.vaultB, accs.a, accs.b, p.progA, p.progB]
    : [p.mintB, p.mintA, p.vaultB, p.vaultA, accs.b, accs.a, p.progB, p.progA];
  return new TransactionInstruction({
    programId: program, data: Buffer.concat([Buffer.from([2, aToB ? 0 : 1]), le64(amountIn), le64(minOut)]),
    keys: [meta(user, false, true), meta(p.address, true), meta(p.auth, false), meta(mi, false), meta(mo, false),
      meta(vi, true), meta(vo, true), meta(ui, true), meta(uo, true), meta(pi, false), meta(po, false)],
  });
}

export const createAtaIx = (payer, owner, mint, tokenProgram) => new TransactionInstruction({
  programId: ATA, data: Buffer.from([1]),
  keys: [meta(payer, true, true), meta(ataOf(owner, mint, tokenProgram), true), meta(owner, false), meta(mint, false),
    meta(SystemProgram.programId, false), meta(tokenProgram, false)],
});
const initAccountIx = (account, mint, owner, tokenProgram) => new TransactionInstruction({
  programId: tokenProgram, data: Buffer.concat([Buffer.from([18]), owner.toBuffer()]), keys: [meta(account, true), meta(mint, false)],
});
/** A lean-token account for `mint`, of `owner`, at the address derived from `payer` and `seed`. */
function leanAccountIxs(payer, seed, mint, owner) {
  const account = withSeed(payer, seed, lean.program);
  return [SystemProgram.createAccountWithSeed({
    fromPubkey: payer, newAccountPubkey: account, basePubkey: payer, seed, lamports: TOKEN_ACCOUNT_RENT, space: 165, programId: lean.program,
  }), initAccountIx(account, mint, owner, lean.program)];
}
/** Instructions that make sure `user` has a token account for `mint`. */
export function ensureAccountIxs(user, mint, tokenProgram) {
  if (!isLean(tokenProgram)) return [createAtaIx(user, user, mint, tokenProgram)];
  return lean.present.has(tokenAccountOf(user, mint, tokenProgram).toBase58()) ? [] : leanAccountIxs(user, seedFor(mint), mint, user);
}
const syncNativeIx = (account) => new TransactionInstruction({ programId: TOKEN, data: Buffer.from([17]), keys: [meta(account, true)] });
const closeIx = (account, owner) => new TransactionInstruction({
  programId: TOKEN, data: Buffer.from([9]), keys: [meta(account, true), meta(owner, true), meta(owner, false, true)],
});
const initMintIx = (mint, decimals, authorityKey) => new TransactionInstruction({
  programId: TOKEN, data: Buffer.concat([Buffer.from([20, decimals]), authorityKey.toBuffer(), Buffer.from([0])]),
  keys: [meta(mint, true)],
});

// ------------------------------------------------------------------ transactions

/** The token program each of the pool's mints belongs to. */
export async function withPrograms(connection, pool) {
  const [a, b] = await connection.getMultipleAccountsInfo([pool.mintA, pool.mintB]);
  if (!a || !b) throw new Error("a mint of this pool is missing");
  return { ...pool, progA: a.owner, progB: b.owner };
}

/** The user's token accounts for a pool (associated ones, or lean-token's; wrapped SOL for SOL). */
export const userAccounts = (p, user) => ({
  a: tokenAccountOf(user, p.mintA, p.progA), b: tokenAccountOf(user, p.mintB, p.progB), lp: ataOf(user, p.lpMint, TOKEN),
});

function budget(units, microLamports) {
  const ixs = [ComputeBudgetProgram.setComputeUnitLimit({ units })];
  if (microLamports > 0) ixs.push(ComputeBudgetProgram.setComputeUnitPrice({ microLamports }));
  return ixs;
}

/** Instructions that put `lamports` of SOL into the user's wrapped-SOL account (made if need be). */
function wrap(user, account, lamports) {
  return [createAtaIx(user, user, WSOL, TOKEN), SystemProgram.transfer({ fromPubkey: user, toPubkey: account, lamports }), syncNativeIx(account)];
}

/** A swap of `amountIn` (A for B if aToB), paying at least `minOut`. SOL in or out is wrapped and unwrapped. */
export function swapTx(program, p, user, aToB, amountIn, minOut, priority = 0) {
  const accs = userAccounts(p, user);
  const [mintIn, mintOut, progOut, accIn] = aToB ? [p.mintA, p.mintB, p.progB, accs.a] : [p.mintB, p.mintA, p.progA, accs.b];
  const tx = new Transaction().add(...budget(80_000, priority));
  if (mintIn.equals(WSOL)) tx.add(...wrap(user, accIn, amountIn));
  for (const ix of ensureAccountIxs(user, mintOut, progOut)) tx.add(ix);
  tx.add(swapIx(program, p, user, accs, aToB, amountIn, minOut));
  if (mintIn.equals(WSOL) || mintOut.equals(WSOL)) tx.add(closeIx(ataOf(user, WSOL, TOKEN), user));
  return { tx, signers: [] };
}

export function depositTx(program, p, user, maxA, maxB, minShares, priority = 0) {
  const accs = userAccounts(p, user);
  const tx = new Transaction().add(...budget(120_000, priority));
  if (p.mintA.equals(WSOL)) tx.add(...wrap(user, accs.a, maxA));
  if (p.mintB.equals(WSOL)) tx.add(...wrap(user, accs.b, maxB));
  tx.add(createAtaIx(user, user, p.lpMint, TOKEN));
  tx.add(depositIx(program, p, user, accs, maxA, maxB, minShares));
  if (p.mintA.equals(WSOL) || p.mintB.equals(WSOL)) tx.add(closeIx(ataOf(user, WSOL, TOKEN), user));
  return { tx, signers: [] };
}

export function withdrawTx(program, p, user, shares, minA, minB, priority = 0) {
  const accs = userAccounts(p, user);
  const tx = new Transaction().add(...budget(120_000, priority));
  for (const ix of [...ensureAccountIxs(user, p.mintA, p.progA), ...ensureAccountIxs(user, p.mintB, p.progB)]) tx.add(ix);
  tx.add(withdrawIx(program, p, user, accs, shares, minA, minB));
  if (p.mintA.equals(WSOL) || p.mintB.equals(WSOL)) tx.add(closeIx(ataOf(user, WSOL, TOKEN), user));
  return { tx, signers: [] };
}

/** Opening a pool of `mintA` and `mintB` with a fee of `fee`: a new pool account and LP mint (keypairs
 * made here, which sign this transaction once and are then of no use), the vaults as associated token
 * accounts of the pool's authority (for lean-token, accounts derived from the payer and the pool),
 * and the program's OpenPool. Returns the pool as it will be. */
export async function openPoolTx(connection, program, payer, mintA, mintB, fee, priority = 0) {
  const [infoA, infoB] = await connection.getMultipleAccountsInfo([mintA, mintB]);
  if (!infoA || !infoB) throw new Error("no such mint");
  const poolKey = Keypair.generate();
  const lpKey = Keypair.generate();
  const [auth, bump] = authority(program, poolKey.publicKey);
  const vaultSeed = (side) => seedFor(poolKey.publicKey, side);
  const vaultOf = (mint, prog, side) => (isLean(prog) ? withSeed(payer, vaultSeed(side), prog) : ataOf(auth, mint, prog));
  const vaultIxs = (mint, prog, side) => (isLean(prog) ? leanAccountIxs(payer, vaultSeed(side), mint, auth) : [createAtaIx(payer, auth, mint, prog)]);
  const p = {
    address: poolKey.publicKey, auth, bump, fee, mintA, mintB, progA: infoA.owner, progB: infoB.owner,
    vaultA: vaultOf(mintA, infoA.owner, "a"), vaultB: vaultOf(mintB, infoB.owner, "b"), lpMint: lpKey.publicKey,
    decA: infoA.data[44], decB: infoB.data[44], resA: 0n, resB: 0n, shares: 0n,
  };
  const [poolRent, mintRent] = await Promise.all([
    connection.getMinimumBalanceForRentExemption(POOL_SIZE), connection.getMinimumBalanceForRentExemption(82)]);
  const tx = new Transaction().add(...budget(100_000, priority),
    SystemProgram.createAccount({ fromPubkey: payer, newAccountPubkey: poolKey.publicKey, lamports: poolRent, space: POOL_SIZE, programId: program }),
    SystemProgram.createAccount({ fromPubkey: payer, newAccountPubkey: lpKey.publicKey, lamports: mintRent, space: 82, programId: TOKEN }),
    initMintIx(lpKey.publicKey, 9, auth),
    ...vaultIxs(mintA, p.progA, "a"), ...vaultIxs(mintB, p.progB, "b"),
    openPoolIx(program, p));
  return { tx, signers: [poolKey, lpKey], pool: p };
}

/** Sends a transaction: the extra keypairs sign it, then `sign` (the wallet's, or a keypair's in tests). */
export async function send(connection, payer, built, sign) {
  const { blockhash, lastValidBlockHeight } = await connection.getLatestBlockhash("confirmed");
  built.tx.feePayer = payer;
  built.tx.recentBlockhash = blockhash;
  if (built.signers.length) built.tx.partialSign(...built.signers);
  const signature = await sign(built.tx);
  // followed by asking, not by a websocket: the page may reach the chain through a relay that has none
  for (;;) {
    const s = (await connection.getSignatureStatuses([signature])).value[0];
    if (s?.err) throw new Error(`the transaction failed: ${JSON.stringify(s.err)}`);
    if (s && (s.confirmationStatus === "confirmed" || s.confirmationStatus === "finalized")) return signature;
    if ((await connection.getBlockHeight("confirmed")) > lastValidBlockHeight) throw new Error("the transaction expired before it landed: try again");
    await new Promise((r) => setTimeout(r, 1000));
  }
}

/** Why the program refused, in words, from its error. */
export function explain(err) {
  const s = String(err?.message ?? err);
  if (s.includes("InvalidArgument") || s.includes('"Custom":8589934592') || s.includes("0x200000000")) return "the price moved past your slippage limit, or the amount is too small";
  if (s.includes('"Custom":1') || s.includes("insufficient")) return "not enough tokens or SOL";
  if (s.includes("InvalidAccountData")) return "the program refused an account (for a new pool: a token with a transfer fee, hook, permanent delegate or other unsupported extension)";
  return s.length > 200 ? s.slice(0, 200) + "…" : s;
}
