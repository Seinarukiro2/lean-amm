// The market page's transactions for lean-token's tokens, sent to a local validator running both programs:
//   node test/lean-token.mjs <RPC> <AMM PROGRAM> <LEAN-TOKEN PROGRAM> <WALLET KEYPAIR FILE>
// A pool of two lean-token tokens is opened, funded, swapped on and emptied through src/amm.js, as the
// page does it. lean-token has no associated token accounts: src/amm.js derives the accounts it uses.
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { Buffer } from "buffer";
import { readFileSync } from "fs";
import * as amm from "../src/amm.js";
import * as tokens from "../src/tokens.js";

const [rpc, programId, leanTokenId, walletFile] = process.argv.slice(2);
const connection = new Connection(rpc, "confirmed");
const program = new PublicKey(programId);
amm.useLeanToken(leanTokenId);
const LEAN = amm.lean.program;
const wallet = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(walletFile, "utf8"))));
const user = wallet.publicKey;

const sign = async (tx) => { tx.partialSign(wallet); return connection.sendRawTransaction(tx.serialize()); };
const send = (built) => amm.send(connection, user, built, sign);
let failed = 0;
const check = (what, ok, detail = "") => { console.log(`${ok ? "ok  " : "FAIL"}  ${what}${detail ? ` (${detail})` : ""}`); if (!ok) failed++; };
const units = async (signature) => (await connection.getTransaction(signature, { commitment: "confirmed", maxSupportedTransactionVersion: 0 })).meta.computeUnitsConsumed;
const balance = async (a) => { const i = await connection.getAccountInfo(a); return i ? i.data.readBigUInt64LE(64) : 0n; };
/** Tells src/amm.js which of the user's accounts for a pool exist, as the page does after reading balances. */
async function note(p) {
  const accs = Object.values(amm.userAccounts(p, user));
  amm.notePresent(accs, await connection.getMultipleAccountsInfo(accs));
}

/** A lean-token mint, with `amount` of it in the user's account. */
async function mint(decimals, amount) {
  const m = Keypair.generate();
  const rent = await connection.getMinimumBalanceForRentExemption(82);
  const account = amm.tokenAccountOf(user, m.publicKey, LEAN);
  const le64 = Buffer.alloc(8); le64.writeBigUInt64LE(amount);
  const tx = new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: user, newAccountPubkey: m.publicKey, lamports: rent, space: 82, programId: LEAN }),
    new TransactionInstruction({ programId: LEAN, keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }],
      data: Buffer.concat([Buffer.from([20, decimals]), user.toBuffer(), Buffer.from([0])]) }),
    ...amm.ensureAccountIxs(user, m.publicKey, LEAN),
    new TransactionInstruction({ programId: LEAN, data: Buffer.concat([Buffer.from([7]), le64]),
      keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }, { pubkey: account, isWritable: true, isSigner: false }, { pubkey: user, isWritable: false, isSigner: true }] }));
  await send({ tx, signers: [m] });
  return m.publicKey;
}

async function pool(address) { return amm.withPrograms(connection, (await amm.fetchPools(connection, program)).find((x) => x.address.equals(address))); }

const mintA = await mint(6, 10_000_000_000n);
const mintB = await mint(9, 10_000_000_000_000n);
const held = await tokens.walletTokens(connection, user).catch(() => []);
check("the wallet's lean-token balances are found", [mintA, mintB].every((m) => held.some((t) => t.mint === m.toBase58() && t.amount > 0n)));
const [infoA] = await connection.getMultipleAccountsInfo([mintA]);
check("a lean-token mint can be pooled", tokens.poolable(infoA).ok === true && tokens.poolable(infoA).decimals === 6);

const opened = await amm.openPoolTx(connection, program, user, mintA, mintB, 30);
let signature = await send(opened);
let p = await pool(opened.pool.address);
check("a pool of two lean-token tokens opens and is listed", !!p && p.fee === 30 && p.shares === 0n && amm.isLean(p.progA) && amm.isLean(p.progB), `${await units(signature)} units`);

await note(p);
signature = await send(amm.depositTx(program, p, user, 2_000_000_000n, 3_000_000_000_000n, 0n));
p = await pool(p.address);
const first = amm.firstShares(2_000_000_000n, 3_000_000_000_000n);
check("the first deposit", p.shares === first && p.resA === 2_000_000_000n, `${first - amm.LOCKED} shares, ${await units(signature)} units`);

const accs = amm.userAccounts(p, user);
for (const aToB of [true, false]) {
  const amount = aToB ? 100_000_000n : 50_000_000_000n;
  const out = aToB ? amm.swapOut(p.resA, p.resB, amount, p.fee) : amm.swapOut(p.resB, p.resA, amount, p.fee);
  const before = await balance(aToB ? accs.b : accs.a);
  await note(p);
  signature = await send(amm.swapTx(program, p, user, aToB, amount, amm.atLeast(out, 50)));
  const got = (await balance(aToB ? accs.b : accs.a)) - before;
  check(`a swap ${aToB ? "A for B" : "B for A"} gets the quote`, got === out, `${out}, ${await units(signature)} units`);
  p = await pool(p.address);
}

const mine = await balance(accs.lp);
const q = amm.withdrawQuote(p, mine);
await note(p);
signature = await send(amm.withdrawTx(program, p, user, mine, amm.atLeast(q.outA, 10), amm.atLeast(q.outB, 10)));
p = await pool(p.address);
check("everything withdrawn but the locked shares", p.shares === amm.LOCKED && (await balance(accs.lp)) === 0n, `${await units(signature)} units`);

// a fresh pool left funded, for a look at the page
const kept = await amm.openPoolTx(connection, program, user, mintA, mintB, 100);
await send(kept);
p = await pool(kept.pool.address);
await note(p);
await send(amm.depositTx(program, p, user, 1_000_000_000n, 1_500_000_000_000n, 0n));

console.log(`\nmints ${mintA.toBase58()} ${mintB.toBase58()}, a funded pool at ${kept.pool.address.toBase58()}`);
console.log(failed === 0 ? "all passed" : `${failed} failed`);
process.exit(failed ? 1 : 0);
