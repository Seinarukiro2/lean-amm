// QED and SORRY: two lean-token tokens, a pool of them on Lean AMM, and one swap. Every program the
// swap runs is written in Lean.
//
//   node demo.mjs <RPC> <AMM PROGRAM> <LEAN-TOKEN PROGRAM> <WALLET KEYPAIR> <QED MINT KEYPAIR> <SORRY MINT KEYPAIR>
//
// Run it yourself: it spends SOL from the wallet (rent for two mints, four token accounts, the pool and
// its LP mint: about 0.02 SOL, plus fees). It can be run again after a failure: what is already there is
// left alone. PRIORITY (micro-lamports per compute unit) sets the priority fee.
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { Buffer } from "buffer";
import { readFileSync } from "fs";
import * as amm from "./src/amm.js";

const [rpc, programId, leanTokenId, walletFile, qedFile, sorryFile] = process.argv.slice(2);
if (!sorryFile) { console.error(readFileSync(new URL(import.meta.url), "utf8").split("\n").slice(0, 8).join("\n")); process.exit(2); }
const keypair = (file) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(file, "utf8"))));
const connection = new Connection(rpc, "confirmed");
const program = new PublicKey(programId);
amm.useLeanToken(leanTokenId);
const LEAN = amm.lean.program;
const wallet = keypair(walletFile);
const user = wallet.publicKey;
const priority = Number(process.env.PRIORITY || 0);

const DECIMALS = 6;
const units = (whole) => BigInt(whole) * 10n ** BigInt(DECIMALS);
// A proof is worth a thousand sorries: the pool opens at 1 QED = 1,000 SORRY.
const tokens = [
  { name: "QED", key: keypair(qedFile), supply: units(1_000_000), pooled: units(1_000) },
  { name: "SORRY", key: keypair(sorryFile), supply: units(1_000_000_000), pooled: units(1_000_000) },
];
const SWAP_IN = units(1_000); // of SORRY

const local = /127\.0\.0\.1|localhost/.test(rpc);
const cluster = local ? `?cluster=custom&customUrl=${encodeURIComponent(rpc)}` : /devnet/.test(rpc) ? "?cluster=devnet" : /testnet/.test(rpc) ? "?cluster=testnet" : "";
const link = (kind, id) => `https://explorer.solana.com/${kind}/${id}${cluster}`;
const sign = async (tx) => { tx.partialSign(wallet); return connection.sendRawTransaction(tx.serialize()); };
const send = (built) => amm.send(connection, user, built, sign);
const le64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };
const meta = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner });
const show = (amount) => (Number(amount) / 10 ** DECIMALS).toLocaleString("en-US", { maximumFractionDigits: DECIMALS });
const balance = async (a) => { const i = await connection.getAccountInfo(a); return i ? i.data.readBigUInt64LE(64) : 0n; };
async function note(p) {
  const accs = Object.values(amm.userAccounts(p, user));
  amm.notePresent(accs, await connection.getMultipleAccountsInfo(accs));
}

console.log(`wallet     ${user.toBase58()}  (${(await connection.getBalance(user)) / 1e9} SOL)`);
console.log(`Lean AMM   ${program.toBase58()}`);
console.log(`lean-token ${LEAN.toBase58()}\n`);

// 1. the two tokens, all of each minted to the wallet
for (const t of tokens) {
  const mint = t.key.publicKey;
  if (await connection.getAccountInfo(mint)) { console.log(`${t.name.padEnd(5)} ${mint.toBase58()}  (already there)`); continue; }
  const account = amm.tokenAccountOf(user, mint, LEAN);
  amm.notePresent([account], await connection.getMultipleAccountsInfo([account]));
  const tx = new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: user, newAccountPubkey: mint, lamports: await connection.getMinimumBalanceForRentExemption(82), space: 82, programId: LEAN }),
    new TransactionInstruction({ programId: LEAN, keys: [meta(mint, true)], data: Buffer.concat([Buffer.from([20, DECIMALS]), user.toBuffer(), Buffer.from([0])]) }),
    ...amm.ensureAccountIxs(user, mint, LEAN),
    new TransactionInstruction({ programId: LEAN, keys: [meta(mint, true), meta(account, true), meta(user, false, true)], data: Buffer.concat([Buffer.from([7]), le64(t.supply)]) }));
  await send({ tx, signers: [t.key] });
  console.log(`${t.name.padEnd(5)} ${mint.toBase58()}  ${show(t.supply)} minted`);
}
const [qed, sorry] = tokens.map((t) => t.key.publicKey);

// 2. the pool of the pair, with its first deposit
const withPrograms = (p) => amm.withPrograms(connection, p);
const find = async () => (await amm.fetchPools(connection, program)).find((p) => p.mintA.equals(qed) && p.mintB.equals(sorry));
let pool = await find();
if (!pool) {
  const opened = await amm.openPoolTx(connection, program, user, qed, sorry, 30, priority);
  await send(opened);
  pool = await find();
}
pool = await withPrograms(pool);
console.log(`pool  ${pool.address.toBase58()}  QED / SORRY, 0.3%`);
if (pool.shares === 0n) {
  await note(pool);
  await send(amm.depositTx(program, pool, user, tokens[0].pooled, tokens[1].pooled, 0n, priority));
  pool = await withPrograms(await find());
}
console.log(`      holds ${show(pool.resA)} QED and ${show(pool.resB)} SORRY: 1 QED = ${show((pool.resB * 10n ** BigInt(DECIMALS)) / pool.resA)} SORRY\n`);

// 3. the swap: SORRY for QED
const accs = amm.userAccounts(pool, user);
const out = amm.swapOut(pool.resB, pool.resA, SWAP_IN, pool.fee);
const before = await balance(accs.a);
await note(pool);
const signature = await send(amm.swapTx(program, pool, user, false, SWAP_IN, amm.atLeast(out, 50), priority));
const got = (await balance(accs.a)) - before;
const result = await connection.getTransaction(signature, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
console.log(`swapped ${show(SWAP_IN)} SORRY for ${show(got)} QED${got === out ? ", as quoted" : ` (quoted ${show(out)})`}, ${result.meta.computeUnitsConsumed} compute units`);
console.log(link("tx", signature));
