// The market page's transactions, sent to a local validator running build/lean_amm.so:
//   solana-test-validator --bpf-program <PROGRAM> build/lean_amm.so ...   then   node test/e2e.mjs <RPC> <PROGRAM> [WALLET KEYPAIR FILE]
import { Connection, Keypair, LAMPORTS_PER_SOL, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { Buffer } from "buffer";
import { readFileSync } from "fs";
import * as amm from "../src/amm.js";

const [rpc, programId, walletFile] = process.argv.slice(2);
const connection = new Connection(rpc, "confirmed");
const program = new PublicKey(programId);
// a funded wallet's keypair file, if given, for a validator whose faucet does not answer
const user = walletFile ? Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(walletFile, "utf8")))) : Keypair.generate();
const sign = async (tx) => { tx.partialSign(user); return connection.sendRawTransaction(tx.serialize()); };
const send = (built) => amm.send(connection, user.publicKey, built, sign);
let failed = 0;
const check = (what, ok, detail = "") => { console.log(`${ok ? "ok  " : "FAIL"}  ${what}${detail ? ` (${detail})` : ""}`); if (!ok) failed++; };
const balance = async (a) => { const i = await connection.getAccountInfo(a); return i ? i.data.readBigUInt64LE(64) : 0n; };

async function mint(decimals, amount) {
  const m = Keypair.generate();
  const rent = await connection.getMinimumBalanceForRentExemption(82);
  const ata = amm.ataOf(user.publicKey, m.publicKey, amm.TOKEN);
  const tx = new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: user.publicKey, newAccountPubkey: m.publicKey, lamports: rent, space: 82, programId: amm.TOKEN }),
    new TransactionInstruction({ programId: amm.TOKEN, keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }],
      data: Buffer.concat([Buffer.from([20, decimals]), user.publicKey.toBuffer(), Buffer.from([0])]) }),
    amm.createAtaIx(user.publicKey, user.publicKey, m.publicKey, amm.TOKEN),
    new TransactionInstruction({ programId: amm.TOKEN, data: Buffer.concat([Buffer.from([7]), (() => { const b = Buffer.alloc(8); b.writeBigUInt64LE(amount); return b; })()]),
      keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }, { pubkey: ata, isWritable: true, isSigner: false }, { pubkey: user.publicKey, isWritable: false, isSigner: true }] }));
  await send({ tx, signers: [m] });
  return m.publicKey;
}

async function pool(p) { return amm.withPrograms(connection, (await amm.fetchPools(connection, program)).find((x) => x.address.equals(p))); }

if (!walletFile) {
  const sig = await connection.requestAirdrop(user.publicKey, 100 * LAMPORTS_PER_SOL);
  await connection.confirmTransaction(sig, "confirmed");
}

for (const label of ["two tokens", "SOL and a token"]) {
  const mintA = label === "two tokens" ? await mint(6, 10_000_000_000n) : amm.WSOL;
  const mintB = await mint(9, 10_000_000_000_000n);
  const opened = await amm.openPoolTx(connection, program, user.publicKey, mintA, mintB, 30);
  await send(opened);
  let p = await pool(opened.pool.address);
  check(`${label}: a pool opens and is listed`, !!p && p.fee === 30 && p.shares === 0n);
  await send(amm.depositTx(program, p, user.publicKey, 2_000_000_000n, 3_000_000_000_000n, 0n));
  p = await pool(p.address);
  const first = amm.firstShares(2_000_000_000n, 3_000_000_000_000n);
  check(`${label}: the first deposit`, p.shares === first && p.resA === 2_000_000_000n, `${first - amm.LOCKED} shares`);
  const accs = amm.userAccounts(p, user.publicKey);
  for (const aToB of [true, false]) {
    const amount = aToB ? 100_000_000n : 50_000_000_000n;
    const out = aToB ? amm.swapOut(p.resA, p.resB, amount, p.fee) : amm.swapOut(p.resB, p.resA, amount, p.fee);
    const sol = await connection.getBalance(user.publicKey);
    const before = await balance(aToB ? accs.b : accs.a);
    await send(amm.swapTx(program, p, user.publicKey, aToB, amount, amm.atLeast(out, 50)));
    const now = aToB ? await balance(accs.b) : (mintA.equals(amm.WSOL) ? BigInt(await connection.getBalance(user.publicKey) - sol) : await balance(accs.a));
    const got = aToB ? now - before : (mintA.equals(amm.WSOL) ? now : now - before);
    check(`${label}: a swap ${aToB ? "A for B" : "B for A"} gets the quote`, mintA.equals(amm.WSOL) && !aToB ? got > out - 20_000n && got <= out : got === out, `${out}`);
    p = await pool(p.address);
  }
  const mine = await balance(accs.lp);
  const q = amm.withdrawQuote(p, mine);
  await send(amm.withdrawTx(program, p, user.publicKey, mine, amm.atLeast(q.outA, 10), amm.atLeast(q.outB, 10)));
  p = await pool(p.address);
  check(`${label}: everything withdrawn but the locked shares`, p.shares === amm.LOCKED && (await balance(accs.lp)) === 0n);
  if (mintA.equals(amm.WSOL)) check(`${label}: no wrapped SOL left behind`, (await connection.getAccountInfo(amm.ataOf(user.publicKey, amm.WSOL, amm.TOKEN))) === null);
}
console.log(failed === 0 ? "\nall passed" : `\n${failed} failed`);
process.exit(failed ? 1 : 0);
