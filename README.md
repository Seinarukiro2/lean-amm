# Lean AMM

A constant-product market (x · y = k) on Solana, **written in Lean 4** and compiled to sBPF v3 by
[lean-svm](https://github.com/aeyakovenko/lean-svm), with a market page that trades on it.

- **0% platform fee.** Each pool's fee (0.01%, 0.05%, 0.3% or 1%, chosen when it opens) goes entirely to
  the people who provide its liquidity. Neither the program nor the page takes anything.
- **No admin.** No key can change a pool, pause it, take a fee from it or take from it. Anyone can open a
  pool for any two SPL Token or Token-2022 tokens.
- **Proven arithmetic.** Lean's kernel checks that a swap never lowers the pool's product, that a deposit
  pays for its shares and a withdrawal is paid no more than its shares are worth, so nothing a user does
  lowers what anyone else's share is worth.
- **Small.** The program is 19 KB of sBPF with no heap allocation; a swap costs about 4,300 compute units
  between two SPL tokens (most of it the token program's).

> **Unaudited.** This is new code. It is tested in Agave's own runtime (below) but has not been audited.
> Pools are permissionless: check the mint addresses of what you trade. Use only what you can afford to lose.

## This fork: lean-token

This fork lets a pool hold tokens of [lean-token](https://github.com/Seinarukiro2/lean-token), SPL Token
written in Lean 4: the same instructions and account layouts under an address of its own. A swap between
two of them runs no program that is not Lean.

- **The program** takes lean-token wherever it takes SPL Token: for either token of a pool and for its LP
  token (`checkPoolTokenProg`, `checkLpTokenProg` in [`LeanAmm/Program.lean`](LeanAmm/Program.lean)). It
  knows lean-token by its address, so a build serves one deployment of it:
  `scripts/lean-token-address.py <ADDRESS>` sets the address, then `make`. The address in the source is
  the one the tests load lean-token at.
- **The tests** (`make test`) run three more pairs through the life of a pool: lean-token with SPL Token,
  two lean-token tokens, and the same with a lean-token LP token. 92 checks. They need lean-token's
  program: a checkout of it built next to this one, or `LEAN_TOKEN_SO`.
- **The page** trades lean-token tokens once `config.js` gives `leanToken`, the program's address. The
  associated token account program serves SPL Token and Token-2022 only, so a lean-token account is one
  derived from its owner with the mint as the seed. `tokens` in `config.js` names mints that Jupiter does
  not list. [`web/test/lean-token.mjs`](web/test/lean-token.mjs) runs the page's transactions for a pair
  of them on a local validator.
- [`scripts/qed-sorry.sh`](scripts/qed-sorry.sh) deploys both programs and makes a pool of two lean-token
  tokens, QED and SORRY, with one swap.

lean-token is unaudited too.

## The program

[`LeanAmm/Program.lean`](LeanAmm/Program.lean) starts from lean-svm's `Examples/Amm.lean` (Anatoly
Yakovenko) and adds what an AMM that holds funds needs:

| | lean-svm's example | Lean AMM |
|---|---|---|
| Shares | one counter in the pool: **any signer could withdraw the whole pool** | an LP token, minted to depositors and burnt by its holder on withdrawal |
| Vaults | any accounts named at opening | token accounts of the pool's authority, which the program proves is its own by signing for it; empty, no delegate, no close authority |
| Token-2022 | any mint | mints with a transfer fee, transfer hook, permanent delegate, default-frozen accounts, pausing or any unknown extension refused: they would let the vault drift from what the pool counts |
| Accounts | read in place | every account must be a full, distinct one (only token programs may repeat), and the pool's own: its mints, vaults, LP mint and authority as recorded |
| Deposits | exact amounts, the excess lost to the pool | as many shares as the scarcer side pays for; the depositor pays their worth, rounded up |
| First deposit | √(a·b) in 64 bits (overflows) | √(a·b) without overflow; 1,000 shares stay with the pool for ever |
| Decimals | taken from the instruction | read from the mints |
| Opening | anyone, any account | only with the pool account's own signature |

Instructions (the layouts are in the file's header):

| | | accounts |
|---|---|---|
| 0 | **OpenPool** `bump, fee` | pool (signer), authority, mints, vaults, LP mint, programs |
| 1 | **Deposit** `maxA, maxB, minShares` | user, pool, authority, mints, vaults, the user's token accounts, LP mint, the user's LP account, programs |
| 2 | **Swap** `direction, amountIn, minOut` | user, pool, authority, mints, vaults, the user's token accounts, programs |
| 3 | **Withdraw** `shares, minA, minB` | as Deposit |

The pool's authority is the address `["auth", pool, bump]` of the program; its vaults can be its
associated token accounts; the LP mint is an SPL Token mint whose only minter is the authority.

## What is proven

Two layers, both checked by Lean's kernel, with no `sorry`.

**The program's own arithmetic** ([`LeanAmm/Verify.lean`](LeanAmm/Verify.lean)). Every amount the program
moves and every count it writes comes from one of three functions in the program: `swapStep`,
`depositStep`, `withdrawStep`. The theorems are about those functions themselves, as lean-svm runs them
(its `SolanaM` monad over its machine state), using lean-svm's proven specification of its 128-bit
multiply-and-divide. Whenever one succeeds:

- `swapStep_ok`: it pays exactly `Math.swapOut` of its inputs; the reserves it returns, which the swap
  writes, have a product no lower than before; the reserve paid from is not empty; and it pays at least the
  minimum asked.
- `depositStep_ok`: the shares are exactly `Math.sharesFor`, each side's payment exactly `Math.cost`
  (rounded up), never above the maximum given; and the reserves and share count it returns leave what each
  share is worth, in either token, no lower.
- `withdrawStep_ok`: each payout is exactly `Math.payout` (rounded down), no more than the reserve; neither
  reserve is left empty, the 1,000 locked shares stay, and what each remaining share is worth is no lower.

**The formulas** ([`LeanAmm/Math.lean`](LeanAmm/Math.lean)): nine theorems that the steps above rest on,
from `swap_keeps_k` to `withdrawal_keeps_share_value`.

`make proofs` prints what each theorem rests on. The formulas rest on Lean's own axioms (`propext`,
`Quot.sound`) alone. The program-level theorems also rest on `Classical.choice` and on lean-svm's
multiply-and-divide lemmas, some of which lean-svm proved with `bv_decide`: a SAT solver whose certificates
Lean checks by running compiled code rather than in the kernel alone (21 to 23 bit-level facts about 64-bit
words, listed as `_native.bv_decide.ax_*`).

**Not proven, and tested instead:** the account checks (which accounts an instruction accepts), the token
transfers (the SPL Token and Token-2022 programs are trusted), and the compilation to sBPF (lean-svm
validates its own translation). The tests below cover them, attacks included. None of this is an audit.

## Tests

`make test` runs `build/lean_amm.so` in [LiteSVM](https://github.com/LiteSVM/litesvm) (Agave's runtime,
with mainnet's features, so p-token as SPL Token, and the real Token-2022 and associated token account
programs): 56 checks.

- The life of a pool for SPL Token, Token-2022 and mixed pairs: opening, the first deposit, a deposit
  that offers more of one side than the price asks, swaps both ways (each output compared with the formula
  to the unit, k checked after each), a withdrawal, everything withdrawn but the locked shares.
- What must be refused: a vault that belongs to someone else, an authority that is not the program's (or
  another bump), a vault with a delegate, an LP mint with a freeze authority or another minter, a fee above
  10%, a pool of a token with itself, an opening without the pool's signature, a second opening, a swap
  paying from an account that is not the vault, a vault named twice, a fake token program, a pool never
  opened, withdrawing shares one does not hold, slippage below the minimum, Token-2022 mints with a transfer
  fee or a permanent delegate (and one with a metadata pointer taken).
- 2,000 random swaps, deposits and withdrawals by four users: after each, the vaults hold exactly what the
  pool counts, the LP supply is the shares less those locked, and k has not fallen through a swap.

The market page's transactions are tested too: [`web/test/e2e.mjs`](web/test/e2e.mjs) opens, funds,
swaps on and empties a token pair and a SOL pair on `solana-test-validator` 4.3 (SOL wrapped and unwrapped
in the same transaction), and the page itself was driven in headless Chromium with a Wallet Standard test
wallet: a pool opened from the page, and a swap that received exactly what the page quoted.

## Build, deploy, verify

```sh
make                 # build/lean_amm.so (Lean 4.36; lean-svm is fetched by Lake)
make test            # the LiteSVM checks (Rust)
WALLET=~/.config/solana/id.json URL=mainnet-beta scripts/deploy.sh
```

`scripts/deploy.sh` needs the Solana CLI 4.x (3.x does not know sBPF v3, which mainnet has run since slot
428,976,000). It makes the program's address (`keys/program.json`, kept out of git) on its first run,
deploys (about 0.14 SOL of rent), and points the page at it. The wallet that deploys is the upgrade
authority; `solana program set-upgrade-authority <PROGRAM> --final` makes the program immutable.

The build is reproducible: `make` from this commit gives `build/lean_amm.so` with SHA-256
`8e54867311af9d39c2320516168743f976d965e6da00e604fca5ed9275566019` (19,256 bytes). To check a deployed
program, `make onchain PROGRAM=<address>`: it builds from this commit (which checks every proof), dumps
what runs at that address, and compares the two byte for byte (a program's account can be larger than its
code; the rest must be zeros).

The same check is published the way Solana explorers read it: [solana-verify](https://github.com/Ellipsis-Labs/solana-verifiable-build),
behind the "verified" mark on Solscan and the Solana Explorer, builds a program from its repository in a
Docker image and compares it with the chain. It builds through `cargo build-sbf`, so `verify/` gives it a
name for the program and an image in which that command is `make`, with Lean's official toolchain
(`verify/Dockerfile`, published by `.github/workflows/verify-image.yml`):

```sh
solana-verify verify-from-repo --program-id <PROGRAM> https://github.com/MidTermDev/lean-amm \
  --library-name lean_amm --workspace-path verify \
  --base-image ghcr.io/midtermdev/lean-amm-verify@sha256:9f5e73defc1187e2011d9f3e7b3509da2db9f3b9bd38f30c199391896c1d6d19
```

Upgrading to a larger build: the runtime extends a program's account only by 10,240 bytes or more at a
time, which `solana program deploy` does not do by itself, so extend first:
`solana program extend <PROGRAM> 10240`, then `solana program deploy build/lean_amm.so --program-id <PROGRAM>`.

## The market page

[`web/`](web/) is a static page (no server): it lists every pool of the program from an RPC node, quotes
with the program's own formulas ([`web/src/amm.js`](web/src/amm.js)), and hands each transaction to the
user's wallet (any Wallet Standard wallet: Phantom, Solflare, Backpack, ...).

- **Swap** by token, not by pool: pick what you pay and what you receive, and the page routes through the
  pool of that pair that pays the most, showing it, the price impact and the dollar values.
- **The token picker** ([`web/src/picker.js`](web/src/picker.js)) searches Jupiter's token list by name,
  symbol or mint address, lists your own tokens with their value, and marks what Jupiter has not verified,
  Token-2022 tokens and freezable ones. Every token shows the start of its mint, so that one of the many
  fake "USDC"s cannot pass for the real one; a short list of mints (SOL, USDC, USDT, LEAN, ...) goes by name.
- **Opening a pool**: two token buttons, the four fees, and the first deposit, checked before anything is
  sent: a token the program would refuse (a transfer fee, a hook, a permanent delegate, ...) is named with
  the reason; a pool of the pair that already exists is offered instead; and the opening price is compared
  with the market's, with a warning past 2% and a button that sets the second amount to the market price,
  since a pool opened off the market price is traded back to it at its depositor's expense. Two
  transactions, shown as two steps; if the second is not signed, it can be made later.
- **Provide and withdraw** liquidity; SOL is wrapped and unwrapped for you. Settings: RPC endpoint,
  slippage, priority fee.

`web/config.js` holds the program's address and the RPC the page reads from. Mainnet's public RPC refuses
browsers, so by default the page goes through [`web/api/rpc.js`](web/api/rpc.js), a serverless function
that passes on only what the page needs to the RPC node in `HELIUS_RPC_URL` (kept on the server). `cd web
&& npm ci && npm run build` rebuilds `app.js` from `src/`. On Vercel, set the project's Root Directory to `web`.

## Credits

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko, whose AMM example
this program grew from. From the makers of [Lean Client](https://leanclient.app). Apache-2.0: see
[LICENSE](LICENSE) and [NOTICE](NOTICE).
