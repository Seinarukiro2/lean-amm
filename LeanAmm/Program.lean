import LeanSVM

/-!
# Lean AMM: the program

A constant-product market (x · y = k) for any two SPL Token or Token-2022 tokens, compiled to sBPF v3
by lean-svm. Anyone can open a pool; the pool's fee, set when it is opened, goes entirely to those who
provide its liquidity. There is no platform fee, no admin, no key that can change a pool, pause it or
take from it.

Built on lean-svm's `Examples/Amm.lean` (Anatoly Yakovenko, Apache-2.0), with what an AMM that holds
real funds needs and that example lacks:

* **Shares are tokens.** Providing liquidity mints the pool's LP token; withdrawing burns it, signed by
  its holder. (The example kept one shared counter, so that any signer could withdraw the whole pool.)
* **The vaults are the pool's own.** When a pool is opened, its two token accounts must belong to the
  pool's authority, an address only this program can sign for; the program proves it can, by signing
  for it. No delegate, no close authority, nothing in them yet.
* **Only tokens that transfer what they say.** Token-2022 mints with a transfer fee, a transfer hook, a
  permanent delegate, frozen-by-default accounts, pausing, or any extension not known to be harmless,
  are refused: they would let what the vault holds drift from what the pool counts.
* **Accounts are what they claim.** Every account passed must be a distinct, full account (only token
  programs may repeat), the pool must be this program's and initialized, and its vaults, mints, LP mint
  and authority must be the ones the pool recorded.
* **Arithmetic that cannot wrap:** 128-bit intermediate products, checked sums, results refused when
  they do not fit; deposits pay for their shares rounded up, withdrawals are paid rounded down
  (`LeanAmm.Math` proves both never lower what a share is worth), and the first deposit leaves 1,000
  shares with the pool for ever.

## Accounts and instructions

Pool account (256 bytes, owned by the program; created by whoever opens the pool, as a new keypair):

    [0..8]     magic "LEANAMM1"
    [8]        bump of the authority  ["auth", pool, bump]
    [9]        decimals of A          [10] decimals of B
    [12..14]   fee, hundredths of a percent (at most 1000)
    [16..48]   mint A                 [48..80]   mint B
    [80..112]  vault A                [112..144] vault B
    [144..176] LP mint                [176..208] authority
    [208..216] reserve A              [216..224] reserve B
    [224..232] shares (the LP mint's supply, and the 1,000 locked)

    0 OpenPool        [0, bump, fee u16]
                      pool (W,S), authority (W), mint A, mint B, vault A, vault B, LP mint,
                      system program, token program, token program of A, of B
    1 Deposit         [1, maxA u64, maxB u64, minShares u64]
                      user (S), pool (W), authority, mint A, mint B, vault A (W), vault B (W),
                      user's A (W), user's B (W), LP mint (W), user's LP (W),
                      token program, token program of A, of B
    2 Swap            [2, direction (0: A for B, 1: B for A), amountIn u64, minOut u64]
                      user (S), pool (W), authority, mint in, mint out, vault in (W), vault out (W),
                      user's in (W), user's out (W), token program of in, of out
    3 Withdraw        [3, shares u64, minA u64, minB u64]
                      as Deposit

The LP mint is an SPL Token mint the opener creates first: no supply, no freeze authority, its mint
authority the pool's authority. Vaults are token accounts of the authority (its associated token
accounts will do).
-/

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace LeanAmm

/-- "LEANAMM1", little-endian. -/
abbrev magic : UInt64 := 0x314d4d414e41454c
/-- "auth": the first seed of a pool's authority. -/
abbrev tagAuth : UInt32 := 0x68747561

abbrev offMagic  : UInt64 := 0
abbrev offBump   : UInt64 := 8
abbrev offDecA   : UInt64 := 9
abbrev offDecB   : UInt64 := 10
abbrev offFee    : UInt64 := 12
abbrev offMintA  : UInt64 := 16
abbrev offMintB  : UInt64 := 48
abbrev offVaultA : UInt64 := 80
abbrev offVaultB : UInt64 := 112
abbrev offLpMint : UInt64 := 144
abbrev offAuth   : UInt64 := 176
abbrev offResA   : UInt64 := 208
abbrev offResB   : UInt64 := 216
abbrev offShares : UInt64 := 224
abbrev poolSize  : UInt64 := 256

abbrev maxFee : UInt16 := 1000
abbrev locked : UInt64 := 1000

/-! ## Token programs -/

/-- lean-token, SPL Token written in Lean 4: the same instructions and the same account layouts under
an address of its own. These are the words of the address the tests load it at; a deployment has
another, and the pool is built for it. -/
abbrev LEAN_TOKEN_W0 : UInt64 := 0x8f5b0240af870805
abbrev LEAN_TOKEN_W1 : UInt64 := 0x83a730ed83aedbb4
abbrev LEAN_TOKEN_W2 : UInt64 := 0xcee6715c10070a03
abbrev LEAN_TOKEN_W3 : UInt64 := 0x000000008c3316cc

@[inline] def isLeanToken (tokProg : AccountView) : SolanaM Bool := do
  let k := AccountView.keyPtr tokProg
  return (← loadU64 k 0) == LEAN_TOKEN_W0 && (← loadU64 k 8) == LEAN_TOKEN_W1 &&
    (← loadU64 k 16) == LEAN_TOKEN_W2 && (← loadU64 k 24) == LEAN_TOKEN_W3

/-- A program whose tokens a pool may hold: SPL Token, Token-2022 or lean-token. -/
@[noinline] def checkPoolTokenProg (tokProg : AccountView) : SolanaM Unit := do
  if ← isLeanToken tokProg then return
  checkTokenOr2022Prog tokProg

/-- A program a pool's LP token may be of: SPL Token or lean-token. -/
@[noinline] def checkLpTokenProg (tokProg : AccountView) : SolanaM Unit := do
  if ← isLeanToken tokProg then return
  checkTokenProg tokProg

/-! ## Checks -/

/-- A token program slot, which may repeat the one at index `i1` or `i2` (`a1`, `a2`). -/
@[inline] def tokenProgramAt (acc : AccountView) (i1 : UInt8) (a1 : AccountView) (i2 : UInt8) (a2 : AccountView) :
    SolanaM AccountView := do
  let d ← rawLoadU8 acc
  if d == ABI.nonDupMarker then
    checkPoolTokenProg acc
    return acc
  if d == i1 then return a1
  SolanaM.require (d == i2) Err.invalidAccountData
  return a2

/-- Is a Token-2022 extension of a mint one the pool can live with? Mint close authority (3, the mint
cannot close while the vault holds any), confidential transfers (4), interest-bearing and scaled
display amounts (10, 25), and metadata, groups and their pointers (18 to 23). -/
@[inline] def harmless (t : UInt16) : Bool :=
  t == 3 || t == 4 || t == 10 || t == 25 || (t >= 18 && t <= 23)

/-- Are all of a Token-2022 mint's extensions, its TLV entries from `off` to `stop`, harmless? -/
def extensionsHarmless (data off stop : UInt64) (fuel : UInt64) : SolanaM Bool := do
  if h : fuel = 0 then
    return false
  else
    if off + 4 > stop then
      return true
    let t ← loadU16 data off
    if t == 0 then
      return true
    if !(harmless t) then
      return false
    let len ← loadU16 data (off + 2)
    extensionsHarmless data (off + 4 + len.toUInt64) stop (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- A mint the pool can hold, owned by `tokProg`: initialized, and, if it is a Token-2022 mint with
extensions, only harmless ones. Returns its decimals. -/
@[noinline] def checkMint (mint tokProg : AccountView) : SolanaM UInt8 := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) Err.illegalOwner
  let len ← AccountView.dataLen mint
  SolanaM.require (len >= 82) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) Err.uninitializedAccount
  if len > 82 then
    SolanaM.require (len >= 166) Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU8 mint 165) == 1) Err.invalidAccountData
    SolanaM.require (← extensionsHarmless (AccountView.dataPtr mint) 166 len 64) Err.invalidAccountData
  AccountView.readDataU8 mint 44

/-- A vault the pool can hold `mint` in: a token account of `tokProg` for `mint`, belonging to `auth`,
empty, with no delegate and no close authority. -/
@[noinline] def checkVault (vault mint tokProg auth : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) >= 165) Err.invalidAccountData
  let d := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq d (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + 32) (AccountView.keyPtr auth)) Err.invalidAccountData
  SolanaM.require ((← loadU64 d 64) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU32 d 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 d 108) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 d 129) == 0) Err.invalidAccountData

/-- The LP mint: an SPL Token mint with no supply and no freeze authority, minted by `auth` alone. -/
@[noinline] def checkLpMint (lpMint tokenProg auth : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpMint) (AccountView.keyPtr tokenProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpMint) == 82) Err.invalidAccountData
  let d := AccountView.dataPtr lpMint
  SolanaM.require ((← loadU32 d 0) == 1) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + 4) (AccountView.keyPtr auth)) Err.invalidAccountData
  SolanaM.require ((← loadU64 d 36) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 d 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← loadU32 d 46) == 0) Err.invalidAccountData

/-- An open pool of this program's. -/
@[noinline] def checkPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == magic) Err.uninitializedAccount

/-- That `acc` is the account the pool recorded at `off`. -/
@[noinline] def requireRecorded (pool acc : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + off) (AccountView.keyPtr acc)) Err.invalidAccountData

/-- The next account, which must be a full, distinct one. -/
@[noinline] def nextDistinct (acc : AccountView) : SolanaM AccountView := do
  let next ← AccountView.nextCursor acc
  AccountView.requireNonDup next
  return next

/-- Shares for a first deposit: √(a·b), from √a·√b where a·b does not fit in 64 bits (any measure
that grows with both will do: only proportions matter after). -/
@[inline] def firstShares (a b : UInt64) : UInt64 :=
  if b <= 0xFFFFFFFFFFFFFFFF / a then isqrt64 (a * b) else isqrt64 a * isqrt64 b

/-! ## The arithmetic of each instruction

Each instruction's amounts are worked out by one of these functions, which the instruction calls and
then acts on: the tokens it moves and the counts it writes are these functions' results. `LeanAmm.Verify`
proves, of these very functions as lean-svm runs them, that whenever one succeeds its results are the
formulas of `LeanAmm.Math` and keep the pool's invariants. -/

/-- A swap of `amountIn` into a pool holding `resIn` of that token and `resOut` of the other, with a
fee of `fee`: what it pays out, and the two reserves after. Refused if either reserve is empty, the fee
is above the cap, or the swap would pay nothing, less than `minOut`, or the whole reserve. -/
def swapStep (resIn resOut amountIn minOut : UInt64) (fee : UInt16) : SolanaM (UInt64 × UInt64 × UInt64) := do
  SolanaM.require (resIn > 0 && resOut > 0) Err.insufficientFunds
  SolanaM.require (fee <= maxFee) Err.invalidArgument
  let inAfterFee ← mulDiv64 amountIn (10000 - fee.toUInt64) 10000
  let total ← checkedAdd64 resIn inAfterFee
  let out ← mulDiv64 inAfterFee resOut total
  SolanaM.require (out > 0 && out >= minOut && out < resOut) Err.invalidArgument
  let newIn ← checkedAdd64 resIn amountIn
  return (out, newIn, resOut - out)

/-- A deposit of up to `maxA` and `maxB` into a pool holding `resA` and `resB` with `supply` shares:
the shares it gets, what it pays of each, and the reserves and supply after. Refused for an empty pool
(the first deposit is `firstShares`), or fewer shares than `minShares`. -/
def depositStep (maxA maxB resA resB supply minShares : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  SolanaM.require (supply > 0) Err.invalidArgument
  let sA ← mulDiv64 maxA supply resA
  let sB ← mulDiv64 maxB supply resB
  let shares := if sA <= sB then sA else sB
  SolanaM.require (shares > 0 && shares >= minShares) Err.invalidArgument
  let payA ← mulDiv64Ceil shares resA supply
  let payB ← mulDiv64Ceil shares resB supply
  SolanaM.require (payA <= maxA && payB <= maxB) Err.invalidArgument
  let newA ← checkedAdd64 resA payA
  let newB ← checkedAdd64 resB payB
  let newSupply ← checkedAdd64 supply shares
  return (shares, payA, payB, newA, newB, newSupply)

/-- A withdrawal of `shares` from a pool holding `resA` and `resB` with `supply` shares: what it pays
of each, and the reserves and supply after. Refused for no shares, the locked shares, or less than
`minA` or `minB`. -/
def withdrawStep (shares resA resB supply minA minB : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  SolanaM.require (shares > 0 && supply > locked && shares <= supply - locked) Err.invalidArgument
  let outA ← mulDiv64 shares resA supply
  let outB ← mulDiv64 shares resB supply
  SolanaM.require (outA >= minA && outB >= minB) Err.invalidArgument
  return (outA, outB, resA - outA, resB - outB, supply - shares)

/-! ## Instructions -/

@[noinline] def openPool (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 4) Err.invalidInstructionData
  let pool := a0
  AccountView.requireNonDup pool
  let auth ← nextDistinct pool
  let mintA ← nextDistinct auth
  let mintB ← nextDistinct mintA
  let vaultA ← nextDistinct mintB
  let vaultB ← nextDistinct vaultA
  let lpMint ← nextDistinct vaultB
  let sysProg ← nextDistinct lpMint
  let tokenProg ← nextDistinct sysProg
  let progA0 ← AccountView.nextCursor tokenProg
  let progA ← tokenProgramAt progA0 8 tokenProg 8 tokenProg
  let progB0 ← AccountView.nextCursor progA0
  let progB ← tokenProgramAt progB0 8 tokenProg 9 progA
  SolanaM.require (← AccountView.isSigner pool) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == 0) Err.accountAlreadyInitialized
  checkSystemProg sysProg
  checkLpTokenProg tokenProg
  let bump ← loadU8 ixPtr 1
  let fee ← loadU16 ixPtr 2
  SolanaM.require (fee <= maxFee) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr mintA) (AccountView.keyPtr mintB))) Err.invalidArgument
  -- the authority is the pool's: this program can sign for it, which a zero-byte allocation proves
  systemAllocateSigned sysProg auth 0 tagAuth (AccountView.keyPtr pool) bump
  let decA ← checkMint mintA progA
  let decB ← checkMint mintB progB
  checkVault vaultA mintA progA auth
  checkVault vaultB mintB progB auth
  checkLpMint lpMint tokenProg auth
  let d := AccountView.dataPtr pool
  storeU64 d offMagic magic
  storeU8 d offBump bump
  storeU8 d offDecA decA
  storeU8 d offDecB decB
  storeU16 d offFee fee
  pubkeyCopy (d + offMintA) (AccountView.keyPtr mintA)
  pubkeyCopy (d + offMintB) (AccountView.keyPtr mintB)
  pubkeyCopy (d + offVaultA) (AccountView.keyPtr vaultA)
  pubkeyCopy (d + offVaultB) (AccountView.keyPtr vaultB)
  pubkeyCopy (d + offLpMint) (AccountView.keyPtr lpMint)
  pubkeyCopy (d + offAuth) (AccountView.keyPtr auth)

/-- The accounts of a deposit or a withdrawal, checked against the pool. -/
structure Liquidity where
  user : AccountView
  pool : AccountView
  auth : AccountView
  mintA : AccountView
  mintB : AccountView
  vaultA : AccountView
  vaultB : AccountView
  userA : AccountView
  userB : AccountView
  lpMint : AccountView
  userLp : AccountView
  tokenProg : AccountView
  progA : AccountView
  progB : AccountView

@[noinline] def liquidityAccounts (a0 : AccountView) (progId : Ptr) : SolanaM Liquidity := do
  let user := a0
  AccountView.requireNonDup user
  let pool ← nextDistinct user
  let auth ← nextDistinct pool
  let mintA ← nextDistinct auth
  let mintB ← nextDistinct mintA
  let vaultA ← nextDistinct mintB
  let vaultB ← nextDistinct vaultA
  let userA ← nextDistinct vaultB
  let userB ← nextDistinct userA
  let lpMint ← nextDistinct userB
  let userLp ← nextDistinct lpMint
  let tokenProg ← nextDistinct userLp
  let progA0 ← AccountView.nextCursor tokenProg
  let progA ← tokenProgramAt progA0 11 tokenProg 11 tokenProg
  let progB0 ← AccountView.nextCursor progA0
  let progB ← tokenProgramAt progB0 11 tokenProg 12 progA
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkLpTokenProg tokenProg
  requireRecorded pool auth offAuth
  requireRecorded pool mintA offMintA
  requireRecorded pool mintB offMintB
  requireRecorded pool vaultA offVaultA
  requireRecorded pool vaultB offVaultB
  requireRecorded pool lpMint offLpMint
  return ⟨user, pool, auth, mintA, mintB, vaultA, vaultB, userA, userB, lpMint, userLp, tokenProg, progA, progB⟩

@[noinline] def deposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let l ← liquidityAccounts a0 progId
  let maxA ← loadU64 ixPtr 1
  let maxB ← loadU64 ixPtr 9
  let minShares ← loadU64 ixPtr 17
  SolanaM.require (maxA > 0 && maxB > 0) Err.invalidArgument
  let d := AccountView.dataPtr l.pool
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  if supply == 0 then
    -- the first deposit sets the price; 1,000 of its shares stay with the pool
    let shares := firstShares maxA maxB
    SolanaM.require (shares > locked) Err.invalidArgument
    SolanaM.require (shares - locked >= minShares) Err.invalidArgument
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user maxA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user maxB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth (shares - locked) tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA maxA
    storeU64 d offResB maxB
    storeU64 d offShares shares
  else
    -- as many shares as the scarcer side pays for, each paid for rounded up (depositStep)
    let (shares, payA, payB, newA, newB, newSupply) ← depositStep maxA maxB resA resB supply minShares
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user payA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user payB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth shares tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    storeU64 d offShares newSupply

@[noinline] def withdraw (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let l ← liquidityAccounts a0 progId
  let shares ← loadU64 ixPtr 1
  let minA ← loadU64 ixPtr 9
  let minB ← loadU64 ixPtr 17
  let d := AccountView.dataPtr l.pool
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  -- each share paid what it is worth, rounded down (withdrawStep)
  let (outA, outB, newA, newB, newSupply) ← withdrawStep shares resA resB supply minA minB
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  -- the shares are burnt first, by their holder: no one else's can be
  tokenBurn l.tokenProg l.userLp l.lpMint l.user shares
  tokenTransferCheckedSigned l.progA l.vaultA l.mintA l.userA l.auth outA decA tagAuth (AccountView.keyPtr l.pool) bump
  tokenTransferCheckedSigned l.progB l.vaultB l.mintB l.userB l.auth outB decB tagAuth (AccountView.keyPtr l.pool) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

@[noinline] def swap (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  let user := a0
  AccountView.requireNonDup user
  let pool ← nextDistinct user
  let auth ← nextDistinct pool
  let mintIn ← nextDistinct auth
  let mintOut ← nextDistinct mintIn
  let vaultIn ← nextDistinct mintOut
  let vaultOut ← nextDistinct vaultIn
  let userIn ← nextDistinct vaultOut
  let userOut ← nextDistinct userIn
  let progIn ← nextDistinct userOut
  checkPoolTokenProg progIn
  let progOut0 ← AccountView.nextCursor progIn
  let progOut ← tokenProgramAt progOut0 9 progIn 9 progIn
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  requireRecorded pool auth offAuth
  let dir ← loadU8 ixPtr 1
  let amountIn ← loadU64 ixPtr 2
  let minOut ← loadU64 ixPtr 10
  SolanaM.require (amountIn > 0 && dir <= 1) Err.invalidArgument
  let d := AccountView.dataPtr pool
  let aToB := dir == 0
  requireRecorded pool mintIn (if aToB then offMintA else offMintB)
  requireRecorded pool mintOut (if aToB then offMintB else offMintA)
  requireRecorded pool vaultIn (if aToB then offVaultA else offVaultB)
  requireRecorded pool vaultOut (if aToB then offVaultB else offVaultA)
  let resIn ← loadU64 d (if aToB then offResA else offResB)
  let resOut ← loadU64 d (if aToB then offResB else offResA)
  let decIn ← loadU8 d (if aToB then offDecA else offDecB)
  let decOut ← loadU8 d (if aToB then offDecB else offDecA)
  let fee ← loadU16 d offFee
  let bump ← loadU8 d offBump
  -- the fee stays in the pool (swapStep)
  let (out, newIn, newOut) ← swapStep resIn resOut amountIn minOut fee
  tokenTransferChecked progIn userIn mintIn vaultIn user amountIn decIn
  tokenTransferCheckedSigned progOut vaultOut mintOut userOut auth out decOut tagAuth (AccountView.keyPtr pool) bump
  storeU64 d (if aToB then offResA else offResB) newIn
  storeU64 d (if aToB then offResB else offResA) newOut

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    openPool a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    deposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    swap a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    withdraw a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end LeanAmm
