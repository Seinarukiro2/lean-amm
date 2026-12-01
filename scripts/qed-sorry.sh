#!/bin/sh
# Deploys lean-token and this Lean AMM built for it, then makes the QED / SORRY pool and one swap.
# Run it yourself: it spends SOL from your wallet. About 0.53 SOL of rent for lean-token and 0.14 SOL
# for the AMM (both come back if the programs are closed), about 0.02 SOL for the tokens and the pool,
# and fees. While a program uploads, the same again is held in a buffer and then returned, so have
# about 1.5 SOL in the wallet.
#
#   WALLET=~/.config/solana/id.json URL=mainnet-beta RPC=https://… scripts/qed-sorry.sh
#
# RPC is the node the swap is sent through: the public one refuses some of what the script asks. Each
# step that is already done is skipped, so the script can be run again after a failure. The keys of the
# two programs and the two mints are in keys/mainnet/ (not committed); the wallet is the upgrade
# authority of both programs.
set -eu
URL=${URL:-mainnet-beta}
WALLET=${WALLET:-$HOME/.config/solana/id.json}
[ -f "$WALLET" ] || { echo "no wallet keypair at $WALLET: set WALLET to the file of the wallet that pays"; exit 1; }
WALLET="$(cd "$(dirname "$WALLET")" && pwd)/$(basename "$WALLET")"
cd "$(dirname "$0")/.."
SOLANA=${SOLANA:-solana}
KEYS=keys/mainnet
TOKEN_SO=${TOKEN_SO:-../lean-token/build/lean_token.so}
AMM_SO=build/lean_amm.mainnet.so
case "$URL" in
  mainnet-beta) RPC=${RPC:-https://api.mainnet-beta.solana.com} ;;
  localhost) RPC=${RPC:-http://127.0.0.1:8899} ;;
  *) RPC=${RPC:-https://api.$URL.solana.com} ;;
esac
case "$($SOLANA --version)" in
  "solana-cli 4."*|"solana-cli 5."*) ;;
  *) echo "the Solana CLI must be 4.x or later (SOLANA=/path/to/solana): $($SOLANA --version)"; exit 1 ;;
esac
for f in "$WALLET" "$TOKEN_SO" "$AMM_SO" $KEYS/programs/lean-token.json $KEYS/programs/lean-amm.json; do
  [ -f "$f" ] || { echo "missing: $f"; exit 1; }
done
QED=$(ls $KEYS/QED*.json); SORRY=$(ls $KEYS/SoRRY*.json)
TOKEN=$(solana-keygen pubkey $KEYS/programs/lean-token.json)
AMM=$(solana-keygen pubkey $KEYS/programs/lean-amm.json)
echo "wallet     $(solana-keygen pubkey "$WALLET") on $URL, $($SOLANA balance --keypair "$WALLET" --url "$URL")"
echo "lean-token $TOKEN  $(shasum -a 256 "$TOKEN_SO" | cut -c1-16)…"
echo "Lean AMM   $AMM  $(shasum -a 256 "$AMM_SO" | cut -c1-16)…"

deploy() { # <address> <keypair> <program>
  if $SOLANA program show "$1" --url "$URL" >/dev/null 2>&1; then echo "$1 is deployed already"; return; fi
  $SOLANA program deploy "$3" --program-id "$2" --keypair "$WALLET" --url "$URL" \
    --with-compute-unit-price 50000 --max-sign-attempts 30 --use-rpc
}
deploy "$TOKEN" $KEYS/programs/lean-token.json "$TOKEN_SO"
deploy "$AMM" $KEYS/programs/lean-amm.json "$AMM_SO"

cd web
PRIORITY=${PRIORITY:-20000} node --experimental-require-module --no-warnings demo.mjs "$RPC" "$AMM" "$TOKEN" "$WALLET" "../$QED" "../$SORRY"
