#!/usr/bin/env bash
set -euo pipefail

SRC="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/lean"
CHECKOUT="$(cd -- "${1:?Usage: bash verify.sh /path/to/pinned/formal-conjectures}" && pwd)"
UPSTREAM=b6a4cd14fbab1afb417777c9b97e02620a64f2ed
MATHLIB=0df444a360eaa60ab8c11dca51a86af692955474

if [[ "$(git -C "$CHECKOUT" rev-parse HEAD)" != "$UPSTREAM" ]]; then
  printf 'Expected Formal Conjectures commit %s\n' "$UPSTREAM" >&2
  exit 1
fi
if [[ "$(git -C "$CHECKOUT/.lake/packages/mathlib" rev-parse HEAD)" != "$MATHLIB" ]]; then
  printf 'Expected Mathlib commit %s; fetch the official pinned cache first.\n' "$MATHLIB" >&2
  exit 1
fi
OUT="$(mktemp -d "${TMPDIR:-/tmp}/stock-yogo-7943.XXXXXXXX")"
printf 'Fresh build output: %s\n' "$OUT"
cd "$CHECKOUT"
sha256sum -c "$SRC/../UPSTREAM-SHA256SUMS"
lake env bash -c '
  set -euo pipefail
  out="$1"
  src="$2"
  export LEAN_PATH="$out:$LEAN_PATH"
  lean --version | tee "$out/lean-version.txt"
  grep -Fq 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$out/lean-version.txt"
  for p in FormalConjecturesForMathlib/Probability/Quantile.lean FormalConjecturesForMathlib/Probability/Distributions/Gaussian/Quantile.lean FormalConjecturesForMathlib/Probability/Distributions/NoncentralChiSquared.lean FormalConjecturesForMathlib/Statistics/InstrumentalVariables/RelativeBias.lean
  do
    printf "\n=== Upstream %s ===\n" "$p"
    mkdir -p "$out/$(dirname "$p")"
    lean -DautoImplicit=false -o "$out/${p%.lean}.olean" "$p"
  done
  cd "$src"
  for m in StockYogoK3Verified StockYogoReductionOnVerifiedK3 StockYogoFinal7943 StockYogoShape7943 StockYogoUpperGamma StockYogoRadialTwo StockYogoTwoArithmetic StockYogoFourArithmetic StockYogoEven StockYogoNC2 StockYogoEvenWeight StockYogoEvenWitness StockYogoNC2Witness StockYogoK4Fixed StockYogoClosed7943 StockYogoAudit7943
  do
    printf "\n=== Proof %s ===\n" "$m"
    sha256sum "$m.lean"
    lean -DautoImplicit=false -o "$out/$m.olean" "$m.lean"
  done
  printf "\nLean clean rebuild completed successfully.\n"
' _ "$OUT" "$SRC"
