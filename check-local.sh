#!/bin/sh
set -eu
cd "$(dirname "$0")"

# Only dependency oleans are read from this checkout.
default_cache="../../../.research/r4/claude-sala/lean/Erdos644/.lake/packages"
cache=$(cd "${MATHLIB_LOCAL_PACKAGES:-$default_cache}" && pwd)
build="$PWD/.lake/local-audit"
mkdir -p "$build/Erdos644Amplification"
export LEAN_PATH="$build"
for package in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  path="$cache/$package/.lake/build/lib/lean"
  LEAN_PATH="$LEAN_PATH:$path"
done

check() {
  lean +leanprover/lean4:v4.36.0 -o "$build/$1.olean" "$1.lean"
}

case "${1:-all}" in
  all|development)
    for name in Prefixes AmplificationBasic AmplificationAnalysis \
      AmplificationCombinatorics AmplificationDominance AmplificationCloning \
      AmplificationSignatures AmplificationLocal AmplificationBudget \
      AmplificationCompleteLayer AmplificationUnrestricted AmplificationExtremal
    do
      check "Erdos644Amplification/$name"
    done
    ;;
  wrappers) ;;
  *) exit 2 ;;
esac
if [ "${1:-all}" != development ]; then
  (export LEAN_PATH="${LEAN_PATH#"$build:"}"; check Challenge)
  check Solution
  python3 check-interface.py "$build"
fi
