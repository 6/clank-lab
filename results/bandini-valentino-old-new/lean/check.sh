#!/bin/sh
# Run from the Lean project directory with the pinned toolchain.
set -eu

check_sources() {
  echo "== frozen statement"
  echo "f0640dcd5c3883a922b5540ca2e841802089ebe74f55ab38a2a3bd79eff0de77  BandiniValentinoGeneralPrime/Statements.lean" | sha256sum -c -
  [ "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.0" ]

  echo "== source scan"
  if grep -rnE '\bsorry\b|native_decide|^axiom\b|\bunsafe\b|implemented_by|@\[extern|^\s*opaque\b|\badmit\b' BandiniValentinoGeneralPrime BandiniValentinoGeneralPrime.lean Checks.lean; then
    echo "forbidden construct"; exit 1
  fi
}

check_axioms() {
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT HUP INT TERM
  echo "== parsed axiom audit"
  lake env lean Checks.lean >"$tmp/checks.log" 2>&1 || { cat "$tmp/checks.log"; exit 1; }
  python3 -I - "$tmp/checks.log" <<'PY'
import re, sys
log = open(sys.argv[1]).read()
assert "error" not in log, log
expected = [
    "BandiniValentinoGeneralPrime.claimHeckePreserves",
    "BandiniValentinoGeneralPrime.claimContraction",
    "BandiniValentinoGeneralPrime.claimEigenvalueBound",
    "BandiniValentinoGeneralPrime.claimDeVriesEigenvalueBound",
    "BandiniValentinoGeneralPrime.claimNoExceptionalSquare",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in expected:
    got = re.findall(rf"'{re.escape(name)}' depends on axioms: \[(.*)\]", log)
    assert len(got) == 1, (name, got)
    ax = {a.strip() for a in got[0].split(",") if a.strip()}
    assert ax <= allowed, (name, ax)
    print(f"{name} uses only {sorted(ax)}")
PY
}

case "${1:-all}" in
  sources) check_sources ;;
  axioms) check_axioms ;;
  all) check_sources; lake build; check_axioms ;;
  *) echo "usage: sh check.sh [sources|axioms|all]" >&2; exit 2 ;;
esac
