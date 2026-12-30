#!/bin/sh
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
MANIFEST="$DIR/evidence/generated-hashes.json"

echo "1. Independent witness checker A (connectivity, hole-freeness, tiling, 17 exclusions)"
python3 "$DIR/check_witness_a.py" "$DIR/witness.json"

echo "2. Independent witness checker B (signed permutation matrices, hand-proof invariants)"
python3 "$DIR/check_witness_b.py" "$DIR/witness.json"

echo "3. Regenerating exact-cover CNFs for the 4 non-trivial smaller rectangles"
python3 "$DIR/encode_exclusions.py" --out-dir "$TMP_DIR"

echo "4. Verifying CNF SHA-256 digests, auditing every clause, and replaying all LRAT and DRAT proofs"
for spec in "k3_6x19 6 19" "k4_8x19 8 19" "k5_5x38 5 38" "k5_10x19 10 19"; do
    set -- $spec
    name="$1"; a="$2"; b="$3"
    python3 "$DIR/audit_cnf.py" "$DIR/witness.json" "$TMP_DIR/$name.cnf" "$TMP_DIR/$name.meta.json" "$a" "$b"
    python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/$name.cnf" "$DIR/evidence/$name.lrat"
    python3 "$DIR/check_lrup.py" --drat --manifest "$MANIFEST" "$TMP_DIR/$name.cnf" "$DIR/evidence/$name.drat"
done

echo "5. Negative proof controls (empty-clause-only, premature empty clause, wrong CNF, truncated, hash mismatch)"
printf '0\n' > "$TMP_DIR/empty_only.drat"
printf '14177 0 1 0\n' > "$TMP_DIR/empty_only.lrat"
if python3 "$DIR/check_lrup.py" --drat --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/empty_only.drat" > "$TMP_DIR/c_empty_drat.log" 2>&1; then
    echo "FAIL control accepted: empty-clause-only DRAT" >&2
    exit 1
fi
grep -Fq 'FAIL DRAT: DRAT step 1 is not RUP' "$TMP_DIR/c_empty_drat.log"
echo "PASS control empty-clause-only DRAT: $(cat "$TMP_DIR/c_empty_drat.log")"

if python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/empty_only.lrat" > "$TMP_DIR/c_empty_lrat.log" 2>&1; then
    echo "FAIL control accepted: empty-clause-only LRAT" >&2
    exit 1
fi
grep -Fq 'FAIL LRUP: hint 1 not unit at step 14177' "$TMP_DIR/c_empty_lrat.log"
echo "PASS control empty-clause-only LRAT: $(cat "$TMP_DIR/c_empty_lrat.log")"

{ head -n 1 "$DIR/evidence/k4_8x19.drat"; printf '0\n'; } > "$TMP_DIR/early_empty.drat"
{ head -n 1 "$DIR/evidence/k4_8x19.lrat"; printf '14180 0 14179 0\n'; } > "$TMP_DIR/early_empty.lrat"
if python3 "$DIR/check_lrup.py" --drat --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/early_empty.drat" > "$TMP_DIR/c_early_drat.log" 2>&1; then
    echo "FAIL control accepted: premature empty clause DRAT" >&2
    exit 1
fi
grep -Fq 'FAIL DRAT: DRAT step 2 is not RUP' "$TMP_DIR/c_early_drat.log"
echo "PASS control premature-empty DRAT: $(cat "$TMP_DIR/c_early_drat.log")"

if python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/early_empty.lrat" > "$TMP_DIR/c_early_lrat.log" 2>&1; then
    echo "FAIL control accepted: premature empty clause LRAT" >&2
    exit 1
fi
grep -Fq 'FAIL LRUP: hint 14179 not unit at step 14180' "$TMP_DIR/c_early_lrat.log"
echo "PASS control premature-empty LRAT: $(cat "$TMP_DIR/c_early_lrat.log")"

if python3 "$DIR/check_lrup.py" --drat --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$DIR/evidence/k5_10x19.drat" > "$TMP_DIR/c_wrong_drat.log" 2>&1; then
    echo "FAIL control accepted: different-CNF DRAT" >&2
    exit 1
fi
grep -Fq 'FAIL DRAT: DRAT step 2 is not RUP' "$TMP_DIR/c_wrong_drat.log"
echo "PASS control different-CNF DRAT: $(cat "$TMP_DIR/c_wrong_drat.log")"

if python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$DIR/evidence/k5_10x19.lrat" > "$TMP_DIR/c_wrong_lrat.log" 2>&1; then
    echo "FAIL control accepted: different-CNF LRAT" >&2
    exit 1
fi
grep -Fq 'FAIL LRUP: hint 7528 not unit at step 21360' "$TMP_DIR/c_wrong_lrat.log"
echo "PASS control different-CNF LRAT: $(cat "$TMP_DIR/c_wrong_lrat.log")"

head -n 2 "$DIR/evidence/k4_8x19.drat" > "$TMP_DIR/trunc.drat"
head -n 2 "$DIR/evidence/k4_8x19.lrat" > "$TMP_DIR/trunc.lrat"
if python3 "$DIR/check_lrup.py" --drat --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/trunc.drat" > "$TMP_DIR/c_trunc_drat.log" 2>&1; then
    echo "FAIL control accepted: truncated DRAT" >&2
    exit 1
fi
grep -Fq 'FAIL DRAT: proof ended without empty clause' "$TMP_DIR/c_trunc_drat.log"
echo "PASS control truncated DRAT: $(cat "$TMP_DIR/c_trunc_drat.log")"

if python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/k4_8x19.cnf" "$TMP_DIR/trunc.lrat" > "$TMP_DIR/c_trunc_lrat.log" 2>&1; then
    echo "FAIL control accepted: truncated LRAT" >&2
    exit 1
fi
grep -Fq 'FAIL LRUP: proof ended without empty clause' "$TMP_DIR/c_trunc_lrat.log"
echo "PASS control truncated LRAT: $(cat "$TMP_DIR/c_trunc_lrat.log")"

mkdir -p "$TMP_DIR/badcnf"
cp "$TMP_DIR/k3_6x19.cnf" "$TMP_DIR/badcnf/k4_8x19.cnf"
if python3 "$DIR/check_lrup.py" --manifest "$MANIFEST" "$TMP_DIR/badcnf/k4_8x19.cnf" "$DIR/evidence/k4_8x19.lrat" > "$TMP_DIR/c_hash_lrat.log" 2>&1; then
    echo "FAIL control accepted: CNF hash mismatch" >&2
    exit 1
fi
grep -Fq 'FAIL LRUP: CNF SHA-256 mismatch for k4_8x19.cnf' "$TMP_DIR/c_hash_lrat.log"
echo "PASS control CNF-hash-mismatch LRAT: $(cat "$TMP_DIR/c_hash_lrat.log")"

echo "6. Comparing both tables and drawings with the checked data"
python3 -B "$DIR/check_paper.py" "$TMP_DIR"

echo "ALL CHECKS PASSED"
