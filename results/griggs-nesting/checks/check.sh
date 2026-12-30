#!/bin/sh
set -eu

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
PAPER_TEX="$DIR/../paper/paper.tex"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

expect_reject_42() {
  tag=$1
  shift
  out="$TMP/neg.out"
  set +e
  "$@" >"$out" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 42 ]; then
    echo "FAIL: expected exit code 42 for [$tag], got $rc" >&2
    cat "$out" >&2
    exit 1
  fi
  if ! grep -Fq "$tag" "$out"; then
    echo "FAIL: expected tag [$tag] in output" >&2
    cat "$out" >&2
    exit 1
  fi
  echo "PASS negative control [$tag] (exit 42)"
}

echo "Compiling verify_stage_b.cpp and count_tuples.cpp..."
g++ -std=c++20 -O2 -fsanitize=bounds -fno-sanitize-recover=bounds "$DIR/verify_stage_b.cpp" -o "$TMP/verify_stage_b"
g++ -std=c++20 -O2 -fsanitize=bounds -fno-sanitize-recover=bounds "$DIR/count_tuples.cpp" -o "$TMP/count_tuples"

echo "--- Positive checks ---"
"$TMP/verify_stage_b"
"$TMP/count_tuples" --tex "$PAPER_TEX"

echo "--- Negative mutation controls (require exit 42 and exact mismatch tag) ---"
expect_reject_42 "EXPECTED_REJECT:COLLISION" "$TMP/verify_stage_b" --corrupt-collision
expect_reject_42 "EXPECTED_REJECT:NON_EDGE" "$TMP/verify_stage_b" --corrupt-nonedge
expect_reject_42 "EXPECTED_REJECT:NOT_NESTED" "$TMP/verify_stage_b" --corrupt-unnested

sed 's/462,502/462,503/' "$PAPER_TEX" > "$TMP/paper_t1.tex"
expect_reject_42 "TABLE1_MISMATCH: r0=20" "$TMP/count_tuples" --tex "$TMP/paper_t1.tex"

sed 's/f(1) = 4 - 3 = 1/f(1) = 4 - 3 = 7/' "$PAPER_TEX" > "$TMP/paper_t2_val.tex"
expect_reject_42 "TABLE2_MISMATCH: (7,9,11,7)" "$TMP/count_tuples" --tex "$TMP/paper_t2_val.tex"

sed 's/f(1) = 4 - 3 = 1 \\ge 0/f(1) = 4 - 3 = 1 \\ge 2/' "$PAPER_TEX" > "$TMP/paper_t2_ineq.tex"
expect_reject_42 "TABLE2_MISMATCH: (7,9,11,7)" "$TMP/count_tuples" --tex "$TMP/paper_t2_ineq.tex"

sed 's/f(1) = 4 - 3 = 1 \\ge 0/f(1) = 4 - 3 = 1.5 \\ge 0/' "$PAPER_TEX" > "$TMP/paper_t2_dec.tex"
expect_reject_42 "TABLE2_MISMATCH: (7,9,11,7)" "$TMP/count_tuples" --tex "$TMP/paper_t2_dec.tex"

sed 's/(9,11,15,9)/(9,11,16,9)/' "$PAPER_TEX" > "$TMP/paper_frontier.tex"
expect_reject_42 "FRONTIER_MISMATCH:" "$TMP/count_tuples" --tex "$TMP/paper_frontier.tex"

expect_reject_42 "F_VALUE_NEG: (9,11,14,9)" "$TMP/count_tuples" --tex "$PAPER_TEX" --corrupt-f

echo "ALL CHECKS AND MUTATION CONTROLS PASSED."
