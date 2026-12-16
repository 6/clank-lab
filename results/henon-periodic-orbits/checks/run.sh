#!/bin/sh
# Entry point of the finite checks behind "every periodic point of period at
# most 70 of the Henon map at a = 7/5, b = 3/10 is a saddle". See README.md in
# this folder. Works from this folder's parent alone.
#
#   sh checks/run.sh
#       Quick check (about 30 CPU-seconds, 160 MB): builds both programs;
#       P1's arithmetic self-test; the small certificates, pinned by SHA-256;
#       P2 accepts them and refuses five corruptions; both programs search the
#       C leaves of the depth-24 certificate at periods 1..20 and the lists
#       agree box for box; the rows in data/ for periods 59..70 cover every
#       leaf of the certificate and agree with data/periods.tsv; the cells of
#       the paper's Tables 1 and 2 equal what data/periods.tsv and
#       data/sink-tests.txt give, and a changed cell of each is refused; the
#       rows of the searches of the whole plane (data/whole-plane.txt) pass
#       whole-plane.py, which refuses a changed row.
#       Prints one "ok:" line per check and a last line PASS.
#   sh checks/run.sh --replay WORK
#       About 20 CPU-minutes, 650 MB of memory, 1 GB of disk in the new
#       directory WORK: writes the certificate again (pinned), P2 checks it
#       leaf by leaf, both programs search all C leaves at periods 1..58, the
#       lists agree, and the counts and smallest |trace| equal data/periods.tsv.
#   sh checks/run.sh --period P K N WORK
#       One part K of N of the C leaves (N parts of the certificate's leaf
#       list, 1 <= K <= N) at period P (59..70) by both programs, with the
#       rows next to the rows in data/ when the part is there. The whole of
#       periods 59..70 is about 46 CPU-hours (README.md).
#
# FLINT 3.4.0 or later with MPFR is needed by P2 and by the ball step of P1.
# It is found by FLINT_PREFIX (a directory with usr/include/flint or
# include/flint, as made by unpacking the Debian packages), else by
# pkg-config, else in the system paths. CC, CXX and PYTHON name other tools.
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(dirname "$here")
data="$root/data"
CC=${CC:-gcc}
CXX=${CXX:-g++}
py=${PYTHON:-python3}
LEAVES=14031816
CERT=08828ec9c4e019c1bbae3655ffe5eecfa6f0d112fcac2f70ec83238ae4b3ae6f
CERT20=371b76fc1eda4e1229db85f42ee9181a7d7f940a05dbf0fb59713576afab01e2
CERT24=48a3aad438128356b8e20d8d337c10b1bf868d6d67957a9c005a5a1ce608bac3
LIMIT=${RUN_TIMEOUT:-3600}
CXXFLAGS_P1="-O2 -frounding-math -ffp-contract=off"
SET="7 5 3 10 8 24 3 2 1 10000000 3 1"      # a, b, m, L, g, sigma, root of p1tree
nok=0

fail() { echo "FAIL: $*"; exit 1; }
ok() { nok=$((nok + 1)); echo "ok: $*"; }
sha() { sha256sum < "$1" | cut -d' ' -f1; }
lim() { if command -v timeout > /dev/null 2>&1; then timeout "$LIMIT" "$@"; else "$@"; fi; }

mode=quick
case ${1:-} in
    "") ;;
    --replay) mode=replay; work=${2:?usage: sh checks/run.sh --replay WORK}; [ $# = 2 ] || fail "usage: sh checks/run.sh --replay WORK" ;;
    --period)
        mode=period
        [ $# = 5 ] || fail "usage: sh checks/run.sh --period P K N WORK"
        PP=$2; KK=$3; NN=$4; work=$5
        case $PP$KK$NN in *[!0-9]*) fail "P, K and N are positive integers" ;; esac
        [ "$PP" -ge 59 ] && [ "$PP" -le 70 ] || fail "P is a period from 59 to 70"
        [ "$KK" -ge 1 ] && [ "$KK" -le "$NN" ] || fail "1 <= K <= N is needed"
        ;;
    *) echo "usage: sh checks/run.sh [--replay WORK | --period P K N WORK]" >&2; exit 2 ;;
esac
if [ "$mode" = quick ]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
else
    [ ! -e "$work" ] || fail "$work exists; give a new directory"
    mkdir -p "$work"
    work=$(CDPATH= cd -- "$work" && pwd)
fi
b="$work/bin"
mkdir -p "$b"

# ---- tools that need no FLINT: P1 and its tree builder -------------------------------------
command -v "$CXX" > /dev/null 2>&1 || fail "no C++ compiler ($CXX); set CXX"
command -v "$py" > /dev/null 2>&1 || fail "no Python 3 ($py); set PYTHON"
"$CXX" $CXXFLAGS_P1 -o "$b/p1" "$here/p1.cpp" || fail "p1.cpp does not build"
"$CXX" $CXXFLAGS_P1 -o "$b/p1tree" "$here/p1tree.cpp" || fail "p1tree.cpp does not build"
ok "built p1 and p1tree with $("$CXX" --version | head -1)"

"$b/p1" selftest 200000 > "$work/selftest.txt"
"$py" "$here/p1-selftest.py" < "$work/selftest.txt" > "$work/selftest.out" || { tail -2 "$work/selftest.out"; fail "P1's interval operations: an enclosure is wrong"; }
ok "P1's interval operations against exact rational arithmetic: $(tail -1 "$work/selftest.out")"

# ---- FLINT ---------------------------------------------------------------------------------
FL_CFLAGS=""; FL_LIBS=""; FL_FROM=""
if [ -n "${FLINT_PREFIX:-}" ]; then
    d=$FLINT_PREFIX
    if [ -f "$d/usr/include/flint/flint.h" ]; then inc="$d/usr/include"
    elif [ -f "$d/include/flint/flint.h" ]; then inc="$d/include"
    else inc=""; fi
    libdir=""
    for c in "$d"/usr/lib/*/libflint.so "$d"/usr/lib/libflint.so "$d"/lib/*/libflint.so "$d"/lib/libflint.so "$d"/lib64/libflint.so; do
        if [ -e "$c" ]; then libdir=$(dirname "$c"); break; fi
    done
    if [ -n "$inc" ] && [ -n "$libdir" ]; then
        FL_CFLAGS="-I$inc"; FL_LIBS="-L$libdir -lflint -lmpfr -lgmp"
        LD_LIBRARY_PATH="$libdir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"; export LD_LIBRARY_PATH
        FL_FROM="FLINT_PREFIX"
    fi
elif command -v pkg-config > /dev/null 2>&1 && pkg-config --exists flint 2> /dev/null; then
    FL_CFLAGS=$(pkg-config --cflags flint); FL_LIBS="$(pkg-config --libs flint) -lmpfr -lgmp"
    FL_FROM="pkg-config"
else
    FL_LIBS="-lflint -lmpfr -lgmp"; FL_FROM="the system paths"
fi
cat > "$work/flintver.c" <<'EOF'
#include <stdio.h>
#include <flint/flint.h>
#include <mpfr.h>
int main(void) { printf("FLINT %s, MPFR %s\n", flint_version, mpfr_get_version()); return 0; }
EOF
FLINT_OK=0
if "$CC" $FL_CFLAGS -o "$b/flintver" "$work/flintver.c" $FL_LIBS -lm 2> "$work/flintver.err" && "$b/flintver" > "$work/flintver.out" 2>&1; then FLINT_OK=1; fi
if [ "$FLINT_OK" = 0 ]; then
    echo "FAIL: FLINT with MPFR was not found (looked at: ${FLINT_PREFIX:+FLINT_PREFIX=$FLINT_PREFIX, }pkg-config flint, the system paths)."
    echo "  These checks could NOT be run: building p1arb and p2; the P2 checks of the certificates and"
    echo "  of the corruptions; the searches of both programs and the comparison of their lists;"
    echo "  and every step of --replay and --period. (Run, and passed above: P1's build and arithmetic self-test.)"
    echo "  Install FLINT 3.4.0 or later and MPFR (libflint-dev, libmpfr-dev), or set FLINT_PREFIX to a"
    echo "  directory holding usr/include/flint and usr/lib/<triplet>/libflint.so."
    exit 1
fi
ok "found $(cat "$work/flintver.out") (via $FL_FROM)"
"$CXX" $CXXFLAGS_P1 -DP1_ARB $FL_CFLAGS -o "$b/p1arb" "$here/p1.cpp" $FL_LIBS || fail "p1.cpp with -DP1_ARB does not build"
"$CC" -O2 $FL_CFLAGS -o "$b/p2" "$here/p2.c" $FL_LIBS -lm || fail "p2.c does not build"
ok "built p1arb (P1 with the ball step) and p2 with $("$CC" --version | head -1)"

# ---- helpers -------------------------------------------------------------------------------
tree() {   # tree DEPTH OUT : P1's tree builder, the settings of the certificates
    lim "$b/p1tree" $SET "$1" "$2" > "$2.log" 2>&1 || { tail -3 "$2.log"; fail "p1tree at depth $1"; }
}
p1_core() {   # p1_core PMIN PMAX CERT LIST OUT [K N]
    if [ $# -ge 7 ]; then pk=$6; pn=$7; else pk=1; pn=1; fi
    lim "$b/p1arb" 7 5 3 10 "$1" "$2" - 0 1 "$3" "$4" - "$pk" "$pn" > "$5" 2>&1 || { tail -3 "$5"; fail "p1arb on the C leaves, periods $1..$2"; }
    if [ "$mode" != period ]; then
        "$py" "$here/check_search.py" P1 "$1" "$2" "$5" "$4"
    fi
}
p2_core() {   # p2_core PMIN PMAX CERT LIST OUT [K N] : one process per period; the lists are put together
    lo=$1; hi=$2; cert=$3; list=$4; out=$5; shift 5
    : > "$list"; : > "$out"
    q=$lo
    while [ "$q" -le "$hi" ]; do
        lim "$b/p2" search 7 5 3 10 "$q" "$q" "$list.$q" core "$cert" "$@" >> "$out" 2>&1 || { tail -3 "$out"; fail "p2 search on the C leaves, period $q"; }
        cat "$list.$q" >> "$list"; rm -f "$list.$q"
        q=$((q + 1))
    done
    if [ "$mode" != period ]; then
        "$py" "$here/check_search.py" P2 "$lo" "$hi" "$out" "$list"
    fi
}
zcount() { awk '/^Z/{n++} END{print n+0}' "$1"; }
agree() {   # agree LISTA LISTB PMIN PMAX : compare-lists.py must end AGREE
    "$py" "$here/compare-lists.py" "$1" "$2" "$3" "$4" > "$work/compare.out" 2>&1 || { tail -5 "$work/compare.out"; fail "the lists of P1 and P2 differ at periods $3..$4"; }
    tail -1 "$work/compare.out" | grep -q '^AGREE' || { tail -3 "$work/compare.out"; fail "compare-lists.py does not end AGREE"; }
}
check_small() {   # P2 accepts a certificate, refuses the corruptions
    for d in 20 24; do
        lim "$b/p2" check "$work/cert-d$d.txt" > "$work/check-d$d.out" 2>&1 || { tail -3 "$work/check-d$d.out"; fail "p2 check refuses cert-d$d.txt"; }
        grep -q '^ACCEPT$' "$work/check-d$d.out" || fail "p2 check does not print ACCEPT for cert-d$d.txt"
    done
    ok "p2 check accepts the depth-20 and depth-24 certificates (the second: $(grep '^leaves' "$work/check-d24.out"))"
    f="$work/cert-d24.txt"
    [ "$(sed -n 12725p "$f")" = "C 24" ] && [ "$(sed -n 27063p "$f")" = "B 20 2" ] && [ "$(sed -n 100p "$f")" = "E 21" ] && [ "$(sed -n 75365p "$f")" = "B 21 1" ] && [ "$(sed -n 4p "$f")" = "root 3 1" ] || fail "cert-d24.txt is not the pinned file"
    sed '12725s/.*/B 24 5/' "$f" > "$work/bad-a.txt"      # a C leaf declared a block leaf
    sed '27063s/.*/B 20 5/' "$f" > "$work/bad-b.txt"      # a block parameter that does not hold
    sed '100d' "$f" > "$work/bad-c.txt"                   # a leaf missing
    sed '75365s/.*/E 21/' "$f" > "$work/bad-d.txt"        # a leaf declared empty that is not
    sed '4s/.*/root 1 0/' "$f" > "$work/bad-e.txt"        # a root square that is too small
    for k in a:block b:block c:format d:empty e:root; do
        st=0
        lim "$b/p2" check "$work/bad-${k%%:*}.txt" > "$work/bad-${k%%:*}.out" 2>&1 || st=$?
        [ "$st" = 1 ] && grep -q "^REJECT [0-9]* ${k#*:}\$" "$work/bad-${k%%:*}.out" || fail "p2 check on corruption ${k%%:*}: exit $st, not a refusal of kind ${k#*:}"
    done
    ok "p2 check refuses each of five corruptions of the depth-24 certificate (exit status 1: a block, a block parameter, a missing leaf, an empty leaf, the root)"
}

# ---- certificates --------------------------------------------------------------------------
if [ "$mode" != period ]; then
    tree 20 "$work/cert-d20.txt"; tree 24 "$work/cert-d24.txt"
    [ "$(sha "$work/cert-d20.txt")" = $CERT20 ] || fail "cert-d20.txt written again has sha256 $(sha "$work/cert-d20.txt")"
    [ "$(sha "$work/cert-d24.txt")" = $CERT24 ] || fail "cert-d24.txt written again has sha256 $(sha "$work/cert-d24.txt")"
    ok "p1tree writes the depth-20 and depth-24 certificates with the pinned SHA-256 ($CERT20 and $CERT24)"
    check_small
fi

if [ "$mode" = quick ]; then
    # both programs on the C leaves of the depth-24 certificate, periods 1..20
    p1_core 1 20 "$work/cert-d24.txt" "$work/p1-d24.lst" "$work/p1-d24.out"
    p2_core 1 20 "$work/cert-d24.txt" "$work/p2-d24.lst" "$work/p2-d24.out"
    n1=$(zcount "$work/p1-d24.lst"); n2=$(zcount "$work/p2-d24.lst")
    [ "$n1" -gt 0 ] || fail "P1 lists no zero on the depth-24 certificate: the comparison would be empty"
    agree "$work/p1-d24.lst" "$work/p2-d24.lst" 1 20
    ok "both programs search the C leaves of the depth-24 certificate at periods 1..20: P1 lists $n1 zeros, P2 $n2, the lists agree box for box"
    "$py" "$here/cover-check.py" "$data" $LEAVES 59 70 > "$work/cover.txt" || { tail -5 "$work/cover.txt"; fail "cover-check.py"; }
    [ "$(tail -1 "$work/cover.txt")" = "COVER CHECK PASSED" ] && grep -q '^planted faults reported: 4 of 4$' "$work/cover.txt" || fail "cover-check.py does not end COVER CHECK PASSED with its four planted faults reported"
    ok "periods 59..70: the parts searched by each program cover every one of the $LEAVES leaves exactly once, every row is clean ($(grep '^totals:' "$work/cover.txt" | sed 's/^totals: //')); four planted faults are reported"
    "$py" "$here/periods-table.py" --check "$data/periods.tsv" 59 70 "$data"/p1e-*.out "$data"/p1d-*.out "$data"/p2e-*.out > "$work/table.out" || { cat "$work/table.out"; fail "data/periods.tsv is not what the rows in data/ give"; }
    ok "$(cat "$work/table.out") (rows in data/)"
    # the paper's two tables, cell by cell, against the rows in data/; a changed cell of each must be refused
    tex="$root/paper/paper.tex"
    [ -f "$tex" ] || fail "no paper/paper.tex in the folder above checks/"
    "$py" "$here/paper-tables.py" "$tex" "$data" > "$work/tables.out" 2>&1 || { cat "$work/tables.out"; fail "the paper's tables are not what the rows in data/ give"; }
    [ "$(tail -1 "$work/tables.out")" = "TABLES MATCH" ] || fail "paper-tables.py does not end TABLES MATCH"
    ok "paper-tables.py: every cell of the paper's Tables 1 and 2 and the numbers of their captions are what data/periods.tsv and data/sink-tests.txt give"
    sed 's/7\.88\\cdot10^{3}/7.89\\cdot10^{3}/' "$tex" > "$work/bad-table-1.tex"
    sed 's/\$11\$ boxes undecided/$12$ boxes undecided/' "$tex" > "$work/bad-table-2.tex"
    for k in "1:Table 1, period 41: smallest |trace|" "2:Table 2, period 55: the first program's outcome"; do
        n=${k%%:*}; why=${k#*:}
        ! cmp -s "$tex" "$work/bad-table-$n.tex" || fail "the corruption of Table $n changes nothing"
        st=0
        "$py" "$here/paper-tables.py" "$work/bad-table-$n.tex" "$data" > "$work/bad-table-$n.out" 2>&1 || st=$?
        [ "$st" = 1 ] && grep -qF "FAIL: $why" "$work/bad-table-$n.out" || { cat "$work/bad-table-$n.out"; fail "paper-tables.py on a changed cell of Table $n: exit $st, not the refusal expected"; }
    done
    ok "paper-tables.py refuses a changed cell of each table (exit status 1): Table 1 with 7.89e3 for the bound 7.88e3 at period 41, Table 2 with 12 for the 11 undecided boxes at period 55"
    # the rows of the searches of the whole plane (the paper's Appendix E); a row with an enclosure at a cell's edge must be refused
    "$py" "$here/whole-plane.py" "$data/whole-plane.txt" > "$work/whole.out" 2>&1 || { tail -3 "$work/whole.out"; fail "the rows of the searches of the whole plane"; }
    [ "$(tail -1 "$work/whole.out")" = "WHOLE PLANE ROWS PASS" ] || fail "whole-plane.py does not end WHOLE PLANE ROWS PASS"
    ok "whole-plane.py: $(grep '^P1: ' "$work/whole.out" | sed 's/^P1: //'); P2's numbers agree; $(grep '^orbits of least period' "$work/whole.out")"
    sed '/^== p1-whole-30$/,/^total/ s/^30 \([0-9]*\) \([0-9]*\) 0 0 0 /30 \1 \2 0 0 1 /' "$data/whole-plane.txt" > "$work/bad-whole.txt"
    ! cmp -s "$data/whole-plane.txt" "$work/bad-whole.txt" || fail "the corruption of the whole-plane rows changes nothing"
    st=0
    "$py" "$here/whole-plane.py" "$work/bad-whole.txt" > "$work/bad-whole.out" 2>&1 || st=$?
    [ "$st" = 1 ] && grep -q '^FAIL: run p1-whole-30, period 30: sinks 0, unproved 0, edge 1,' "$work/bad-whole.out" || { cat "$work/bad-whole.out"; fail "whole-plane.py on a row with edge 1: exit $st, not the refusal expected"; }
    ok "whole-plane.py refuses the rows with one enclosure at a cell's edge at period 30 (exit status 1)"
    echo "PASS"
    exit 0
fi

# ---- the frozen certificate ----------------------------------------------------------------
tree 48 "$work/cert-frozen.txt"
[ "$(sha "$work/cert-frozen.txt")" = $CERT ] || fail "the frozen certificate written again has sha256 $(sha "$work/cert-frozen.txt")"
[ "$(grep -c . "$work/cert-frozen.txt")" -gt 1000 ] || fail "the frozen certificate is too short"
ok "p1tree writes the certificate (depth 48) with the pinned SHA-256 $CERT"
cert="$work/cert-frozen.txt"

if [ "$mode" = replay ]; then
    k=1
    while [ "$k" -le 8 ]; do
        lim "$b/p2" check "$cert" "$k" 8 > "$work/check-frozen-$k.out" 2>&1 || { tail -3 "$work/check-frozen-$k.out"; fail "p2 check refuses part $k of 8 of the certificate"; }
        grep -q '^ACCEPT$' "$work/check-frozen-$k.out" || fail "p2 check does not print ACCEPT for part $k of 8"
        k=$((k + 1))
    done
    ok "p2 check accepts the certificate leaf by leaf (its 8 parts)"
    p1_core 1 48 "$cert" "$work/p1-1-48.lst" "$work/p1-1-48.out"
    p1_core 49 58 "$cert" "$work/p1-49-58.lst" "$work/p1-49-58.out"
    p2_core 1 58 "$cert" "$work/p2-1-58.lst" "$work/p2-1-58.out"
    agree "$work/p1-1-48.lst" "$work/p2-1-58.lst" 1 48
    agree "$work/p1-49-58.lst" "$work/p2-1-58.lst" 49 58
    ok "both programs searched all C leaves at periods 1..58; the lists agree box for box ($(zcount "$work/p1-1-48.lst") + $(zcount "$work/p1-49-58.lst") zeros of P1 listed, $(zcount "$work/p2-1-58.lst") of P2)"
    "$py" "$here/periods-table.py" --check "$data/periods.tsv" 1 58 "$work/p1-1-48.out" "$work/p1-49-58.out" "$work/p2-1-58.out" > "$work/table.out" || { cat "$work/table.out"; fail "the counts of the replay differ from data/periods.tsv"; }
    ok "$(cat "$work/table.out") (this run)"
    echo "PASS"
    exit 0
fi

# ---- --period P K N WORK ---------------------------------------------------------------------
p1_core "$PP" "$PP" "$cert" "$work/p1-part.lst" "$work/p1-part.out" "$KK" "$NN"
p2_core "$PP" "$PP" "$cert" "$work/p2-part.lst" "$work/p2-part.out" "$KK" "$NN"
# Require clean rows and lists even when neither part has an archived row.
"$py" -B "$here/compare-lists.py" --part "$PP" "$KK" "$NN" "$cert" \
    "$work/p1-part.out" "$work/p1-part.lst" "$work/p2-part.out" "$work/p2-part.lst" \
    > "$work/compare.out" 2>&1 || { tail -5 "$work/compare.out"; fail "part comparison"; }
tail -1 "$work/compare.out" | grep -q '^AGREE:' || fail "no part comparison verdict"
cat "$work/compare.out"
r1=$(awk -v p="$PP" '$1 == p' "$work/p1-part.out")
r2=$(grep "^S $PP " "$work/p2-part.out" | head -1)
[ -n "$r1" ] && [ -n "$r2" ] || fail "a program printed no row for period $PP"
# the same rows as in data/, with the part in front: P1 "K N period found ...", P2 "K N period zeros ..."
echo "P1 columns: K N period found saddles sinks unproved edge outside min_exponent min_abs_trace second max_rel_width max_box_width nodes krawczyk arb cpu_s dropped cut in_empty"
echo "P1 this run: $KK $NN $r1"
d1=$(cat "$data"/p1e-"$PP"-*.out 2> /dev/null | awk -v k="$KK" -v n="$NN" -v p="$PP" '$1 == k && $2 == n && $3 == p')
if [ -z "$d1" ] && [ "$NN" = 64 ]; then
    d1=$(cat "$data"/p1d-parts-"$PP"-of-64-*.out 2> /dev/null | awk -v k="$KK" -v p="$PP" '$1 == k && $2 == p { r = $1 " 64"; for (i = 2; i <= NF; i++) r = r " " $i; print r }')
fi
if [ -n "$d1" ]; then echo "P1 in data: $d1"; else echo "P1 in data: this part is not in data/"; fi
echo "P2 columns: K N period zeros saddles sinks trace_only unproved min_abs_trace cpu_s nodes maxdepth list_bytes list_sha256"
nd=$(awk -v p="$PP" '$1 == "#" && $2 == "p" && $3 == p { print $5, $7 }' "$work/p2-part.out" | head -1)
row2="$KK $NN $PP $(echo "$r2" | awk '{ print $3, $4, $5, $6, $7, $8, $9 }') $nd $(wc -c < "$work/p2-part.lst" | tr -d ' ') $(sha "$work/p2-part.lst")"
echo "P2 this run: $row2"
d2=$(cat "$data"/p2e-"$PP"-*.out 2> /dev/null | awk -v k="$KK" -v n="$NN" -v p="$PP" '$1 == k && $2 == n && $3 == p')
if [ -n "$d2" ]; then echo "P2 in data (compact: the first nine fields, the trace rounded down to 8 digits): $d2"; else echo "P2 in data: this part is not in data/"; fi
# the counts of this run equal the row in data/ (all fields but CPU time)
if [ -n "$d1" ]; then
    mine=$(echo "$KK $NN $r1" | awk '{ $18 = ""; print }'); theirs=$(echo "$d1" | awk '{ $18 = ""; print }')
    [ "$mine" = "$theirs" ] || fail "P1's row of this run differs from the row in data/ in a field other than CPU time"
    ok "P1's row equals the row in data/ in every field but CPU time"
fi
if [ -n "$d2" ]; then
    mine=$("$py" "$here/compact-p2-rows.py" --row $row2)
    [ "$mine" = "$d2" ] || fail "P2's row of this run (compact: $mine) differs from the row in data/"
    ok "P2's row equals the row in data/ (zeros, saddles, sinks, trace-only, unproved boxes and the smallest |trace| to 8 digits)"
fi
echo "PASS"
