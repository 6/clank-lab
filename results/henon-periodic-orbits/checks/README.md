# Checks

The finite computations behind the theorem that every periodic point of
period at most 70 of the Hénon map H(x, y) = (1 − a x² + y, b x) at
a = 7/5, b = 3/10 is a saddle. The Lean proof in `../lean/` reduces the
theorem to the finite conditions that two independently written programs
establish here. This folder holds the programs, the checkers and their entry
point; `../data/` holds the rows of the long searches at periods 59–70 and of
the test runs of the paper's Appendix E.

Everything is started by one script, from the folder above this one:

```text
sh checks/run.sh                          # quick check
sh checks/run.sh --replay WORK            # periods 1–58 in full
sh checks/run.sh --period P K N WORK      # one part of one period, 59 ≤ P ≤ 70
```

WORK is a directory that does not exist yet. The script needs `g++` and
`gcc`, Python 3 (standard library only) and FLINT 3.4.0 with MPFR (see
`requirements.txt`). FLINT is found by `FLINT_PREFIX` (a directory holding
`usr/include/flint` or `include/flint`, for example the Debian packages
`libflint-dev` 3.4.0-1, `libflint22` 3.4.0-1 and `libmpfr-dev` 4.2.2-3 unpacked
with `dpkg-deb -x`), else by `pkg-config flint`, else in the system paths. If
FLINT is not found the script says which checks it could not run and exits with
a nonzero status; it never skips a check silently. Every check prints one line
starting `ok:`; the last line of a run that passed is `PASS`.

## Files

| file | what |
|---|---|
| `run.sh` | the entry point |
| `p1.cpp` | P1: searches for the zeros of H^p − id with interval arithmetic (doubles, outward rounding), proves each box holds one zero and encloses its trace. Compiled with `-DP1_ARB` it also includes `p1arb.cpp` and decides, with FLINT ball arithmetic, the traces that double intervals leave open; `p1.cpp selftest N` prints random interval operations for `p1-selftest.py`. |
| `p1arb.cpp` | the ball-arithmetic step of P1 (included by `p1.cpp`) |
| `p1tree.cpp` | writes the tree certificate (below) |
| `p1-selftest.py` | checks the interval operations that `p1 selftest` prints against exact rational arithmetic |
| `p2.c` | P2, written separately in C with FLINT balls: `p2 check` checks a certificate leaf by leaf, `p2 search` lists the zeros |
| `check_search.py` | checks fresh search rows and lists and verifies the boundary cases for a single part |
| `compare-lists.py` | compares the lists of the two programs box for box |
| `cover-check.py` | checks that the parts searched at each period 59–70 cover every leaf of the certificate exactly once and that every row is clean |
| `fifth-box.py` | checks, in exact rational arithmetic, the box at period 67 that only P1 lists: it holds one zero, whose pair lies just outside the `C` leaves (below, "The fifth box") |
| `compact-p2-rows.py` | writes the compact rows of P2 that `../data/p2e-*.out` hold |
| `periods-table.py` | adds up the rows of the programs' outputs per period; writes and checks `../data/periods.tsv` |
| `paper-tables.py` | reads every cell of the paper's Tables 1 and 2 from `../paper/paper.tex` and compares it with what `../data/periods.tsv` and `../data/sink-tests.txt` give |
| `whole-plane.py` | checks the rows of the searches of the whole plane (`../data/whole-plane.txt`) and prints the numbers of orbits of each least period up to 36 |
| `figure.py` | from the certificate, draws the figure of the main README (`../data/attractor.svg`) and, with `--tikz`, the picture of the paper's Figure 1; no check uses it |
| `requirements.txt` | the tools and versions |

## The certificate

`p1tree` writes, and `p2 check` reads, a tree certificate: a binary tree of
boxes for z₀ = (x₋₁, x₀) that tiles the square [−3/2, 3/2]². A text file, one
item per line:

```text
henon-tree 1
a AN AD          a = AN/AD
b BN BD
root RN RK       the square [−ρ, ρ]², ρ = RN/2^RK
m M
g GN GD
sigma SN SD
leaves NLEAVES
E d              one line per leaf, depth first: kind, depth d,
B d l            and for B the length l
C d
end
```

A node of even depth is halved in x₀ and one of odd depth in x₋₁, the half
with the smaller coordinates first, so every corner is a dyadic number. A leaf
of kind `E` holds no point of a bounded orbit, a leaf `B l` satisfies the
cone-and-block condition of the paper with length l at every point of a bounded
orbit, and a leaf `C` ("core") asserts nothing. Orbits with no point in a `C`
leaf are saddles by the blocks; the searches settle the zeros with a point in a
`C` leaf. `p2 check` re-derives every `E` and `B` leaf in ball arithmetic. The
certificate used for periods 1–70 has depth up to 48, 14,031,816 leaves (the
number `L` below), m = 8, g = 3/2, σ = 10⁻⁷, ρ = 3/2, block lengths up to 24;
its SHA-256 is `08828ec9c4e019c1bbae3655ffe5eecfa6f0d112fcac2f70ec83238ae4b3ae6f`.
Two small certificates (depth 20 and 24, same settings) serve as tests; their
SHA-256 values are in `run.sh`.

`p2 check CERT` prints `ACCEPT` and exits 0, or prints `REJECT line kind` (kind
`block`, `empty`, `format` or `root`) and exits 1. `p2 check CERT K N` checks
the leaf lines whose number minus 9 is K − 1 modulo N; the N parts together
check every leaf.

## Searches and lists

```text
p2 search 7 5 3 10 PMIN PMAX LIST core CERT [K N]
p1arb     7 5 3 10 PMIN PMAX - 0 1 CERT LIST - [K N]    (p1.cpp built with -DP1_ARB)
```

search for the zeros of H^p − id, p = PMIN..PMAX, whose point z₀ lies in a `C`
leaf of CERT (the `core` domain). With K N only the part K of N of the leaves is
searched: the leaves whose index i among all leaf lines (counted from 0) has
⌊(K−1)L/N⌋ ≤ i < ⌊KL/N⌋. A zero on the edge between two leaves may be found
from both sides. A box is listed when it is proved to hold exactly one zero and
its rectangle of (x_{p−1}, x₀) meets a `C` leaf of the part. So the list holds
every zero whose z₀ lies in those leaves, and it may hold a zero that lies just
outside them: the number of boxes is an upper bound of the number of such
zeros, not a count of them. The theorem uses no count. LIST receives one line per box, bounds as C99 hexadecimal
doubles (lower bounds rounded down, upper bounds up), coordinates in the order
x₀, …, x_{p−1}:

```text
Z p KIND TRLO TRHI LO_0 HI_0 … LO_{p-1} HI_{p-1}   a box with exactly one zero; the trace
                                                   at that zero lies in [TRLO, TRHI]; KIND
                                                   is SADDLE, SINK or UNDECIDED
T p TRLO TRHI LO_0 HI_0 …                          a box where only the trace is bounded
U p LO_0 HI_0 …                                    a box the program gave up on
```

A period passes when its lists have only `SADDLE` boxes and no `T`, `U`,
`SINK` or `UNDECIDED` box. `compare-lists.py A B [PMIN PMAX]` requires that the
`Z` boxes of each list are pairwise disjoint and that each `Z` box of one list
meets exactly one `Z` or `T` box of the other, with the same kind and meeting
traces; it prints `AGREE at every period` and exits 0 when they do.

In all three modes `run.sh` also checks each fresh row against its list.
It requires every box to be decided, every zero to be a saddle and every
listed trace interval to prove the strict saddle inequality
|trace| > 1 + (−3/10)ᵖ. P1 must also report zero boxes meeting only leaves
certified empty (`in_empty`). These checks apply even when there is no archived row.

For a single part the wrapper runs
`compare-lists.py --part P K N CERT P1_OUT P1_LIST P2_OUT P2_LIST` with the
certificate whose SHA-256 it has checked. This mode permits just two exceptions
to one-to-one agreement, as in Appendix D.

- Two nested P1 boxes can represent one zero. Both must meet the same single
  P2 box, all three traces must have a common point, and P1 must report two
  edge boxes per pair. The inner box contains the unique zero of the outer.
- A box with no partner must meet a closed `C` leaf of this part in the
  (x_{p−1}, x₀) plane. The exact test from `fifth-box.py` must prove a zero
  and narrow its box until it misses every such leaf. A zero that might
  belong to the part fails this test.

Other discrepancies stop the run with a nonzero exit status before `PASS`.

Standard output of `p2 search` has the line

```text
S p zeros saddles sinks trace_only unproved min_abs_trace cpu_seconds
```

and that of P1 one row per period:

```text
period found saddles sinks unproved edge outside min_exponent min_abs_trace second
max_rel_width max_box_width nodes krawczyk arb cpu_s dropped cut in_empty
```

(`found` boxes listed, `edge` the boxes touching a cell edge, `min_abs_trace`
the smallest lower bound of |trace| over the saddles, `cpu_s` CPU seconds).

## Rows in `../data/`

The searches at periods 59–70 were run in parts (the part K of N of the leaves
above), each program with its own partition of the leaf list. A part's row has
the part in front:

| files | one row |
|---|---|
| `p1e-P-W.out` | `K N` and the 19 columns of P1's row (period P, worker W) |
| `p1d-parts-P-of-64-A-B.out` | `part` (K of 64) and the same columns, without N, for periods 60 and 64 |
| `p2e-P-W.out` | `K N period zeros saddles sinks trace_only unproved min_abs_trace`, the smallest \|trace\| rounded down to 8 digits (`compact-p2-rows.py` makes these rows from the longer rows of P2's runs, which end `cpu_s nodes maxdepth list_bytes list_sha256`) |

`cover-check.py DATA 14031816 59 70` reads these rows and checks for each
period and program that no part occurs twice, that the parts in order follow
one another with no gap or overlap from leaf 0 to leaf L, and that every row is
clean (no sink, nothing unproved, as many saddles as zeros). It then plants four
faults in a copy of the rows (a row taken out, a row twice, a part replaced by
its first half, a row with an unproved box) and requires each to be reported.
So every leaf, hence every `C` leaf, is searched at each period 59–70 by each
program, and every zero listed is a proved saddle. P1 lists five boxes more than
P2, at periods 67–70: four zeros on an edge between two cells of P1's search,
each listed twice (the `edge` column of its rows is 2 in its parts 10/64 at
period 67, 11/64 at 68, 29/64 at 69 and 246/256 at 70, and 0 in every other
part at periods 59–70), and at period 67, in its part 245/256, one zero that
lies about 7.4·10⁻¹⁵ outside the `C` leaves. That zero has x_{p−1} ≈
0.4412461515302 and x₀ ≈ 0.927530586719520; its pair lies in the `B` leaf of
index 13,412,430 (ℓ = 7), above the side it shares with the `C` leaf of index
13,412,429. P1's box for it reaches that `C` leaf, and P2 lists no box meeting
it. `fifth-box.py` checks all of this in exact arithmetic (below, "The fifth
box"). The paper's Appendix D
describes how the two programs' lists were compared on a sample of P2's parts.
P2's part K of N at period P is in the sample when
the first eight hexadecimal digits of the SHA-256 of the text `P K N` (for
example `67 3916 4096`) form a number divisible by 10, or when it holds or lies
in a part of P1 whose `edge` column is not 0.

`../data/periods.tsv` has a header and one tab-separated line per period 1–70:
for P1 the number of boxes listed, saddles, sinks, unproved and the smallest
|trace| over its saddles; for P2 the number of boxes listed (the columns are
named `zeros`: each box holds exactly one zero), saddles, sinks, unproved,
trace-only boxes and the smallest |trace|. It was made with

```text
python3 checks/periods-table.py P1_OUT_1_48 P1_OUT_49_58 P2_OUT_PERIODS_1_58... data/*.out > data/periods.tsv
```

from the outputs of `--replay` (the standard output of `p1arb` for periods 1–48
and 49–58 and of `p2 search`, period by period, for 1–58) and the rows in
`data/`; the same rows give 16,501,946 boxes of P1 and 16,501,941 boxes of P2 at
periods 59–70, and 62,488 boxes of each at periods 1–58. `run.sh` checks the
table: against the rows in `data/` (quick check, periods 59–70) and against a
run of both programs (`--replay`, periods 1–58), in every column; the smallest
|trace| is compared as a decimal number.

## The fifth box

`fifth-box.py` checks the zero at period 67 that P1 lists and P2 does not
(above, and the paper's Appendix D). Its input, `../data/fifth-box.txt`, is a
line `part 245 256` and P1's `Z` line for that zero, unchanged from the list
that

```text
sh checks/run.sh --period 67 245 256 WORK
```

writes as `WORK/p1-part.lst` (that run's row of P1 equals the row in `data/` but
for CPU time). Then

```text
python3 checks/fifth-box.py data/fifth-box.txt WORK/cert-frozen.txt WORK/p1-part.lst WORK/p2-part.lst
```

computes with exact fractions (Python's standard library) and

- requires that the box be the one `Z` box of P1's list that meets no `Z` or `T`
  box of P2's list of the same leaves (without the two lists it skips this
  step);
- applies the Krawczyk test of the paper's Appendix B to the box, rounding the
  ends of each box K outward to multiples of 2⁻²⁵⁶: part (b) of the lemma holds
  on the box itself, so the box holds exactly one zero, and part (a) narrows
  that zero to a box of width at most 2⁻²⁰⁰, with x_{p−1} = 0.44124615153018613854…
  and x₀ = 0.92753058671952038183…; it refuses the box moved by three of its
  widths in x₀;
- requires the certificate's SHA-256 to be the one `run.sh` pins, walks its
  leaf lines with exact integer corners, checking that they tile the root
  square, and keeps the leaves within 2⁻⁴⁰ of the zero's pair;
- finds the pair in the interior of the leaf of index 13,412,430 (`B 47 7`,
  line 13,412,439), whose nearest side, x₀ = 15561381/2²⁴, it shares with the
  `C` leaf of index 13,412,429 (`C 48`): the pair lies 7.44238·10⁻¹⁵ to
  7.44239·10⁻¹⁵ above that side, so as far from that `C` leaf, and more than
  10⁻⁷ from the other sides. Every other leaf lies outside the interior of the
  `B` leaf, so no `C` leaf is nearer;
- checks that both leaves are in P1's part 245 of 256 and that P1's box reaches
  1.94·10⁻¹⁴ below that side, into the `C` leaf, which is why P1 lists it.

It prints what it checks, the leaves' corners as exact fractions, and ends
`FIFTH BOX CHECK PASSED`. `../data/fifth-box.log` is its output for the command
above, with SHA-256
`392ec9c81da9a63ff07b8114c9516838f8f630e1d19ad8e795977e617c7c4519`. It takes
about 7 CPU-seconds and 115 MB (5 seconds and 40 MB without the lists); the
`--period` run before it about 520 CPU-seconds and 460 MB.

## Test runs and the paper's tables

`../data/whole-plane.txt` and `../data/sink-tests.txt` hold the rows of the runs
of the paper's Appendix E. Each run is a line `== NAME`, its command after `$ `
(the programs as `run.sh` builds them; `LIST` and `CERT` name files that the
command writes or reads) and what the program printed. Each file's head says how
its rows were made:

- `whole-plane.txt`: P1 on the whole square at periods 1–36 (periods 33–36 in
  slices of x₀) and P2 on the whole square at periods 1–24 and, in 16 strips of
  x₀, at period 31. P1's rows were made by an earlier version of `p1.cpp`, before
  its options for certificates were added; at periods 1–24 the `p1.cpp` of this
  folder prints the same rows, but for CPU times and three more columns. Four
  runs named `again` replace slices in which that version had left one box
  undecided; they were run again after a one-line correction of its search loop.
- `sink-tests.txt`: the tests at the five parameter points of Table 2, where the
  map has a sink, run again on December 15, 2026 with the programs of this
  folder; their rows equal those of the runs the paper reports but for CPU times.
  P1 searches the whole square at periods 13, 18 and 28, and the `C` leaves of a
  certificate written by `p1tree` at the parameter point at periods 40 and 55; P2
  searches the whole square at periods 13 and 18 and small rectangles around
  points of a numerically computed periodic orbit at periods 28, 40 and 55,
  their bounds given as fractions over a power of ten. P2's line
  `# search a=... b=...`, which repeats the parameters of the command, is left
  out of these blocks. Together the runs take about 3 CPU-minutes.

`paper-tables.py ../paper/paper.tex ../data` reads the paper's two tables from
the LaTeX source and checks every cell and the numbers of their captions: in
Table 1, for each period 36–70, the number of boxes P2 listed and the smallest
|trace| at their zeros rounded down to three significant digits (`--` where there
is no box), from `periods.tsv`; in Table 2 the parameters a and b of every run
at each test, as exact fractions, and the first program's outcome ("sink
certified" or "N boxes undecided"), and for the caption that every run of P2
proves a sink. `whole-plane.py ../data/whole-plane.txt` checks that P1's runs
cover periods 1–36 with no sink, no undecided box and no listed enclosure at the
edge of its cell (so that no zero is listed twice), that P2's numbers at periods
1–24 equal P1's, that its 16 strips at period 31 tile the square and list P1's
number of zeros, and prints the number of orbits of each least period. The
quick check runs both, and refuses three corruptions: Table 1 with 7.89·10³ for
the bound 7.88·10³ at period 41, Table 2 with 12 for the 11 undecided boxes at
period 55, and the rows with one enclosure at a cell's edge at period 30.

## What each mode does, and what it costs

Measured on one core of an aarch64 machine with FLINT 3.4.0; times are CPU
seconds (user and system) and the memory the peak of the whole script.

| command | what | CPU | memory |
|---|---|---|---|
| `sh checks/run.sh` | builds; P1's 1,695,977 interval-operation checks; writes the two small certificates (pinned); `p2 check` accepts them and refuses 5 corruptions; both programs search the `C` leaves of the depth-24 certificate at periods 1–20 (2,731 zeros) and the lists agree; `cover-check.py` and the table on the rows in `data/`; `paper-tables.py` and `whole-plane.py`, with their three corruptions | 30 s | 160 MB |
| `sh checks/run.sh --replay WORK` | as above for the quick part up to the certificates, then writes the depth-48 certificate (pinned), `p2 check` on it leaf by leaf (8 parts), both programs on all `C` leaves at periods 1–58, lists compared, counts equal `data/periods.tsv` | 1,170 s (19.5 min) | 630 MB, 1 GB disk |
| `sh checks/run.sh --period P K N WORK` | the depth-48 certificate, then part K of N at period P by both programs; their rows next to the rows in `data/` (P1's equal in every field but CPU time, P2's in its counts and its smallest |trace|) when the part is there | 65 s for `62 10 64`, 180 s for `70 105 256` (writing the certificate is 30 s of it) | 370 MB |

The whole of periods 59–70 is about 46 CPU-hours for the two programs together
(P1 about 11 hours in 1,218 parts, P2 about 35 hours in 3,050 parts, the latter
including the runs of P1 whose lists were compared with P2's); the longest part
of P2 took 31 minutes and 0.9 GB, the longest of P1 5 minutes and 0.25 GB.
`run.sh` does not repeat it; the rows in `data/` are its output, and `--period`
repeats any part of it.

## A missing test in P2's `propagate_fx`

Known and left as it is: the code of `p2.c` is that of the long runs at periods
59–70 (this copy differs from the file of those runs only in its head comment,
the banner lines it prints and the name of one local variable). `propagate_fx`
rounds the box outward to the grid at entry and at exit writes back only the
ends that narrowed. It does not then test lo ≤ hi. When the
rules narrow a coordinate to a grid point that lies just outside the box's own
exact end (an end that is not a multiple of 2⁻⁵⁶), the function returns 1 with
that coordinate's lower end above its upper end, where it should return 0: the
box holds no zero, since every zero of the box lies both in the box and in the
narrowed grid interval, and these do not meet. A case: a = b = 1/2, p = 2,
X₀ = [1, 1], X₁ = [1 + 2⁻⁶⁰, 3/2]; x₁ comes back as [1 + 2⁻⁶⁰, 1].

This cannot lose a zero or list a false one. Such a box holds no zero. Every
later step only raises a lower end or lowers an upper end (the intersections,
the write-back itself, the Krawczyk intersection, and the bisection, which cuts
a coordinate at a point strictly inside it and gives the box up when there is
none), so the coordinate stays out of order in every box made from it. A `Z`
line needs a unique-zero test, and the Krawczyk step fails first thing when a
radius is negative. So such a box can only be dropped as empty, which is right,
or end as a `T` or `U` line, which would show as a run that did not finish
clean; no run has a `T` or `U` line. `p2 check` does not call `propagate_fx`.
Tested on the whole `C` part at periods 1–55 with three programs (`p2.c`, the
same with a counter, and the same with the test `if (arf_cmp(X->lo + k, X->hi + k)
> 0) return 0;` added in the write-back loop): in 2,487,731 calls that returned 1
the ends were never out of order, and the three write the same lists byte for
byte (15,583 zeros) with the same node counts. A later version of P2 should add
that test.

## Names in the comments of `p2.c`

`p2.c` was written from a specification that is not in this folder, and its
comments use that specification's names.

- F1: the bound $`|x_n| \le R`$ on bounded orbits (the paper's Lemma 3).
- F2: for a box $X$ and a zero $x$ in $X$,
  $`x_{k+1} \in 1 - aX_k^2 + bX_{k-1}`$,
  $`x_{k-1} \in (X_{k+1} - 1 + aX_k^2)/b`$ and
  $`x_k^2 \in (1 - X_{k+1} + bX_{k-1})/a`$.
- F3: $`F(x) = F(m) + J(m)(x-m) + a(x-m)^2`$, the square taken coordinate by
  coordinate, with $J$ the derivative of $F$.
- F4: the Krawczyk test (the paper's Appendix B).
- F5: a box in which every zero has its trace outside
  $`[-(1+(-b)^p),\ 1+(-b)^p]`$ holds only saddles.

"Addendum n" is a dated addition to the specification and "test An" one of its
tests; the commands `mkcert`, `pointblock`, `arithtest` and `contracttest`
exist for those tests, and `run.sh` does not use them. "README" in a comment
is the program's own notes. The argument cited from them for the fixed-point
rules: a number is an integer v standing for v/2⁵⁶; the rules are used only
when 1/4 ≤ a ≤ 2, 1/4 ≤ b < 1 and every end of the box has |x| ≤ 2, so that
|v| ≤ 2⁵⁷, the constants are at most 2⁵⁸ and every product fits in 128 bits;
any other box goes through the same rules in ball arithmetic.

## Further credits

Beyond the works named in the main README:

- Contributors to the Left to Solve repository
  [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)
  posted these pull requests before this result was posted (December 12, 2026,
  12:11 UTC), each with a program claiming to exclude stable cycles (sinks) up
  to the period shown: tarnhold, 32
  ([#218305](https://github.com/lefttosolve2/open-math-agents/pull/218305), December 7, 00:23 UTC);
  joehalloweenflorida, 35 ([#219029](https://github.com/lefttosolve2/open-math-agents/pull/219029), 03:05);
  PhantasticUniverse, 37 ([#219982](https://github.com/lefttosolve2/open-math-agents/pull/219982), 07:10);
  Dave-lab12, 40 ([#220733](https://github.com/lefttosolve2/open-math-agents/pull/220733), 10:10);
  gwr0-0, 38, 39 and 40 ([#220922](https://github.com/lefttosolve2/open-math-agents/pull/220922),
  [#221356](https://github.com/lefttosolve2/open-math-agents/pull/221356) and
  [#224694](https://github.com/lefttosolve2/open-math-agents/pull/224694), all three since closed);
  futurum-dev, 56 ([#223606](https://github.com/lefttosolve2/open-math-agents/pull/223606), 17:32);
  laurilehtinen, 64 ([#242178](https://github.com/lefttosolve2/open-math-agents/pull/242178), December 10, 00:39);
  wtho704, 68 ([#244384](https://github.com/lefttosolve2/open-math-agents/pull/244384), 04:52); and
  jaykobdetar, 102 ([#262446](https://github.com/lefttosolve2/open-math-agents/pull/262446), December 12, 02:55).
  On December 8, gwr0-0 withdrew its own three as superseded by futurum-dev's
  and reported a partial check of that program: a rerun, an audit of its
  reduction and a test of one of its steps
  ([comment](https://github.com/lefttosolve2/open-math-agents/pull/224694#issuecomment-7523289469)).
  We reran the programs of futurum-dev, wtho704 and jaykobdetar as posted;
  each printed the bound it claims. We have not checked their arguments.
- Michael Benedicks and Lennart Carleson proved that for small b > 0 the Hénon
  map has a strange attractor for a set of parameters a of positive measure
  ([Annals of Mathematics 133 (1991)](https://doi.org/10.2307/2944326)).
- The existence and uniqueness test for a zero in a box uses the operator of
  Rudolf Krawczyk ([Computing 4 (1969)](https://doi.org/10.1007/BF02234767));
  a standard reference is Arnold Neumaier, *Interval Methods for Systems of
  Equations* (Cambridge University Press, 1990).
- Zbigniew Galias applied interval operators to the system of equations of a
  periodic orbit of the Hénon map, first for short periods
  ([Rigorous numerical studies of the existence of periodic orbits for the
  Hénon map](https://doi.org/10.3217/jucs-004-02-0114), 1998) and then for all
  orbits up to period 30 in Hénon's trapping region. That count has one of the
  two fixed points, the one inside the region; the searches here cover the
  whole plane and find both, and the same numbers of orbits at every least
  period from 2 to 30; so for every p up to 30 the whole plane has one more
  fixed point of the p-th iterate than the region. Alexandre Goldsztejn, Laurent Granvilliers and
  Christophe Jermann repeated the count for prime periods with constraint
  programming ([Constraint based computation of periodic orbits of chaotic
  dynamical systems](https://doi.org/10.1007/978-3-642-40627-0_57), 2013).
- The orbit counts of Galias and Tucker for periods 31 to 50 were found with
  the method of Ofer Biham and Wolfgang Wenzel ([Physical Review Letters 63
  (1989)](https://doi.org/10.1103/PhysRevLett.63.819)).
- Yogesh Joshi, Denis Blackmore and Aminur Rahman state that near the classical
  parameters the closure of the unstable manifold of a fixed point is a chaotic
  strange attractor in the sense they define
  ([arXiv:1611.04133](https://arxiv.org/abs/1611.04133)); that does not decide
  whether the orbits Hénon observed approach a stable cycle.
- Suzanne Lynch Hruska proved hyperbolicity of complex Hénon maps by a cone
  condition checked by computer on a model made of boxes ([Foundations of
  Computational Mathematics 6 (2006)](https://doi.org/10.1007/s10208-006-0141-2)),
  and Zin Arai proved hyperbolicity of real Hénon maps on large parameter
  regions by another criterion, quasihyperbolicity ([Experimental Mathematics
  16 (2007)](https://doi.org/10.1080/10586458.2007.10128992)). R. Arias
  Cantillo, R. J. Álvarez Bilbao and D. Rojas Rodríguez used invariant cone
  fields in 2026 for a horseshoe of the map at b = 0.3 and large a ([Chaos,
  Solitons & Fractals (2026)](https://doi.org/10.1016/j.chaos.2026.119235)).
  Sarah Day, Rafael Frongillo and Rodrigo Treviño proved that the classical map
  has positive topological entropy, and removed a neighborhood of the fold of
  the attractor in one of their bounds ([SIAM Journal on Applied Dynamical
  Systems 7 (2008)](https://doi.org/10.1137/070688080)).
- Guilherme Silveira's second record, on the Lyapunov exponents of the periodic
  orbits of periods 13 to 42:
  [doi:10.5281/zenodo.18824095](https://doi.org/10.5281/zenodo.18824095).
- Ball arithmetic: Arb, by Fredrik Johansson ([IEEE Transactions on Computers
  66 (2017)](https://doi.org/10.1109/TC.2017.2690633)), now part of
  [FLINT](https://flintlib.org), with [MPFR](https://www.mpfr.org) and
  [GMP](https://gmplib.org).
- [Lean 4](https://lean-lang.org) and
  [Mathlib](https://github.com/leanprover-community/mathlib4). The Lean proofs
  were also checked with a second kernel,
  [nanoda](https://github.com/robsimmons/nanoda_lib), on a file written by
  [lean4export](https://github.com/leanprover/lean4export); `../lean/README.md`
  says how.
