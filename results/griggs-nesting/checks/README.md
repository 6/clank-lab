# Public checks and further credits

This folder contains two standalone C++20 programs and a single entry point `check.sh`. No external libraries beyond a standard C++20 compiler (`g++`) are required.

## Run

From the result folder:

```sh
sh checks/check.sh
```

The script compiles both programs with `-std=c++20 -O2 -fsanitize=bounds -fno-sanitize-recover=bounds`, runs the positive checks, and runs nine isolated negative mutation controls (each required to exit with code `42` and emit its specific rejection tag, distinguishing expected rejections from crashes). Execution takes under three seconds on one core.

## What is checked

1. `verify_stage_b.cpp`: constructively executes the integral-flow algorithms of Theorems 1, 2, and 3(a)–(c) on 9,000 extremal and random normalized matching posets across ranks 3, 4, and 5, passing every constructed chain decomposition to the single general-rank independent validator `validate_nesting` (which checks cover-edge membership, vertex-disjointness, full level coverage, and nested rank sets). Three isolated negative controls exercise the same `validate_nesting` function on a baseline `NM(2,3,4,2)` instance: `--corrupt-collision` (vertex collision with valid edges, expecting `EXPECTED_REJECT:COLLISION`), `--corrupt-nonedge` (removing edge `(1,1)` from a copy of $G_{12}$ while keeping the valid chains unchanged, expecting `EXPECTED_REJECT:NON_EDGE`), and `--corrupt-unnested` (splitting a `{1,2}`-chain into `{1}` and `{2}`, expecting `EXPECTED_REJECT:NOT_NESTED`).
2. `count_tuples.cpp`: recomputes Table 1 in exact integer arithmetic for $`r_0 \in \{6, 7, 8, 9, 10, 12, 16, 20\}`$ and checks all 48 printed cells verbatim against `paper/paper.tex`; recomputes the eight residual profiles for $`\max(r_0, r_3) \le 8`$ or $`\max(r_1, r_2) \le 14`$ and compares every full printed cell of Table 2 (profile, range, formula, inequality, and separators) against `paper/paper.tex`; and computes the minimum open peak and ordered open reduced profiles under all stated criteria (including the full Theorem 2 test over all $(a, b)$ together with prior work and Theorems 1, 4, 5, and 6), comparing the printed Section 1 peak and ordered quadruple list verbatim against `paper/paper.tex`. Six negative controls verify that mutating Table 1's `462,502` to `462,503` triggers `TABLE1_MISMATCH: r0=20`, mutating Table 2's `f(1) = 4 - 3 = 1` to `7`, `1 \ge 0` to `1 \ge 2`, or `1 \ge 0` to `1.5 \ge 0` triggers `TABLE2_MISMATCH: (7,9,11,7)`, mutating Section 1's `(9,11,15,9)` to `(9,11,16,9)` triggers `FRONTIER_MISMATCH:`, and perturbing $f(1)$ on $(9,11,14,9)$ by $-1$ (`--corrupt-f`) triggers `F_VALUE_NEG: (9,11,14,9)`.

These programs are finite constructive and enumerative checks supporting the Lean 4 formalization and written proofs in `paper/paper.pdf`.

## Further credits

Beyond the papers cited directly in the README, the proofs in the appendices rely on Alan J. Hoffman's circulation integrality theorem (1960), Jack Edmonds's matroid partitioning theorem (*J. Res. NBS* 69B, 1965, 67–72, Theorem 1) and matroid packing theorem (*J. Res. NBS* 69B, 1965, 73–77, Theorem 2), and the Mendelsohn–Dulmage bipartite matching theorem (1958). Griggs also surveyed the nesting conjecture and related chain-partition problems in 1988 (*Discrete Mathematics* 72, 157–162) and 1995 (*Discrete Mathematics* 144, 33–46).
