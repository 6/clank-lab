# Checks

Run every check from this result's folder with

```sh
make -C checks verify
```

It requires Python 3.12 or later (standard library only), a C and C++ compiler, `make`, `curl`, `sha256sum`, `tar`, and HTTPS access to download the pinned upstream sources of CaDiCaL 3.0.1 and DRAT-trim listed in [tools.txt](tools.txt). Both downloads are checked against their SHA-256 digests and compiled in a temporary directory that is removed on exit. Allow about two to three minutes. Passing `CADICAL_BIN=...` and `DRAT_TRIM_BIN=...` skips downloading and building those tools.

## Files

- `data/still_life_444.txt`: the 444-cell $C_4$-symmetric still life as a $38 \times 38$ grid of `.` (dead) and `o` (live) cells.
- `data/still_life_444.rle`: the same still life in standard Game of Life run-length-encoded (RLE) format.
- `data/still_life_444.svg`: visual diagram generated from `data/still_life_444.txt`.
- `checks/Makefile`: single entry point (`make -C checks verify`) building the pinned native tools and driving the verification and corruption controls.
- `checks/tools.txt`: immutable upstream URLs and SHA-256 digests for CaDiCaL 3.0.1 and DRAT-trim.
- `checks/verify.py`: pure-Python (standard library only, no search code) direct verifier and CNF emitter/summarizer invoked by `checks/Makefile`.

## What the SAT certificates cover and what separate code checks

The theorem is established by two distinct layers:

1. **SAT and DRAT certificates** (produced by CaDiCaL 3.0.1 and verified by DRAT-trim with exit status 0 and exact status line `s VERIFIED`):
   - **Variant A (all live cells forced):** unsatisfiability of the $M = 1$ window formula $\Phi_{x,S(x),1}$ on image window $W_1 = [-1, 38]^2$ and unconstrained preimage window $W_2 = [-2, 39]^2$, certified under both local `B3/S23` encodings (`truth512`: 1,764 variables, 327,009 clauses; `unary`: 27,364 variables, 171,017 clauses).
   - **Variant B (convex hull forced):** unsatisfiability of $\Phi_{x,H(x),1}$ on the same windows, where $H(x) = \mathrm{conv}(S(x)) \cap \mathbb{Z}^2$ has 1,032 lattice points (444 live and 588 dead), certified under both local encodings (`truth512`: 1,764 variables, 327,009 clauses; `unary`: 27,364 variables, 171,017 clauses).
   - The two local encodings share the surrounding window loop, variable numbering, convex-hull computation, mismatch clause assembly, solver, and proof checker.

2. **Separate Python code checks** (direct finite evaluation in `checks/verify.py`, outside the SAT certificates):
   - Exhaustive single-cell semantic audit confirming that both `truth512` and `unary` match the Game of Life transition rule `B3/S23` on all $2^{10} = 1{,}024$ combinations of desired output, center cell, and eight Moore neighbors.
   - Direct evaluation of `B3/S23` on $[-2, 39]^2$ confirming $g(x) = x$, population 444, tight $38 \times 38$ bounding box, $C_4$ symmetry under $R(a,b) = (37 - b, a)$, and exact agreement with `data/still_life_444.rle`.
   - Dual convex-hull certification: Andrew's monotone chain finds the 12 extreme vertices, every vertex is checked to be live and strictly convex, every one of the 588 dead hull sites is certified by exact nonnegative integer barycentric coordinates in a fan triangulation, and every one of the 412 dead non-hull sites in $[0, 37]^2$ is certified by a strictly separating hull edge.
   - Structural examples and paper tables: the 14 king-graph islands (sizes 392 and thirteen 4s, each small island at Chebyshev distance 2 from the main body), the four explicit non-strictness tub splits ($T_0, T_1, T_2, T_3$ and their 440-cell complements each stable in isolation, sharing 7 dead neighbors each adjacent to one live cell from each side), the hull-only perturbation $y_{\text{hull}}$ (including exact checks that $(0,11)$ and $(0,12)$ violate edge 12 and $(1,7)$ violates edge 1), all four rows of Table 1 (variables, clauses, auxiliary variables per cell), and all twelve rows of Table 2 (directed edges, primitive half-planes, and live edge cells).

3. **Calibration and corruption controls** (every corruption test must fail as intended):
   - Calibration on the $2 \times 2$ block still life: directly checks via `step_finite` that the 3-cell L-tromino (the block minus one corner) evolves on the whole plane to the exact $2 \times 2$ block, and runs a local SAT calibration confirming that both $M = 1$ relaxed window encodings return SAT (exit 10) rather than spuriously reporting UNSAT.
   - Flipping live cell $(28, 0)$ to dead breaks the direct still-life check.
   - Mutating one character of `data/still_life_444.rle` is rejected by the RLE comparator.
   - Mutating an entry in either Table 1 or Table 2 is rejected by the table assertions.
   - Removing the mismatch clause makes all four formulas SAT (CaDiCaL exit 10, witnessed by $y = x$).
   - Checking each unchanged DRAT proof against its mismatch-deleted CNF causes DRAT-trim to exit 1 with exact status line `s NOT VERIFIED`.

The proof relies on the finite-window locality reduction (Connecting step 1 of the paper), the Python verifier, the C/C++ compiler, and DRAT-trim. The search code that discovered $x$ is not part of the proof and is not needed for verification.

## Further credits

- John H. Conway posed the unique father problem in *Lifeline* vol. 6 (1972, edited by Robert Wainwright) and restated it in a 1992 email to Dean Hickerson on the *LifeCA* mailing list, as cited by Salo and Törmä.
- Ville Salo and Ilkka Törmä, [*What can oracles teach us about the ultimate fate of life?*](https://doi.org/10.4230/LIPIcs.ICALP.2022.131) (ICALP 2022, LIPIcs vol. 229, 131:1–131:20; [arXiv:2202.07346](https://arxiv.org/abs/2202.07346)) proved the subpattern version (Theorem 4) using the *kynnös* agar and explicitly noted that forcing all live cells or all convex-hull cells stayed open. Their later paper [*Structure and computability of preimages in the Game of Life*](https://doi.org/10.1016/j.tcs.2025.115237) ([arXiv:2308.10198](https://arxiv.org/abs/2308.10198)) studies computational universality and preimage structure.
- ConwayLife forum contributors (thread [`t=6830`](https://conwaylife.com/forums/viewtopic.php?t=6830), *Stable patterns which are not glider-constructible*) reduced the population of still lifes reported to contain a forced subpattern, including a 153-cell example by `400spartans` (September 2026) and a 152-cell example by `Mrhumpyabutt` (November 27, 2026, reporting 111 required live and 140 required dead cells).
- Matthias Merzenich ([January 2022 ConwayLife Forums post `p=142094`](https://conwaylife.com/forums/viewtopic.php?p=142094)) asked how to formalize a "complete" unique-father still life as opposed to a compatible patch, wording also used on [LifeWiki's Open problem page](https://conwaylife.com/wiki/Problem); neither phrasing requires island-indecomposability. Separately, the [Life Lexicon](https://conwaylife.com/ref/lexicon/lex_s.htm) defines strict (island-indecomposable) still lifes and islands.
- Zi-Yue Gan, Zi-Ran Li, and Jia-Dong Zhu, [*The Ultimate Fate of Life Is Not Shared*](https://arxiv.org/abs/2609.34122) (September 2026) settles a separate Salo–Törmä question on transitivity of the limit set using the *kynnös* agar; this work does not use it.
- Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and Florian Pollitt, [*CaDiCaL 2.0*](https://doi.org/10.1007/978-3-031-65627-9_7) (CAV 2024, LNCS 14681, 133–152), for CaDiCaL.
- Nathan Wetzler, Marijn J. H. Heule, and Warren A. Hunt, Jr., [*DRAT-trim: Efficient checking and trimming using expressive clausal proofs*](https://doi.org/10.1007/978-3-319-09284-3_31) (SAT 2014, LNCS 8561, 422–429), for DRAT-trim and the DRAT proof format.
