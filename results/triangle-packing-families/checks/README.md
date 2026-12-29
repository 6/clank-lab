# What the programs check

`python3 checks/check_all.py` runs all of them. It needs Python 3 with `mpmath`, and a C++ compiler with 128-bit integers.

| File | Use |
| --- | --- |
| `layers.txt`, `cores/` | the rows of Table 1 with the data for building each layer |
| `make_piece.py`, `make_layer.py` | write a layer as integers in units of 1e-12, with a clearance of about 1e-10 (the second is used for the two layers at excess 0.1545, and shortens the last steps to end at a prescribed offset) |
| `check_layer.py` | checks a layer in integers (which also puts it on the grid that Section 4 asks for): walls, conditions (a) to (c) of Section 4, the gain, and every distance that could be less than 1 |
| `sides.py` | interval arithmetic for Section 5, and a comparison with the values printed in the 1995 paper |
| `make_single.py`, `check_exact.cpp` | write all 1,037,521 points of Proposition 11, and check every wall and distance in integers |

In a layer, a point is stored as (x, q) and stands for (x, q√3), so a squared distance is Δx² + 3Δq². Floating point only chooses the points. The checkers decide whether they are valid.
Through `sides.py`, `check_all.py` compares both halves of Table 1 in `paper/paper.tex` with `layers.txt`, tests rejection of an altered table cell and checks that the ranges of k join up. It moves one point of each layer by 1e-6 and confirms that the checker rejects the changed copy.

## Outside the programs

All eleven numbered statements have [Lean proofs](../lean/README.md). The separate integer programs check the 23 layers and the scaled packing of Proposition 11. Lean checks the latter packing before scaling.

Before the formalization of Theorem 1, three independent reads found its written proof correct, one of them for an earlier version. They were made by AI models from two families, neither of which wrote it. The first read covered an earlier version, for a fixed number of added disks, with all lemmas. The other two covered the present statement. The last read covered both directions, Oler's inequality for a triangle of any real side, the claim that m ≥ Cc suffices for every c ≥ 1, the consequence for the three families uniformly in q, and the bound for the cage on excesses up to 0.1548, with its own interval arithmetic. It did not rebuild the Lean proof or rerun the exact checks of the packings.
The contacts of the pattern for T(2k + 1) + 1 are read from the figures of the 1995 paper for 67 and 92 disks. The computed reciprocal sides match the printed digits for 29 and 46 disks. For 67, 92 and 121 disks the differences are less than $3 \cdot 10^{-16}$. At 29 and 46 disks the 1995 paper ranks these packings (t29b63.2 and t46b106.2) second. It ranks the depressed cage first at 67, 92 and 121 disks.
