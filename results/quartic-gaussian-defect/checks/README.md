# Checking the dimension formulas

Run `sh checks/check.sh` from the directory containing the paper, after installing `checks/requirements.txt`. The program generates the witnesses from their defining coefficients, reconstructs the selected matrices and evaluates their determinants in prime fields. The full matrices can be discarded after each check.

## The block calculation

Each block has eight variables. An edge between two blocks carries eleven bilinear quadrics and eleven linear forms. The column labels of a multiplication matrix specify an edge, a generator on that edge and a multiplier monomial. Its row labels specify monomials in the variables of the blocks. The seven nonempty ideal strands up to symmetry have the following witnesses. The digits in the first column are the degrees in the successive nonempty blocks.

| Block degrees | Columns | Relations | Minor order | Residue mod 2 |
| --- | ---: | ---: | ---: | ---: |
| 11 | 11 | 0 | 11 | 1 |
| 21 | 88 | 0 | 88 | 1 |
| 111 | 264 | 0 | 264 | 1 |
| 31 | 396 | 0 | 396 | 1 |
| 22 | 704 | 55 | 649 | 1 |
| 211 | 1804 | 121 | 1683 | 1 |
| 1111 | 4224 | 363 | 3861 | 1 |

[Strand reconstruction and binary elimination](strands.py) gives the pivot rows and columns in the original matrix and evaluates the resulting minor with FLINT. The relations in the third column come from skew matrices acting on the quadrics.

| Quotient test | Ideal rank | Added mean columns | Joint order | Prime | Determinant |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cubics on a pair, degrees 21 and 12 | 176 | 11 | 187 | 65521 | 60469 |
| Quartics on a pair, degrees 31, 22 and 13 | 1441 | 176 | 1617 | 65521 | 49347 |
| Quartics on a triple, degrees 211, 121 and 112 | 5049 | 264 | 5313 | 5 | 4 |

The pair generator chooses minors of the joint matrices. A separate replay computes the entries from the generator and multiplier labels. For the triple, the replay rebuilds each of the three ideal matrices and the mean columns from their coefficient tensors. It eliminates the three selected ideal minors and computes the determinant on the remaining 264 columns, with the row and column order fixed. Multiplication by the three ideal determinants recovers the raw determinant. [Pair generator](pair_witness.py) · [Pair replay](pair.py) · [Triple generator](triple_witness.py) · [Triple replay](triple.py)

The support check enumerates the ways a generator times a monomial, or a cube of a mean times a variable, can land in each projected multidegree. Section 3 of the paper proves how these finite calculations assemble for arbitrarily many blocks, including unused variables and deletion of components. [Support enumeration](support.py)

## The diagonal calculation

At eight variables and eleven components the homogenized coefficient Jacobian has 495 rows and 495 columns. Dropping its last row and last column gives determinant 729 modulo 1009. A lexicographically sorted four-tuple of variable indices identifies each row. Within each component the columns are the weight, eight means and the upper triangle of its covariance in row order. The program reconstructs the integer point and differentiates the fourth-moment formula, including the factor of two for off-diagonal covariance entries. [Seed generator and determinant](seed.py)

The cubic threshold checks straddle maximal rank for linear multiples of quadrics at component counts 15 and 16 in eight variables, 18 and 19 in nine, and 30 and 31 in twelve. The respective rank pairs are (120, 120), (162, 165) and (360, 364). With the pure cubes added, the ranks at thirteen and fourteen components in eight variables are 117 and 120. On the diagonal the ranks at eight, nine and twelve variables are 99, 120 and 195. The paper proves the general cubic assertion using Hochster and Laksov and polarization. The lift uses three pivot determinants, 4, 2 and 2. [Thresholds and lift matrices](thresholds.py)

## What Lean proves

The [challenge](../lean/Challenge.lean) states the conclusions as Krull dimensions of algebras of normalized coefficient functions. Their fraction-field coordinates are the coefficients of the homogenized mixture divided by its total weight. The field is of characteristic zero. In Section 2 of the paper the multinomial factors and extension from the rationals to the complex numbers identify these coordinates with the normalized moment variety.

The large-dimensional theorem takes four hypotheses. These are statements about the generic matrices at all the indicated sizes. In the descriptions below, $m$ is the binomial coefficient $\binom{n+2}{2}$ and $K$ is eleven times the number of pairs of eight-variable blocks.

1. `GenericRankEqualsProjectiveDimension` identifies the generic unnormalized Jacobian rank with one plus the normalized dimension for every positive component count.
2. `ForcedSkewDirections` gives the dimension of the skew space and inclusion of its image in the kernel for every $n,k$, and injectivity of that map whenever $k\le m$. Lean independently proves the inclusion with no hypotheses. The skew-space dimension and injectivity use the generic frames in Section 2.
3. `BlockRankTransfer` supplies all five polynomial ranks for every $0<k\le K$. Section 3 labels these properties (P1) through (P5). They concern the quadrics, their linear multiples, their quadratic relations, cubes of the means modulo the cubic ideal, and linear multiples of those cubes modulo the quartic ideal.
4. `BlockTangentExtraction` puts the Jacobian kernel inside the skew image whenever those five properties hold, for every $n,k$. Section 3 extracts coefficients to do this.

The diagonal theorem takes the same first two hypotheses and four more.

3. `Witness.RecordedDeterminant` specifies the residue 729 of the concrete ordered seed minor. Lean proves the passage from that residue to the generic rank bound. The finite-field calculation is performed by the seed checker.
4. `HochsterLaksovQuadrics` gives independence of the linear multiples for all positive $n,k$ with $kn\le\binom{n+2}{3}$, after the change from covariance entries to shifted quadrics.
5. `CubicExtensionByPolarization` extends this independent family by the pure cubes whenever $k(n+1)\le\binom{n+2}{3}$ and the linear multiples are independent.
6. `FirstRayProjectionLift` says that, for every $n\ge8$, independence of the joint cubic columns at $(n,n+3)$ makes the generic nullity at $(n+1,n+4)$ at most the old nullity.

Lean checks the dimension deductions from these inputs, including the block capacity, the seed implication and the diagonal induction. Section 4 proves the lift by successively projecting the tangent columns in the new variable. The guarded axiom checks for both implications and for the unconditional skew inclusion admit `propext`, `Classical.choice` and `Quot.sound`. [Definitions of the inputs](../lean/Quartic/Dimension.lean) · [Skew inclusion](../lean/Quartic/Forced.lean) · [Seed specialization](../lean/Quartic/SeedGeneric.lean)

## Further credits

Améndola, Ranestad and Sturmfels report the finite computations used for comparison in Table 2 and Example 20. Blomenhofer’s equation (61) and Conjecture 4.3 concern homogeneous fourth moments. The proof of Blomenhofer’s Lemma 3.3 uses disjoint sets of variables. The present edge construction retains the lower moments and tests the mixed block degrees. [Améndola, Ranestad and Sturmfels](https://arxiv.org/abs/1612.01129v2) · [Blomenhofer](https://arxiv.org/abs/2307.03850v1)

Proposition 2.1 of Migliore and Miró-Roig states that linear multiples of general forms of a fixed degree have maximal span in the next degree over an infinite field, and credits Hochster and Laksov. The application here takes the forms to be quadrics and uses the injective range. [Migliore and Miró-Roig](https://arxiv.org/abs/math/0205133v1) · [Hochster and Laksov](https://doi.org/10.1080/00927872.1987.10487449)

For general quadrics, the degree-four ideal rank in (P3) agrees with Fröberg’s Hilbert series conjecture in this range. Vojdanovski proves the Hilbert function through twice the generator degree in sufficiently many variables in Theorem 1.1 and treats quadrics in Appendix D. Here the block proof also gives independent mean columns modulo the ideal in (P4) and (P5) at the explicit cutoff used in the theorem. [Fröberg](https://doi.org/10.7146/math.scand.a-12092) · [Vojdanovski, pinned version](https://github.com/Vlado-V/froberg-2d/blob/9f34ec2d32e0f4ec1928acb6f099d0d058bcd4ee/Froberg_through_degree_2d.pdf)

With freely varying complex symmetric covariances, Theorem 1 of the separate cubic paper gives the minimum number of components for prescribed moments through order three as one plus the slice rank of the centered cubic. [Cubic paper, version 1](https://doi.org/10.5281/zenodo.24758694)
