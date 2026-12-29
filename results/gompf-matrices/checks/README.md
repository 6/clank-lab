# From a list of rays to the hypothesis of the Lean theorem

The Lean theorem in [Audit.lean](../lean/Audit.lean) derives the separation
from `Checked out`. Here we compare [atlas.py](atlas.py) with that
exact hypothesis. This comparison is outside the proof kernel.

## What the kernel covers

A ray has step d and residue c. For each trace on the ray there is
at most one matrix up to conjugacy. A finite list of rays is enough
if it contains the starting one and at each of its bounded trace
values we check all the next rays that could stay in bounds. We must
also check quantitative conditions ruling out a detour via traces
outside those bounds. The key point is that the list need not certify
any enumeration of conjugacy classes.

* [FiniteGram](../lean/FiniteGram.lean), [Boxes](../lean/Boxes.lean) and
  [Cells](../lean/Cells.lean) prove the small representative bound for both a
  matrix and its transpose. The change of basis commutes with the
  matrix. Thus a vector giving an index can be replaced by a bounded
  one giving the **same** index. The argument applies at every positive
  normalized trace n ≥ 70.
* [Project](../lean/Project.lean) proves the moments and the sufficiency of
  every grid meeting the stated inequalities. [Audit](../lean/Audit.lean)
  proves that the cross product and one Bézout vector suffice to
  determine which tests to run. It proves the restriction to small
  divisors in the mark tests.
* [Atlas](../lean/Atlas.lean) proves that the local conditions propagate to
  the entire bounded component, including changes of basis and
  reflected traces. This gives all four remaining fields of the
  [original reduction](../lean/Reduction.lean) using [Assemble](../lean/Assemble.lean).
  No bound on the number of steps or size of an excursion enters Claim.

## Which cells have to be checked

Take `out` to be membership in the set of pairs in [rays.txt](../data/rays.txt).
The checker reads every line and requires (104,141). For positive d,
`segment(B,a,d)` returns every integer in [−B,B] congruent to a.
Its first term is −B plus the remainder of a+B on division by d. The
exclusive endpoint B+1 includes B.

In `verify`, inversion of c(c−1) modulo d gives exactly the coset
t ≡ c+1−1/(c(c−1)) required in `Checked.scan`. A failed inversion
would abort the check. Intersect with [5−30000,30000]. Every t must
satisfy n = max(t,5−t) ≥ 70. If n ≠ t, `partner` supplies the witness
s in `Partner`, retaining d and taking the unique representative
1 ≤ s ≤ d with (s−1)(c−1) ≡ 1 modulo d. From here on, c denotes
this new residue in the reflected case.

In `cell`, b = (c−1)(n−c−1) and ad = 1+bc by checked exact division.
Thus the canonical matrix with rows (0,a,b), (0,c,d), (1,0,n−c)
satisfies both determinant conditions, as required for the partner.
Functions A and T multiply column vectors by this matrix and its
transpose. The caps in [Cells](../lean/Cells.lean) are q = ⌊41(n+165)/100⌋
on the left and max(30000+n−5,limit) on the right, where limit is
⌊cutoff(n)n/100⌋ with the four branches through 30000 inclusive.

## Covering a grid

The calls of `moments` pass mass dq and d² times the right cap
respectively. Set D = 3(n−1)² mass and K = n+7. The code tests
`overshoot` directly for the integers Y,W,B and for a(y),b(y)
at **every** nonzero y in [−Y,Y]. Outside that set the two functions
can be extended by zero. The inequalities are strict at the first
excluded integer. Correctness does not require that the bounds
computed from square and cube roots be optimal.

The sum P+Q+R is (n−1)y. At y = 0, P and Q are bounded by B.
On the right they are multiples of d. On the left P is arbitrary
and Q ≡ −cP. The code omits P = Q = 0, giving the zero vector,
which is excluded on the left and has zero value on the right.

Otherwise `orders` in [Boxes](../lean/Boxes.lean) gives six alternatives.
The code loops over all six ordered index pairs (i,j) and both signs
of y. It takes u in [−a(y),a(y)], v in [−b(y),b(y)], and fills the
remaining index k by w = (n−1)y−u−v. Discarding |w| > W is allowed
by `grid`. Overlaps and ties require no special treatment.

* On the right the moments are respectively c, 1/c and 1/(1−c)
  times y modulo d. This gives the two independent cosets used for
  u and v. We need only inclusion. Extra tuples are harmless.
* On the left put h = (c,1,0). Elimination of w gives
  (hⱼ−hₖ)v ≡ (c(n−c)−hₖ(n−1))y+(hₖ−hᵢ)u modulo d.
  The coefficient of v is a unit as checked by inversion. This gives
  exactly one coset of v for each integer u.

The divisions in `leftVec` and `rightVec` have zero remainder,
tested in `cell`. Both determinant expressions evaluate
|det(v,Av,A²v)| with the appropriate matrix. The strict left comparison
is made on every yielded vector.

## Discharging audit on the right

Write e for the absolute determinant. Only 0 < e ≤ cap needs work.
For each such vector the code verifies the positive multiplier g
and the identities v × Av = gF and F·w = 1. This gives the three
existential witnesses in `audit`. If g is 1 or 3 and g² divides e,
then j = e/g² is the only positive step to test. Evaluating
(AᵀF)·w gives exactly the residue in `audit` after reducing to [1,j].
Within one cell the tests now depend only on (r,j,g), so the set
`seen` can skip duplicates after these witness checks.

For g = 1 and j ≤ 30000+n−5 require the pair in the list. If reflected,
apply `partner` to r before checking membership. This proves the
universal quantifier in `flipped out`, since the inverse has just one
representative in the prescribed interval.

For e ≤ limit use the **current**, positive-side residue in `exclude`.
Let b = 4 at g = 1 and b = 1 at g = 3. Require j > b². Both signs
of y and k with 1 ≤ |yk| ≤ b occur. For each row in the table, one
factor has square at most the absolute product by `narrow`.

| Factors | Product |
| --- | --- |
| Q−y, R−y | kj+y² |
| P−y, R | kj−y² |
| P, Q | kj+y² |

Try both choices of that factor in its required coset, through the
integer square root inclusive. The product is nonzero. Exact division
recovers the other factor and the code tests its coset. Any hit must
have b = 1. Fill in the third moment by the sum and require
3j² ∤ IJ+JK+KI using the definitions in [Reduction](../lean/Reduction.lean).
These are precisely the conclusions in `Factors`. No additional
congruence on the third moment is assumed.

## A second check

[cover.py](cover.py) uses different bounds and residue recovery.
It does not evaluate `Checked` literally. Both scripts have the same
author. [run.sh](run.sh) also removes the first ray from a temporary
copy. Both checkers must reject the missing (37,275) at (104,141,70)
with exit status 1. This test cannot detect a shared error in the bounds.
