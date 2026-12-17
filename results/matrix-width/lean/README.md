# Checking the sharp bound

Run `lake exe cache get` and `lake build` here with Lean 4.34.0.
The toolchain, Mathlib revision and transitive dependencies are pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

Start with [Challenge.Published.sharp](Sharp.lean), which proves Corollary 3(i)
of the [paper](../paper/paper.pdf) from five published results.

```lean
theorem sharp (I : Inputs) :
    (∀ n, 2 ≤ n → bound n 4) ∧ ¬ (∀ n, 2 ≤ n → bound n 3) ∧ exactWidth 10 4
```

[Challenge.lean](Challenge.lean) defines `bound n h`. Fix a polynomial and a
matrix in the span of its values on complex matrices of size $n$. The matrix
must be a linear combination of at most $h$ values of that same polynomial.
Each term may use its own inputs. [Top.lean](Top.lean) allows constants and
ordered products. Each expression uses finitely many variables.
[FreeEval.lean](FreeEval.lean) connects this syntax to Mathlib's free algebra.

## Five published inputs

The four fields of `Challenge.Published.Inputs` group five hypotheses.
Lean checks the deduction from them. Comparing the hypotheses with their
sources is outside the formal proof. The middle conjunct follows from the
last and lets a user extract the failure of a uniform three-term bound
directly.

1. [`kbmr`](PowerCentral.lean). Kanel-Belov, Malev and Rowen,
   *Power-central polynomials on matrices*, [Proposition 1 and Definitions 1–2](https://arxiv.org/abs/1310.1598v1).
   For positive odd $q$, including 1, there is a homogeneous 2-central polynomial in sizes $2q$
   and $4q$. It has a nonscalar value.
   Its square is scalar-valued and does not vanish identically.
   Taking $q=5$ gives the homogeneous polynomial $g$ at size ten. It
   has zero constant term. The full-span witness in [Join](Join.lean)
   is $1+g$, which is neither homogeneous nor constant-free.
2. [`spenko`](Spenko.lean). Špenko, *On the image of a noncommutative
   polynomial*, [Proposition 2.1](https://arxiv.org/abs/1212.4600v2).
   For $t=2n^2$ there are central polynomials $c_0,\ldots,c_n$, each
   nonzero on some input, with $c_0$ multilinear in $t$ variables and
   $c_i(x,a)=\mathrm{tr}(a^i)c_0(x)$ for $1\le i\le n$.
3. [`amitsur`](Indeterminates.lean). Amitsur's generic division algebra
   theorem. See Kanel-Belov, Malev, Rowen and Yavich, [SIGMA 16 (2020),
   071, §1.4.1 and Proposition 1.31, p. 11](https://doi.org/10.3842/SIGMA.2020.071),
   and Kanel-Belov, Malev and Rowen, [§2, p. 2](https://arxiv.org/abs/1310.1598v1)
   for the dimension.
   The paragraph before Proposition 1.31 indexes the generators by $k \ge 1$.
   The algebra of countably many generic matrices embeds
   in a division algebra of dimension $n^2$ over its center, with every
   element a fraction with central denominator.
4. [`crawley.geometry`](Crawley.lean). Crawley-Boevey, *Geometry of the
   moment map for representations of quivers*, Theorem 8.1. The proof uses
   the exceptional cases for a star quiver with full support and zero parameter.
   Both star hypotheses require a positive number of lists, each of length
   at least two.
5. [`crawley.classes`](Crawley.lean). Crawley-Boevey, *On matrices in
   prescribed conjugacy classes with no common invariant subspace and sum
   zero*, [Theorem 1](https://arxiv.org/abs/math/0103101v5). Only the
   sufficient condition for a sum-zero tuple is needed.

## Following the proof

[GenericBound.lean](GenericBound.lean) supplies the spectral properties
of polynomial values. [OrbitBound.lean](OrbitBound.lean) supplies the
conjugacy class argument. [PowerCentral.lean](PowerCentral.lean) combines
them with the witness at ten and the obstruction in [Challenge.lean](Challenge.lean).
The build checks the axiom list of `Challenge.Published.sharp` with
`#guard_msgs`. The list contains only `propext`, `Classical.choice` and
`Quot.sound`. That list does not test the truth of the
five hypotheses or establish that they hold simultaneously.

The full classification by size still uses the written small-size
argument (`Small` in `Challenge.sizes`). The reduction to powers of two
still uses the written odd-factor descent. Neither is needed for `sharp`.
The separate `Challenge.Published.optimal46` uses Brešar and Šemrl,
Corollary 4.5, in addition to the five inputs, to give
`Bound46 4 ∧ ¬ Bound46 3`.

## Archived formalization

Open version 2 of the record at [10.5281/zenodo.25328485](https://doi.org/10.5281/zenodo.25328485)
(Zenodo concept DOI) and
download `matrix-width-v2.zip`. The theorem is in
`matrix-width-v2/results/matrix-width/lean/Sharp.lean`.
Run the commands above from the directory containing that file.
The [version DOI for v1](https://doi.org/10.5281/zenodo.25328486) identifies
the earlier archive, which lacks `Challenge.Published.sharp`.
