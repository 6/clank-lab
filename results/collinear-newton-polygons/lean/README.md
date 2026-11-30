# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.34.0 (`lean-toolchain`) and Mathlib revision [`5ed2965256430c3649e86755f9576b54eca72435`](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) (`lakefile.toml`, `lake-manifest.json`). With Mathlib's cache the build takes a few minutes and peaks at about 7 GB of memory.

## What the build checks

[`Challenge.lean`](Challenge.lean) imports only Mathlib. It defines vertices, collinear and parallel factors, and states the three theorems as propositions `Challenge.TheoremA`, `Challenge.TheoremB` and `Challenge.TheoremC`. [`Checks.lean`](Checks.lean) proves them from the development and guards the axioms with `#guard_msgs`:

```text
'Challenge.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It also checks two small examples of the vertex definition: a corner of the unit square is a vertex, and the midpoint of a segment is not. The sources contain no `sorry`, `native_decide` or new axioms.

## The statements and the paper

A Laurent polynomial in $x$ and $y$ over a field `K` is an element of `AddMonoidAlgebra K (ℤ × ℤ)`, and `F.coeff.support` is the set of exponents with nonzero coefficient. The theorems hold for every field `K : Type`.

- `IsVertex S p` says that $p\in S$ and some integer linear functional takes its strictly smallest value on $S$ at $p$. For finite $S$ these are the vertices of the convex hull of $S$ (Lemma 2.1 of the paper, proved there by hand), so `numVertices F` is the number of vertices of the Newton polygon.
- `IsCollinear f` says that the support of $f$ lies in $a+\mathbb{Z}d$ for some $a,d$; zero and monomials are allowed.
- `IsParallelTo f d` says that the support of $f$ lies in $a+\mathbb{Z}d$ for some $a$.
- Theorem A: for collinear $f_1,\dots,f_m,g_1,\dots,g_m$, `numVertices (∏ j, f j + ∏ j, g j) ≤ 8 * m ^ 2 + 8 * m + 2`.
- Theorem B: the same with `60 * m + 2`.
- Theorem C: if `u.1 * v.2 - u.2 * v.1 ≠ 0` and every factor `f i j` is parallel to `u` or to `v`, then `numVertices (∑ i, ∏ j, f i j) ≤ 4 * k`, for any numbers of factors `m i`. A factor parallel to a multiple of a vector is parallel to the vector, so this covers primitive and non-primitive directions.

## Layout

- `Tau/Statement.lean`, `Tau/StatementB.lean` and `TauExt/StatementC.lean` state the theorems in the namespace `TauNewton` (`Claim`, `ClaimB`, `ClaimC`); `Challenge.lean` restates them with the definitions written out.
- `Tau/Sectors.lean`: the sign vectors of admissible weights (Lemma 3.1).
- `Tau/CandidateBase.lean`, `Tau/CandidateAlgebra.lean`, `Tau/Candidate.lean`: lowest terms, the telescoping identity and the marks (Lemma 3.2).
- `Tau/Exposure.lean`, `Tau/Reduction.lean`, `Tau/Proof.lean`: generic exposing weights and the count for Theorem A (`TauNewton.claim`).
- `Tau/MarksB.lean`, `Tau/ReductionB.lean`, `Tau/EnvelopeAffine.lean`, `Tau/EnvelopeCount.lean`, `Tau/EnvelopeSample.lean`, `Tau/EnvelopeB.lean`: global marks and the change count of Lemma 3.3, giving Theorem B (`TauNewton.claimB`).
- `TauExt/ExposureC.lean`, `TauExt/QuadrantC.lean`, `TauExt/TriangularC.lean`, `TauExt/ProductsC.lean`, `TauExt/CosetsC.lean`, `TauExt/InputsC.lean`, `TauExt/ProofC.lean`: quadrants, the triangular minor (Lemma 4.1), products of univariate factors and cosets, giving Theorem C (`TauNewton.claimC`).

Exports of `TauNewton.claim`, `TauNewton.claimB` and `TauNewton.claimC` made with lean4export were also checked by the independent kernel [nanoda_lib](https://github.com/ammkrn/nanoda_lib), allowing only the three axioms above; each was accepted with no type-checker errors.
