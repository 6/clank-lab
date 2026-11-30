# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.34.0 (`lean-toolchain`) and Mathlib revision [`5ed2965256430c3649e86755f9576b54eca72435`](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) (`lakefile.toml`, `lake-manifest.json`). With Mathlib's cache the build takes a few minutes and peaks at about 8 GB of memory.

## What the build checks

[`Challenge.lean`](Challenge.lean) imports only Mathlib. It defines vertices and collinear polynomials and states the theorem as the proposition `Challenge.TheoremW`. [`Checks.lean`](Checks.lean) proves it from the development and guards its axioms with `#guard_msgs`:

```text
'Challenge.theoremW' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It also checks two small examples of the vertex definition (a corner of the unit square is a vertex, the midpoint of a segment is not) and that the definitions in `Challenge.lean` agree with those the development uses. The sources contain no `sorry`, `native_decide` or new axioms.

## The statement and the paper

A Laurent polynomial in $x$ and $y$ over a field `K` is an element of `AddMonoidAlgebra K (ℤ × ℤ)`, and `F.coeff.support` is the set of exponents with nonzero coefficient.

```lean
def TheoremW : Prop :=
  ∃ V : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] (k m : ℕ)
    (f : Fin k → Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ i j, IsCollinear (f i j)) → numVertices (∑ i, ∏ j, f i j) ≤ V k m
```

- `IsVertex S p` says that $p\in S$ and some integer linear functional takes its strictly smallest value on $S$ at $p$. For finite $S$ these are the vertices of the convex hull of $S$ (Lemma 2.1 of the paper, proved there by hand), so `numVertices F` is the number of vertices of the Newton polygon.
- `IsCollinear f` says that the support of $f$ lies in $a+\mathbb{Z}d$ for some $a,d$; zero and monomials are allowed.
- The bound `V` is chosen before the field, the polynomials and their coefficients, so it depends on $k$ and $m$ only. Products with fewer than $m$ factors are padded with the factor $1$.
- The theorem is stated for every field `K : Type`, Lean's lowest universe.

The theorem is existential. The proof's witness is `fun k m => TauNewton.W.directionBound (k * m) k` in [`TauW/ProofW.lean`](TauW/ProofW.lean), defined with `TauNewton.W.chainBound` in [`TauW/ChainW.lean`](TauW/ChainW.lean). It is a different bound from $W(k,km)$ of the paper's Theorem 1, which is proved by hand: for $k=m=1$ the witness is $2$ and $W(1,1)=3$.

## Layout

- [`Tau/Statement.lean`](Tau/Statement.lean), [`Tau/Reduction.lean`](Tau/Reduction.lean), [`Tau/CandidateBase.lean`](Tau/CandidateBase.lean) and [`Tau/Exposure.lean`](Tau/Exposure.lean) are unchanged from the Lean development of the earlier paper on two products: the definitions `TauNewton.IsVertex`, `TauNewton.IsCollinear` and `TauNewton.numVertices`, and `TauNewton.Exposure.expose_input`, which gives every vertex an integer exposing weight avoiding finitely many lines.
- [`TauW/StatementW.lean`](TauW/StatementW.lean) states the theorem as `TauNewton.ClaimW`.
- [`TauW/ShiftW.lean`](TauW/ShiftW.lean): the shift $X^p\mapsto q^{\det(z,p)}X^p$ and the bracket $gS(h)-hS(g)$ (Section 3 of the paper), over a domain with an injective family of powers $q^n$.
- [`TauW/RolleW.lean`](TauW/RolleW.lean): lowest terms and the Rolle step (Lemma 3.3).
- [`TauW/ExpressionsW.lean`](TauW/ExpressionsW.lean): sums of products of factors in a set of directions, and how their size grows under the bracket (Lemma 3.2).
- [`TauW/ChainW.lean`](TauW/ChainW.lean): the elimination chain (Lemma 3.4), counting weights grouped by the lowest exponent of each pivot.
- [`TauW/ProofW.lean`](TauW/ProofW.lean): induction on the number of directions and the passage from a field `K` to the Laurent polynomials `K[q, q⁻¹]` as coefficients, giving `TauNewton.claimW`.

## Independent kernel replay

The build does not run this check. An export of `TauNewton.claimW` and its dependencies, made from a clean build of this development, was replayed by an independent kernel:

- exporter: [lean4export](https://github.com/leanprover/lean4export), tag `v4.34.0`, commit `076e8e57707e813375e8f9da8bf989799ace9680` (export format 3.1.0, Lean 4.34.0);
- checker: [nanoda_lib](https://github.com/ammkrn/nanoda_lib), commit `90b9055e25a4e4a3fd0ad324649af8576dfa5754` (v0.4.33), built with `cargo build --release --locked`;
- settings: permitted axioms `propext`, `Quot.sound` and `Classical.choice`, with an unpermitted axiom a hard error;
- export: 140,084,573 bytes, SHA-256 `a3936bfc20a60b656512d91d0ff24095ee8ea09850a183a8bf56b1c02d1792d0`;
- outcome: "Checked 24656 declarations with no typechecker errors", exit 0 (it also printed one pretty-printer message, "Unable to print axioms", which is not a type-check error).

Two corrupted exports, with the proof value of `TauNewton.claimW` swapped for that of another theorem, were rejected.
