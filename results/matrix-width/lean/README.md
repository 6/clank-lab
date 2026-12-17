# Lean module and declaration summary

The Lean 4 formalization uses the core definitions in `Top.lean`: `Poly K` (free associative polynomials in finitely many variables with constants in $K$), `Span p T` and `Can p T h` (linear span and representation by at most $h$ scaled values), `Upper K n h` and `Exact K n h` ($W(M_n(K)) \le h$ and $W(M_n(K)) = h$), `Binary K n` ($P(n)$ with an explicit nonzero-square clause, automatic over $\mathbb{C}$ by Lemma 5(iii)), and `Claim K n` (Theorem 1).
`Join.lean` defines `Width.Uniform h` ($\forall n \ge 2, W(M_n(\mathbb{C})) \le h$).
`Challenge.lean` (in namespace `Challenge`) restates the headline theorems for matrices of type Mathlib `Matrix (Fin n) (Fin n) ℂ` (rewriting `Upper`, `Exact`, and `Binary` as `bound`, `exactWidth`, and `test` via `bound_iff` and `test_iff`), with polynomials as the project's `Poly` syntax trees evaluated by `Width.eval`; the hypotheses `Generic`, `Orbit`, `Small`, `TraceOps` remain project definitions, and `#guard_msgs` checks that `Challenge.sizes`, `Challenge.sharp`, and `Challenge.obstruction` use only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Key declarations | Role and hypotheses |
| --- | --- | --- |
| `Top.lean` | `impossible_counts`, `main_of_inputs` | Unconditional count exclusion ($n \ge 8$); conditional assembly from `Inputs`. |
| `Linear.lean` | `scalarLine`, `conjugate` | Lemma 4 over an arbitrary field (unconditional). |
| `Square.lean` | `square_nilpotent` | Lemma 8 over an arbitrary field (unconditional). |
| `Trace.lean` | `Moments.traceGraph` | Lemma 9 (char $0$, conditional on `TraceOps`). |
| `Residual.lean` | `Residual.noThree` | Lemma 10 (char $0$, $n \ge 7$, unconditional). |
| `Join.lean` | `Uniform`, `residual`, `even_of_binary`, `classification`, `uniform_four`, `uniform_direct` | Defines `Uniform`; discharges $1 + g$ obstruction (`residual`); `classification` assumes `Generic`, `Orbit`, `Small`, `TraceOps`; `uniform_direct` assumes `Generic`, `Orbit`, `Binary` $\mathbb{C}$ $10$. |
| `Challenge.lean` | `bound`, `exactWidth`, `test`, `sizes`, `sharp`, `obstruction` | Namespace `Challenge` (Mathlib `Matrix`, project `Poly`/`eval` and hypotheses): `sizes` $\leftrightarrow$ Theorem 1 (`Generic`, `Orbit`, `Small`, `TraceOps`); `sharp` proves $\sup = 4$ in Corollary 3(i) (`Generic`, `Orbit` for all $n \ge 2$, `test 10`), with attainment at $n = 10$ combining that upper bound with `obstruction` at $n = 10$ (no single Lean theorem states $W(M_{10}(\mathbb{C})) = 4$); `obstruction` combines `residual` with `impossible_counts` for the existence part of Corollary 3(iii) (witness $1 + g$ in the written proof; `Generic`, `Orbit`, `test n`, $n \ge 8$). |
