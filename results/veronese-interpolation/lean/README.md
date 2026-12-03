# The tangent theorem in Lean

Use Elan and run `lake exe cache get` followed by `lake build` from this directory. The toolchain file pins Lean 4.34.0, and the manifest pins Mathlib and its dependencies. After the Mathlib download the build takes under a minute. It checks the three proof files, the statement in `Challenge.lean`, and the axioms of three headline theorems. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

[Challenge.lean](Challenge.lean) states `veronese_tangent_surjective` with Mathlib's `MvPolynomial.eval` and `MvPolynomial.pderiv`. The finite type `A` indexes coordinates on the space $U$ of dimension $n+1$, `B` lists the exponent vectors of total degree $d$ through a bijection `e`, and `I` indexes the points `x i`, with rational coordinates. The theorem assumes $d\ne0$, nonzero weights `w i`, that a form of degree $d$ vanishing at every point is zero (`hun`), and that every relation among the evaluation vectors of the points is $u_i=w_i\sum_a f_a x_{i,a}$ for some linear form $f$ (`hker`). It concludes that for every target `y` there are a square matrix `C` indexed by `B` and point directions `h` with

```math
\sum_{c} C_{b,c}\, x_i^{e(c)} + \sum_{j} h_{i,j}\,\bigl(\partial_j X^{e(b)}\bigr)(x_i) = y_{i,b}
```

for all `i` and `b`. This is Proposition 6 of the paper, in monomial coordinates over the rationals.

- [VeroneseEuler.lean](VeroneseEuler.lean) proves the coefficient form of Euler's identity, `VeroneseEuler.all_coefficients_zero` (Appendix B of the paper).
- [ConfigurationTangent.lean](ConfigurationTangent.lean) defines the differential as a linear map and proves `VeroneseConfig.tangent_surjective`, assuming a compatibility identity between evaluation and differentiation of monomials.
- [MonomialTangent.lean](MonomialTangent.lean) proves that identity for ordinary monomials, including zero exponents and zero coordinates, and states `VeroneseConfig.monomial_tangent_surjective`.

Lean does not check the three hypotheses for the explicit configuration of the paper, the passage from the rationals to an algebraically closed field of characteristic zero, or the dominance and dimension arguments. The paper proves these in writing (Lemmas 3–5 and Section 5).

Changing the derivative in the statement to plain evaluation makes `Challenge.lean` fail to build. Lean's `leanchecker` replays the compiled modules. The three proof files were also replayed by the independent Lean4Lean kernel.
