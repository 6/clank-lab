import ProjectionComparison

/-!
# A counterexample to Skrzypek's maximal-hyperplane conjecture in real ℓ₄¹⁴

Vectors are `x : Fin 14 → ℝ`. For such `x`, `∑ i, x i ^ 4` is the fourth power of the
ℓ₄ norm of `x`, so a bound `∑ i, (P x i) ^ 4 ≤ c * ∑ i, x i ^ 4` for every `x` says that
the operator norm of `P` on ℓ₄¹⁴ is at most `c ^ (1/4)`.

* `K = {x : x 0 + ⋯ + x 13 = 0}` is the kernel of the all-ones functional.
* `H = {x : x 0 + ⋯ + x 12 = 0}` is the kernel of `(1, …, 1, 0)`.

A linear map `P` is a projection onto the kernel of a functional `f` exactly when
`f (P x) = 0` for all `x` and `P x = x` whenever `f x = 0`
(`SkrzypekMaximalHyperplanes.isProjectionOnto_iff_range_idempotent`).

The theorem below says: some projection onto `K` has fourth-power norm at most `1077/500`;
every projection onto `H` has fourth-power norm at least `111656559/51820639`; and
`1077/500 < 111656559/51820639`. Hence `λ(K, ℓ₄¹⁴) < λ(H, ℓ₄¹⁴)`.

The upper bound uses one cited input, stated as the axiom
`CenteringQuartic.rienerHalfDegreePrinciple` (Timofte's half-degree principle in Riener's
formulation, *J. Pure Appl. Algebra* 216 (2012), Theorem 1.3, real-space part).
The lower bound uses only Lean's standard axioms.
-/

open scoped BigOperators

theorem skrzypek_counterexample_l4_14 :
    (∃ P : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ),
        (∀ x, ∑ i, P x i = 0) ∧
        (∀ x, ∑ i, x i = 0 → P x = x) ∧
        ∀ x, ∑ i, (P x i) ^ 4 ≤ (1077 / 500 : ℝ) * ∑ i, x i ^ 4) ∧
    (∀ Q : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ),
        (∀ x, ∑ i : Fin 13, Q x i.castSucc = 0) →
        (∀ x, ∑ i : Fin 13, x i.castSucc = 0 → Q x = x) →
        ∃ x, 0 < ∑ i, x i ^ 4 ∧
          (111656559 / 51820639 : ℝ) * ∑ i, x i ^ 4 ≤ ∑ i, (Q x i) ^ 4) ∧
    (1077 / 500 : ℝ) < 111656559 / 51820639 := by
  obtain ⟨⟨P, hP, hb⟩, hQ, hlt⟩ := SkrzypekMaximalHyperplanes.projection_comparison
  exact ⟨⟨P, hP.1, hP.2, hb⟩, fun Q h1 h2 => hQ Q ⟨h1, h2⟩, hlt⟩

/--
info: 'skrzypek_counterexample_l4_14' depends on axioms: [propext,
 CenteringQuartic.rienerHalfDegreePrinciple,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms skrzypek_counterexample_l4_14

/--
info: 'SkrzypekMaximalHyperplanes.first_projection_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SkrzypekMaximalHyperplanes.first_projection_lower

/--
info: 'CenteringQuartic.lowerWitness13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CenteringQuartic.lowerWitness13

-- Unit tests: the test vector and its fourth-power sum.
example : CenteringQuartic.fourthPowerSum CenteringQuartic.lowerVector = 94348 := by
  simp [CenteringQuartic.fourthPowerSum, CenteringQuartic.lowerVector, Fin.sum_univ_succ]
  norm_num
