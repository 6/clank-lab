import Main

/-!
# Statements

Both statements use Mathlib's definitions only. `Metric.diam` is the
diameter, `Isometry` is preservation of distances, with no surjectivity, and
`Function.Commute S T` says that `S (T x) = T (S x)` for all `x`.
-/

/-- Theorem 1 of the paper. -/
example :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (K : Set E), K.Nonempty ∧ Bornology.IsBounded K ∧ IsClosed K ∧ Convex ℝ K ∧
      Metric.diam K = 1 ∧
      ∃ S T : K → K, Isometry S ∧ Isometry T ∧ Function.Commute S T ∧
        (∀ x, dist (S x) (T x) = 1) ∧
        (∀ x, 1/2 ≤ max (dist x (S x)) (dist x (T x))) ∧
        ∀ ε < (1/2 : ℝ), ¬ ∃ x, dist x (S x) ≤ ε ∧ dist x (T x) ≤ ε :=
  Baillon.main

/-- The negative answer to Question 1 of Kirk (2009), for real spaces. -/
example :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (K : Set E),
      K.Nonempty → Bornology.IsBounded K → IsClosed K → Convex ℝ K →
      ∀ S T : K → K,
        (∀ x y, ‖(S x : E) - S y‖ ≤ ‖(x : E) - y‖) →
        (∀ x y, ‖(T x : E) - T y‖ ≤ ‖(x : E) - y‖) →
        (∀ x, S (T x) = T (S x)) →
        ∀ ε > (0 : ℝ), ∃ x : K, ‖(x : E) - S x‖ ≤ ε ∧ ‖(x : E) - T x‖ ≤ ε :=
  Baillon.kirk_question_one

/-- info: 'Baillon.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Baillon.main

/-- info: 'Baillon.kirk_question_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Baillon.kirk_question_one
