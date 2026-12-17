import Endpoint

open MeasureTheory Metric
universe u

/-- The target has the sup metric. For finite n it is bi-Lipschitz
equivalent to the Euclidean metric. -/
theorem regular_map_to_line
    (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (f : X → ℝ) (hq : 0 < q)
    (growth : ∃ A : ℝ, 1 ≤ A ∧ ∀ (x : X) (r : ℝ), 0 < r →
      (∃ a b : X, r < dist a b) →
      ENNReal.ofReal (r ^ q / A) ≤ μ (ball x r) ∧
      μ (ball x r) ≤ ENNReal.ofReal (A * r ^ q))
    (regular : ∃ (C : ℝ) (M : ℕ), 1 ≤ C ∧
      (∀ x y, dist (f x) (f y) ≤ C * dist x y) ∧
      ∀ t r : ℝ, 0 < r → ∃ S : Finset X, S.card ≤ M ∧
        ∀ x, dist (f x) t < r → ∃ z ∈ S, dist x z < C * r) :
    ∃ (n : ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧ ∃ g : X → Fin n → ℝ,
      ∀ x y, a * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ b * dist x y :=
  LineCase.heinonen_semmes_line X μ q f hq growth regular

/-- info: 'regular_map_to_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regular_map_to_line

-- The identity has a one-ball preimage cover.
example : LineCase.Regular (fun x : ℝ => x) := by
  refine ⟨1, 1, le_rfl, fun x y => by simp, fun t r _ => ?_⟩
  exact ⟨{t}, by simp, fun x hx => ⟨t, by simp, by simpa using hx⟩⟩

-- Below-diameter growth is vacuous on a singleton, even for q > 1.
example {X : Type u} [MetricSpace X] [MeasurableSpace X] [Subsingleton X] :
    LineCase.Growth (0 : Measure X) 2 := by
  refine ⟨1, le_rfl, fun x r hr h => ?_⟩
  obtain ⟨a, b, hab⟩ := h
  rw [Subsingleton.elim a b, dist_self] at hab
  exact (not_lt_of_ge hr.le hab).elim
