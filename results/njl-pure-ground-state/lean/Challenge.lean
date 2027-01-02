import AxiomChecks

/-!
Theorem 1 of the paper, written out in full. The only hypothesis taken from
elsewhere is `gk`, inequality (4.1) of Goto and Koma (arXiv:2412.19244v3).

The definitions to compare with the paper are in these files.

* Fock.lean: the fermion operators on Fock space.
* Model.lean: the algebra `CAR`, the fields `S j x` and `P j x`, the bond terms,
  `energy κ g n` (all bond terms that meet the cube of radius n), the average
  `mean F n` over that cube, the torus Hamiltonian and its Gibbs states `gibbs`.
* Vacuum.lean and Trial.lean: `torusState` is the trace ρ_L and `trialState` is η_L.
-/
open MeasureTheory Filter Topology NJL.Model NJL.Choquet
open scoped ComplexOrder

/-- Theorem 1(a). There is a pure ground state with both means positive. -/
theorem pure_ground_state {α₀ : ℝ}
    (gk : ∀ g > 0, ∀ κ : ℝ, |κ| / g ≤ α₀ → ∃ c > 0, ∀ᶠ L in atTop, ∃ w : ℝ, c < w ∧
      Tendsto (fun β => gibbs κ g L β (torusMean (S 1) L * torusMean (S 1) L)) atTop (𝓝 (w : ℂ)))
    {g κ : ℝ} (hg : 0 < g) (hκ : |κ| / g ≤ α₀) :
    ∃ ψ : CAR →L[ℂ] ℂ,
      -- ψ is a state with ψ(A* [H, A]) ≥ 0 for every local A
      ((ψ 1 = 1 ∧ ∀ A, 0 ≤ ψ (star A * A)) ∧ ∀ n, ∀ A ∈ localAlgebra n,
        0 ≤ ψ (star A * (energy κ g n * A - A * energy κ g n))) ∧
      -- ψ is an extreme point of the set of states
      ψ ∈ Set.extremePoints ℝ {φ : CAR →L[ℂ] ℂ | φ 1 = 1 ∧ ∀ A, 0 ≤ φ (star A * A)} ∧
      ∃ s p : ℝ, 0 < s ∧ 0 < p ∧
        Tendsto (fun n => ψ (mean (S 1) n)) atTop (𝓝 (s : ℂ)) ∧
        Tendsto (fun n => ψ (mean (P 2) n)) atTop (𝓝 (p : ℂ)) :=
  NJL.Paper.main_a gk hg hκ

/-- Theorem 1(b). Every limit of the trial states is a mixed ground state, and
every decomposition into pure states gives positive weight to pure ground
states with both means positive. -/
theorem every_decomposition_of_the_trial_limit {α₀ : ℝ}
    (gk : ∀ g > 0, ∀ κ : ℝ, |κ| / g ≤ α₀ → ∃ c > 0, ∀ᶠ L in atTop, ∃ w : ℝ, c < w ∧
      Tendsto (fun β => gibbs κ g L β (torusMean (S 1) L * torusMean (S 1) L)) atTop (𝓝 (w : ℂ)))
    {g κ : ℝ} (hg : 0 < g) (hκ : |κ| / g ≤ α₀) {η : CAR →L[ℂ] ℂ} {k : ℕ → ℕ} (hk : StrictMono k)
    (lim : ∀ A, Tendsto (fun n => trialState κ g (k n) A) atTop (𝓝 (η A))) :
    IsGround κ g η ∧ ¬ IsPure η ∧ ∀ μ : Measure (StateSpace CAR), IsProbabilityMeasure μ →
      (∀ᵐ φ ∂μ, IsPure φ.fn) → (∀ A, ∫ φ, φ.fn A ∂μ = η A) →
      ∃ B, MeasurableSet B ∧ 0 < μ B ∧ ∀ φ ∈ B, IsGround κ g φ.fn ∧ IsPure φ.fn ∧
        ∃ s p : ℝ, 0 < s ∧ 0 < p ∧
          Tendsto (fun n => φ.fn (mean (S 1) n)) atTop (𝓝 (s : ℂ)) ∧
          Tendsto (fun n => φ.fn (mean (P 2) n)) atTop (𝓝 (p : ℂ)) := by
  obtain ⟨ground, mixed, weight⟩ := NJL.Paper.main_b gk hg hκ ⟨k, hk, lim⟩
  refine ⟨ground, mixed, fun μ prob pure bary => ?_⟩
  obtain ⟨B, meas, sub, pos⟩ := weight μ ⟨prob, pure, bary⟩
  exact ⟨B, meas, pos, sub⟩

/-- info: 'pure_ground_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure_ground_state

/-- info: 'every_decomposition_of_the_trial_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_decomposition_of_the_trial_limit

/-! Unit tests of the definitions. -/

-- The fermion operators anticommute.
example (i j : Mode) : field i * field j = -(field j * field i) := NJL.Model.anti i j

-- The Dirac matrices satisfy γ₀² = γ₅² = 1 and γ₀γ₅ = -γ₅γ₀.
example : γ₀ * γ₀ = 1 ∧ γ₅ * γ₅ = 1 ∧ γ₀ * γ₅ = -(γ₅ * γ₀) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ₀, γ₅, Matrix.mul_apply, Fin.sum_univ_four]

-- The cube of radius 1 has 27 sites, and the torus with L = 1 has 8.
example : (cube 1).card = 27 ∧ (torus 1).card = 8 := by
  constructor <;> simp [cube, torus, Fintype.card_piFinset]

-- The torus state is the limit of the Gibbs states at temperature zero.
example (κ g : ℝ) (L : ℕ) (A : CAR) :
    Tendsto (fun β => gibbs κ g L β A) atTop (𝓝 (torusState κ g L A)) :=
  torusState_apply κ g L A ▸ gibbs_vacuum κ g L A

-- The trial states have limits, and every limit has a decomposition into pure states.
example (κ g : ℝ) : (∃ η, TrialLimit κ g η) ∧
    ∀ η, TrialLimit κ g η → ∃ μ, NJL.Paper.Decomposes μ η := NJL.Paper.not_vacuous κ g
