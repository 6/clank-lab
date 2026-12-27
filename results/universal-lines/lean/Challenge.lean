import Endpoint

/-! The published statement, with every definition restated here.

Bárány, Kalai and Pór, "Universal sequences of lines in ℝᵈ", Israel J. Math. 256 (2023), 35–60,
prove that a continuous universal family of oriented lines in `ℝᵈ` has trivial type when `d ≥ 5`,
and write that they believe the same holds in `ℝ⁴`. This file states the case `d = 4`.

The oriented line `L(t)` passes through the point `a t` in the direction `v t`. -/

namespace UniversalLines

/-- For three parameters `t₁, t₂, t₃`, the number `h i = det (a (tᵢ), v t₁, v t₂, v t₃)`, the
determinant of the matrix with these four columns. -/
noncomputable def height (a v : ℝ → Fin 4 → ℝ) (t₁ t₂ t₃ : ℝ) (i : Fin 3) : ℝ :=
  Matrix.det (Matrix.of fun j k => ![a (![t₁, t₂, t₃] i), v t₁, v t₂, v t₃] k j)

/-- The family is universal of type `σ` on `I`: for all `t₁ < t₂ < t₃` in `I`, the three heights
are distinct and `σ` lists the lines in increasing order of height. -/
def IsUniversal (I : Set ℝ) (a v : ℝ → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I, t₁ < t₂ → t₂ < t₃ →
    height a v t₁ t₂ t₃ (σ 0) < height a v t₁ t₂ t₃ (σ 1) ∧
    height a v t₁ t₂ t₃ (σ 1) < height a v t₁ t₂ t₃ (σ 2)

/-- A continuous universal family of oriented lines in `ℝ⁴` has trivial type: `σ` is the identity
or the reversal. Here `I` is any nonempty open set, for example an open interval, bounded or
not. -/
theorem trivial_type (I : Set ℝ) (hI : IsOpen I) (hne : I.Nonempty)
    (a v : ℝ → Fin 4 → ℝ) (ha : ContinuousOn a I) (hv : ContinuousOn v I)
    (σ : Equiv.Perm (Fin 3)) (h : IsUniversal I a v σ) :
    σ = 1 ∨ σ = Equiv.swap 0 2 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
  exact bkp_universal_lines_d4 l r (hlr.1.trans hlr.2) a v (ha.mono hsub) (hv.mono hsub) σ
    fun t₁ h₁ t₂ h₂ t₃ h₃ => h t₁ (hsub h₁) t₂ (hsub h₂) t₃ (hsub h₃)

/-- A test of the definitions: the lines through `(t, 0, 0, 0)` in the direction
`(1, t, t², t³)`, for `t > 0`, form a universal family whose type is the identity. -/
example : IsUniversal (Set.Ioi 0) (fun t => ![t, 0, 0, 0]) (fun t => ![1, t, t ^ 2, t ^ 3]) 1 := by
  intro t₁ h₁ t₂ h₂ t₃ h₃ h₁₂ h₂₃
  have key : ∀ i, height (fun t => ![t, 0, 0, 0]) (fun t => ![1, t, t ^ 2, t ^ 3]) t₁ t₂ t₃ i =
      ![t₁, t₂, t₃] i * (t₁ * t₂ * t₃ * ((t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂))) := by
    intro i
    unfold height
    generalize ![t₁, t₂, t₃] i = x
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    left; ring
  have h₁' : 0 < t₁ := h₁
  have h₂' : 0 < t₂ := h₂
  have h₃' : 0 < t₃ := h₃
  have hc : 0 < t₁ * t₂ * t₃ * ((t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂)) := by
    have := sub_pos.2 h₁₂
    have := sub_pos.2 h₂₃
    have := sub_pos.2 (h₁₂.trans h₂₃)
    positivity
  rw [key, key, key]
  exact ⟨mul_lt_mul_of_pos_right h₁₂ hc, mul_lt_mul_of_pos_right h₂₃ hc⟩

/-- info: 'UniversalLines.trivial_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trivial_type

end UniversalLines
