import LimitCycles.Ovals

/-! The three limit cycles. -/

open Set MvPolynomial

namespace AlgebraicLimitCycles

variable {mx rx my al ry : ℝ}

/-- The oval in a box. -/
noncomputable def oval (mx rx my al ry : ℝ) : Set (ℝ × ℝ) := box mx rx my al ry ∩ curve ⁻¹' {0}

theorem BoxData.isLimitCycle (B : BoxData mx rx my al ry) :
    IsLimitCycle (field pP qP) (oval mx rx my al ry) :=
  B.toOval.limitCycle (contDiff_field _ _) (contDiff_eval fP) (contDiff_eval kP).continuous
    curve_flow

/-- The integral of the divergence over a period is positive. On the oval the divergence is the
cofactor plus the derivative of `log |y| - log |x² - 1|` along the flow. -/
theorem BoxData.divergence_pos (B : BoxData mx rx my al ry) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsSolution (field pP qP) γ) (hT : 0 < T) (hγT : γ T = γ 0)
    (hin : ∀ t, γ t ∈ oval mx rx my al ry) :
    0 < ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) := by
  have hγc := hγ.continuous
  have hK := B.toOval.integral_pos (contDiff_field _ _) (contDiff_eval kP).continuous hγ
    (fun t => ⟨(hin t).1, (hin t).2⟩) hT hγT
  have hside : ∀ t, (γ t).2 ≠ 0 ∧ (γ t).1 ^ 2 - 1 ≠ 0 := by
    intro t
    obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords B.rx_pos B.ry_pos (hin t).1
    have hs := B.side u v hu hv
    rw [← h1, ← h2] at hs
    constructor <;> intro h <;> rw [h] at hs <;> simp at hs
  have g1 : ∀ t, HasDerivAt (fun t => (γ t).1) (pR (γ t).1 (γ t).2) t := fun t => by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    rw [← eval_pP]; exact this
  have g2 : ∀ t, HasDerivAt (fun t => (γ t).2) (qR (γ t).1 (γ t).2) t := fun t => by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    rw [← eval_qP]; exact this
  let D : ℝ → ℝ := fun t => eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP)
  have hDc : Continuous D := (contDiff_eval _).continuous.comp hγc
  have hKc : Continuous fun t => cofactor (γ t) := (contDiff_eval kP).continuous.comp hγc
  have hlog : ∀ t, HasDerivAt
      (fun t => Real.log (γ t).2 - Real.log ((γ t).1 ^ 2 - 1)) (D t - cofactor (γ t)) t := by
    intro t
    obtain ⟨hy, hq⟩ := hside t
    have h := ((g2 t).log hy).sub ((((g1 t).pow 2).sub_const 1).log hq)
    refine h.congr_deriv ?_
    have hf : fR (γ t).1 (γ t).2 = 0 := by rw [← eval_fP]; exact (hin t).2
    simp only [D, div_eq, cofactor, eval_kP]
    unfold pR qR kR
    unfold fR at hf
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    rw [div_sub_div _ _ hy hq, div_eq_iff (mul_ne_zero hy hq)]
    linear_combination 2 * hf
  have h0 : ∫ t in (0 : ℝ)..T, (D t - cofactor (γ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t)
      ((hDc.sub hKc).intervalIntegrable _ _), hγT, sub_self]
  rw [intervalIntegral.integral_sub (hDc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)] at h0
  change 0 < ∫ t in (0 : ℝ)..T, D t
  linarith [hK]

/-- The three ovals. -/
noncomputable def ovals : Fin 3 → Set (ℝ × ℝ) :=
  ![oval (-(171 / 20)) (101 / 20) (417 / 1000) (-(51 / 1000)) (9 / 200),
    oval (-(327 / 400)) (71 / 400) (-(27 / 200)) 0 (1 / 8),
    oval (33 / 40) (31 / 200) (27 / 200) 0 (23 / 200)]

theorem ovals_disjoint : ∀ i j, i ≠ j → Disjoint (ovals i) (ovals j) := by
  have key : ∀ {a b a' b' c d e c' d' e' : ℝ}, (a + b < a' - b' ∨ a' + b' < a - b) →
      Disjoint (oval a b c d e) (oval a' b' c' d' e') := by
    intro a b a' b' c d e c' d' e' h
    rw [Set.disjoint_left]
    intro p hp hp'
    have h1 := abs_le.1 hp.1.1
    have h2 := abs_le.1 hp'.1.1
    rcases h with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact key (by norm_num)

theorem ovals_spec (i : Fin 3) : IsLimitCycle (field pP qP) (ovals i) ∧
    (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsSolution (field pP qP) γ → 0 < T → (∀ t, γ (t + T) = γ t) →
      range γ = ovals i →
      ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) ≠ 0) ∧
    ∀ p ∈ ovals i, eval ![p.1, p.2] fP = 0 := by
  fin_cases i
  · exact ⟨B1.isLimitCycle, fun γ T hγ hT hp hr => (B1.divergence_pos hγ hT (by simpa using hp 0)
      (fun t => hr.le (mem_range_self t))).ne', fun p hp => hp.2⟩
  · exact ⟨B2.isLimitCycle, fun γ T hγ hT hp hr => (B2.divergence_pos hγ hT (by simpa using hp 0)
      (fun t => hr.le (mem_range_self t))).ne', fun p hp => hp.2⟩
  · exact ⟨B3.isLimitCycle, fun γ T hγ hT hp hr => (B3.divergence_pos hγ hT (by simpa using hp 0)
      (fun t => hr.le (mem_range_self t))).ne', fun p hp => hp.2⟩

end AlgebraicLimitCycles
