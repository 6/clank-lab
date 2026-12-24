import LimitCycles.Main

/-! The supporting statements of the paper, in the paper's order. -/

open Set MvPolynomial

namespace AlgebraicLimitCycles

/-- The criterion: an oval cut out by `f = 0` in a compact convex set, with the data of `OvalData`,
is a limit cycle, and the cofactor has a positive integral over every period. -/
theorem oval_criterion {X : ℝ × ℝ → ℝ × ℝ} {f K : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hX : ContDiff ℝ 1 X) (hf : ContDiff ℝ 1 f) (hK : Continuous K)
    (hfX : ∀ p, fderiv ℝ f p (X p) = K p * f p) (D : OvalData X f K R) :
    IsLimitCycle X {p | p ∈ R ∧ f p = 0} ∧
      ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsSolution X γ → (∀ t, γ t ∈ R ∧ f (γ t) = 0) → 0 < T →
        γ T = γ 0 → 0 < ∫ t in (0 : ℝ)..T, K (γ t) :=
  ⟨D.limitCycle hX hf hK hfX, fun _ _ hγ hin hT hγT => D.integral_pos hX hK hγ hin hT hγT⟩

/-- The three boxes. -/
noncomputable def boxes : Fin 3 → Set (ℝ × ℝ) :=
  ![box (-(171 / 20)) (101 / 20) (417 / 1000) (-(51 / 1000)) (9 / 200),
    box (-(327 / 400)) (71 / 400) (-(27 / 200)) 0 (1 / 8),
    box (33 / 40) (31 / 200) (27 / 200) 0 (23 / 200)]

/-- Each box satisfies the hypotheses of the criterion. -/
theorem boxes_data (i : Fin 3) :
    Nonempty (OvalData (field pP qP) curve cofactor (boxes i)) := by
  fin_cases i
  · exact ⟨B1.toOval⟩
  · exact ⟨B2.toOval⟩
  · exact ⟨B3.toOval⟩

/-- The identities behind the example, with `q = x² - 1`: `q P = y f_y - 3 f`, `q Q = 2 f - y f_x`
and `q K = 2 f_y - 3 f_x`; the curve is invariant with cofactor `K`; `y K = 2 P + 3 Q`; and
`y q (div X - K) = q Q - 2 x y P - 2 f`. -/
theorem identities :
    (X 0 ^ 2 - 1) * pP = X 1 * pderiv 1 fP - C 3 * fP ∧
    (X 0 ^ 2 - 1) * qP = C 2 * fP - X 1 * pderiv 0 fP ∧
    (X 0 ^ 2 - 1) * kP = C 2 * pderiv 1 fP - C 3 * pderiv 0 fP ∧
    pP * pderiv 0 fP + qP * pderiv 1 fP = kP * fP ∧
    X 1 * kP = C 2 * pP + C 3 * qP ∧
    X 1 * (X 0 ^ 2 - 1) * (pderiv 0 pP + pderiv 1 qP - kP) =
      (X 0 ^ 2 - 1) * qP - C 2 * X 0 * X 1 * pP - C 2 * fP := by
  refine ⟨?_, ?_, ?_, invariant, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro p <;>
    simp [fP, pP, qP, kP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow] <;> ring

/-- Over a period of a solution on one of the ovals, the integral of the divergence equals that of
the cofactor and twice that of `x' / y`, and it is positive. -/
theorem BoxData.divergence_integral {mx rx my al ry : ℝ} (B : BoxData mx rx my al ry)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hγ : IsSolution (field pP qP) γ) (hT : 0 < T) (hγT : γ T = γ 0)
    (hin : ∀ t, γ t ∈ oval mx rx my al ry) :
    (∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP)) =
        2 * ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] pP / (γ t).2 ∧
      0 < ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) := by
  have hγc := hγ.continuous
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
  have hDc : Continuous fun t => eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) :=
    (contDiff_eval _).continuous.comp hγc
  have hIc : Continuous fun t => 2 * (eval ![(γ t).1, (γ t).2] pP / (γ t).2) :=
    continuous_const.mul (((contDiff_eval pP).continuous.comp hγc).div
      (continuous_snd.comp hγc) (fun t => (hside t).1))
  -- the difference is the derivative of `4 log |y| - log |x² - 1|`
  have hlog : ∀ t, HasDerivAt
      (fun t => 4 * Real.log (γ t).2 - Real.log ((γ t).1 ^ 2 - 1))
      (eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) -
        2 * (eval ![(γ t).1, (γ t).2] pP / (γ t).2)) t := by
    intro t
    obtain ⟨hy, hq⟩ := hside t
    have h := (((g2 t).log hy).const_mul 4).sub ((((g1 t).pow 2).sub_const 1).log hq)
    refine h.congr_deriv ?_
    have hf : fR (γ t).1 (γ t).2 = 0 := by rw [← eval_fP]; exact (hin t).2
    simp only [div_eq, eval_pP]
    unfold pR qR
    unfold fR at hf
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hy hq, eq_sub_iff_add_eq,
      div_add_div _ _ (mul_ne_zero hy hq) hy, div_eq_iff (mul_ne_zero (mul_ne_zero hy hq) hy)]
    linear_combination 2 * (γ t).2 * hf
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hlog t)
    ((hDc.sub hIc).intervalIntegrable _ _)
  rw [hγT, sub_self, intervalIntegral.integral_sub (hDc.intervalIntegrable _ _)
    (hIc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h0
  exact ⟨by linarith, B.divergence_pos hγ hT hγT hin⟩

theorem ovals_divergence (i : Fin 3) (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : IsSolution (field pP qP) γ)
    (hT : 0 < T) (hγT : ∀ t, γ (t + T) = γ t) (hr : range γ = ovals i) :
    (∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP)) =
        2 * ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] pP / (γ t).2 ∧
      0 < ∫ t in (0 : ℝ)..T, eval ![(γ t).1, (γ t).2] (pderiv 0 pP + pderiv 1 qP) := by
  have h0 : γ T = γ 0 := by simpa using hγT 0
  have hin := fun t => hr.le (mem_range_self t)
  fin_cases i
  · exact B1.divergence_integral hγ hT h0 hin
  · exact B2.divergence_integral hγ hT h0 hin
  · exact B3.divergence_integral hγ hT h0 hin

/-- At `(1, 0)` and at `(-1, 0)` the curve is singular and its Hessian determinant is zero, so
neither point is a transversal crossing of two branches. -/
theorem singular_points :
    (eval ![1, 0] fP = 0 ∧ eval ![1, 0] (pderiv 0 fP) = 0 ∧ eval ![1, 0] (pderiv 1 fP) = 0 ∧
      eval ![1, 0] (pderiv 0 (pderiv 0 fP) * pderiv 1 (pderiv 1 fP) -
        pderiv 0 (pderiv 1 fP) ^ 2) = 0) ∧
    (eval ![-1, 0] fP = 0 ∧ eval ![-1, 0] (pderiv 0 fP) = 0 ∧ eval ![-1, 0] (pderiv 1 fP) = 0 ∧
      eval ![-1, 0] (pderiv 0 (pderiv 0 fP) * pderiv 1 (pderiv 1 fP) -
        pderiv 0 (pderiv 1 fP) ^ 2) = 0) := by
  constructor <;> simp [fP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]

end AlgebraicLimitCycles
