import CommonDisk.Params
open Real Set

/-- `F < απ` along the family of disks holding exactly `α` of the unit circle, before the radius
of the outer circle is lost. -/
lemma family_lt {α a b : ℝ} (h0 : 0 < α) (h1 : α < 1/2) (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (haκ : cos (π*α) ≤ a) (hPQ : α * ((1 - a^2)/a) = (1-α) * ((b^2-1)/b))
    (hx : (1-α) * a * (b - cos (π*α)) < α * b * (a + cos (π*α)))
    {x : ℝ} (hx0 : 0 ≤ x) (hB : (cos (π*α) + x*(b^2-1))/b ≤ 1) :
    α * arccos ((cos (π*α) - x*(1-a^2))/a) + (1-α) * arccos ((cos (π*α) + x*(b^2-1))/b) < α*π := by
  have hp := pi_pos
  have ht0 : 0 < π*α := by positivity
  have ht : π*α < π/2 := by nlinarith
  have hs : 0 < sin (π*α) := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hκ0 : 0 < cos (π*α) := by linarith [cos_gt_chord h0 h1]
  set κ := cos (π*α) with hκ
  set P := (1-a^2)/a with hP
  set Q := (b^2-1)/b with hQ
  have hQ0 : 0 < Q := div_pos (by nlinarith) (by linarith)
  have hP0 : 0 < P := div_pos (by nlinarith) ha0
  have hb0 : 0 < b := by linarith
  have hPQ' : Q < P := by nlinarith
  set A : ℝ → ℝ := fun x => κ/a - x*P with hAd
  set B : ℝ → ℝ := fun x => κ/b + x*Q with hBd
  have eA : ∀ x, (κ - x*(1-a^2))/a = A x := fun x => by simp only [hAd, hP]; field_simp
  have eB : ∀ x, (κ + x*(b^2-1))/b = B x := fun x => by simp only [hBd, hQ]; field_simp
  rw [eB] at hB
  rw [eA, eB]
  have hA0 : κ/a ≤ 1 := (div_le_one ha0).2 haκ
  have hB0 : 0 < κ/b := by positivity
  -- step 1
  have step1 : ∀ y, 0 ≤ y → 0 ≤ A y → B y ≤ 1 → α * arccos (A y) + (1-α) * arccos (B y) < α*π := by
    intro y hy h2 h3
    have hAy : A y ≤ 1 := by have := mul_nonneg hy hP0.le; simp only [hAd]; linarith
    have hBy : 0 ≤ B y := by have := mul_nonneg hy hQ0.le; simp only [hBd]; linarith
    have t1 := arccos_tangent ht0 ht h2 hAy
    have t2 := arccos_tangent ht0 ht hBy h3
    have t3 : 0 < α * (A y - κ) + (1-α) * (B y - κ) := by
      have e1 : A y - κ = P * (κ/(1+a) - y) := by
        simp only [hAd, hP]; field_simp; ring
      have e2 : B y - κ = Q * (y - κ/(1+b)) := by
        simp only [hBd, hQ]; field_simp; ring
      have e3 : α * (A y - κ) + (1-α) * (B y - κ) = α * P * (κ/(1+a) - κ/(1+b)) := by
        rw [e1, e2]; linear_combination (-(y - κ/(1+b))) * hPQ
      rw [e3]
      have : κ/(1+b) < κ/(1+a) := by gcongr; linarith
      have := sub_pos.2 this
      positivity
    have t4 : 0 < (α * (A y - κ) + (1-α) * (B y - κ)) / sin (π*α) := div_pos t3 hs
    have t5 : α * arccos (A y) + (1-α) * arccos (B y) ≤
        π*α - (α * (A y - κ) + (1-α) * (B y - κ)) / sin (π*α) := by
      have := mul_le_mul_of_nonneg_left t1 h0.le
      have := mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ 1-α)
      have e : (α * (A y - κ) + (1-α) * (B y - κ)) / sin (π*α)
        = α * ((A y - κ)/sin (π*α)) + (1-α) * ((B y - κ)/sin (π*α)) := by ring
      rw [e]; linarith
    linarith
  have k2 : (1-α) * (1-κ/b) < α * (1+κ/a) := by
    have e1 : (1-α) * (1-κ/b) = ((1-α)*a*(b-κ))/(a*b) := by field_simp
    have e2 : α * (1+κ/a) = (α*b*(a+κ))/(a*b) := by field_simp
    rw [e1, e2]; gcongr
  clear_value P Q κ
  clear hP hQ hx eA eB
  by_cases hAx : 0 ≤ A x
  · exact step1 x hx0 hAx hB
  push Not at hAx
  -- step 2
  set xc := κ/a/P with hxc
  set x0 := (1 - κ/b)/Q with hx0'
  have hxc0 : 0 ≤ xc := by positivity
  have hcx : xc < x := by
    rw [hxc, div_lt_iff₀ hP0]; simp only [hAd] at hAx; linarith
  have hxx : x ≤ x0 := by
    rw [hx0', le_div_iff₀ hQ0]; simp only [hBd] at hB; linarith
  have hAc : A xc = 0 := by simp only [hAd, hxc]; field_simp; ring
  have hBx0 : B x0 = 1 := by simp only [hBd, hx0']; field_simp; ring
  have hAx0 : -1 < A x0 := by
    have k1 : P * (1 - κ/b) < (1 + κ/a) * Q := by
      have k3 := mul_lt_mul_of_pos_right k2 hQ0
      have : α * (P*(1-κ/b)) < α * ((1+κ/a)*Q) := by
        have : α * (P*(1-κ/b)) = (1-α)*(1-κ/b)*Q := by linear_combination (1-κ/b)*hPQ
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left this h0.le
    have : x0 * P < 1 + κ/a := by
      rw [hx0', div_mul_eq_mul_div, div_lt_iff₀ hQ0]; linarith
    simp only [hAd]; linarith
  set g : ℝ → ℝ := fun y => α * arccos (A y) + (1-α) * arccos (B y) with hg
  have hAcont : Continuous A := by simp only [hAd]; fun_prop
  have hBcont : Continuous B := by simp only [hBd]; fun_prop
  have hgc : Continuous g := by
    simp only [hg]
    exact (continuous_const.mul (continuous_arccos.comp hAcont)).add
      (continuous_const.mul (continuous_arccos.comp hBcont))
  have Amono : ∀ y z, y < z → A z < A y := fun y z h => by
    have := mul_lt_mul_of_pos_right h hP0; simp only [hAd]; linarith
  have Bmono : ∀ y z, y < z → B y < B z := fun y z h => by
    have := mul_lt_mul_of_pos_right h hQ0; simp only [hBd]; linarith
  have hder : ∀ y, xc < y → y < x0 → HasDerivAt g
      ((α*P) * (1/√(1 - (A y)^2) - 1/√(1 - (B y)^2))) y := by
    intro y hy1 hy2
    have a1 := Amono _ _ hy1; have a2 := Amono _ _ hy2
    have b1 := Bmono _ _ hy2
    have b2 : 0 < B y := by
      have := mul_nonneg (hxc0.trans hy1.le) hQ0.le; simp only [hBd]; linarith
    have dA : HasDerivAt A (-P) y := by
      simpa using ((hasDerivAt_id y).mul_const P).const_sub (κ/a)
    have dB : HasDerivAt B Q y := by
      have := ((hasDerivAt_id y).mul_const Q).const_add (κ/b)
      rw [one_mul] at this; exact this
    have d1 := (hasDerivAt_arccos (x := A y) (by linarith) (by linarith)).comp y dA
    have d2 := (hasDerivAt_arccos (x := B y) (by linarith) (by linarith)).comp y dB
    have d := (d1.const_mul α).add (d2.const_mul (1-α))
    refine d.congr_deriv ?_
    linear_combination (1/√(1 - (B y)^2)) * hPQ
  have hgx : g x < α*π := by
    by_cases hs1 : -(A x) ≤ B x
    · -- decreasing on [xc, x]
      have : AntitoneOn g (Icc xc x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc.continuousOn ?_ ?_
        · intro y hy; rw [interior_Icc] at hy
          exact (hder y hy.1 (hy.2.trans_le hxx)).differentiableAt.differentiableWithinAt
        · intro y hy; rw [interior_Icc] at hy
          rw [(hder y hy.1 (hy.2.trans_le hxx)).deriv]
          have b1 := Bmono _ _ (hy.2.trans_le hxx)
          have a1 := Amono _ _ hy.1
          have hle : -(A y) ≤ B y := by
            have : (x - y) * Q ≤ (x-y) * P :=
              mul_le_mul_of_nonneg_left hPQ'.le (sub_nonneg.2 hy.2.le)
            simp only [hAd, hBd] at hs1 ⊢; linarith
          have hsq : (A y)^2 ≤ (B y)^2 := by
            rw [← neg_sq]; exact pow_le_pow_left₀ (by linarith) hle 2
          have b2 : 0 < 1 - (B y)^2 := by
            have : 0 ≤ B y := by linarith
            have := pow_lt_one₀ this (by linarith) two_ne_zero
            linarith
          have : 1/√(1 - (A y)^2) ≤ 1/√(1 - (B y)^2) :=
            one_div_le_one_div_of_le (sqrt_pos.2 b2) (sqrt_le_sqrt (by linarith))
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h7 := this (left_mem_Icc.2 hcx.le) (right_mem_Icc.2 hcx.le) hcx.le
      have h8 := step1 xc hxc0 hAc.ge ((Bmono _ _ hcx).le.trans hB)
      exact h7.trans_lt h8
    · push Not at hs1
      have : MonotoneOn g (Icc x x0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgc.continuousOn ?_ ?_
        · intro y hy; rw [interior_Icc] at hy
          exact (hder y (hcx.trans hy.1) hy.2).differentiableAt.differentiableWithinAt
        · intro y hy; rw [interior_Icc] at hy
          rw [(hder y (hcx.trans hy.1) hy.2).deriv]
          have a2 := Amono _ _ hy.2
          have a3 := Amono _ _ (hcx.trans hy.1)
          have b2 : 0 < B y := by
            have := mul_nonneg (hx0.trans hy.1.le) hQ0.le; simp only [hBd]; linarith
          have hle : B y ≤ -(A y) := by
            have : (y - x) * Q ≤ (y-x) * P :=
              mul_le_mul_of_nonneg_left hPQ'.le (sub_nonneg.2 hy.1.le)
            simp only [hAd, hBd] at hs1 ⊢; linarith
          have hsq : (B y)^2 ≤ (A y)^2 := by
            rw [← neg_sq (A y)]; exact pow_le_pow_left₀ b2.le hle 2
          have a4 : 0 < 1 - (A y)^2 := by
            have : 0 ≤ -(A y) := by linarith
            have := pow_lt_one₀ this (by linarith) two_ne_zero
            rw [neg_sq] at this; linarith
          have : 1/√(1 - (B y)^2) ≤ 1/√(1 - (A y)^2) :=
            one_div_le_one_div_of_le (sqrt_pos.2 a4) (sqrt_le_sqrt (by linarith))
          exact mul_nonneg (by positivity) (by linarith)
      have h7 := this (left_mem_Icc.2 hxx) (right_mem_Icc.2 hxx) hxx
      refine h7.trans_lt ?_
      simp only [hg, hBx0, arccos_one, mul_zero, add_zero]
      have : arccos (A x0) < π := by
        refine lt_of_le_of_ne (arccos_le_pi _) (fun h => ?_)
        rw [arccos_eq_pi] at h; linarith
      exact mul_lt_mul_of_pos_left this h0
  exact hgx

/-- Lemma 3 of the paper: the bound on the whole range before the inner circle is swallowed. -/
lemma circles_lt {α a b : ℝ} (h0 : 0 < α) (h1 : α < 1/2) (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (haκ : cos (π*α) ≤ a) (hPQ : α * ((1 - a^2)/a) = (1-α) * ((b^2-1)/b))
    (h01 : (b - cos (π*α))/(b^2-1) < (a + cos (π*α))/(1-a^2))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < (a + cos (π*α))/(1-a^2)) :
    α * arccos ((cos (π*α) - x*(1-a^2))/a) + (1-α) * arccos ((cos (π*α) + x*(b^2-1))/b) < α*π := by
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b^2-1 := by nlinarith
  have ha2 : 0 < 1-a^2 := by nlinarith
  by_cases hB : (cos (π*α) + x*(b^2-1))/b ≤ 1
  · refine family_lt h0 h1 ha0 ha1 hb1 haκ hPQ ?_ hx0 hB
    rw [div_lt_div_iff₀ hb2 ha2] at h01
    have e : α * (1-a^2) * b = (1-α) * (b^2-1) * a := by
      have := hPQ; field_simp at this; linarith
    have h3 := mul_lt_mul_of_pos_left h01 (by positivity : 0 < α*b)
    have e2 : (1-α) * a * (b - cos (π*α)) * (b^2-1) = α * b * ((b - cos (π*α)) * (1-a^2)) := by
      linear_combination (-(b - cos (π*α))) * e
    refine lt_of_mul_lt_mul_right (?_ : _ * (b^2-1) < _ * (b^2-1)) hb2.le
    rw [e2]; linarith
  · push Not at hB
    rw [arccos_of_one_le hB.le, mul_zero, add_zero]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_ne (arccos_le_pi _) fun h => ?_) h0
    rw [arccos_eq_pi, div_le_iff₀ ha0] at h
    rw [lt_div_iff₀ ha2] at hx1
    linarith
