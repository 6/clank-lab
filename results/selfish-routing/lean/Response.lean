import Reduction

/-! Scalar bounds for the nearby changes in the three-block estimate. -/
namespace Traffic.V2.Response
noncomputable section

def ramp (d x : ℝ) : ℝ := min 1 (max 0 (x / d))

def cap (U p : ℝ) : ℝ := ramp (U / 4) (3 * U / 4 - p)

def R (ξ c U p : ℝ) : ℝ := ramp c (p - ξ) * cap U p

def θ (ξ U p : ℝ) : ℝ := p * ramp ξ (p - 2 * ξ) * cap U p

variable {ξ c U p q τ μ μ' γ κ d x y : ℝ}

theorem ramp_nonneg (d x : ℝ) : 0 ≤ ramp d x :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (d x : ℝ) : ramp d x ≤ 1 := min_le_left _ _

theorem ramp_zero (hd : 0 < d) (hx : x ≤ 0) : ramp d x = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hx hd.le), min_eq_right zero_le_one]

theorem ramp_one (hd : 0 < d) (hx : d ≤ x) : ramp d x = 1 :=
  min_eq_left (le_max_of_le_right ((one_le_div hd).2 hx))

theorem ramp_mono (hd : 0 < d) (h : x ≤ y) : ramp d x ≤ ramp d y :=
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right h hd.le))

private theorem ramp_scaled (hd : 0 < d) (hx : 0 ≤ x) : ramp d x * d ≤ x := by
  apply (le_div_iff₀ hd).mp
  unfold ramp
  rw [max_eq_right (div_nonneg hx hd.le)]
  exact min_le_right _ _

private theorem ramp_step (hd : 0 < d) (ht : 0 ≤ τ) (h : x ≤ y + τ) :
    (ramp d x - ramp d y) * d ≤ τ := by
  rcases le_total x 0 with hx | hx
  · rw [ramp_zero hd hx]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ramp_nonneg d y)) hd.le).trans ht
  rcases le_total d y with hy | hy
  · rw [ramp_one hd hy]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ramp_le_one d x)) hd.le).trans ht
  have hlow : y ≤ ramp d y * d :=
    (div_le_iff₀ hd).mp (le_min ((div_le_one hd).mpr hy) (le_max_right _ _))
  linarith only [hlow, h, ramp_scaled hd hx]

theorem cap_nonneg (U p : ℝ) : 0 ≤ cap U p := ramp_nonneg _ _

theorem cap_le_one (U p : ℝ) : cap U p ≤ 1 := ramp_le_one _ _

theorem cap_anti (hU : 0 < U) (hpq : p ≤ q) : cap U q ≤ cap U p :=
  ramp_mono (by positivity) (sub_le_sub_left hpq _)

theorem cap_one (hU : 0 < U) (hp : p ≤ U / 2) : cap U p = 1 :=
  ramp_one (by positivity) (by linarith)

theorem cap_zero (hU : 0 < U) (hp : 3 * U / 4 ≤ p) : cap U p = 0 :=
  ramp_zero (by positivity) (sub_nonpos.mpr hp)

theorem R_nonneg (ξ c U p : ℝ) : 0 ≤ R ξ c U p :=
  mul_nonneg (ramp_nonneg _ _) (cap_nonneg _ _)

private theorem product_le_one (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    x * y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy'

theorem R_le_one (ξ c U p : ℝ) : R ξ c U p ≤ 1 :=
  product_le_one (ramp_le_one _ _) (cap_nonneg _ _) (cap_le_one _ _)

theorem R_zero_left (hc : 0 < c) (hp : p ≤ ξ) : R ξ c U p = 0 := by
  rw [R, ramp_zero hc (sub_nonpos.mpr hp), zero_mul]

theorem R_zero_right (hU : 0 < U) (hp : 3 * U / 4 ≤ p) : R ξ c U p = 0 := by
  rw [R, cap_zero hU hp, mul_zero]

theorem R_one (hc : 0 < c) (hU : 0 < U) (hl : c + ξ ≤ p) (hr : p ≤ U / 2) :
    R ξ c U p = 1 := by
  rw [R, ramp_one hc (by linarith : c ≤ p - ξ), cap_one hU hr, mul_one]

theorem θ_zero_left (hξ : 0 < ξ) (hp : p ≤ 2 * ξ) : θ ξ U p = 0 := by
  rw [θ, ramp_zero hξ (sub_nonpos.mpr hp), mul_zero, zero_mul]

theorem θ_zero_right (hU : 0 < U) (hp : 3 * U / 4 ≤ p) : θ ξ U p = 0 := by
  rw [θ, cap_zero hU hp, mul_zero]

theorem θ_eq (hξ : 0 < ξ) (hU : 0 < U) (hl : 3 * ξ ≤ p) (hr : p ≤ U / 2) :
    θ ξ U p = p := by
  rw [θ, ramp_one hξ (by linarith : ξ ≤ p - 2 * ξ), cap_one hU hr, mul_one, mul_one]

theorem θ_nonneg (hp : 0 ≤ p) : 0 ≤ θ ξ U p :=
  mul_nonneg (mul_nonneg hp (ramp_nonneg _ _)) (cap_nonneg _ _)

theorem θ_le_p (hp : 0 ≤ p) : θ ξ U p ≤ p := by
  rw [θ, mul_assoc]
  exact mul_le_of_le_one_right hp
    (product_le_one (ramp_le_one _ _) (cap_nonneg _ _) (cap_le_one _ _))

theorem θ_le_U (hU : 0 < U) (hp : 0 ≤ p) : θ ξ U p ≤ U := by
  rcases le_total p (3 * U / 4) with h | h
  · exact (θ_le_p hp).trans (by linarith)
  rw [θ_zero_right hU h]
  exact hU.le


private theorem ramp_pos (hd : 0 < d) (hx : 0 < x) : 0 < ramp d x :=
  lt_min zero_lt_one (lt_max_of_lt_right (div_pos hx hd))

theorem cap_pos_iff (hU : 0 < U) : 0 < cap U p ↔ p < 3 * U / 4 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hn => (ne_of_gt h) (cap_zero hU hn))
  · exact fun h => ramp_pos (by positivity) (sub_pos.mpr h)

theorem R_pos_iff (hc : 0 < c) (hU : 0 < U) :
    0 < R ξ c U p ↔ ξ < p ∧ p < 3 * U / 4 := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun hl => (ne_of_gt h) (R_zero_left hc hl)),
      lt_of_not_ge (fun hr => (ne_of_gt h) (R_zero_right hU hr))⟩
  · rintro ⟨hl, hr⟩
    exact mul_pos (ramp_pos hc (sub_pos.mpr hl)) ((cap_pos_iff hU).mpr hr)

theorem θ_pos_iff (hξ : 0 < ξ) (hU : 0 < U) :
    0 < θ ξ U p ↔ 2 * ξ < p ∧ p < 3 * U / 4 := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun hl => (ne_of_gt h) (θ_zero_left hξ hl)),
      lt_of_not_ge (fun hr => (ne_of_gt h) (θ_zero_right hU hr))⟩
  · rintro ⟨hl, hr⟩
    exact mul_pos (mul_pos (by linarith : 0 < p) (ramp_pos hξ (sub_pos.mpr hl)))
      ((cap_pos_iff hU).mpr hr)

theorem R_le_div (hξ : 0 ≤ ξ) (hc : 0 < c) (hp : 0 ≤ p) :
    R ξ c U p ≤ p / c := by
  calc
    R ξ c U p ≤ ramp c (p - ξ) :=
      mul_le_of_le_one_right (ramp_nonneg _ _) (cap_le_one _ _)
    _ ≤ ramp c p := ramp_mono hc (sub_le_self _ hξ)
    _ ≤ p / c := (le_div_iff₀ hc).mpr (ramp_scaled hc hp)

theorem R_step (hc : 0 < c) (hU : 0 < U) (ht : 0 ≤ τ) :
    (R ξ c U p - R ξ c U (p - τ)) * c ≤ τ := by
  have hcap := cap_anti hU (sub_le_self p ht)
  have hmono : ramp c (p - τ - ξ) ≤ ramp c (p - ξ) :=
    ramp_mono hc (by linarith)
  calc
    _ ≤ ((ramp c (p - ξ) - ramp c (p - τ - ξ)) * cap U p) * c := by
      apply mul_le_mul_of_nonneg_right _ hc.le
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcap (ramp_nonneg _ _)) _
    _ ≤ (ramp c (p - ξ) - ramp c (p - τ - ξ)) * c :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sub_nonneg.mpr hmono) (cap_le_one _ _)) hc.le
    _ ≤ τ := ramp_step hc ht (by linarith)

/-- Outer increase. Only the backward mass comparison is needed. -/
theorem outer (hξ : 0 ≤ ξ) (hc : 0 < c) (hU : 0 < U) (ht : 0 ≤ τ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hg : 0 ≤ γ)
    (h : p * (μ - μ') ≤ 8 * γ * τ * μ) :
    μ * R ξ c U p - μ' * R ξ c U (p - τ) ≤ (8 * γ + 1) * τ * μ / c := by
  apply (le_div_iff₀ hc).mpr
  have hb : R ξ c U (p - τ) * c ≤ p := by
    rcases le_total (p - τ) ξ with hl | hl
    · rw [R_zero_left hc hl, zero_mul]
      exact hp
    exact ((le_div_iff₀ hc).mp (R_le_div hξ hc (hξ.trans hl))).trans (sub_le_self p ht)
  have hx : R ξ c U (p - τ) * c * (μ - μ') ≤ 8 * γ * τ * μ := by
    rcases le_total μ μ' with hle | hle
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (R_nonneg _ _ _ _) hc.le) (sub_nonpos.mpr hle)).trans (by positivity)
    exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hle)).trans h
  have hs := mul_le_mul_of_nonneg_left (R_step (ξ := ξ) (p := p) hc hU ht) hm
  linarith only [hx, hs]


theorem cap_step (hU : 0 < U) (ht : 0 ≤ τ) (hp : 0 ≤ p) :
    p * (cap U p - cap U (p + τ)) ≤ 4 * τ := by
  rcases le_total p U with h | h
  · have hx : (cap U p - cap U (p + τ)) * (U / 4) ≤ τ :=
      ramp_step (by positivity) ht (by linarith)
    have hy := sub_nonneg.mpr (cap_anti hU (le_add_of_nonneg_right ht : p ≤ p + τ))
    exact (mul_le_mul_of_nonneg_right h hy).trans (by linarith only [hx])
  rw [cap_zero hU (by linarith : 3 * U / 4 ≤ p)]
  exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (cap_nonneg _ _))).trans
    (by positivity)

/-- Global middle decrease, including the falling cutoff. -/
theorem middle (hξ : 0 < ξ) (hU : 0 < U) (ht : 0 ≤ τ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hk : 0 ≤ κ)
    (h : p * μ - (p + τ) * μ' ≤ 4 * κ * τ * μ) :
    μ * θ ξ U p - μ' * θ ξ U (p + τ) ≤ (4 * κ + 4) * τ * μ := by
  have hr : ramp ξ (p - 2 * ξ) ≤ ramp ξ (p + τ - 2 * ξ) :=
    ramp_mono hξ (by linarith)
  have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hp)
    (cap_nonneg U p)
  have hs := mul_le_mul_of_nonneg_right (cap_step hU ht hp)
    (ramp_nonneg ξ (p + τ - 2 * ξ))
  have hl : θ ξ U p - p * ramp ξ (p + τ - 2 * ξ) * cap U (p + τ) ≤ 4 * τ := by
    rw [θ]
    linarith only [hr', hs, mul_le_of_le_one_right (by positivity : 0 ≤ 4 * τ)
      (ramp_le_one ξ (p + τ - 2 * ξ))]
  have hb := mul_le_mul h
    (product_le_one (ramp_le_one ξ (p + τ - 2 * ξ)) (cap_nonneg U (p + τ))
      (cap_le_one U (p + τ)))
    (mul_nonneg (ramp_nonneg _ _) (cap_nonneg _ _)) (by positivity)
  unfold θ at hl ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hl hm]

theorem middle_nonpos (hξ : 0 < ξ) (hU : 0 < U) (ht : 0 ≤ τ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (h : p * μ ≤ (p + τ) * μ') (hcut : p + τ ≤ U / 2) :
    μ * θ ξ U p - μ' * θ ξ U (p + τ) ≤ 0 := by
  have hr : ramp ξ (p - 2 * ξ) ≤ ramp ξ (p + τ - 2 * ξ) :=
    ramp_mono hξ (by linarith)
  have hb := mul_le_mul h hr (ramp_nonneg _ _) ((mul_nonneg hp hm).trans h)
  rw [θ, θ, cap_one hU (by linarith : p ≤ U / 2), cap_one hU hcut]
  linarith only [hb]

theorem middle_R (hξ : 0 < ξ) (hc : 0 < c) (hU : 0 < U) (ht : 0 ≤ τ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hk : 0 ≤ κ)
    (h : p * μ - (p + τ) * μ' ≤ 4 * κ * τ * μ)
    (hcut : p ≤ U / 2)
    (hcase : c + ξ ≤ p ∨ (p * μ ≤ (p + τ) * μ' ∧ p + τ ≤ U / 2)) :
    μ * θ ξ U p - μ' * θ ξ U (p + τ) ≤ (4 * κ + 4) * τ * μ * R ξ c U p := by
  rcases hcase with hhigh | ⟨hinc, hnext⟩
  · rw [R_one hc hU hhigh hcut, mul_one]
    exact middle hξ hU ht hp hm hk h
  exact (middle_nonpos hξ hU ht hp hm hinc hnext).trans
    (mul_nonneg (by positivity) (R_nonneg _ _ _ _))


/-- On the support of the shifted multiplier the lower ramp already
controls the new price. The estimate also holds for a zero shift. -/
theorem θ_shift_le_R (hξ : 0 < ξ) (hc : 0 < c) (hcU : c ≤ U)
    (ht : 0 ≤ τ) (htξ : 4 * τ ≤ ξ) (hp : 0 ≤ p) (hcut : p ≤ U / 2) :
    θ ξ U (p + τ) ≤ 5 * U * R ξ c U p := by
  have hU := hc.trans_le hcU
  have hq := add_nonneg hp ht
  rcases le_total (p + τ) (2 * ξ) with hz | hz
  · rw [θ_zero_left hξ hz]
    exact mul_nonneg (by positivity) (R_nonneg _ _ _ _)
  rcases le_total (c + ξ) p with hhigh | hlow
  · rw [R_one hc hU hhigh hcut, mul_one]
    exact (θ_le_U hU hq).trans (by linarith)
  have hr : p - ξ ≤ R ξ c U p * c := by
    rw [R, cap_one hU hcut, mul_one]
    exact (div_le_iff₀ hc).mp
      (le_min ((div_le_one hc).mpr (by linarith)) (le_max_right _ _))
  have hb := hr.trans (mul_le_mul_of_nonneg_left hcU (R_nonneg _ _ _ _))
  exact (θ_le_p hq).trans (by linarith only [hb, htξ, hz, ht])

theorem forward (hξ : 0 < ξ) (hc : 0 < c) (hcU : c ≤ U)
    (ht : 0 ≤ τ) (htξ : 4 * τ ≤ ξ) (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hm' : μ' ≤ 2 * μ) (hcut : p ≤ U / 2) :
    μ' * θ ξ U (p + τ) ≤ 10 * U * μ * R ξ c U p := by
  have h := mul_le_mul hm' (θ_shift_le_R hξ hc hcU ht htξ hp hcut)
    (θ_nonneg (add_nonneg hp ht)) (by positivity)
  linarith only [h]

end
end Traffic.V2.Response

#print axioms Traffic.V2.Response.outer
#print axioms Traffic.V2.Response.middle
#print axioms Traffic.V2.Response.middle_nonpos
#print axioms Traffic.V2.Response.middle_R
#print axioms Traffic.V2.Response.θ_shift_le_R
#print axioms Traffic.V2.Response.forward
