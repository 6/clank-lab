import Offsets

/-! Pointwise comparisons for the two-sided exponential and its rounded interior atoms. -/
namespace Traffic.V2.Offsets
noncomputable section
open Real

variable {γ κ m x y v ν : ℝ} {K i : ℕ}

/-- Density before rounding and clipping. -/
def f (γ κ m x : ℝ) : ℝ :=
  γ * κ / (γ + κ) * exp (min (κ * (x - m)) (γ * (m - x)))

theorem f_pos (hγ : 0 < γ) (hκ : 0 < κ) : 0 < f γ κ m x := by
  unfold f
  positivity

theorem f_left (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ m) :
    f γ κ m x = γ * κ / (γ + κ) * exp (κ * (x - m)) := by
  unfold f
  rw [min_eq_left ((mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr h)).trans
    (mul_nonneg hγ.le (sub_nonneg.mpr h)))]

theorem f_right (hγ : 0 < γ) (hκ : 0 < κ) (h : m ≤ x) :
    f γ κ m x = γ * κ / (γ + κ) * exp (γ * (m - x)) := by
  unfold f
  rw [min_eq_right ((mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr h)).trans
    (mul_nonneg hκ.le (sub_nonneg.mpr h)))]

theorem f_le (hγ : 0 < γ) (hκ : 0 < κ) : f γ κ m x ≤ γ := by
  have he : min (κ * (x - m)) (γ * (m - x)) ≤ 0 := by
    rcases le_total x m with h | h
    · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr h))
    · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr h))
  unfold f
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr he)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < γ + κ)]
  nlinarith [sq_nonneg γ]

theorem f_reflect (γ κ m x : ℝ) : f κ γ (-m) (-x) = f γ κ m x := by
  unfold f
  rw [neg_sub_neg, neg_sub_neg, min_comm, mul_comm κ γ, add_comm κ γ]

/-- A right shift can decrease the density at rate γ or increase it at rate κ. -/
theorem f_add (hγ : 0 < γ) (hκ : 0 < κ) (hv : 0 ≤ v) :
    exp (-γ * v) * f γ κ m x ≤ f γ κ m (x + v) ∧
    f γ κ m (x + v) ≤ exp (κ * v) * f γ κ m x := by
  have hs : 0 ≤ γ * v + κ * v := by positivity
  have hc : 0 ≤ γ * κ / (γ + κ) := by positivity
  unfold f
  rw [mul_left_comm (exp (-γ * v)), mul_left_comm (exp (κ * v)), ← exp_add, ← exp_add]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    apply le_min
    · linarith only [hs, min_le_left (κ * (x - m)) (γ * (m - x))]
    · linarith only [min_le_right (κ * (x - m)) (γ * (m - x))]
  · apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    rw [← sub_le_iff_le_add']
    apply le_min
    · linarith only [min_le_left (κ * (x + v - m)) (γ * (m - (x + v)))]
    · linarith only [hs, min_le_right (κ * (x + v - m)) (γ * (m - (x + v)))]

theorem f_sub (hγ : 0 < γ) (hκ : 0 < κ) (hv : 0 ≤ v) :
    exp (-κ * v) * f γ κ m x ≤ f γ κ m (x - v) ∧
    f γ κ m (x - v) ≤ exp (γ * v) * f γ κ m x := by
  have h := f_add (x := -x) (m := -m) hκ hγ hv
  rwa [show -x + v = -(x - v) by ring, f_reflect, f_reflect] at h

private theorem exp_increment (a b : ℝ) :
    (b - a) * exp a ≤ exp b - exp a ∧ exp b - exp a ≤ (b - a) * exp b := by
  have h (s t : ℝ) : (t - s) * exp s ≤ exp t - exp s := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (t - s)) (exp_pos s).le
    rw [← exp_add, sub_add_cancel] at hh
    linarith only [hh]
  exact ⟨h a b, by linarith only [h b a]⟩

variable {L U : ℝ}

private theorem cdf_piece (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ y)
    (side : y ≤ m ∨ m ≤ x)
    (hx : L ≤ f γ κ m x ∧ f γ κ m x ≤ U)
    (hy : L ≤ f γ κ m y ∧ f γ κ m y ≤ U) :
    (y - x) * L ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ (y - x) * U := by
  have hd := sub_nonneg.mpr h
  rcases side with hl | hr
  · rw [cdf_left hγ hκ hl, cdf_left hγ hκ (h.trans hl), ← mul_sub]
    obtain ⟨ha, hb⟩ := exp_increment (κ * (x - m)) (κ * (y - m))
    have hc : 0 ≤ γ / (γ + κ) := by positivity
    refine ⟨(mul_le_mul_of_nonneg_left hx.1 hd).trans ?_,
      le_trans ?_ (mul_le_mul_of_nonneg_left hy.2 hd)⟩
    · rw [f_left hγ hκ (h.trans hl)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha hc)
    · rw [f_left hγ hκ hl]
      exact le_trans (mul_le_mul_of_nonneg_left hb hc) (le_of_eq (by ring))
  · rw [cdf_right (hr.trans h), cdf_right hr, sub_sub_sub_cancel_left, ← mul_sub]
    obtain ⟨ha, hb⟩ := exp_increment (γ * (m - y)) (γ * (m - x))
    have hc : 0 ≤ κ / (γ + κ) := by positivity
    refine ⟨(mul_le_mul_of_nonneg_left hy.1 hd).trans ?_,
      le_trans ?_ (mul_le_mul_of_nonneg_left hx.2 hd)⟩
    · rw [f_right hγ hκ (hr.trans h)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha hc)
    · rw [f_right hγ hκ hr]
      exact le_trans (mul_le_mul_of_nonneg_left hb hc) (le_of_eq (by ring))

/-- Transfer uniform density bounds to a CDF increment, splitting at the mode if needed. -/
theorem cdf_bounds (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ y)
    (hb : ∀ z, x ≤ z → z ≤ y → L ≤ f γ κ m z ∧ f γ κ m z ≤ U) :
    (y - x) * L ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ (y - x) * U := by
  have hx := hb x le_rfl h
  have hy := hb y h le_rfl
  rcases le_total y m with hm | hm
  · exact cdf_piece hγ hκ h (.inl hm) hx hy
  rcases le_total m x with hn | hn
  · exact cdf_piece hγ hκ h (.inr hn) hx hy
  have mid := hb m hn hm
  obtain ⟨hl, hu⟩ := cdf_piece hγ hκ hn (.inl le_rfl) hx mid
  obtain ⟨hl', hu'⟩ := cdf_piece hγ hκ hm (.inr le_rfl) mid hy
  constructor <;> linarith only [hl, hu, hl', hu']

theorem cdf_add_bounds (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 ≤ ν) :
    ν * exp (-γ * ν) * f γ κ m x ≤ cdf γ κ m (x + ν) - cdf γ κ m x ∧
    cdf γ κ m (x + ν) - cdf γ κ m x ≤ ν * exp (κ * ν) * f γ κ m x := by
  have hb (z : ℝ) (hz : x ≤ z) (hz' : z ≤ x + ν) :
      exp (-γ * ν) * f γ κ m x ≤ f γ κ m z ∧
      f γ κ m z ≤ exp (κ * ν) * f γ κ m x := by
    have hv : z - x ≤ ν := by linarith
    have hf := (f_pos (m := m) (x := x) hγ hκ).le
    have hs := f_add (m := m) (x := x) hγ hκ (sub_nonneg.mpr hz)
    rw [show x + (z - x) = z by ring] at hs
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr hγ.le))) hf) hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hv hκ.le)) hf)⟩
  have h := cdf_bounds hγ hκ (le_add_of_nonneg_right hν) hb
  rwa [add_sub_cancel_left, ← mul_assoc, ← mul_assoc] at h

/-- An interior point y receives the mass of the bin from y to y + ν. -/
theorem mass_bounds (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν)
    (hi : 0 < i) (hi' : i < 2 * K) :
    ν * exp (-γ * ν) * f γ κ m (point ν K i) ≤ mass γ κ m ν K i ∧
    mass γ κ m ν K i ≤ ν * exp (κ * ν) * f γ κ m (point ν K i) := by
  rw [mass_eq hi hi']
  exact cdf_add_bounds hγ hκ hν.le

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.f_pos
#print axioms Traffic.V2.Offsets.f_le
#print axioms Traffic.V2.Offsets.f_reflect
#print axioms Traffic.V2.Offsets.f_add
#print axioms Traffic.V2.Offsets.f_sub
#print axioms Traffic.V2.Offsets.cdf_bounds
#print axioms Traffic.V2.Offsets.cdf_add_bounds
#print axioms Traffic.V2.Offsets.mass_bounds
