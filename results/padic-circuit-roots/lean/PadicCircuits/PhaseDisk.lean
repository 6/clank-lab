import PadicCircuits.GaleFibers
import PadicCircuits.RationalDisk

/-! A prescribed first digit selects one rational disk at a fixed distance from a center. -/

noncomputable section

namespace LocalFewnomial

variable {p : ℕ} [Fact p.Prime]

/-- A phase-one element of absolute value one is close to one. -/
theorem PhaseOne.norm_sub_one_of_norm_one {x : ℚ_[p]} (hx : PhaseOne x) (hn : ‖x‖ = 1) :
    ‖x - 1‖ ≤ ‖(p : ℚ_[p])‖ := by
  obtain ⟨_, e, t, ht, heq⟩ := hx
  have hpt : ‖(p : ℚ_[p]) * t‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hlt := hpt.trans_lt (Padic.norm_p_lt_one (p := p))
  have hu : ‖1 + (p : ℚ_[p]) * t‖ = 1 := by
    have hd : ‖(1 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) * t‖ := by simpa using hlt.ne'
    rw [Padic.add_eq_max_of_ne hd, norm_one, max_eq_left hlt.le]
  rw [heq, norm_mul, hu, mul_one, Padic.norm_p_zpow] at hn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he : e = 0 := by
    have h := (zpow_eq_one_iff_right₀ (zero_le_one.trans hp.le) hp.ne').mp hn
    omega
  simpa only [heq, he, zpow_zero, one_mul, add_comm (1 : ℚ_[p]), add_sub_cancel_right] using hpt

/-- Elements with the same prescribed phase and norm occupy one disk of relative radius 1/p. -/
theorem norm_sub_le_of_same_phase {d x y : ℚ_[p]}
    (hx : PhaseOne (d * x)) (hy : PhaseOne (d * y)) (hn : ‖x‖ = ‖y‖) :
    ‖x - y‖ ≤ ‖(p : ℚ_[p])‖ * ‖y‖ := by
  have hd := (mul_ne_zero_iff.mp hy.1).1
  have hy' := (mul_ne_zero_iff.mp hy.1).2
  have hdiv : PhaseOne (x / y) := by
    have h := hx.div hy
    rwa [mul_div_mul_left _ _ hd] at h
  have hu := hdiv.norm_sub_one_of_norm_one (by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hy')])
  have heq : x - y = (x / y - 1) * y := by field_simp
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

/-- With center a and representative b, take p(b-a) as a rational scale for the whole fiber. -/
theorem phase_disk_coordinate {d a b u : ℚ_[p]}
    (hu : PhaseOne (d * (u - a))) (hb : PhaseOne (d * (b - a)))
    (hn : ‖u - a‖ = ‖b - a‖) :
    ‖(u - b) / ((p : ℚ_[p]) * (b - a))‖ ≤ 1 := by
  have h := norm_sub_le_of_same_phase hu hb hn
  have hba := (mul_ne_zero_iff.mp hb.1).2
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [norm_div, div_le_one (norm_pos_iff.mpr (mul_ne_zero hp hba)), norm_mul]
  simpa only [sub_sub_sub_cancel_right] using h

/-- The enlarged radius in the Wronskian estimate is still strictly below every nearest-center
distance. -/
theorem phase_disk_enlarged_lt {b a : ℚ_[p]} (h : b ≠ a) :
    ‖(p : ℚ_[p]) * (b - a)‖ * Real.sqrt (p : ℝ) < ‖b - a‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hps : Real.sqrt (p : ℝ) < p := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
    nlinarith [Real.sqrt_nonneg (p : ℝ), mul_pos (sub_pos.mpr hp) (zero_lt_one.trans hp)]
  have hp' : 0 < (p : ℝ) := zero_lt_one.trans hp
  rw [norm_mul, mul_right_comm, Padic.norm_p]
  have hs : (p : ℝ)⁻¹ * Real.sqrt (p : ℝ) < 1 := by
    rwa [← div_eq_inv_mul, div_lt_one hp']
  simpa only [one_mul] using mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr (sub_ne_zero.mpr h))

end LocalFewnomial
