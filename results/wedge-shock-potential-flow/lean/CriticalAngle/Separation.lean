import CriticalAngle.Units
import CriticalAngle.Incident
import CriticalAngle.SeparationCore

/-! # `θ_s < π/4 ≤ θ_d` for `γ ≥ 7/5` and `u₁ > c₁`

The inequality behind Corollary 2, by hand. A shock whose density ratio is `T` turns a stream by an angle of tangent at
most `(T - 1)/(2√T)` (`turning_le`). Units `ρ₁ = c₁ = 1`, `k = ρ₀/ρ₁`, `a = γ - 1 ≥ 2/5`.

* A steady shock with upstream state (1) has `T^a < 1 + (a/2) u₁² < 2`, so `T < 2^(5/2)`: the tangent is below `49/50`.
* At `P₀`, for the wedge angle `π/4`, a state (2) turns the stream by an angle of tangent `(1 - k)/(1 + k)`, and
  `T^a ≤ 1 + (1 - k^a) y` with `y = (1 + k²)/(1 - k²)`. The bound on `T` is largest for `a = 2/5` (Bernoulli's
  inequality), and then `(T - 1)/(2√T) < (1 - k)/(1 + k)` is an inequality in `k` alone. `u₁ > c₁` gives
  `k^(2/5) < 63/100`; five intervals are enough.

No cited theorem is used. -/

open Set Filter Topology Complex

namespace DetachedShock

/-- **The largest turning angle for a given density ratio `v²`.** `W` is the velocity ahead of the shock and `q` behind it:
the tangent of the angle between them is at most `(v² - 1)/(2v)`. -/
theorem turning_le {W q ν : ℂ} {a v : ℝ} (hν : normSq ν = 1) (hW : W - q = a * ν)
    (hm : v ^ 2 * dot q ν = dot W ν) (hq : 0 < dot q ν) (hlt : dot q ν < dot W ν) :
    2 * v * |q.im * W.re - q.re * W.im| ≤ (v ^ 2 - 1) * dot W q := by
  have h1 : W.re = q.re + a * ν.re := by
    have := congrArg Complex.re hW
    simp only [sub_re, re_ofReal_mul] at this; linarith
  have h2 : W.im = q.im + a * ν.im := by
    have := congrArg Complex.im hW
    simp only [sub_im, im_ofReal_mul] at this; linarith
  rw [normSq_apply] at hν
  have ha : a = (v ^ 2 - 1) * dot q ν := by
    have : dot W ν = dot q ν + a := by
      simp only [dot, h1, h2]; linear_combination a * hν
    linarith
  have hv : 0 < v ^ 2 - 1 := by
    have : 0 < (v ^ 2 - 1) * dot q ν := by linarith
    exact (pos_iff_pos_of_mul_pos this).2 hq
  set n := dot q ν with hn
  set c := q.im * ν.re - q.re * ν.im with hc
  have hX : q.im * W.re - q.re * W.im = (v ^ 2 - 1) * (n * c) := by
    rw [h1, h2, ha, hc]; ring
  have hD : dot W q = c ^ 2 + v ^ 2 * n ^ 2 := by
    have e : dot W q = q.re * q.re + q.im * q.im + a * n := by simp only [dot, h1, h2, hn]; ring
    have e2 : q.re * q.re + q.im * q.im = n ^ 2 + c ^ 2 := by
      simp only [hn, hc, dot]
      linear_combination (-(q.re * q.re + q.im * q.im)) * hν
    rw [e, e2, ha]; ring
  rw [hX, hD, abs_mul, abs_of_pos hv]
  have h3 : 2 * v * |n * c| ≤ c ^ 2 + v ^ 2 * n ^ 2 := by
    have h4 := sq_nonneg (v * |n| - |c|)
    have h5 := sq_nonneg (v * |n| + |c|)
    rw [abs_mul]
    have e1 := sq_abs n
    have e2 := sq_abs c
    nlinarith
  calc 2 * v * ((v ^ 2 - 1) * |n * c|) = (v ^ 2 - 1) * (2 * v * |n * c|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hv.le

/-! ### The incident shock in the units `ρ₁ = c₁ = 1` -/

namespace Data
variable (D : Data)

/-- `u₁ > c₁` keeps `k^(2/5)` below `63/100`. -/
theorem z_le (h1 : D.ρ₁ = 1) (hγ : 7 / 5 ≤ D.γ) (hu : 1 < D.u₁) : D.ρ₀ ^ ((2 : ℝ) / 5) ≤ 63 / 100 := by
  have h0 := D.ρ₀_pos
  have h2 := D.ρ₀_lt_one h1
  set k := D.ρ₀
  set z := k ^ ((2 : ℝ) / 5) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos h0 _
  have hkz : k ^ 2 = z ^ 5 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have ha : 1 ≤ (D.γ - 1) / (2 / 5) := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hB : 1 + (D.γ - 1) / (2 / 5) * (z - 1) ≤ k ^ (D.γ - 1) := by
    have := one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith) ha
    rwa [add_sub_cancel, hz, ← Real.rpow_mul h0.le, mul_div_cancel₀ _ (by norm_num : (2 / 5 : ℝ) ≠ 0)] at this
  have hs := D.u₁_sq h1
  have hu2 : 1 < D.u₁ ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  have hk : 63 / 200 < k := by
    refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
    rw [hkz]
    calc (63 / 200 : ℝ) ^ 2 < (63 / 100) ^ 5 := by norm_num
      _ ≤ z ^ 5 := by gcongr
  have ha0 := D.γ_sub_pos
  -- `1 + k < 5 (1 - z)(1 - k)`
  have e1 : (D.γ - 1) / 2 * (1 + k) < (D.γ - 1) / 2 * D.u₁ ^ 2 * (1 + k) := by
    have : 0 < (D.γ - 1) / 2 * (1 + k) := by positivity
    nlinarith
  have e2 : (1 - k ^ (D.γ - 1)) * (1 - k) ≤ (D.γ - 1) / 2 * (5 * (1 - z)) * (1 - k) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e3 : (D.γ - 1) / 2 * (1 + k) < (D.γ - 1) / 2 * (5 * (1 - z) * (1 - k)) := by linarith
  have e4 := lt_of_mul_lt_mul_left e3 (by linarith)
  have e5 : 5 * (1 - z) * (1 - k) ≤ 5 * (37 / 100) * (137 / 200) := by
    apply mul_le_mul <;> linarith
  linarith

/-- **A steady shock with upstream state (1) turns by less than `arctan (49/50)`**, for `γ ≥ 7/5`. -/
theorem sin_lt_of_shockState (h1 : D.ρ₁ = 1) (hγ : 7 / 5 ≤ D.γ) {s θ : ℝ} (hs : 0 < s)
    (h0 : 0 ≤ Real.sin θ) (h : D.IsShockState (s * wedgeDir θ)) : Real.sin θ ≤ 49 / 50 * Real.cos θ := by
  obtain ⟨-, -, -, -, -, hb⟩ := id h
  obtain ⟨d, b, hd, hb0, hW, hn, hsum, hm⟩ := h.normal
  have hu := D.u₁_pos
  have ha := D.γ_sub_pos
  set T := D.ρSteady (s * wedgeDir θ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hb _
  rw [h1, one_mul] at hm
  have hv0 : 0 < √T := Real.sqrt_pos.2 hT0
  have hv2 : √T ^ 2 = T := Real.sq_sqrt hT0.le
  have key := turning_le (v := √T) hd hW (by rw [hv2]; exact hm) hn (by linarith)
  -- the density ratio
  have hTa : T ^ (D.γ - 1) < 2 := by
    rw [hT, ρSteady, ← Real.rpow_mul hb.le, one_div_mul_cancel ha.ne', Real.rpow_one, normSq_polar, c₁sq, h1,
      Real.one_rpow]
    have := D.u₁_sq_lt h1
    have : 0 < (D.γ - 1) / 2 * s ^ 2 := by positivity
    linarith
  have hT5 : T ^ 2 < 32 := by
    rcases le_or_gt T 1 with h' | h'
    · nlinarith
    · have : T ^ ((2 : ℝ) / 5) < 2 :=
        lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h'.le (by linarith)) hTa
      calc T ^ 2 = (T ^ ((2 : ℝ) / 5)) ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
        _ < 2 ^ 5 := by gcongr
        _ = 32 := by norm_num
  set v := √T
  have hv : v < 2379 / 1000 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    calc v ^ 4 = T ^ 2 := by rw [← hv2]; ring
      _ < 32 := hT5
      _ < _ := by norm_num
  have hv' : v ^ 2 - 1 ≤ 2 * v * (49 / 50) := by nlinarith
  have hX : (s * wedgeDir θ : ℂ).im * (D.u₁ : ℂ).re - (s * wedgeDir θ : ℂ).re * (D.u₁ : ℂ).im =
      s * D.u₁ * Real.sin θ := by
    simp only [wedgeDir, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im]; ring
  have hD : dot (D.u₁ : ℂ) (s * wedgeDir θ) = s * D.u₁ * Real.cos θ := by
    simp only [dot, wedgeDir, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im]; ring
  have hp : 0 < s * D.u₁ := mul_pos hs hu
  rw [hX, hD, abs_of_nonneg (mul_nonneg hp.le h0)] at key
  have hv1 : 0 < v ^ 2 - 1 := by
    rw [hv2]
    have : dot (s * wedgeDir θ) d < T * dot (s * wedgeDir θ) d := by rw [hm]; linarith
    nlinarith
  have hcos : 0 ≤ Real.cos θ := by
    have : 0 ≤ (v ^ 2 - 1) * (s * D.u₁) * Real.cos θ :=
      calc 0 ≤ 2 * v * (s * D.u₁ * Real.sin θ) := by positivity
        _ ≤ _ := by linarith
    exact nonneg_of_mul_nonneg_right this (mul_pos hv1 hp)
  have k1 : (v ^ 2 - 1) * (s * D.u₁ * Real.cos θ) ≤ 2 * v * (49 / 50) * (s * D.u₁ * Real.cos θ) :=
    mul_le_mul_of_nonneg_right hv' (mul_nonneg hp.le hcos)
  have k2 : 2 * v * (s * D.u₁) * Real.sin θ ≤ 2 * v * (s * D.u₁) * (49 / 50 * Real.cos θ) := by linarith
  exact le_of_mul_le_mul_left k2 (by positivity)

theorem θs_lt_unit (h1 : D.ρ₁ = 1) (hγ : 7 / 5 ≤ D.γ) : D.θs < Real.pi / 4 := by
  have hpi := Real.pi_pos
  have h2 : Real.arctan (49 / 50) < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  refine lt_of_le_of_lt (Real.sSup_le ?_ (Real.arctan_nonneg.2 (by norm_num))) h2
  rintro θ ⟨hθ, s, hs, h⟩
  have h3 := D.sin_lt_of_shockState h1 hγ hs (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])) h
  by_contra hlt
  push Not at hlt
  have hφ := Real.cos_arctan_pos (49 / 50)
  have h4 : 0 < Real.sin (θ - Real.arctan (49 / 50)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, Real.arctan_nonneg.2 (by norm_num : (0:ℝ) ≤ 49/50)])
  have h5 : Real.sin (Real.arctan (49 / 50)) = 49 / 50 * Real.cos (Real.arctan (49 / 50)) := by
    conv_lhs => rw [← Real.tan_mul_cos hφ.ne', Real.tan_arctan]
  rw [Real.sin_sub, h5] at h4
  nlinarith

/-- **No state (2) at `P₀` for the wedge angle `π/4`**, if `γ ≥ 7/5` and `u₁ > c₁`. -/
theorem not_isState₂ (h1 : D.ρ₁ = 1) (hγ : 7 / 5 ≤ D.γ) (hu : 1 < D.u₁) (q : ℂ) :
    ¬ D.IsState₂ (Real.pi / 4) q := by
  rintro ⟨ν, hν, ⟨b, hb0, hW⟩, hc, hm, hlt, hq, hslip⟩
  have hξ := D.ξ₀_pos
  have ha := D.γ_sub_pos
  have hk0 := D.ρ₀_pos
  have hk1 := D.ρ₀_lt_one h1
  have hs2 : 0 < √2 / 2 := by positivity
  have hWre : (D.W₀ (Real.pi / 4)).re = -(D.ρ₀ * D.ξ₀) := by
    simp only [W₀, P₀, wedgeDir, sub_re, re_ofReal_mul, ofReal_re, Real.cos_pi_div_four]
    rw [div_mul_cancel₀ _ hs2.ne', D.u₁_eq h1]; ring
  have hWim : (D.W₀ (Real.pi / 4)).im = -D.ξ₀ := by
    simp only [W₀, P₀, wedgeDir, sub_im, im_ofReal_mul, ofReal_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [div_mul_cancel₀ _ hs2.ne']; ring
  have hqq : q.im = q.re := by
    simp only [dot, wedgeNormal, Real.cos_pi_div_four, Real.sin_pi_div_four] at hslip
    have : (q.im - q.re) * (√2 / 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hs2.ne']
  have hWn : normSq (D.W₀ (Real.pi / 4)) = (1 + D.ρ₀ ^ 2) * D.ξ₀ ^ 2 := by
    rw [normSq_apply, hWre, hWim]; ring
  set T := D.ρ (normSq q) (D.φ₁ (D.P₀ (Real.pi / 4))) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hc _
  rw [h1, one_mul] at hm
  have hv0 : 0 < √T := Real.sqrt_pos.2 hT0
  have hv2 : √T ^ 2 = T := Real.sq_sqrt hT0.le
  have key := turning_le (v := √T) hν hW (by rw [hv2]; exact hm) hq hlt
  -- the density ratio
  have hp : 0 < 1 - D.ρ₀ ^ 2 := by nlinarith
  have hTa : T ^ (D.γ - 1) ≤ 1 + (1 - D.ρ₀ ^ (D.γ - 1)) * ((1 + D.ρ₀ ^ 2) / (1 - D.ρ₀ ^ 2)) := by
    rw [hT, ρ, ← Real.rpow_mul hc.le, one_div_mul_cancel ha.ne', Real.rpow_one, D.cSq_of_eq,
      show (D.u₁ : ℂ) - D.P₀ (Real.pi / 4) = D.W₀ (Real.pi / 4) from rfl, hWn, c₁sq, h1, Real.one_rpow,
      ← D.ξ₀_sq h1]
    have e : (D.γ - 1) / 2 * ((1 - D.ρ₀ ^ 2) * D.ξ₀ ^ 2) * ((1 + D.ρ₀ ^ 2) / (1 - D.ρ₀ ^ 2)) =
        (D.γ - 1) / 2 * ((1 + D.ρ₀ ^ 2) * D.ξ₀ ^ 2) := by field_simp
    rw [e]
    have := mul_nonneg (half_pos ha).le (normSq_nonneg q)
    linarith
  have hTb := rpow_bound_of_le hT0 hk0 hk1 (by positivity) (by norm_num) (by linarith : (2 / 5 : ℝ) ≤ D.γ - 1) hTa
  have hz := D.z_le h1 hγ hu
  set z := D.ρ₀ ^ ((2 : ℝ) / 5) with hzdef
  have hz0 : 0 < z := Real.rpow_pos_of_pos hk0 _
  have hkz : D.ρ₀ ^ 2 = z ^ 5 := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hT2 : √T ^ 4 = (T ^ ((2 : ℝ) / 5)) ^ 5 := by
    have : √T ^ 4 = (√T ^ 2) ^ 2 := by ring
    rw [this, hv2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hcore := core hk0 hz0.le hkz hv0 hz (by
    rw [hT2, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (Real.rpow_pos_of_pos hT0 _).le hp.le) ?_ 5
    refine (mul_le_mul_of_nonneg_right hTb hp.le).trans_eq ?_
    field_simp)
  set v := √T
  have hv1 : 0 < v ^ 2 - 1 := by
    rw [hv2]
    have : dot q ν < T * dot q ν := by rw [hm]; exact hlt
    nlinarith
  have hX : q.im * (D.W₀ (Real.pi / 4)).re - q.re * (D.W₀ (Real.pi / 4)).im = q.re * (D.ξ₀ * (1 - D.ρ₀)) := by
    rw [hqq, hWre, hWim]; ring
  have hD : dot (D.W₀ (Real.pi / 4)) q = -q.re * (D.ξ₀ * (1 + D.ρ₀)) := by
    simp only [dot]; rw [hqq, hWre, hWim]; ring
  have hξk : 0 < D.ξ₀ * (1 - D.ρ₀) := mul_pos hξ (by linarith)
  rw [hX, hD, abs_mul, abs_of_pos hξk] at key
  have hqre : q.re < 0 := by
    by_contra hcon
    push Not at hcon
    have hle : (v ^ 2 - 1) * (-q.re * (D.ξ₀ * (1 + D.ρ₀))) ≤ 0 := by
      have : 0 ≤ (v ^ 2 - 1) * (q.re * (D.ξ₀ * (1 + D.ρ₀))) := by positivity
      linarith
    have h0 : 2 * v * (|q.re| * (D.ξ₀ * (1 - D.ρ₀))) = 0 := le_antisymm (key.trans hle) (by positivity)
    have hr : q.re = 0 := by
      by_contra hne
      have := abs_pos.2 hne
      have : 0 < 2 * v * (|q.re| * (D.ξ₀ * (1 - D.ρ₀))) := by positivity
      linarith
    simp [dot, hqq, hr] at hq
  rw [abs_of_neg hqre] at key
  have k1 : -q.re * D.ξ₀ * (2 * (1 - D.ρ₀) * v) ≤ -q.re * D.ξ₀ * ((v ^ 2 - 1) * (1 + D.ρ₀)) := by linarith
  have := le_of_mul_le_mul_left k1 (mul_pos (by linarith) hξ)
  linarith

end Data
end DetachedShock

namespace CriticalAngle
open DetachedShock

/-- **`θ_s < π/4`** for `γ ≥ 7/5`, in any units. -/
theorem θs_lt_pi_div_four (D : Data) (hγ : 7 / 5 ≤ D.γ) : D.θs < Real.pi / 4 := by
  rw [← (scaled_unit D).θs]
  exact (unitData D).θs_lt_unit rfl hγ

/-- **`π/4 ≤ θ_d`** for `γ ≥ 7/5` and `u₁ > c₁`, in any units. That there is an angle above which two states (2) exist is
part of [B] Theorem 7.1.1 and is a hypothesis here. -/
theorem pi_div_four_le_θd (D : Data) (hγ : 7 / 5 ≤ D.γ) (hu : D.c₁sq < D.u₁ ^ 2)
    (hne : D.twoStateAngles.Nonempty) : Real.pi / 4 ≤ D.θd := by
  have hpi := Real.pi_pos
  by_contra hcon
  push Not at hcon
  obtain ⟨θ', h', hlt⟩ := exists_lt_of_csInf_lt hne hcon
  obtain ⟨q, -, -, hq, -⟩ := h'.2 (Real.pi / 4) ⟨hlt, by linarith⟩
  exact (unitData D).not_isState₂ rfl hγ (unit_u₁ D hu) _ ((scaled_unit D).isState₂ hq)

end CriticalAngle
