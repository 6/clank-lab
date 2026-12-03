module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform ratio estimates for the genus-two numerator

The inputs are estimates on the composition remainders, the Artin zeta function,
and the rational point count. The statements make the exact mass identities
explicit and derive the two ratio errors and the resulting coefficient bounds.
-/

@[expose] public section

namespace WengGenusTwo.RatioBounds

private lemma abs_sub_triangle (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

/-- The scale bound valid in both ranges of the uniform argument. -/
theorem scale_of_ranges {q : ℝ} {n : ℕ} (hq : 2 ≤ q)
    (hrange : 13 ≤ n ∨ 64 ≤ q ∧ 4 ≤ n) : 2048 * q ^ 2 ≤ q ^ n := by
  have hq₀ : 0 ≤ q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  rcases hrange with hn | ⟨hq₆₄, hn⟩
  · have h₁ : (2 : ℝ) ^ 11 ≤ q ^ 11 := pow_le_pow_left₀ (by norm_num) hq _
    calc
      2048 * q ^ 2 ≤ q ^ 11 * q ^ 2 := by norm_num at h₁; gcongr
      _ = q ^ 13 := by ring
      _ ≤ q ^ n := pow_le_pow_right₀ hq₁ hn
  · have h₁ : (64 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq₆₄ _
    calc
      2048 * q ^ 2 ≤ q ^ 2 * q ^ 2 := by norm_num at h₁; gcongr; linarith
      _ = q ^ 4 := by ring
      _ ≤ q ^ n := pow_le_pow_right₀ hq₁ hn

/-- The two field-scale inequalities of (8). -/
theorem field_ratios {q Q : ℝ} (hq : 2 ≤ q) (hscale : 2048 * q ^ 2 ≤ Q) :
    0 < Q ∧ q / Q ≤ 1 / 4096 ∧ q ^ 2 / Q ≤ 1 / 2048 := by
  have hq₀ : 0 < q := by linarith
  have hq₂ : 2 * q ≤ q ^ 2 := by nlinarith [mul_nonneg hq₀.le (sub_nonneg.mpr hq)]
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hscale
  exact ⟨hQ, (div_le_iff₀ hQ).mpr (by linarith), (div_le_iff₀ hQ).mpr (by linarith)⟩

/-- The remaining small factors in (8), for `ρ = q/Q` and `d = ρ H`. -/
theorem small_mass_factors {q Q H d : ℝ} (hq : 2 ≤ q) (hQ : 0 < Q)
    (hH : 0 ≤ H) (hcap : q * H ≤ 1 / 6) (hρ : q / Q ≤ 1 / 4096)
    (hd : d = q / Q * H) :
    H / q ≤ 1 / 24 ∧ d ≤ q / Q ∧ d / q ≤ q / Q ∧ 0 < 1 - d := by
  have hq₀ : 0 < q := by linarith
  have hr₀ : 0 ≤ q / Q := by positivity
  have htwo : 2 * H ≤ q * H := mul_le_mul_of_nonneg_right hq hH
  have hdρ : d ≤ q / Q := by
    rw [hd]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show H ≤ 1 by linarith) hr₀
  have hquot : d / q ≤ q / Q := by
    apply (div_le_iff₀ hq₀).mpr
    exact hdρ.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ q by linarith) hr₀)
  exact ⟨(div_le_iff₀ hq₀).mpr (by linarith), hdρ, hquot, by linarith⟩

/-- Equation (9) follows from the zeta upper bound and the lower mass factor. -/
theorem zeta_over_lower_mass_lt {ρ d Z : ℝ} (hρ : ρ ≤ 1 / 4096)
    (hd : d ≤ ρ) (hZ : Z ≤ 1 / (1 - ρ) ^ 4) : Z / (1 - d) < 17 / 16 := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hδ : 0 < 1 - d := by linarith
  have h5 : 0 < 1 - 5 * ρ := by linarith
  have hb : 1 - 5 * ρ ≤ (1 - ρ) ^ 5 := by
    have hp : 0 ≤ ρ ^ 2 * (10 * (1 - ρ) + ρ ^ 2 * (5 - ρ)) := by
      have : 0 ≤ 5 - ρ := by linarith
      positivity
    linarith [show (1 - ρ) ^ 5 - (1 - 5 * ρ) =
      ρ ^ 2 * (10 * (1 - ρ) + ρ ^ 2 * (5 - ρ)) by ring]
  have hden : 1 - 5 * ρ ≤ (1 - ρ) ^ 4 * (1 - d) := calc
    1 - 5 * ρ ≤ (1 - ρ) ^ 5 := hb
    _ = (1 - ρ) ^ 4 * (1 - ρ) := by ring
    _ ≤ (1 - ρ) ^ 4 * (1 - d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    Z / (1 - d) ≤ (1 / (1 - ρ) ^ 4) / (1 - d) := div_le_div_of_nonneg_right hZ hδ.le
    _ = 1 / ((1 - ρ) ^ 4 * (1 - d)) := by rw [div_div]
    _ ≤ 1 / (1 - 5 * ρ) := one_div_le_one_div_of_le h5 hden
    _ < 17 / 16 := (div_lt_iff₀ h5).mpr (by linarith)

/-- The exact subtraction in the first ratio of (1). `C` is the convolution sum. -/
theorem first_ratio_subtraction {A N Q F D C M : ℝ} (hM : M ≠ 0)
    (hA : A = N + (F - D - C) / M) :
    A - Q - N = (F - Q * M - D - C) / M := by
  rw [hA]
  field_simp
  ring

/-- The first half of (10), using the composition estimates for `F`, `D`, and `C`. -/
theorem first_ratio_error_le {A N q Q F D C M v H d : ℝ}
    (hv : 0 < v) (hδ : 0 < 1 - d) (hM : v * (1 - d) ≤ M)
    (hA : A = N + (F - D - C) / M)
    (hF : |F - Q * M| ≤ Q * v * d)
    (hD : |D| ≤ v * (q / Q + d / q)) (hC : |C| ≤ v * (H / q)) :
    |A - Q - N| ≤ (Q * d + q / Q + d / q + H / q) / (1 - d) := by
  have hMpos : 0 < M := (mul_pos hv hδ).trans_le hM
  have hnum : |F - Q * M - D - C| ≤ v * (Q * d + q / Q + d / q + H / q) := calc
    _ ≤ |F - Q * M - D| + |C| := abs_sub_triangle _ _
    _ ≤ |F - Q * M| + |D| + |C| := add_le_add (abs_sub_triangle _ _) le_rfl
    _ ≤ _ := by linarith [add_le_add (add_le_add hF hD) hC]
  have hsum : 0 ≤ v * (Q * d + q / Q + d / q + H / q) :=
    (abs_nonneg _).trans hnum
  rw [first_ratio_subtraction hMpos.ne' hA, abs_div, abs_of_pos hMpos]
  calc
    _ ≤ (v * (Q * d + q / Q + d / q + H / q)) / M := div_le_div_of_nonneg_right hnum hMpos.le
    _ ≤ _ / (v * (1 - d)) := div_le_div_of_nonneg_left hsum (mul_pos hv hδ) hM
    _ = _ := by field_simp

/-- Equation (10), including its strict `9/40` bound. -/
theorem first_ratio_error_lt {A N q Q F D C M v H d : ℝ}
    (hq : 2 ≤ q) (hQ : 0 < Q) (hv : 0 < v) (hH : 0 ≤ H)
    (hcap : q * H ≤ 1 / 6) (hρ : q / Q ≤ 1 / 4096) (hd : d = q / Q * H)
    (hM : v * (1 - d) ≤ M) (hA : A = N + (F - D - C) / M)
    (hF : |F - Q * M| ≤ Q * v * d)
    (hD : |D| ≤ v * (q / Q + d / q)) (hC : |C| ≤ v * (H / q)) :
    |A - Q - N| < 9 / 40 := by
  obtain ⟨hHq, hdρ, hdq, hδ⟩ := small_mass_factors hq hQ hH hcap hρ hd
  have hQd : Q * d = q * H := by rw [hd]; field_simp
  have hInv : 1 / (1 - d) ≤ 65 / 64 := (div_le_iff₀ hδ).mpr (by linarith)
  calc
    _ ≤ (Q * d + q / Q + d / q + H / q) / (1 - d) := first_ratio_error_le hv hδ hM hA hF hD hC
    _ ≤ (1 / 6 + 1 / 24 + 2 / 4096) / (1 - d) :=
      div_le_div_of_nonneg_right (by rw [hQd]; linarith) hδ.le
    _ = (1 / 6 + 1 / 24 + 2 / 4096) * (1 / (1 - d)) := by ring
    _ ≤ (1 / 6 + 1 / 24 + 2 / 4096) * (65 / 64) := mul_le_mul_of_nonneg_left hInv (by norm_num)
    _ < _ := by norm_num

/-- The mass ratio expressed by the signed relative errors at the two ranks. -/
theorem second_ratio_subtraction {B Q Z Vm Vn Mm Mn em en : ℝ}
    (hv : Vm ≠ 0) (he : 1 + em ≠ 0) (hB : B = Mn / Mm)
    (hV : Vn = Q * Z * Vm) (hMm : Mm = Vm * (1 + em)) (hMn : Mn = Vn * (1 + en)) :
    B - Q * Z = Q * Z * (en - em) / (1 + em) := by
  rw [hB, hMn, hMm, hV]
  field_simp
  ring

/-- The second ratio compared to `Q Z` by its signed mass errors. -/
theorem second_ratio_zeta_error_le {B q Q Z Vm Vn Mm Mn em en Hm Hn d : ℝ}
    (hQ : 0 < Q) (hZ₀ : 0 ≤ Z) (hv : 0 < Vm) (hδ : 0 < 1 - d)
    (hd : d = q / Q * Hm) (hem : |em| ≤ d) (hen : |en| ≤ Hn / Q)
    (hB : B = Mn / Mm) (hV : Vn = Q * Z * Vm)
    (hMm : Mm = Vm * (1 + em)) (hMn : Mn = Vn * (1 + en)) :
    |B - Q * Z| ≤ (Z / (1 - d)) * (Hn + q * Hm) := by
  have he : 1 - d ≤ 1 + em := by have := (abs_le.mp hem).1; linarith
  have hep := hδ.trans_le he
  have hnum : |en - em| ≤ (Hn + q * Hm) / Q := calc
    _ ≤ |en| + |em| := abs_sub_triangle _ _
    _ ≤ Hn / Q + d := add_le_add hen hem
    _ = _ := by rw [hd]; ring
  have hprod : 0 ≤ Q * Z * ((Hn + q * Hm) / Q) :=
    mul_nonneg (by positivity) ((abs_nonneg _).trans hnum)
  calc
    |B - Q * Z| = Q * Z * |en - em| / (1 + em) := by
      rw [second_ratio_subtraction hv.ne' hep.ne' hB hV hMm hMn, abs_div, abs_mul,
        abs_of_nonneg (mul_nonneg hQ.le hZ₀), abs_of_pos hep]
    _ ≤ (Q * Z * ((Hn + q * Hm) / Q)) / (1 + em) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) hep.le
    _ ≤ (Q * Z * ((Hn + q * Hm) / Q)) / (1 - d) := div_le_div_of_nonneg_left hprod hδ he
    _ = _ := by field_simp

/-- Equation (11), with `hTaylor` bounding the ordinary Artin zeta remainder. -/
theorem second_ratio_error_lt {B N q Q Z Vm Vn Mm Mn em en Hm Hn d : ℝ}
    (hq : 2 ≤ q) (hQ : 0 < Q) (hv : 0 < Vm) (hHm : 0 ≤ Hm)
    (hcap : q * Hm ≤ 1 / 6) (hHn : Hn ≤ 1 / 32)
    (hρ : q / Q ≤ 1 / 4096) (hqρ : q ^ 2 / Q ≤ 1 / 2048)
    (hd : d = q / Q * Hm) (hem : |em| ≤ d) (hen : |en| ≤ Hn / Q)
    (hB : B = Mn / Mm) (hV : Vn = Q * Z * Vm)
    (hMm : Mm = Vm * (1 + em)) (hMn : Mn = Vn * (1 + en))
    (hZ₀ : 0 ≤ Z) (hZ : Z ≤ 1 / (1 - q / Q) ^ 4)
    (hTaylor : |Q * Z - Q - N| ≤ 20 * (q ^ 2 / Q)) : |B - Q - N| < 9 / 40 := by
  obtain ⟨_, hdρ, _, hδ⟩ := small_mass_factors hq hQ hHm hcap hρ hd
  have hZratio := zeta_over_lower_mass_lt hρ hdρ hZ
  have hsum : 0 ≤ Hn + q * Hm := by
    have hHn₀ := (le_div_iff₀ hQ).mp ((abs_nonneg _).trans hen)
    have : 0 ≤ Hn := by simpa only [zero_mul] using hHn₀
    positivity
  have hErr := second_ratio_zeta_error_le hQ hZ₀ hv hδ hd hem hen hB hV hMm hMn
  calc
    |B - Q - N| = |(B - Q * Z) + (Q * Z - Q - N)| := by congr 1; ring
    _ ≤ |B - Q * Z| + |Q * Z - Q - N| := abs_add_le _ _
    _ ≤ (Z / (1 - d)) * (Hn + q * Hm) + 20 * (q ^ 2 / Q) := add_le_add hErr hTaylor
    _ ≤ (17 / 16) * (Hn + q * Hm) + 20 * (q ^ 2 / Q) := by
      gcongr
    _ ≤ (17 / 16) * (1 / 6 + 1 / 32) + 20 / 2048 := by linarith
    _ < _ := by norm_num

/-- Substituting the two errors into the numerator coefficients of (1). -/
theorem coefficient_subtraction {A B Q N a b : ℝ}
    (ha : a = A - Q - 1) (hb : b = (Q - 1) * B + 2 * Q - (Q + 1) * A) :
    a = N - 1 + (A - Q - N) ∧
    b = -2 * N + (Q - 1) * (B - Q - N) - (Q + 1) * (A - Q - N) := by
  constructor
  · rw [ha]; ring
  · rw [hb]; ring

/-- The two ratio estimates imply both strict coefficient bounds. -/
theorem small_coefficients {A B q Q N a b : ℝ}
    (hq : 2 ≤ q) (hscale : 2048 * q ^ 2 ≤ Q) (hN₀ : 0 ≤ N) (hN : N ≤ 2 * (q + 1))
    (ha : a = A - Q - 1) (hb : b = (Q - 1) * B + 2 * Q - (Q + 1) * A)
    (hA : |A - Q - N| < 9 / 40) (hB : |B - Q - N| < 9 / 40) :
    |a| < Real.sqrt Q / 2 ∧ |b| < Q / 2 := by
  obtain ⟨hQ, hρ, _⟩ := field_ratios hq hscale
  obtain ⟨ha', hb'⟩ := coefficient_subtraction (N := N) ha hb
  have hq₀ : 0 ≤ q := by linarith
  have hq₂ : 2 * q ≤ q ^ 2 := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq)]
  have hQ₁ : 1 ≤ Q := by linarith
  have hs : 6 * q ≤ Real.sqrt Q := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg Q)).mp
    rw [Real.sq_sqrt hQ.le]
    nlinarith [sq_nonneg q]
  have hN₁ : |N - 1| ≤ 2 * q + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hQρ := (div_le_iff₀ hQ).mp hρ
  constructor
  · calc
      |a| = |N - 1 + (A - Q - N)| := by rw [ha']
      _ ≤ |N - 1| + |A - Q - N| := abs_add_le _ _
      _ < 3 * q := by linarith
      _ ≤ Real.sqrt Q / 2 := by linarith
  · calc
      |b| = |-2 * N + (Q - 1) * (B - Q - N) - (Q + 1) * (A - Q - N)| := by rw [hb']
      _ ≤ |-2 * N| + |(Q - 1) * (B - Q - N)| + |(Q + 1) * (A - Q - N)| :=
        (abs_sub_triangle _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = 2 * N + (Q - 1) * |B - Q - N| + (Q + 1) * |A - Q - N| := by
        rw [abs_of_nonpos (by linarith : -2 * N ≤ 0), abs_mul, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ Q - 1), abs_of_nonneg (by linarith : 0 ≤ Q + 1)]
        ring
      _ ≤ 2 * N + (Q - 1) * (9 / 40) + (Q + 1) * (9 / 40) := by gcongr
      _ ≤ 6 * q + (9 / 20) * Q := by linarith
      _ < Q / 2 := by linarith

/-- Assemble the uniform bounds from the short composition and Artin inequalities. -/
theorem uniform_coefficient_bounds {A B q Q N a b F D C Vm Vn Mm Mn em en Hm Hn d Z : ℝ}
    (hq : 2 ≤ q) (hscale : 2048 * q ^ 2 ≤ Q) (hN₀ : 0 ≤ N) (hN : N ≤ 2 * (q + 1))
    (hv : 0 < Vm) (hHm : 0 ≤ Hm) (hcap : q * Hm ≤ 1 / 6) (hHn : Hn ≤ 1 / 32)
    (hd : d = q / Q * Hm) (hem : |em| ≤ d) (hen : |en| ≤ Hn / Q)
    (hA : A = N + (F - D - C) / Mm) (hB : B = Mn / Mm) (hV : Vn = Q * Z * Vm)
    (hMm : Mm = Vm * (1 + em)) (hMn : Mn = Vn * (1 + en))
    (hF : |F - Q * Mm| ≤ Q * Vm * d)
    (hD : |D| ≤ Vm * (q / Q + d / q)) (hC : |C| ≤ Vm * (Hm / q))
    (hZ₀ : 0 ≤ Z) (hZ : Z ≤ 1 / (1 - q / Q) ^ 4)
    (hTaylor : |Q * Z - Q - N| ≤ 20 * (q ^ 2 / Q))
    (ha : a = A - Q - 1) (hb : b = (Q - 1) * B + 2 * Q - (Q + 1) * A) :
    |a| < Real.sqrt Q / 2 ∧ |b| < Q / 2 := by
  obtain ⟨hQ, hρ, hqρ⟩ := field_ratios hq hscale
  have hM : Vm * (1 - d) ≤ Mm := by
    rw [hMm]
    exact mul_le_mul_of_nonneg_left (by have := (abs_le.mp hem).1; linarith) hv.le
  exact small_coefficients hq hscale hN₀ hN ha hb
    (first_ratio_error_lt hq hQ hv hHm hcap hρ hd hM hA hF hD hC)
    (second_ratio_error_lt hq hQ hv hHm hcap hHn hρ hqρ hd hem hen hB hV hMm hMn hZ₀ hZ hTaylor)

/-- The ordinary genus-two zeta function, expressed by its reciprocal quartic. -/
noncomputable def artinZeta (q u v t : ℝ) : ℝ :=
  (1 + u * t + v * t ^ 2 + q * u * t ^ 3 + q ^ 2 * t ^ 4) / ((1 - t) * (1 - q * t))

/-- Remove the constant and linear terms of the ordinary zeta function exactly. -/
theorem artin_taylor_subtraction {q u v t : ℝ} (ht : 1 - t ≠ 0) (hqt : 1 - q * t ≠ 0) :
    artinZeta q u v t - (1 + (q + 1 + u) * t) =
      t ^ 2 * (v - q + (q + 1) * (q + 1 + u) - q * (q + 1) * t + q ^ 2 * t ^ 2) /
        ((1 - t) * (1 - q * t)) := by
  have hden : (1 - t) * (1 - q * t) ≠ 0 := mul_ne_zero ht hqt
  have hpoly : 1 + u * t + v * t ^ 2 + q * u * t ^ 3 + q ^ 2 * t ^ 4 =
      (1 + (q + 1 + u) * t) * ((1 - t) * (1 - q * t)) +
        t ^ 2 * (v - q + (q + 1) * (q + 1 + u) - q * (q + 1) * t + q ^ 2 * t ^ 2) := by ring
  unfold artinZeta
  rw [hpoly, add_div, mul_div_cancel_right₀ _ hden]
  ring

/-- The remainder used in (11) follows directly from the genus-two numerator. -/
theorem artin_remainder_abs_le {q Q u v : ℝ} (hq : 2 ≤ q) (hQ : 0 < Q)
    (hρ : q / Q ≤ 1 / 4096) (hN₀ : 0 ≤ q + 1 + u) (hN : q + 1 + u ≤ 2 * (q + 1))
    (hv₀ : -2 * q ≤ v) (hv : v ≤ 6 * q) :
    |Q * artinZeta q u v (1 / Q) - Q - (q + 1 + u)| ≤ 20 * (q ^ 2 / Q) := by
  let t : ℝ := 1 / Q
  let C : ℝ := v - q + (q + 1) * (q + 1 + u)
  have hq₀ : 0 ≤ q := by linarith
  have hq₁ : 0 ≤ q + 1 := by linarith
  have hq₂ : 2 * q ≤ q ^ 2 := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq)]
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have htq : t ≤ q * t := by nlinarith [mul_nonneg ht₀ (show 0 ≤ q - 1 by linarith)]
  have hqt : q * t ≤ 1 / 4096 := by dsimp [t]; rwa [mul_one_div]
  have ht₁ : t ≤ 1 := by linarith
  have hqt₁ : q * t ≤ 1 := by linarith
  have htpos : 0 < 1 - t := by linarith
  have hqtpos : 0 < 1 - q * t := by linarith
  have hden : 1 / 2 ≤ (1 - t) * (1 - q * t) := calc
    1 / 2 ≤ (3 / 4) * (3 / 4) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) htpos.le
  have hC : |C| ≤ 7 * q ^ 2 := by
    dsimp [C]
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg hq₁ hN₀]
    · nlinarith [mul_le_mul_of_nonneg_left hN hq₁]
  have hterm₁ : |q * (q + 1) * t| ≤ q ^ 2 := calc
    _ = (q + 1) * (q * t) := by rw [abs_of_nonneg (by positivity)]; ring
    _ ≤ (q + 1) * 1 := mul_le_mul_of_nonneg_left hqt₁ hq₁
    _ ≤ _ := by linarith
  have hterm₂ : |q ^ 2 * t ^ 2| ≤ q ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ ht₀ ht₁ 2
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg q)).trans_eq (by ring)
  have hnum : |C - q * (q + 1) * t + q ^ 2 * t ^ 2| ≤ 9 * q ^ 2 := calc
    _ ≤ |C - q * (q + 1) * t| + |q ^ 2 * t ^ 2| := abs_add_le _ _
    _ ≤ |C| + |q * (q + 1) * t| + |q ^ 2 * t ^ 2| := add_le_add (abs_sub_triangle _ _) le_rfl
    _ ≤ _ := by linarith
  have he : Q * artinZeta q u v t - Q - (q + 1 + u) =
      (C - q * (q + 1) * t + q ^ 2 * t ^ 2) / ((1 - t) * (1 - q * t)) / Q := calc
    _ = Q * (artinZeta q u v t - (1 + (q + 1 + u) * t)) := by dsimp [t]; field_simp; ring
    _ = Q * (t ^ 2 * (C - q * (q + 1) * t + q ^ 2 * t ^ 2) / ((1 - t) * (1 - q * t))) := by
      rw [artin_taylor_subtraction htpos.ne' hqtpos.ne']
    _ = (Q * t ^ 2) * (C - q * (q + 1) * t + q ^ 2 * t ^ 2) / ((1 - t) * (1 - q * t)) := by ring
    _ = _ := by
      have htQ : Q * t ^ 2 = 1 / Q := by dsimp [t]; field_simp [hQ.ne']
      rw [htQ]
      ring
  change |Q * artinZeta q u v t - Q - (q + 1 + u)| ≤ _
  rw [he, abs_div, abs_div, abs_of_pos hQ, abs_of_pos (mul_pos htpos hqtpos)]
  calc
    _ ≤ ((9 * q ^ 2) / ((1 - t) * (1 - q * t))) / Q := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity)) hQ.le
    _ ≤ ((9 * q ^ 2) / (1 / 2)) / Q := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden) hQ.le
    _ ≤ _ := by
      rw [show 20 * (q ^ 2 / Q) = 20 * q ^ 2 / Q by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg q]) hQ.le

/-- All the ordinary zeta inputs to the ratio estimates follow from its quartic. -/
theorem artin_evaluation_bounds {q Q u v : ℝ} (hq : 2 ≤ q) (hQ : 0 < Q)
    (hρ : q / Q ≤ 1 / 4096) (hN₀ : 0 ≤ q + 1 + u) (hN : q + 1 + u ≤ 2 * (q + 1))
    (hv₀ : -2 * q ≤ v) (hv : v ≤ 6 * q) :
    let Z := artinZeta q u v (1 / Q)
    0 ≤ Z ∧ Z ≤ 1 / (1 - q / Q) ^ 4 ∧
      |Q * Z - Q - (q + 1 + u)| ≤ 20 * (q ^ 2 / Q) := by
  let Z := artinZeta q u v (1 / Q)
  let N := q + 1 + u
  let ρ := q / Q
  have hr₀ : 0 ≤ ρ := by
    have hq₀ : 0 ≤ q := by linarith
    exact div_nonneg hq₀ hQ.le
  have hr : ρ ≤ 1 / 4096 := hρ
  have hrem : |Q * Z - Q - N| ≤ 20 * (q ^ 2 / Q) :=
    artin_remainder_abs_le hq hQ hρ hN₀ hN hv₀ hv
  have hrem' : |Z - 1 - N / Q| ≤ 20 * ρ ^ 2 := calc
    _ = |Q * Z - Q - N| / Q := by
      rw [show Q * Z - Q - N = Q * (Z - 1 - N / Q) by field_simp [hQ.ne'],
        abs_mul, abs_of_pos hQ]
      field_simp [hQ.ne']
    _ ≤ (20 * (q ^ 2 / Q)) / Q := div_le_div_of_nonneg_right hrem hQ.le
    _ = _ := by dsimp [ρ]; ring
  have hquad : 20 * ρ ^ 2 ≤ ρ := by
    nlinarith [mul_nonneg hr₀ (show 0 ≤ 1 - 20 * ρ by linarith)]
  have hNlo : 0 ≤ N / Q := div_nonneg hN₀ hQ.le
  have hNhi : N / Q ≤ 3 * ρ := calc
    _ ≤ (3 * q) / Q := div_le_div_of_nonneg_right (by dsimp [N]; linarith) hQ.le
    _ = _ := by dsimp [ρ]; ring
  have hz₀ : 0 ≤ Z := by linarith [(abs_le.mp hrem').1]
  have hz : Z ≤ 1 + 4 * ρ := by linarith [(abs_le.mp hrem').2]
  have hrpos : 0 < 1 - ρ := by linarith
  have hrInv : 1 + ρ ≤ 1 / (1 - ρ) := (le_div_iff₀ hrpos).mpr (by nlinarith [sq_nonneg ρ])
  refine ⟨hz₀, ?_, hrem⟩
  calc
    Z ≤ 1 + 4 * ρ := hz
    _ ≤ (1 + ρ) ^ 4 := by nlinarith [sq_nonneg ρ, pow_nonneg hr₀ 3, pow_nonneg hr₀ 4]
    _ ≤ (1 / (1 - ρ)) ^ 4 := pow_le_pow_left₀ (by linarith) hrInv 4
    _ = _ := by rw [div_pow, one_pow]

/-- The uniform estimates with the ordinary zeta inputs discharged algebraically. -/
theorem uniform_coefficient_bounds_from_artin {A B q Q u v a b F D C Vm Vn Mm Mn em en Hm Hn d : ℝ}
    (hq : 2 ≤ q) (hscale : 2048 * q ^ 2 ≤ Q)
    (hN₀ : 0 ≤ q + 1 + u) (hN : q + 1 + u ≤ 2 * (q + 1)) (hv₀ : -2 * q ≤ v) (hv₁ : v ≤ 6 * q)
    (hv : 0 < Vm) (hHm : 0 ≤ Hm) (hcap : q * Hm ≤ 1 / 6) (hHn : Hn ≤ 1 / 32)
    (hd : d = q / Q * Hm) (hem : |em| ≤ d) (hen : |en| ≤ Hn / Q)
    (hA : A = q + 1 + u + (F - D - C) / Mm) (hB : B = Mn / Mm)
    (hV : Vn = Q * artinZeta q u v (1 / Q) * Vm)
    (hMm : Mm = Vm * (1 + em)) (hMn : Mn = Vn * (1 + en))
    (hF : |F - Q * Mm| ≤ Q * Vm * d)
    (hD : |D| ≤ Vm * (q / Q + d / q)) (hC : |C| ≤ Vm * (Hm / q))
    (ha : a = A - Q - 1) (hb : b = (Q - 1) * B + 2 * Q - (Q + 1) * A) :
    |a| < Real.sqrt Q / 2 ∧ |b| < Q / 2 := by
  obtain ⟨hQ, hρ, _⟩ := field_ratios hq hscale
  obtain ⟨hZ₀, hZ, hTaylor⟩ := artin_evaluation_bounds hq hQ hρ hN₀ hN hv₀ hv₁
  exact uniform_coefficient_bounds hq hscale hN₀ hN hv hHm hcap hHn hd hem hen
    hA hB hV hMm hMn hF hD hC hZ₀ hZ hTaylor ha hb

end WengGenusTwo.RatioBounds
