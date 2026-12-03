module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weng's genus-two nonabelian Riemann hypothesis

The reciprocal quartic is reduced to a real quadratic to prove the circle
criterion. The geometric theorem is stated in `QuarticExtraction`.
-/

@[expose] public section

namespace WengGenusTwo

/-- The reciprocal quartic with constant coefficient one, evaluated at `T`. -/
def numerator {K : Type*} [CommRing K] (Q a b T : K) : K :=
  1 + a * T + b * T ^ 2 + a * Q * T ^ 3 + Q ^ 2 * T ^ 4

/-- The four nonnegative margins in the finite check, in the checker's order. -/
def CircleMargins {K : Type*} [CommRing K] [LE K] (Q a b : K) : Prop :=
  0 ≤ a ^ 2 - 4 * (b - 2 * Q) ∧
  0 ≤ 16 * Q - a ^ 2 ∧
  0 ≤ b + 2 * Q ∧
  0 ≤ (b + 2 * Q) ^ 2 - Q * (2 * a) ^ 2

/-- Every zero of the normalized numerator has modulus `1 / sqrt Q`.
This includes boundary and repeated roots. -/
def AllRootsOnCircle (Q a b : ℝ) : Prop :=
  ∀ T : ℂ, numerator (Q : ℂ) (a : ℂ) (b : ℂ) T = 0 → ‖T‖ = (Real.sqrt Q)⁻¹

theorem real_pair_iff_margins {Q a b : ℝ} (hQ : 0 < Q) :
    CircleMargins Q a b ↔
      ∃ x y : ℝ, x + y = -a ∧ x * y = b - 2 * Q ∧
        -(2 * Real.sqrt Q) ≤ x ∧ x ≤ y ∧ y ≤ 2 * Real.sqrt Q := by
  let s := Real.sqrt Q
  have hs : 0 ≤ s := Real.sqrt_nonneg Q
  have hss : s ^ 2 = Q := Real.sq_sqrt hQ.le
  have hE : (2 * s * a) ^ 2 = Q * (2 * a) ^ 2 := by
    calc
      _ = s ^ 2 * (2 * a) ^ 2 := by ring
      _ = _ := by rw [hss]
  have hcenter : 0 ≤ 16 * Q - a ^ 2 ↔ |a| ≤ 4 * s := by
    have ha : 0 ≤ |a| := abs_nonneg a
    rw [← sq_le_sq₀ ha (by positivity : 0 ≤ 4 * s), sq_abs]
    constructor <;> intro h <;> nlinarith
  have hends : (0 ≤ b + 2 * Q ∧ 0 ≤ (b + 2 * Q) ^ 2 - Q * (2 * a) ^ 2) ↔
      |2 * s * a| ≤ b + 2 * Q := by
    constructor
    · rintro ⟨h₁, h₂⟩
      apply (sq_le_sq₀ (abs_nonneg _) h₁).mp
      rw [sq_abs, hE]
      linarith
    · intro h
      have h₁ := (abs_nonneg (2 * s * a)).trans h
      have h₂ := (sq_le_sq₀ (abs_nonneg _) h₁).mpr h
      rw [sq_abs, hE] at h₂
      exact ⟨h₁, sub_nonneg.mpr h₂⟩
  change _ ↔ ∃ x y : ℝ, x + y = -a ∧ x * y = b - 2 * Q ∧
    -(2 * s) ≤ x ∧ x ≤ y ∧ y ≤ 2 * s
  constructor
  · rintro ⟨hd, hc, hl, hp⟩
    let d := a ^ 2 - 4 * (b - 2 * Q)
    let u := Real.sqrt d
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have huu : u ^ 2 = a ^ 2 - 4 * (b - 2 * Q) := Real.sq_sqrt hd
    have ⟨hcl, hcr⟩ := abs_le.mp (hcenter.mp hc)
    have ⟨hel, her⟩ := abs_le.mp (hends.mp ⟨hl, hp⟩)
    have hleft : u ≤ 4 * s - a := by
      apply (sq_le_sq₀ hu (by linarith)).mp
      calc
        u ^ 2 = (4 * s - a) ^ 2 - 4 * (b + 2 * Q - 2 * s * a) := by
          rw [huu]
          nlinarith
        _ ≤ (4 * s - a) ^ 2 := by linarith
    have hright : u ≤ 4 * s + a := by
      apply (sq_le_sq₀ hu (by linarith)).mp
      calc
        u ^ 2 = (4 * s + a) ^ 2 - 4 * (b + 2 * Q + 2 * s * a) := by
          rw [huu]
          nlinarith
        _ ≤ (4 * s + a) ^ 2 := by linarith
    refine ⟨(-a - u) / 2, (-a + u) / 2, by ring, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · linarith
    · linarith
  · rintro ⟨x, y, ha, hb, hxl, hxy, hyr⟩
    have hdisc : 0 ≤ a ^ 2 - 4 * (b - 2 * Q) := by
      rw [← hb, ← neg_eq_iff_eq_neg.mpr ha]
      nlinarith [sq_nonneg (x - y)]
    have hc : |a| ≤ 4 * s := by
      apply abs_le.mpr
      constructor <;> linarith
    have ha' : a = -x - y := by linarith
    have hbl : 0 ≤ b + 2 * Q - 2 * s * a := by
      rw [ha']
      nlinarith [mul_nonneg (show 0 ≤ 2 * s + x by linarith)
        (show 0 ≤ 2 * s + y by linarith)]
    have hbr : 0 ≤ b + 2 * Q + 2 * s * a := by
      rw [ha']
      nlinarith [mul_nonneg (show 0 ≤ 2 * s - x by linarith)
        (show 0 ≤ 2 * s - y by linarith)]
    have ⟨hl, hp⟩ := hends.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact ⟨hdisc, hcenter.mpr hc, hl, hp⟩

private lemma quartic_factor {Q a b x y : ℝ} (ha : x + y = -a)
    (hb : x * y = b - 2 * Q) (T : ℂ) :
    numerator (Q : ℂ) (a : ℂ) (b : ℂ) T =
      ((Q : ℂ) * T ^ 2 - (x : ℂ) * T + 1) *
      ((Q : ℂ) * T ^ 2 - (y : ℂ) * T + 1) := by
  have ha' : (x : ℂ) + (y : ℂ) = -(a : ℂ) := by exact_mod_cast ha
  have hb' : (x : ℂ) * (y : ℂ) = (b : ℂ) - 2 * (Q : ℂ) := by exact_mod_cast hb
  unfold numerator
  linear_combination (T + (Q : ℂ) * T ^ 3) * ha' - T ^ 2 * hb'

private lemma quadratic_circle {Q z : ℝ} (hQ : 0 < Q)
    (hz : |z| ≤ 2 * Real.sqrt Q) {T : ℂ}
    (hT : (Q : ℂ) * T ^ 2 - (z : ℂ) * T + 1 = 0) :
    ‖T‖ = (Real.sqrt Q)⁻¹ := by
  have hs := Real.sq_sqrt hQ.le
  have hz' := (sq_le_sq₀ (abs_nonneg z) (by positivity : 0 ≤ 2 * Real.sqrt Q)).mpr hz
  rw [sq_abs] at hz'
  let v := Real.sqrt (4 * Q - z ^ 2)
  have hv : v ^ 2 = 4 * Q - z ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv' : (v : ℂ) ^ 2 = 4 * (Q : ℂ) - (z : ℂ) ^ 2 := by exact_mod_cast hv
  have h : (2 * (Q : ℂ) * T - z - (v : ℂ) * Complex.I) *
      (2 * (Q : ℂ) * T - z + (v : ℂ) * Complex.I) = 0 := by
    linear_combination 4 * (Q : ℂ) * hT + hv' +
      (v : ℂ) ^ 2 * (-Complex.I_sq)
  have hnormSq : ∀ w : ℝ, w ^ 2 = 4 * Q - z ^ 2 →
      ‖(z : ℂ) + (w : ℂ) * Complex.I‖ = 2 * Real.sqrt Q := by
    intro w hw
    apply le_antisymm <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;>
      rw [Complex.sq_norm, Complex.normSq_apply] <;>
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hnormT (w : ℝ) (hw : w ^ 2 = 4 * Q - z ^ 2)
      (hwT : (2 * (Q : ℂ)) * T = (z : ℂ) + (w : ℂ) * Complex.I) :
      ‖T‖ = (Real.sqrt Q)⁻¹ := by
    have hmul := congrArg norm hwT
    rw [Complex.norm_mul, hnormSq w hw] at hmul
    have hc : ‖(2 * (Q : ℂ))‖ = 2 * Q := by
      exact_mod_cast Real.norm_of_nonneg (show 0 ≤ 2 * Q by positivity)
    rw [hc] at hmul
    rw [← one_div, eq_div_iff (Real.sqrt_pos.2 hQ).ne']
    apply (mul_right_cancel₀ (show (2 : ℝ) * Real.sqrt Q ≠ 0 by positivity))
    calc
      ‖T‖ * Real.sqrt Q * (2 * Real.sqrt Q) = (2 * Q) * ‖T‖ := by
        linear_combination (2 * ‖T‖) * hs
      _ = 1 * (2 * Real.sqrt Q) := by simpa only [one_mul] using hmul
  rcases mul_eq_zero.mp h with h | h
  · exact hnormT v hv (by linear_combination h)
  · exact hnormT (-v) (by simpa using hv) (by push_cast; linear_combination h)

/-- Construct a complex square root using real square roots of the two
nonnegative half sums. Only quadratic root existence is needed here. -/
private lemma complex_exists_square (z : ℂ) : ∃ u : ℂ, u ^ 2 = z := by
  have ⟨hl, hr⟩ := abs_le.mp (Complex.abs_re_le_norm z)
  let x := Real.sqrt ((‖z‖ + z.re) / 2)
  let y := Real.sqrt ((‖z‖ - z.re) / 2)
  have hx : x ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.sq_norm_sub_sq_re z
  have hs : (2 * x * y) ^ 2 = |z.im| ^ 2 := by
    rw [sq_abs]
    calc
      _ = 4 * x ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [hx, hy]; nlinarith
  have hn : 0 ≤ 2 * x * y :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hi : 2 * x * y = |z.im| :=
    le_antisymm ((sq_le_sq₀ hn (abs_nonneg _)).mp hs.le)
      ((sq_le_sq₀ (abs_nonneg _) hn).mp hs.ge)
  by_cases h : 0 ≤ z.im
  · refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩ <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im]
    · nlinarith
    · rw [abs_of_nonneg h] at hi
      nlinarith
  · refine ⟨⟨x, -y⟩, Complex.ext ?_ ?_⟩ <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im]
    · nlinarith
    · rw [abs_of_nonpos (le_of_not_ge h)] at hi
      nlinarith

/-- A zero of the reduced quadratic lifts to a zero of the original quartic. -/
private lemma lift_reduced {Q a b : ℝ} (hQ : 0 < Q) {Z : ℂ}
    (hZ : Z ^ 2 + (a : ℂ) * Z + (b : ℂ) - 2 * (Q : ℂ) = 0) :
    ∃ T : ℂ, numerator (Q : ℂ) (a : ℂ) (b : ℂ) T = 0 ∧
      Z = T⁻¹ + (Q : ℂ) * T := by
  obtain ⟨u, hu⟩ := complex_exists_square (Z ^ 2 - 4 * (Q : ℂ))
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  let T := (Z + u) / (2 * (Q : ℂ))
  have hT : (Q : ℂ) * T ^ 2 - Z * T + 1 = 0 := by
    dsimp [T]
    field_simp
    linear_combination hu
  have hn : T ≠ 0 := by
    intro h
    norm_num [h] at hT
  have he : Z = T⁻¹ + (Q : ℂ) * T := by
    field_simp
    linear_combination -hT
  refine ⟨T, ?_, he⟩
  unfold numerator
  rw [he] at hZ
  field_simp at hZ
  linear_combination hZ

private lemma reduced_real_interval {Q : ℝ} (hQ : 0 < Q) {T : ℂ}
    (hT : ‖T‖ = (Real.sqrt Q)⁻¹) :
    ∃ x : ℝ, T⁻¹ + (Q : ℂ) * T = (x : ℂ) ∧ |x| ≤ 2 * Real.sqrt Q := by
  have hs := Real.sq_sqrt hQ.le
  have hn : (Real.sqrt Q) ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hns : (Complex.normSq T)⁻¹ = Q := by
    rw [← Complex.sq_norm, hT, inv_pow, inv_inv, hs]
  have he : T⁻¹ = (Q : ℂ) * (starRingEnd ℂ) T := by
    simp [Complex.inv_def, hns, mul_comm]
  refine ⟨2 * Q * T.re, ?_, ?_⟩
  · rw [he]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re]
      ring
    · simp [Complex.add_im, Complex.mul_im]
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Q by positivity)]
    calc
      (2 * Q) * |T.re| ≤ (2 * Q) * ‖T‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm T) (by positivity)
      _ = 2 * Real.sqrt Q := by
        rw [hT]
        field_simp
        nlinarith

theorem circleMargins_iff_allRootsOnCircle {Q a b : ℝ} (hQ : 0 < Q) :
    CircleMargins Q a b ↔ AllRootsOnCircle Q a b := by
  constructor
  · intro hm T hT
    obtain ⟨x, y, ha, hb, hxl, hxy, hyr⟩ := (real_pair_iff_margins hQ).mp hm
    rw [quartic_factor ha hb] at hT
    rcases mul_eq_zero.mp hT with hx | hy
    · exact quadratic_circle hQ (abs_le.mpr ⟨hxl, hxy.trans hyr⟩) hx
    · exact quadratic_circle hQ (abs_le.mpr ⟨hxl.trans hxy, hyr⟩) hy
  · intro h
    let d : ℂ := (a : ℂ) ^ 2 - 4 * ((b : ℂ) - 2 * (Q : ℂ))
    obtain ⟨u, hu⟩ := complex_exists_square d
    let Z₁ : ℂ := (-(a : ℂ) - u) / 2
    let Z₂ : ℂ := (-(a : ℂ) + u) / 2
    have hr₁ : Z₁ ^ 2 + (a : ℂ) * Z₁ + (b : ℂ) - 2 * (Q : ℂ) = 0 := by
      dsimp [Z₁, d] at *
      linear_combination hu / 4
    have hr₂ : Z₂ ^ 2 + (a : ℂ) * Z₂ + (b : ℂ) - 2 * (Q : ℂ) = 0 := by
      dsimp [Z₂, d] at *
      linear_combination hu / 4
    obtain ⟨T₁, hT₁, he₁⟩ := lift_reduced hQ hr₁
    obtain ⟨T₂, hT₂, he₂⟩ := lift_reduced hQ hr₂
    obtain ⟨x, hx, hxb⟩ := reduced_real_interval hQ (h T₁ hT₁)
    obtain ⟨y, hy, hyb⟩ := reduced_real_interval hQ (h T₂ hT₂)
    have hzx : Z₁ = (x : ℂ) := he₁.trans hx
    have hzy : Z₂ = (y : ℂ) := he₂.trans hy
    have hsum : x + y = -a := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hzx, ← hzy]
      dsimp [Z₁, Z₂]
      ring
    have hprod : x * y = b - 2 * Q := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hzx, ← hzy]
      dsimp [Z₁, Z₂, d] at *
      linear_combination -hu / 4
    apply (real_pair_iff_margins hQ).mpr
    rcases le_total x y with hxy | hyx
    · exact ⟨x, y, hsum, hprod, (abs_le.mp hxb).1, hxy, (abs_le.mp hyb).2⟩
    · exact ⟨y, x, by rwa [add_comm], by rwa [mul_comm],
        (abs_le.mp hyb).1, hyx, (abs_le.mp hxb).2⟩

/-- The uniform coefficient estimates imply the same four rational sign conditions. -/
theorem circleMargins_of_small_coefficients {Q a b : ℝ} (hQ : 0 < Q)
    (ha : |a| < Real.sqrt Q / 2) (hb : |b| < Q / 2) :
    CircleMargins Q a b := by
  have ⟨hbl, hbr⟩ := abs_lt.mp hb
  have hs := Real.sq_sqrt hQ.le
  have hspos := Real.sqrt_pos.2 hQ
  have ha' := (sq_le_sq₀ (abs_nonneg a) (by positivity : 0 ≤ Real.sqrt Q / 2)).mpr ha.le
  rw [sq_abs] at ha'
  have h₁ : 0 ≤ a ^ 2 - 4 * (b - 2 * Q) := by nlinarith [sq_nonneg a]
  have h₂ : 0 ≤ 16 * Q - a ^ 2 := by nlinarith
  have h₃ : 0 ≤ b + 2 * Q := by linarith
  have h₄ : (2 * Real.sqrt Q) * |a| ≤ b + 2 * Q := by
    have hmul := mul_le_mul_of_nonneg_left ha.le (by positivity : 0 ≤ 2 * Real.sqrt Q)
    nlinarith
  have h₅ := (sq_le_sq₀ (by positivity) h₃).mpr h₄
  rw [mul_pow, sq_abs] at h₅
  refine ⟨h₁, h₂, h₃, sub_nonneg.mpr ?_⟩
  calc
    Q * (2 * a) ^ 2 = (2 * Real.sqrt Q) ^ 2 * a ^ 2 := by
      rw [mul_pow (2 : ℝ) (Real.sqrt Q), hs]
      ring
    _ ≤ (b + 2 * Q) ^ 2 := h₅

/-- The exact criterion for the rational coefficients emitted by the finite checker. -/
theorem rationalCircleMargins_iff_allRootsOnCircle {Q a b : ℚ} (hQ : 0 < Q) :
    CircleMargins Q a b ↔ AllRootsOnCircle (Q : ℝ) (a : ℝ) (b : ℝ) := by
  rw [← circleMargins_iff_allRootsOnCircle (by exact_mod_cast hQ)]
  unfold CircleMargins
  norm_cast

end WengGenusTwo
