import Planar.Line
import Planar.Impact

/-!
# Force integrals on free lines (§2.2)

`self_bounds` and `cross_bounds` give (3) and (4) for a scalar force dominated
in absolute value by the indicated power of the source length. Use the power
itself for the displayed integrals in §2.2, or the absolute value of a signed
force for bounds without cancellation. The initial length allowance is
`B * L` with arbitrary `B > 0`. Taking `B = 1` leaves only constants in `α`.
The time of closest approach may be negative, incorporating any time shift.

In the notation of (1), `Ray.a` is the magnitude of the angular momentum
and `F` is written out as `L ^ (1 - α)`. The bounds hold for every positive
`L` and every `s ≥ 0`. The normalized forms `self_power` and `cross_power`
have constants `K α` for (3) and `2 * K α` for (4). For initial lengths
bounded by `B * L`, the extra factors in the general results are
`B ^ (1 - α)` and `B * B ^ (1 - α)`, respectively for self and cross terms.
-/

set_option autoImplicit false

noncomputable section
namespace Planar.Deflection

open MeasureTheory Set

/-- Data for a free line with positive impact parameter and speed. -/
structure Ray where
  d : ℝ
  g : ℝ
  t₀ : ℝ
  hd : 0 < d
  hg : 0 < g

def Ray.len (e : Ray) (t : ℝ) : ℝ := Line.length e.d e.g e.t₀ t
def Ray.a (e : Ray) : ℝ := e.d * e.g
def Ray.force (e : Ray) (α t : ℝ) : ℝ := e.len t ^ (-1 - α)

/-- Match the free lines of §2.2 in planar coordinates. Take `g = |v|`,
`d = |x ∧ v| / g` and subtract the restart time `τ` from the time of closest
approach. Neither the sign of `τ` nor that of the resulting `t₀` matters. -/
theorem Ray.len_eq (e : Ray) (x y vx vy τ : ℝ)
    (speed : e.g ^ 2 = vx ^ 2 + vy ^ 2)
    (impact : e.d = |x * vy - y * vx| / e.g)
    (closest : e.t₀ = -(x * vx + y * vy) / e.g ^ 2 - τ) (t : ℝ) :
    e.len t = Real.sqrt ((x + (τ + t) * vx) ^ 2 + (y + (τ + t) * vy) ^ 2) := by
  have hg := e.hg
  unfold Ray.len Line.length
  congr 1
  rw [impact, div_pow, sq_abs, closest]
  field_simp
  rw [speed]
  ring

theorem Ray.d_le (e : Ray) (t : ℝ) : e.d ≤ e.len t :=
  Line.le_length _ _ _ _

theorem Ray.pos (e : Ray) (t : ℝ) : 0 < e.len t := e.hd.trans_le (e.d_le t)

theorem Ray.a_pos (e : Ray) : 0 < e.a := mul_pos e.hd e.hg

theorem Ray.longitudinal (e : Ray) (t : ℝ) : |(t - e.t₀) * e.g| ≤ e.len t := by
  rw [← Real.sqrt_sq_eq_abs, mul_pow, mul_comm ((t - e.t₀) ^ 2)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem Ray.travel (e : Ray) (s t : ℝ) : (s - t) * e.g ≤ e.len s + e.len t := by
  have hs := (le_abs_self _).trans (e.longitudinal s)
  have ht := (neg_le_abs _).trans (e.longitudinal t)
  linarith only [hs, ht]

theorem Ray.integrable (f : Ray) (α s : ℝ) :
    IntervalIntegrable (f.force α) volume 0 s :=
  Line.intervalIntegrable_length_rpow f.hd _ _ _ _ _

theorem Ray.force_nonneg (f : Ray) (α t : ℝ) : 0 ≤ f.force α t :=
  Real.rpow_nonneg (f.pos t).le _

variable {α s L A B : ℝ}

/-- A common upper bound for the constants of both line integrals. -/
def K (α : ℝ) : ℝ := 2 * (1 + 1 / α) + 2 / (1 - α)

private theorem constants (ha : 0 < α) (ha' : α < 1) :
    0 < K α ∧ 2 * (1 + 1 / α) ≤ K α ∧ 2 / (1 - α) ≤ K α := by
  have : 0 < 1 - α := sub_pos.mpr ha'
  unfold K
  exact ⟨by positivity, le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_left (by positivity)⟩

variable {u : ℝ → ℝ} {e f : Ray}

/-- First step of (3), independent of both the launch scale and the target. -/
theorem impulse_le (ha : 0 < α) (hs : 0 ≤ s)
    (hu : IntervalIntegrable u volume 0 s) (h : ∀ t ∈ Icc 0 s, |u t| ≤ f.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ 2 * (1 + 1 / α) * (f.d ^ (-α) / f.g) := by
  refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
  refine (intervalIntegral.integral_mono_on hs hu.abs (f.integrable α s) h).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← mul_div_assoc]
  exact Line.integral_neg_one_sub_le f.hd f.hg ha f.t₀ 0 s

/-- Second step of (3) with a general upper bound on the initial length. -/
theorem scale_le (ha' : α < 1) (hf : f.len 0 ≤ L) :
    f.d ^ (-α) / f.g ≤ L ^ (1 - α) / f.a := by
  have hd := f.hd
  have hg := f.hg
  have hpow := Real.rpow_le_rpow hd.le ((f.d_le 0).trans hf) (sub_nonneg.mpr ha'.le)
  rw [Real.rpow_sub hd, Real.rpow_one] at hpow
  rw [Real.rpow_neg hd.le, Ray.a]
  field_simp
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos hd α), mul_comm] at hpow

theorem weighted_integrable (hu : IntervalIntegrable u volume 0 s) :
    IntervalIntegrable (fun t => (s - t) * u t) volume 0 s :=
  hu.continuousOn_mul (continuous_const.sub continuous_id).continuousOn

/-- The crude time bound, used only for distinct labels. -/
theorem moment_le (hs : 0 ≤ s) (hu : IntervalIntegrable u volume 0 s)
    (h : ∀ t ∈ Icc 0 s, |u t| ≤ f.force α t) :
    |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤ s * ∫ t in (0 : ℝ)..s, f.force α t := by
  refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hs (weighted_integrable hu).abs
    ((f.integrable α s).const_mul s) ?_
  intro t ht
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact mul_le_mul (sub_le_self s ht.1) (h t ht) (abs_nonneg _) hs

/-- For a self interaction, integrate the longitudinal triangle inequality
before using (1). The extra length factor softens the singularity by one power. -/
theorem self_moment_le (hs : 0 ≤ s) (hu : IntervalIntegrable u volume 0 s)
    (h : ∀ t ∈ Icc 0 s, |u t| ≤ e.force α t) :
    e.g * |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤
      e.len s * (∫ t in (0 : ℝ)..s, e.force α t) +
      ∫ t in (0 : ℝ)..s, e.len t ^ (-α) := by
  have hi : IntervalIntegrable (fun t => e.len t ^ (-α)) volume 0 s :=
    Line.intervalIntegrable_length_rpow e.hd _ _ _ _ _
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hs)
    e.hg.le).trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((e.integrable α s).const_mul (e.len s)) hi]
  refine intervalIntegral.integral_mono_on hs ((weighted_integrable hu).abs.const_mul e.g)
    (((e.integrable α s).const_mul (e.len s)).add hi) ?_
  intro t ht
  have ht' := sub_nonneg.mpr ht.2
  rw [abs_mul, abs_of_nonneg ht', ← mul_assoc, mul_comm e.g]
  calc
    _ ≤ (e.len s + e.len t) * e.force α t :=
      mul_le_mul (e.travel s t) (h t ht) (abs_nonneg _)
        (add_nonneg (e.pos s).le (e.pos t).le)
    _ = _ := by
      rw [add_mul]
      congr 1
      unfold Ray.force
      rw [show -1 - α = -α - 1 by ring, Real.rpow_sub (e.pos t), Real.rpow_one,
        mul_div_cancel₀ _ (e.pos t).ne']

private theorem kernel_impulse (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hf : f.len 0 ≤ L) :
    (∫ t in (0 : ℝ)..s, f.force α t) ≤ K α * (L ^ (1 - α) / f.a) := by
  refine (le_abs_self _).trans ((impulse_le (f := f) ha hs (f.integrable α s) ?_).trans ?_)
  · exact fun t _ => (abs_of_nonneg (f.force_nonneg α t)).le
  · have hd := f.hd
    have hg := f.hg
    exact mul_le_mul (constants ha ha').2.1 (scale_le ha' hf) (by positivity)
      (constants ha ha').1.le

/-- Combine the first two steps of (3) with the common constant. -/
theorem dominated_impulse (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hf : f.len 0 ≤ L) (hu : IntervalIntegrable u volume 0 s)
    (h : ∀ t ∈ Icc 0 s, |u t| ≤ f.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ K α * (L ^ (1 - α) / f.a) :=
  (intervalIntegral.abs_integral_le_integral_abs hs).trans
    ((intervalIntegral.integral_mono_on hs hu.abs (f.integrable α s) h).trans
      (kernel_impulse ha ha' hs hf))

/-- The self-interaction estimate immediately before applying (1). -/
theorem self_scaled (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (he : e.len 0 ≤ L) (hu : IntervalIntegrable u volume 0 s)
    (h : ∀ t ∈ Icc 0 s, |u t| ≤ e.force α t) :
    e.g ^ 2 * |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤
      K α * (L ^ (1 - α) * e.len s / e.d + (max L (e.len s)) ^ (1 - α)) := by
  have hd := e.hd
  have hg := e.hg
  have hR := (e.pos s).trans_le (le_max_right L _)
  have weak : (∫ t in (0 : ℝ)..s, e.len t ^ (-α)) ≤
      K α * (max L (e.len s)) ^ (1 - α) / e.g := by
    refine (le_abs_self _).trans ?_
    refine (Line.integral_neg_le e.hd e.hg ha ha' (t₀ := e.t₀) (a := 0) (b := s)
      (he.trans (le_max_left _ _)) (le_max_right _ _)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (constants ha ha').2.2 (by positivity)) hg.le
  rw [sq, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (self_moment_le hs hu h) hg.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (kernel_impulse ha ha' hs he) (e.pos s).le) weak) hg.le).trans ?_
  unfold Ray.a
  exact le_of_eq (by field_simp)

/-- Same label with initial length at most `L`. -/
theorem self_normalized (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (he : e.len 0 ≤ L)
    (gap : A * L ^ (1 - α) < e.d * min 1 (e.g ^ 2))
    (hu : IntervalIntegrable u volume 0 s) (h : ∀ t ∈ Icc 0 s, |u t| ≤ e.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ K α * (e.g / A) ∧
    |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤ K α * (2 * e.len s / A) := by
  have hk := (constants ha ha').1
  have hg := e.hg
  have hd := e.hd
  constructor
  · refine (dominated_impulse ha ha' hs he hu h).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
    have fast := (Impact.split_gap hA (by positivity) gap).2
    unfold Ray.a
    field_simp
    linarith only [fast]
  · rw [mul_comm (K α), ← div_le_iff₀ hk]
    apply Impact.self_displacement hL hA (le_min ((e.d_le 0).trans he) (e.d_le s)) ha rfl gap
    rw [← mul_div_assoc, div_le_iff₀ hk, mul_comm _ (K α)]
    exact self_scaled ha ha' hs he hu h

/-- Distinct labels with both initial lengths at most `L`. -/
theorem cross_normalized (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (he : e.len 0 ≤ L) (hf : f.len 0 ≤ L)
    (cross : A * L * L ^ (1 - α) < e.a * f.a)
    (hu : IntervalIntegrable u volume 0 s) (h : ∀ t ∈ Icc 0 s, |u t| ≤ f.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ K α * (e.g / A) ∧
    |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤ K α * (2 * e.len s / A) := by
  have hk := (constants ha ha').1
  have ht : s * e.g ≤ L + e.len s := by linarith only [e.travel s 0, he]
  obtain ⟨hi, hw⟩ := Impact.impulse hL (by positivity) hA e.hd rfl f.a_pos
    (le_min ((e.d_le 0).trans he) (e.d_le s)) ht cross
  refine ⟨(dominated_impulse ha ha' hs hf hu h).trans (mul_le_mul_of_nonneg_left hi hk.le), ?_⟩
  refine (moment_le hs hu h).trans ?_
  refine (mul_le_mul_of_nonneg_left (kernel_impulse ha ha' hs hf) hs).trans ?_
  rw [mul_left_comm, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw hk.le

/-- Same label, with the initial length constant from §2.2 shown explicitly.
The gap uses the original scale `F = L^(1-α)`. No cross test is needed. -/
theorem self_bounds (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (hB : 0 < B) (he : e.len 0 ≤ B * L)
    (gap : A * L ^ (1 - α) < e.d * min 1 (e.g ^ 2))
    (hu : IntervalIntegrable u volume 0 s) (h : ∀ t ∈ Icc 0 s, |u t| ≤ e.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ K α * B ^ (1 - α) * (e.g / A) ∧
    |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤ K α * B ^ (1 - α) * (2 * e.len s / A) := by
  have gap' : A / B ^ (1 - α) * (B * L) ^ (1 - α) < e.d * min 1 (e.g ^ 2) := by
    rw [Real.mul_rpow hB.le hL.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB _).ne']
    exact gap
  obtain ⟨hi, hw⟩ := self_normalized ha ha' hs (mul_pos hB hL) (by positivity) he gap' hu h
  exact ⟨hi.trans_eq (by rw [div_div_eq_mul_div]; ring),
    hw.trans_eq (by rw [div_div_eq_mul_div]; ring)⟩

/-- Distinct labels. The cross test alone suffices for positive line data.
The extra factor `B` comes from replacing `L` by `B * L` in the travel bound. -/
theorem cross_bounds (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (hB : 0 < B)
    (he : e.len 0 ≤ B * L) (hf : f.len 0 ≤ B * L)
    (cross : A * L * L ^ (1 - α) < e.a * f.a)
    (hu : IntervalIntegrable u volume 0 s) (h : ∀ t ∈ Icc 0 s, |u t| ≤ f.force α t) :
    |∫ t in (0 : ℝ)..s, u t| ≤ K α * (B * B ^ (1 - α)) * (e.g / A) ∧
    |∫ t in (0 : ℝ)..s, (s - t) * u t| ≤ K α * (B * B ^ (1 - α)) * (2 * e.len s / A) := by
  have cross' : A / (B * B ^ (1 - α)) * (B * L) * (B * L) ^ (1 - α) < e.a * f.a := by
    rw [Real.mul_rpow hB.le hL.le]
    convert cross using 1
    field_simp
  obtain ⟨hi, hw⟩ :=
    cross_normalized ha ha' hs (mul_pos hB hL) (by positivity) he hf cross' hu h
  exact ⟨hi.trans_eq (by rw [div_div_eq_mul_div]; ring),
    hw.trans_eq (by rw [div_div_eq_mul_div]; ring)⟩

/-- Exactly the two power integrals of §2.2 in the same-label case. -/
theorem self_power (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (he : e.len 0 ≤ L)
    (gap : A * L ^ (1 - α) < e.d * min 1 (e.g ^ 2)) :
    (∫ t in (0 : ℝ)..s, e.len t ^ (-1 - α)) ≤ K α * (e.g / A) ∧
    (∫ t in (0 : ℝ)..s, (s - t) * e.len t ^ (-1 - α)) ≤ K α * (2 * e.len s / A) := by
  obtain ⟨hi, hw⟩ := self_normalized ha ha' hs hL hA he gap (e.integrable α s)
    (fun t _ => (abs_of_nonneg (e.force_nonneg α t)).le)
  exact ⟨(le_abs_self _).trans hi, (le_abs_self _).trans hw⟩

/-- Exactly the two power integrals of §2.2 for distinct labels. -/
theorem cross_power (ha : 0 < α) (ha' : α < 1) (hs : 0 ≤ s)
    (hL : 0 < L) (hA : 0 < A) (he : e.len 0 ≤ L) (hf : f.len 0 ≤ L)
    (cross : A * L * L ^ (1 - α) < e.a * f.a) :
    (∫ t in (0 : ℝ)..s, f.len t ^ (-1 - α)) ≤ K α * (e.g / A) ∧
    (∫ t in (0 : ℝ)..s, (s - t) * f.len t ^ (-1 - α)) ≤ K α * (2 * e.len s / A) := by
  obtain ⟨hi, hw⟩ := cross_normalized ha ha' hs hL hA he hf cross (f.integrable α s)
    (fun t _ => (abs_of_nonneg (f.force_nonneg α t)).le)
  exact ⟨(le_abs_self _).trans hi, (le_abs_self _).trans hw⟩

end Planar.Deflection
