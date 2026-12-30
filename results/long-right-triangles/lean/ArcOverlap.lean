import PathLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Appendix A. Arc overlap and the published rearrangement inequality.

This module formalizes the quantitative zero-set substitute `L(a, b, c)` on `[0, 1]³`
and the parametric interface to Christ–Iliopoulou Theorem 1.5 (Amer. J. Math. 2022,
arXiv:1808.08368v2, Theorem 1.5, eq. (1.18)):

1. Closed-form formula `arcL a b c = s² - (s - a)_+² - (s - b)_+² - (s - c)_+²`
   where `s = max 0 ((a + b + c - 1) / 2)`.
2. Continuity, full `S₃`-symmetry, nonnegativity, and exact zero set
   `arcL a b c = 0 ↔ Phi a b c = 0` on `[0, 1]³`.
3. Integral representation `arcL a b c = 2 ∫_{(1-c)/2}^{1/2} arcConv a b z dz`
   and separate convexity in each of the three arguments (`arcL_convex_first`,
   `arcL_convex_second`, `arcL_convex_third`).
4. Exact identification on `ℝ/ℤ = AddCircle (1 : ℝ)` of the centred-arc triple
   convolution `⟨1_{A*} * 1_{B*}, 1_{C*}⟩_𝕋 = a * b - arcL a b (1 - c)`.
5. Parametric definition `ChristIliopoulouThm1_5 : Prop` (NO `axiom` declared) and
   the lower bound `arcL (∫ f) (∫ g) (∫ h) ≤ ∫_x ∫_y f(x) h(y) g(x + y)` on every
   compact connected Hausdorff abelian topological group.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Interval

namespace Graham.ArcOverlap

open Graham.PathLimit

/-! ### 1. Closed-form `arcL`, symmetry, continuity, and exact zero set -/

/-- Closed-form expression for `L(a, b, c)` on `[0, 1]³`:
`s² - (s - a)_+² - (s - b)_+² - (s - c)_+²` with `s = max 0 ((a + b + c - 1) / 2)`. -/
def arcL (a b c : ℝ) : ℝ :=
  let s := max 0 ((a + b + c - 1) / 2)
  s ^ 2 - max 0 (s - a) ^ 2 - max 0 (s - b) ^ 2 - max 0 (s - c) ^ 2

theorem arcL_continuous : Continuous (fun p : ℝ × ℝ × ℝ => arcL p.1 p.2.1 p.2.2) := by
  unfold arcL
  fun_prop

theorem arcL_comm_ab (a b c : ℝ) : arcL a b c = arcL b a c := by
  unfold arcL
  have h : a + b + c - 1 = b + a + c - 1 := by ring
  rw [h]; ring

theorem arcL_comm_bc (a b c : ℝ) : arcL a b c = arcL a c b := by
  unfold arcL
  have h : a + b + c - 1 = a + c + b - 1 := by ring
  rw [h]; ring

theorem arcL_comm_ac (a b c : ℝ) : arcL a b c = arcL c b a := by
  rw [arcL_comm_ab, arcL_comm_bc, arcL_comm_ab]

/-- On `[0, 1]³`, at most one of `s - a, s - b, s - c` can be positive. -/
private lemma arcL_cases {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    (a + b + c ≤ 1 ∧ arcL a b c = 0) ∨
    (1 + c ≤ a + b ∧ arcL a b c = c * (a + b - 1)) ∨
    (1 + b ≤ a + c ∧ arcL a b c = b * (a + c - 1)) ∨
    (1 + a ≤ b + c ∧ arcL a b c = a * (b + c - 1)) ∨
    (1 < a + b + c ∧ a + b < 1 + c ∧ a + c < 1 + b ∧ b + c < 1 + a ∧
      arcL a b c = (a + b + c - 1) ^ 2 / 4) := by
  unfold arcL
  dsimp only
  by_cases h1 : a + b + c ≤ 1
  · left
    have hs : max 0 ((a + b + c - 1) / 2) = 0 := max_eq_left (by linarith)
    rw [hs]
    have hma : max 0 (0 - a) = 0 := max_eq_left (by linarith [ha.1])
    have hmb : max 0 (0 - b) = 0 := max_eq_left (by linarith [hb.1])
    have hmc : max 0 (0 - c) = 0 := max_eq_left (by linarith [hc.1])
    rw [hma, hmb, hmc]
    exact ⟨h1, by ring⟩
  push Not at h1
  have hs : max 0 ((a + b + c - 1) / 2) = (a + b + c - 1) / 2 := max_eq_right (by linarith)
  rw [hs]
  by_cases h2 : 1 + c ≤ a + b
  · right; left
    have hma : max 0 ((a + b + c - 1) / 2 - a) = 0 := max_eq_left (by linarith [hb.2])
    have hmb : max 0 ((a + b + c - 1) / 2 - b) = 0 := max_eq_left (by linarith [ha.2])
    have hmc : max 0 ((a + b + c - 1) / 2 - c) = (a + b + c - 1) / 2 - c :=
      max_eq_right (by linarith)
    rw [hma, hmb, hmc]
    exact ⟨h2, by ring⟩
  by_cases h3 : 1 + b ≤ a + c
  · right; right; left
    have hma : max 0 ((a + b + c - 1) / 2 - a) = 0 := max_eq_left (by linarith [hc.2])
    have hmb : max 0 ((a + b + c - 1) / 2 - b) = (a + b + c - 1) / 2 - b :=
      max_eq_right (by linarith)
    have hmc : max 0 ((a + b + c - 1) / 2 - c) = 0 := max_eq_left (by linarith [ha.2])
    rw [hma, hmb, hmc]
    exact ⟨h3, by ring⟩
  by_cases h4 : 1 + a ≤ b + c
  · right; right; right; left
    have hma : max 0 ((a + b + c - 1) / 2 - a) = (a + b + c - 1) / 2 - a :=
      max_eq_right (by linarith)
    have hmb : max 0 ((a + b + c - 1) / 2 - b) = 0 := max_eq_left (by linarith [hc.2])
    have hmc : max 0 ((a + b + c - 1) / 2 - c) = 0 := max_eq_left (by linarith [hb.2])
    rw [hma, hmb, hmc]
    exact ⟨h4, by ring⟩
  push Not at h2 h3 h4
  right; right; right; right
  have hma : max 0 ((a + b + c - 1) / 2 - a) = 0 := max_eq_left (by linarith)
  have hmb : max 0 ((a + b + c - 1) / 2 - b) = 0 := max_eq_left (by linarith)
  have hmc : max 0 ((a + b + c - 1) / 2 - c) = 0 := max_eq_left (by linarith)
  rw [hma, hmb, hmc]
  exact ⟨h1, h2, h3, h4, by ring⟩

theorem arcL_nonneg {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ arcL a b c := by
  rcases arcL_cases ha hb hc with ⟨_, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨_, _, _, _, h⟩
  · linarith
  · rw [h]; exact mul_nonneg hc.1 (by linarith [hc.1])
  · rw [h]; exact mul_nonneg hb.1 (by linarith [hb.1])
  · rw [h]; exact mul_nonneg ha.1 (by linarith [ha.1])
  · rw [h]; positivity

/-- on `[0, 1]³`, `L(a, b, c) = 0 ↔ Φ(a, b, c) = 0`. -/
theorem arcL_eq_zero_iff_Phi_eq_zero {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    arcL a b c = 0 ↔ Phi a b c = 0 := by
  rw [Phi_eq_zero_iff ha.1 hb.1 hc.1]
  rcases arcL_cases ha hb hc with ⟨h1, heq⟩ | ⟨h1, heq⟩ | ⟨h1, heq⟩ | ⟨h1, heq⟩ | ⟨h1, h2, h3, h4, heq⟩
  · rw [heq]; simp [h1]
  · rw [heq, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by linarith [hc.1])))
    · rintro (rfl | rfl | rfl | hsum)
      · left; linarith [hb.2, hc.1]
      · left; linarith [ha.2, hc.1]
      · exact Or.inl rfl
      · left; linarith [hc.1]
  · rw [heq, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (by linarith [hb.1])))
    · rintro (rfl | rfl | rfl | hsum)
      · left; linarith [hc.2, hb.1]
      · exact Or.inl rfl
      · left; linarith [ha.2, hb.1]
      · left; linarith [hb.1]
  · rw [heq, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (by linarith [ha.1])))
    · rintro (rfl | rfl | rfl | hsum)
      · exact Or.inl rfl
      · left; linarith [hc.2, ha.1]
      · left; linarith [hb.2, ha.1]
      · left; linarith [ha.1]
  · rw [heq]
    have hpos : 0 < (a + b + c - 1) ^ 2 / 4 := by positivity
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    constructor
    · intro h; linarith
    · rintro (rfl | rfl | rfl | hsum) <;> linarith

/-! ### 2. Radial convolution kernel `arcConv` and separate convexity of `arcL` -/

/-- Exact value of `(1_{I*(a)} * 1_{I*(b)})(z)` on `AddCircle 1` at `z ∈ [0, 1/2]`. -/
def arcConv (a b z : ℝ) : ℝ :=
  if a + b ≤ 1 then max 0 (min a (min b ((a + b) / 2 - z)))
  else a + b - 1 + max 0 (min (1 - a) (min (1 - b) (1 - (a + b) / 2 - z)))

theorem arcConv_continuous_z (a b : ℝ) : Continuous (arcConv a b) := by
  unfold arcConv
  split_ifs <;> fun_prop

theorem arcConv_antitone (a b : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    arcConv a b z₂ ≤ arcConv a b z₁ := by
  unfold arcConv
  split_ifs
  · exact max_le_max_left 0 (min_le_min_left a (min_le_min_left b (by linarith)))
  · gcongr

/-- Elementary integral of `max 0 (min m (t - z))` on `[p, q]`. -/
private lemma integral_trapezoid {m t p q : ℝ} (hm : 0 ≤ m) :
    ∫ z in p..q, max 0 (min m (t - z)) =
      (max 0 (t - p) ^ 2 / 2 - max 0 (t - m - p) ^ 2 / 2) -
      (max 0 (t - q) ^ 2 / 2 - max 0 (t - m - q) ^ 2 / 2) := by
  have hhalf_deriv (c : ℝ) : ∀ u : ℝ, HasDerivAt (fun x => max 0 (c - x) ^ 2 / 2) (-max 0 (c - u)) u := by
    intro u
    rcases lt_trichotomy u c with hlt | rfl | hgt
    · have h1 : HasDerivAt (fun x => (c - x) ^ 2 / 2) (-(c - u)) u := by
        have hd := (((hasDerivAt_id u).const_sub c).pow 2).div_const 2
        exact hd.congr_deriv (by simp; ring)
      have hev : (fun x => max 0 (c - x) ^ 2 / 2) =ᶠ[𝓝 u] fun x => (c - x) ^ 2 / 2 := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        have hx' : x < c := Set.mem_Iio.mp hx
        rw [max_eq_right (by linarith)]
      rw [max_eq_right (by linarith)]
      exact h1.congr_of_eventuallyEq hev
    · rw [sub_self, max_self, neg_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ h : ℝ, ‖h⁻¹ • (max 0 (u - (u + h)) ^ 2 / 2 - max 0 (u - u) ^ 2 / 2)‖ ≤ |h| / 2 := by
        intro h
        by_cases hh : h = 0
        · simp [hh]
        rw [sub_self, max_self, zero_pow two_ne_zero, zero_div, sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg (max 0 (u - (u + h))))]
        have hle : max 0 (u - (u + h)) ≤ |h| := by
          rw [show u - (u + h) = -h by ring]
          exact max_le (abs_nonneg h) (neg_le_abs h)
        have hsq : max 0 (u - (u + h)) ^ 2 ≤ |h| ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) hle 2
        have hpos : 0 < |h| := abs_pos.mpr hh
        calc |h|⁻¹ * (max 0 (u - (u + h)) ^ 2 / 2)
            ≤ |h|⁻¹ * (|h| ^ 2 / 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) (by positivity)
          _ = |h| / 2 := by field_simp [hpos.ne']
      refine squeeze_zero_norm (f := fun h : ℝ => h⁻¹ • (max 0 (u - (u + h)) ^ 2 / 2 - max 0 (u - u) ^ 2 / 2))
        hbound ?_
      have : Tendsto (fun h : ℝ => |h| / 2) (𝓝[≠] 0) (𝓝 (|0| / 2)) :=
        (continuous_abs.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using this
    · have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
      have hev : (fun x => max 0 (c - x) ^ 2 / 2) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        have hx' : c < x := Set.mem_Ioi.mp hx
        rw [max_eq_left (by linarith)]; norm_num
      rw [max_eq_left (by linarith), neg_zero]
      exact h1.congr_of_eventuallyEq hev
  have hG_deriv : ∀ u : ℝ,
      HasDerivAt (fun x => -(max 0 (t - x) ^ 2 / 2 - max 0 (t - m - x) ^ 2 / 2))
        (max 0 (min m (t - u))) u := by
    intro u
    have hd := ((hhalf_deriv t u).sub (hhalf_deriv (t - m) u)).neg
    have hval : -(-max 0 (t - u) - -max 0 (t - m - u)) = max 0 (min m (t - u)) := by
      rcases le_total (t - u) 0 with h1 | h1
      · rw [max_eq_left h1, max_eq_left (by linarith : t - m - u ≤ 0),
          min_eq_right (by linarith), max_eq_left h1]; ring
      · rcases le_total (t - u) m with h2 | h2
        · rw [max_eq_right h1, max_eq_left (by linarith : t - m - u ≤ 0),
            min_eq_right h2, max_eq_right h1]; ring
        · rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ t - m - u),
            min_eq_left h2, max_eq_right hm]; ring
    rwa [hval] at hd
  have hcont : Continuous (fun z => max 0 (min m (t - z))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG_deriv u) (hcont.intervalIntegrable p q)]
  ring

/-- integral representation of `arcL` via `arcConv`. -/
theorem arcL_eq_integral {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    arcL a b c = 2 * ∫ z in ((1 - c) / 2)..((1 : ℝ) / 2), arcConv a b z := by
  unfold arcConv
  split_ifs with hab
  · have hmin_eq : ∀ z, min a (min b ((a + b) / 2 - z)) = min (min a b) ((a + b) / 2 - z) :=
      fun z => (min_assoc a b _).symm
    simp_rw [hmin_eq]
    rw [integral_trapezoid (le_min ha.1 hb.1)]
    have hq1 : max 0 ((a + b) / 2 - 1 / 2) = 0 := max_eq_left (by linarith)
    have hq2 : max 0 ((a + b) / 2 - min a b - 1 / 2) = 0 :=
      max_eq_left (by linarith [le_min ha.1 hb.1])
    rw [hq1, hq2]
    have ht : (a + b) / 2 - (1 - c) / 2 = (a + b + c - 1) / 2 := by ring
    rw [ht]
    unfold arcL
    dsimp only
    have hsc : max 0 (max 0 ((a + b + c - 1) / 2) - c) = 0 := by
      apply max_eq_left
      rcases le_total ((a + b + c - 1) / 2) 0 with h | h
      · rw [max_eq_left h]; linarith [hc.1]
      · rw [max_eq_right h]; linarith
    rw [hsc]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle]
      have hsb : max 0 (max 0 ((a + b + c - 1) / 2) - b) = 0 := by
        apply max_eq_left
        rcases le_total ((a + b + c - 1) / 2) 0 with h | h
        · rw [max_eq_left h]; linarith [hb.1]
        · rw [max_eq_right h]; linarith [hc.2]
      rw [hsb]
      have hsa : max 0 (max 0 ((a + b + c - 1) / 2) - a) = max 0 ((a + b) / 2 - a - (1 - c) / 2) := by
        rcases le_total ((a + b + c - 1) / 2) 0 with h | h
        · rw [max_eq_left h, max_eq_left (by linarith [ha.1]), max_eq_left (by linarith [ha.1])]
        · rw [max_eq_right h]; congr 1; ring
      rw [hsa]; ring
    · rw [min_eq_right hle]
      have hsa : max 0 (max 0 ((a + b + c - 1) / 2) - a) = 0 := by
        apply max_eq_left
        rcases le_total ((a + b + c - 1) / 2) 0 with h | h
        · rw [max_eq_left h]; linarith [ha.1]
        · rw [max_eq_right h]; linarith [hc.2]
      rw [hsa]
      have hsb : max 0 (max 0 ((a + b + c - 1) / 2) - b) = max 0 ((a + b) / 2 - b - (1 - c) / 2) := by
        rcases le_total ((a + b + c - 1) / 2) 0 with h | h
        · rw [max_eq_left h, max_eq_left (by linarith [hb.1]), max_eq_left (by linarith [hb.1])]
        · rw [max_eq_right h]; congr 1; ring
      rw [hsb]; ring
  · push Not at hab
    have hmin_eq : ∀ z, min (1 - a) (min (1 - b) (1 - (a + b) / 2 - z)) =
        min (min (1 - a) (1 - b)) (1 - (a + b) / 2 - z) := fun z => (min_assoc _ _ _).symm
    simp_rw [hmin_eq]
    rw [intervalIntegral.integral_add (intervalIntegrable_const)
      ((by fun_prop : Continuous fun z => max 0 (min (min (1 - a) (1 - b)) (1 - (a + b) / 2 - z))).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      integral_trapezoid (le_min (by linarith [ha.2]) (by linarith [hb.2]))]
    have hq1 : max 0 (1 - (a + b) / 2 - 1 / 2) = 0 := max_eq_left (by linarith)
    have hq2 : max 0 (1 - (a + b) / 2 - min (1 - a) (1 - b) - 1 / 2) = 0 :=
      max_eq_left (by linarith [le_min (by linarith [ha.2] : 0 ≤ 1 - a) (by linarith [hb.2] : 0 ≤ 1 - b)])
    rw [hq1, hq2]
    unfold arcL
    dsimp only
    have hs : max 0 ((a + b + c - 1) / 2) = (a + b + c - 1) / 2 := max_eq_right (by linarith [hc.1])
    rw [hs]
    by_cases hsc : 1 + c ≤ a + b
    · have hm1 : max 0 (1 - (a + b) / 2 - (1 - c) / 2) = 0 := max_eq_left (by linarith)
      have hm2 : max 0 (1 - (a + b) / 2 - min (1 - a) (1 - b) - (1 - c) / 2) = 0 :=
        max_eq_left (by linarith [le_min (by linarith [ha.2] : 0 ≤ 1 - a) (by linarith [hb.2] : 0 ≤ 1 - b)])
      have hma : max 0 ((a + b + c - 1) / 2 - a) = 0 := max_eq_left (by linarith [hb.2])
      have hmb : max 0 ((a + b + c - 1) / 2 - b) = 0 := max_eq_left (by linarith [ha.2])
      have hmc : max 0 ((a + b + c - 1) / 2 - c) = (a + b + c - 1) / 2 - c := max_eq_right (by linarith)
      rw [hm1, hm2, hma, hmb, hmc]
      ring
    · push Not at hsc
      have hm1 : max 0 (1 - (a + b) / 2 - (1 - c) / 2) = 1 - (a + b) / 2 - (1 - c) / 2 :=
        max_eq_right (by linarith)
      have hmc : max 0 ((a + b + c - 1) / 2 - c) = 0 := max_eq_left (by linarith)
      rw [hm1, hmc]
      rcases le_total a b with hle | hle
      · rw [min_eq_right (by linarith : 1 - b ≤ 1 - a)]
        have hmb : max 0 ((a + b + c - 1) / 2 - b) = 0 := max_eq_left (by linarith [hc.2])
        have heq_a : 1 - (a + b) / 2 - (1 - b) - (1 - c) / 2 = (a + b + c - 1) / 2 - a := by ring
        rw [hmb, heq_a]; ring
      · rw [min_eq_left (by linarith : 1 - a ≤ 1 - b)]
        have hma : max 0 ((a + b + c - 1) / 2 - a) = 0 := max_eq_left (by linarith [hc.2])
        have heq_b : 1 - (a + b) / 2 - (1 - a) - (1 - c) / 2 = (a + b + c - 1) / 2 - b := by ring
        rw [hma, heq_b]; ring

/-- `c ↦ arcL a b c` is convex on `[0, 1]`. -/
theorem arcL_convex_third {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun c => arcL a b c) := by
  refine ⟨convex_Icc 0 1, fun c₁ hc₁ c₂ hc₂ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
  have hconv_step : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 →
      arcL a b (s₁ * u + s₂ * v) ≤ s₁ * arcL a b u + s₂ * arcL a b v := by
    intro u v hu hv huv s₁ s₂ hs₁ hs₂ hs
    have hcmem : s₁ * u + s₂ * v ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    rw [arcL_eq_integral ha hb hu, arcL_eq_integral ha hb hv, arcL_eq_integral ha hb hcmem]
    let x₁ : ℝ := (1 - u) / 2
    let x₂ : ℝ := (1 - v) / 2
    let xm : ℝ := (1 - (s₁ * u + s₂ * v)) / 2
    have hx_ord1 : x₂ ≤ xm := by
      dsimp only [x₂, xm]
      have : s₁ * u + s₂ * v ≤ v := by
        calc s₁ * u + s₂ * v ≤ s₁ * v + s₂ * v := by gcongr
          _ = (s₁ + s₂) * v := by ring
          _ = v := by rw [hs, one_mul]
      linarith
    have hx_ord2 : xm ≤ x₁ := by
      dsimp only [xm, x₁]
      have : u ≤ s₁ * u + s₂ * v := by
        calc u = (s₁ + s₂) * u := by rw [hs, one_mul]
          _ = s₁ * u + s₂ * u := by ring
          _ ≤ s₁ * u + s₂ * v := by gcongr
      linarith
    have hf_cont : Continuous (arcConv a b) := arcConv_continuous_z a b
    have hsplit_v : ∫ z in x₂..(1 / 2), arcConv a b z =
        (∫ z in x₂..xm, arcConv a b z) + ∫ z in xm..(1 / 2), arcConv a b z :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hsplit_m : ∫ z in xm..(1 / 2), arcConv a b z =
        (∫ z in xm..x₁, arcConv a b z) + ∫ z in x₁..(1 / 2), arcConv a b z :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hlb : (xm - x₂) * arcConv a b xm ≤ ∫ z in x₂..xm, arcConv a b z := by
      have h1 : (xm - x₂) * arcConv a b xm = ∫ _ in x₂..xm, arcConv a b xm := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      exact intervalIntegral.integral_mono_on hx_ord1 intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _) (fun z hz => arcConv_antitone a b hz.2)
    have hub : ∫ z in xm..x₁, arcConv a b z ≤ (x₁ - xm) * arcConv a b xm := by
      have h1 : (x₁ - xm) * arcConv a b xm = ∫ _ in xm..x₁, arcConv a b xm := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      exact intervalIntegral.integral_mono_on hx_ord2 (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const (fun z hz => arcConv_antitone a b hz.1)
    have hbal : s₂ * (xm - x₂) = s₁ * (x₁ - xm) := by
      dsimp only [x₁, x₂, xm]
      have : s₁ = 1 - s₂ := by linarith
      rw [this]; ring
    have hcomb : s₁ * ∫ z in xm..x₁, arcConv a b z ≤ s₂ * ∫ z in x₂..xm, arcConv a b z := by
      calc s₁ * ∫ z in xm..x₁, arcConv a b z
          ≤ s₁ * ((x₁ - xm) * arcConv a b xm) := mul_le_mul_of_nonneg_left hub hs₁
        _ = s₂ * ((xm - x₂) * arcConv a b xm) := by
            rw [← mul_assoc, ← mul_assoc, hbal]
        _ ≤ s₂ * ∫ z in x₂..xm, arcConv a b z := mul_le_mul_of_nonneg_left hlb hs₂
    change 2 * ∫ z in xm..(1 / 2), arcConv a b z ≤
      s₁ * (2 * ∫ z in x₁..(1 / 2), arcConv a b z) + s₂ * (2 * ∫ z in x₂..(1 / 2), arcConv a b z)
    rw [hsplit_v, hsplit_m]
    have hrem_eq : s₁ * (2 * ∫ z in x₁..(1 / 2), arcConv a b z) +
        s₂ * (2 * ((∫ z in x₂..xm, arcConv a b z) + ((∫ z in xm..x₁, arcConv a b z) + ∫ z in x₁..(1 / 2), arcConv a b z))) -
        2 * ((∫ z in xm..x₁, arcConv a b z) + ∫ z in x₁..(1 / 2), arcConv a b z) =
        2 * (s₂ * (∫ z in x₂..xm, arcConv a b z) - s₁ * (∫ z in xm..x₁, arcConv a b z)) +
        2 * (s₁ + s₂ - 1) * ((∫ z in xm..x₁, arcConv a b z) + ∫ z in x₁..(1 / 2), arcConv a b z) := by ring
    rw [hs, sub_self, mul_zero, zero_mul, add_zero] at hrem_eq
    linarith
  simp only [smul_eq_mul]
  rcases le_total c₁ c₂ with hle | hle
  · exact hconv_step c₁ c₂ hc₁ hc₂ hle t₁ t₂ ht₁ ht₂ hsum
  · have h := hconv_step c₂ c₁ hc₂ hc₁ hle t₂ t₁ ht₂ ht₁ (by linarith)
    rw [show t₁ * c₁ + t₂ * c₂ = t₂ * c₂ + t₁ * c₁ by ring]
    linarith

/-- `a ↦ arcL a b c` is convex on `[0, 1]`. -/
theorem arcL_convex_first {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => arcL a b c) := by
  have heq : (fun a => arcL a b c) = fun a => arcL c b a := by
    ext a; exact arcL_comm_ac a b c
  rw [heq]
  exact arcL_convex_third hc hb

/-- `b ↦ arcL a b c` is convex on `[0, 1]`. -/
theorem arcL_convex_second {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => arcL a b c) := by
  have heq : (fun b => arcL a b c) = fun b => arcL a c b := by
    ext b; exact arcL_comm_bc a b c
  rw [heq]
  exact arcL_convex_third ha hc

/-! ### 3. Centred arcs on `𝕋 = AddCircle (1 : ℝ)` and Christ–Iliopoulou Theorem 1.5 -/

/-- Centred interval of length `a ∈ [0, 1]` around `0` in `𝕋 = ℝ/ℤ = AddCircle (1 : ℝ)`. -/
def centeredArc (a : ℝ) : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Ioo (-a / 2) (a / 2)

/-- Triple convolution pairing `⟨f * g, h⟩_G = ∫_G (∫_G f(x - y) g(y) dμ(y)) h(x) dμ(x)`. -/
def triplePairing (G : Type*) [AddCommGroup G] [MeasurableSpace G] (μ : Measure G)
    (f g h : G → ℝ) : ℝ :=
  ∫ x, (∫ y, f (x - y) * g y ∂μ) * h x ∂μ

/-- Centred-arc upper bound on `𝕋 = ℝ/ℤ`: `⟨1_{A*} * 1_{B*}, 1_{C*}⟩_𝕋`. -/
def circleUpper (a b c : ℝ) : ℝ :=
  triplePairing (AddCircle (1 : ℝ)) (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
    ((centeredArc a).indicator 1) ((centeredArc b).indicator 1) ((centeredArc c).indicator 1)

/-- Indicator identity on `[-1/2, 1/2]` for `centeredArc a` (`a ∈ [0, 1]`). -/
private lemma mem_centeredArc_iff {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) :
    ((t : ℝ) : AddCircle (1 : ℝ)) ∈ centeredArc a ↔ t ∈ Ioo (-a / 2) (a / 2) := by
  constructor
  · rintro ⟨s, hs, hEq⟩
    have hsub : -s + t ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp hEq
    obtain ⟨k, hk⟩ := hsub
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_lt : |(k : ℝ)| < 1 := by
      rw [hk, abs_lt]
      exact ⟨by linarith [hs.2, ht.1, ha.2], by linarith [hs.1, ht.2, ha.2]⟩
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_lt
      have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    have hst : s = t := by
      rw [hk0, Int.cast_zero] at hk
      linarith
    rwa [← hst]
  · intro h; exact ⟨t, h, rfl⟩

/-- Exact computation of `circleUpper a b c = a * b - arcL a b (1 - c)` on `[0, 1]³`. -/
theorem circleUpper_eq {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    circleUpper a b c = a * b - arcL a b (1 - c) := by
  -- Use `AddCircle.integral_preimage` on `Ioc (-1/2) (1/2)` (which agrees a.e. with `Ioo (-1/2) (1/2)`).
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hconv_pt : ∀ x : ℝ, x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) →
      (∫ y : AddCircle (1 : ℝ),
        (centeredArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) ((x : AddCircle (1 : ℝ)) - y) *
          (centeredArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ) y ∂AddCircle.haarAddCircle) =
        arcConv a b |x| := by
    intro x hx
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    rw [← AddCircle.integral_preimage (T := (1 : ℝ)) (t := -(1 / 2 : ℝ))]
    have hsub : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rw [hsub]
    -- On `y ∈ (-1/2, 1/2)`, `y ∈ centeredArc b ↔ y ∈ (-b/2, b/2)`.
    -- And `(x - y : AddCircle 1) ∈ centeredArc a` iff `x - y ∈ (-a/2, a/2) ∪ (1 - a/2, 1 + a/2) ∪ (-1 - a/2, -1 + a/2)`!
    -- Indeed `x - y ∈ (-1, 1)`, so the only integer shifts of `(-a/2, a/2)` intersecting `(-1, 1)` are `k ∈ {-1, 0, 1}`!
    let S0 : Set ℝ := Ioo (-b / 2) (b / 2) ∩ Ioo (x - a / 2) (x + a / 2)
    let S1 : Set ℝ := Ioo (-b / 2) (b / 2) ∩ Ioo (x - 1 - a / 2) (x - 1 + a / 2)
    let S2 : Set ℝ := Ioo (-b / 2) (b / 2) ∩ Ioo (x + 1 - a / 2) (x + 1 + a / 2)
    have hmem_int : ∀ y ∈ Ioo (-(1 : ℝ) / 2) (1 / 2),
        ((centeredArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) ((x : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ))) *
          (centeredArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ))) =
          (S0 ∪ S1 ∪ S2).indicator (1 : ℝ → ℝ) y := by
      intro y hy
      have hby : ((y : ℝ) : AddCircle (1 : ℝ)) ∈ centeredArc b ↔ y ∈ Ioo (-b / 2) (b / 2) :=
        mem_centeredArc_iff hb hy
      have hay : ((x : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ))) ∈ centeredArc a ↔
          y ∈ Ioo (x - a / 2) (x + a / 2) ∪ Ioo (x - 1 - a / 2) (x - 1 + a / 2) ∪
              Ioo (x + 1 - a / 2) (x + 1 + a / 2) := by
        rw [← QuotientAddGroup.mk_sub]
        constructor
        · rintro ⟨s, hs, hEq⟩
          obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hEq
          simp only [zsmul_eq_mul, mul_one] at hk
          -- `-s + (x - y) = k` with `|s| < a/2 ≤ 1/2` and `|x - y| < 1`, so `|k| < 2`, hence `k ∈ {-1, 0, 1}`!
          have hk_lt : |(k : ℝ)| < 2 := by
            rw [hk, abs_lt]
            exact ⟨by linarith [hs.2, hx.1, hy.2, ha.2], by linarith [hs.1, hx.2, hy.1, ha.2]⟩
          have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
            have h1 : (-2 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 2 := abs_lt.mp hk_lt
            have h2 : (-2 : ℤ) < k := by exact_mod_cast h1.1
            have h3 : k < (2 : ℤ) := by exact_mod_cast h1.2
            omega
          rcases hk_cases with rfl | rfl | rfl
          · simp only [Int.cast_zero] at hk
            exact Or.inl (Or.inl ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          · simp only [Int.cast_one] at hk
            exact Or.inl (Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          · simp only [Int.cast_neg, Int.cast_one] at hk
            exact Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        · rintro ((h | h) | h)
          · refine ⟨x - y, ⟨by linarith [h.2], by linarith [h.1]⟩, rfl⟩
          · refine ⟨x - y - 1, ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
            rw [QuotientAddGroup.eq]
            exact ⟨1, by simp⟩
          · refine ⟨x - y + 1, ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
            rw [QuotientAddGroup.eq]
            exact ⟨-1, by simp; ring⟩
      by_cases hyb : y ∈ Ioo (-b / 2) (b / 2)
      · have h1 : (centeredArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ)) = 1 :=
          Set.indicator_of_mem (hby.mpr hyb) _
        rw [h1, mul_one]
        by_cases hya : ((x : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ))) ∈ centeredArc a
        · rw [Set.indicator_of_mem hya]
          have hmem : y ∈ S0 ∪ S1 ∪ S2 := by
            rcases hay.mp hya with (h | h) | h
            · exact Or.inl (Or.inl ⟨hyb, h⟩)
            · exact Or.inl (Or.inr ⟨hyb, h⟩)
            · exact Or.inr ⟨hyb, h⟩
          rw [Set.indicator_of_mem hmem]; rfl
        · rw [Set.indicator_of_notMem hya]
          have hnot : y ∉ S0 ∪ S1 ∪ S2 := by
            intro hmem
            apply hya
            rw [hay]
            rcases hmem with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          rw [Set.indicator_of_notMem hnot]
      · have h1 : (centeredArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ)) = 0 :=
          Set.indicator_of_notMem (mt hby.mp hyb) _
        rw [h1, mul_zero]
        have hnot : y ∉ S0 ∪ S1 ∪ S2 := by
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact hyb h
        rw [Set.indicator_of_notMem hnot]
    -- Replace `Ioc` by `Ioo` (a.e. equal), apply `hmem_int`, and compute `volume (S0 ∪ S1 ∪ S2)`!
    have hae_set : (Ioc (-(1 / 2 : ℝ)) (1 / 2) : Set ℝ) =ᵐ[volume] Ioo (-(1 : ℝ) / 2) (1 / 2) := by
      rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
      exact Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set hae_set, setIntegral_congr_fun measurableSet_Ioo hmem_int]
    have hsub_Ioo : S0 ∪ S1 ∪ S2 ⊆ Ioo (-(1 : ℝ) / 2) (1 / 2) := by
      rintro y ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
      all_goals exact ⟨by linarith [h.1, hb.2], by linarith [h.2, hb.2]⟩
    have hdisj01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun y h0 h1 => by
      linarith [h0.2.1, h1.2.2, ha.2]
    have hdisj02 : Disjoint S0 S2 := Set.disjoint_left.mpr fun y h0 h2 => by
      linarith [h0.2.2, h2.2.1, ha.2]
    have hdisj12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun y h1 h2 => by
      linarith [h1.2.2, h2.2.1, ha.2]
    have hS0m : MeasurableSet S0 := measurableSet_Ioo.inter measurableSet_Ioo
    have hS1m : MeasurableSet S1 := measurableSet_Ioo.inter measurableSet_Ioo
    have hS2m : MeasurableSet S2 := measurableSet_Ioo.inter measurableSet_Ioo
    rw [setIntegral_indicator (hS0m.union hS1m |>.union hS2m), inter_eq_right.mpr hsub_Ioo]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [measure_union (Disjoint.union_left hdisj02 hdisj12) hS2m,
      measure_union hdisj01 hS1m]
    have hlen_Ioo (p₁ q₁ p₂ q₂ : ℝ) :
        volume (Ioo p₁ q₁ ∩ Ioo p₂ q₂) = ENNReal.ofReal (max 0 (min q₁ q₂ - max p₁ p₂)) := by
      rw [Set.Ioo_inter_Ioo, Real.volume_Ioo]
      rcases le_total (min q₁ q₂ - max p₁ p₂) 0 with h | h
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_right h]
    rw [hlen_Ioo, hlen_Ioo, hlen_Ioo,
      ← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
      ← ENNReal.ofReal_add (by positivity) (le_max_left _ _),
      ENNReal.toReal_ofReal (by positivity)]
    -- Pure real algebra: compare the sum of the 3 overlap lengths with `arcConv a b |x|`!
    have h_overlap (u : ℝ) :
        max 0 (min (b / 2) (u + a / 2) - max (-b / 2) (u - a / 2)) =
          max 0 (min a (min b ((a + b) / 2 - |u|))) := by
      congr 1
      apply le_antisymm
      · refine le_min ?_ (le_min ?_ ?_)
        · linarith [min_le_right (b / 2) (u + a / 2), le_max_right (-b / 2) (u - a / 2)]
        · linarith [min_le_left (b / 2) (u + a / 2), le_max_left (-b / 2) (u - a / 2)]
        · rcases le_total 0 u with hu | hu
          · rw [abs_of_nonneg hu]
            linarith [min_le_left (b / 2) (u + a / 2), le_max_right (-b / 2) (u - a / 2)]
          · rw [abs_of_nonpos hu]
            linarith [min_le_right (b / 2) (u + a / 2), le_max_left (-b / 2) (u - a / 2)]
      · rcases le_total (b / 2) (u + a / 2) with h1 | h1 <;>
          rcases le_total (-b / 2) (u - a / 2) with h2 | h2
        · rw [min_eq_left h1, max_eq_right h2]
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [le_abs_self u]))
        · rw [min_eq_left h1, max_eq_left h2]
          exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
        · rw [min_eq_right h1, max_eq_right h2]
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h1, max_eq_left h2]
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [neg_le_abs u]))
    rw [h_overlap x, h_overlap (x - 1), h_overlap (x + 1)]
    have hsum_sym :
        max 0 (min a (min b ((a + b) / 2 - |x|))) +
        max 0 (min a (min b ((a + b) / 2 - |x - 1|))) +
        max 0 (min a (min b ((a + b) / 2 - |x + 1|))) =
        max 0 (min a (min b ((a + b) / 2 - |x|))) +
        max 0 (min a (min b ((a + b) / 2 - (1 - |x|)))) := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, abs_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ x + 1)]
        have hzero : max 0 (min a (min b ((a + b) / 2 - (x + 1)))) = 0 :=
          max_eq_left (min_le_of_right_le (min_le_of_right_le (by linarith [ha.2, hb.2])))
        rw [hzero, add_zero]; ring_nf
      · rw [abs_of_nonpos hx0, abs_of_nonpos (by linarith : x - 1 ≤ 0),
          abs_of_nonneg (by linarith [hx.1] : 0 ≤ x + 1)]
        have hzero : max 0 (min a (min b ((a + b) / 2 - -(x - 1)))) = 0 :=
          max_eq_left (min_le_of_right_le (min_le_of_right_le (by linarith [ha.2, hb.2])))
        rw [hzero, add_zero]; ring_nf
    rw [hsum_sym]
    unfold arcConv
    have hx_le : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    split_ifs with hab
    · have hzero : max 0 (min a (min b ((a + b) / 2 - (1 - |x|)))) = 0 :=
        max_eq_left (min_le_of_right_le (min_le_of_right_le (by linarith)))
      rw [hzero, add_zero]
    · -- When `a + b > 1`, simplify the sum of the two terms to `arcConv a b |x|`!
      have hterm1 : max 0 (min a (min b ((a + b) / 2 - |x|))) = min a (min b ((a + b) / 2 - |x|)) :=
        max_eq_right (le_min ha.1 (le_min hb.1 (by linarith)))
      have hterm2_min : min a (min b ((a + b) / 2 - (1 - |x|))) = (a + b) / 2 - (1 - |x|) := by
        rw [min_eq_right (by linarith [ha.2, hx_le] : (a + b) / 2 - (1 - |x|) ≤ b),
            min_eq_right (by linarith [hb.2, hx_le] : (a + b) / 2 - (1 - |x|) ≤ a)]
      rw [hterm1, hterm2_min]
      rcases le_total |x| (1 - (a + b) / 2) with hcut | hcut
      · rw [max_eq_left (by linarith : (a + b) / 2 - (1 - |x|) ≤ 0), add_zero]
        rw [max_eq_right (le_min (by linarith [ha.2]) (le_min (by linarith [hb.2]) (by linarith)))]
        rw [add_min, add_min]
        have h1 : a + b - 1 + (1 - a) = b := by ring
        have h2 : a + b - 1 + (1 - b) = a := by ring
        have h3 : a + b - 1 + (1 - (a + b) / 2 - |x|) = (a + b) / 2 - |x| := by ring
        rw [h1, h2, h3, min_left_comm]
      · have hmin1 : min a (min b ((a + b) / 2 - |x|)) = (a + b) / 2 - |x| := by
          rw [min_eq_right (by linarith [ha.2] : (a + b) / 2 - |x| ≤ b),
              min_eq_right (by linarith [hb.2] : (a + b) / 2 - |x| ≤ a)]
        rw [hmin1, max_eq_right (by linarith : 0 ≤ (a + b) / 2 - (1 - |x|)),
            max_eq_left (min_le_of_right_le (min_le_of_right_le (by linarith)))]
        ring
  -- Now integrate `hconv_pt` against `1_{centeredArc c}` over `x ∈ (-1/2, 1/2)`!
  unfold circleUpper triplePairing
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [← AddCircle.integral_preimage (T := (1 : ℝ)) (t := -(1 / 2 : ℝ))]
  have hsub : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hsub]
  have hae_set : (Ioc (-(1 / 2 : ℝ)) (1 / 2) : Set ℝ) =ᵐ[volume] Ioo (-(1 : ℝ) / 2) (1 / 2) := by
    rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
    exact Ioo_ae_eq_Ioc.symm
  rw [setIntegral_congr_set hae_set]
  have hfun : EqOn
      (fun x : ℝ =>
        (∫ y : AddCircle (1 : ℝ),
          (centeredArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) ((x : AddCircle (1 : ℝ)) - y) *
            (centeredArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ) y ∂AddCircle.haarAddCircle) *
          (centeredArc c).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x : AddCircle (1 : ℝ)))
      (fun x : ℝ => (Ioo (-c / 2) (c / 2)).indicator (fun t => arcConv a b |t|) x)
      (Ioo (-(1 : ℝ) / 2) (1 / 2)) := by
    intro x hx
    dsimp only
    rw [hconv_pt x hx]
    by_cases hxc : x ∈ Ioo (-c / 2) (c / 2)
    · rw [Set.indicator_of_mem ((mem_centeredArc_iff hc hx).mpr hxc), Set.indicator_of_mem hxc]
      simp
    · rw [Set.indicator_of_notMem (mt (mem_centeredArc_iff hc hx).mp hxc), Set.indicator_of_notMem hxc,
        mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hfun, setIntegral_indicator measurableSet_Ioo]
  have hsub_c : Ioo (-(1 : ℝ) / 2) (1 / 2) ∩ Ioo (-c / 2) (c / 2) = Ioo (-c / 2) (c / 2) :=
    inter_eq_right.mpr fun x hx => ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.2]⟩
  rw [hsub_c]
  have hIoo_eq_int : ∫ x in Ioo (-c / 2) (c / 2), arcConv a b |x| =
      2 * ∫ z in (0 : ℝ)..(c / 2), arcConv a b z := by
    have hc_le : -c / 2 ≤ c / 2 := by linarith [hc.1]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc_le]
    have hcont : Continuous (fun t => arcConv a b |t|) :=
      (arcConv_continuous_z a b).comp continuous_abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-c / 2) 0) (hcont.intervalIntegrable 0 (c / 2))]
    have hleft : ∫ t in (-c / 2)..0, arcConv a b |t| = ∫ t in (0 : ℝ)..(c / 2), arcConv a b t := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t => arcConv a b |t|) (a := -c / 2) (b := 0)
      simp only [neg_zero, neg_div, neg_neg, abs_neg] at hcomp
      rw [show (-c / 2 : ℝ) = -(c / 2) by ring, hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith [hc.1] : (0 : ℝ) ≤ c / 2)] at ht
      simp [abs_of_nonneg ht.1]
    have hright : ∫ t in (0 : ℝ)..(c / 2), arcConv a b |t| = ∫ t in (0 : ℝ)..(c / 2), arcConv a b t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith [hc.1] : (0 : ℝ) ≤ c / 2)] at ht
      simp [abs_of_nonneg ht.1]
    rw [hleft, hright]; ring
  rw [hIoo_eq_int]
  -- Finally: `2 ∫_0^{c/2} arcConv a b = 2 ∫_0^{1/2} arcConv a b - 2 ∫_{c/2}^{1/2} arcConv a b = a * b - arcL a b (1 - c)`!
  have hcont_z : Continuous (arcConv a b) := arcConv_continuous_z a b
  have hsplit_full : ∫ z in (0 : ℝ)..(1 / 2), arcConv a b z =
      (∫ z in (0 : ℝ)..(c / 2), arcConv a b z) + ∫ z in (c / 2)..(1 / 2), arcConv a b z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_z.intervalIntegrable _ _) (hcont_z.intervalIntegrable _ _)).symm
  have htotal : 2 * ∫ z in (0 : ℝ)..(1 / 2), arcConv a b z = a * b := by
    have h1 := arcL_eq_integral ha hb ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_div] at h1
    rw [← h1]
    unfold arcL
    rw [show a + b + 1 - 1 = a + b by ring]
    have hs : max 0 ((a + b) / 2) = (a + b) / 2 := max_eq_right (by linarith [ha.1, hb.1])
    rw [hs]
    dsimp only
    have hsc : max 0 ((a + b) / 2 - 1) = 0 := max_eq_left (by linarith [ha.2, hb.2])
    rw [hsc]
    rcases le_total a b with hle | hle
    · rw [max_eq_right (by linarith : 0 ≤ (a + b) / 2 - a),
          max_eq_left (by linarith : (a + b) / 2 - b ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : (a + b) / 2 - a ≤ 0),
          max_eq_right (by linarith : 0 ≤ (a + b) / 2 - b)]
      ring
  have hrem : 2 * ∫ z in (c / 2)..(1 / 2), arcConv a b z = arcL a b (1 - c) := by
    have h1 := arcL_eq_integral (c := 1 - c) ha hb ⟨by linarith [hc.2], by linarith [hc.1]⟩
    rw [show (1 - (1 - c)) / 2 = c / 2 by ring] at h1
    exact h1.symm
  linarith

/-- Parametric statement of Christ–Iliopoulou Theorem 1.5 (Amer. J. Math. 144 (2022), 1367–1435;
arXiv:1808.08368v2, p. 5, eq. (1.18)).
Declared as a `def : Prop` (NOT an `axiom`) so all theorems remain purely on standard axioms. -/
def ChristIliopoulouThm1_5 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (f g h : G → ℝ),
    Measurable f → Measurable g → Measurable h →
    (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ x, g x ∈ Icc (0 : ℝ) 1) → (∀ x, h x ∈ Icc (0 : ℝ) 1) →
    triplePairing G μ f g h ≤ circleUpper (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, h x ∂μ)

/-- given `ChristIliopoulouThm1_5`, on any compact connected
Hausdorff abelian group `(G, μ)` with normalized Haar probability measure and measurable
`f, g, h : G → [0, 1]`, the count of triples `(x, y, x + y)` with second function at `x + y`
is at least `arcL (∫ f) (∫ g) (∫ h)`. -/
theorem tripleCount_ge_arcL (hCI : ChristIliopoulouThm1_5)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {f g h : G → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hh01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    arcL (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, h x ∂μ) ≤
      triplePairing G μ f h g := by
  have hint (φ : G → ℝ) (hm : Measurable φ) (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) : Integrable φ μ :=
    ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(h01 x).1], (h01 x).2⟩)⟩
  have hmean_mem (φ : G → ℝ) (hm : Measurable φ) (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
      ∫ x, φ x ∂μ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg fun x => (h01 x).1
    · calc ∫ x, φ x ∂μ ≤ ∫ _ : G, (1 : ℝ) ∂μ :=
            integral_mono (hint φ hm h01) (integrable_const 1) (fun x => (h01 x).2)
        _ = 1 := by simp
  -- Apply `hCI` to `f, h, 1 - g`.
  have hcomp_meas : Measurable (fun x => 1 - g x) := measurable_const.sub hg
  have hcomp_01 : ∀ x, 1 - g x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [(hg01 x).2], by linarith [(hg01 x).1]⟩
  have hupper := hCI G μ f h (fun x => 1 - g x) hf hh hcomp_meas hf01 hh01 hcomp_01
  have hmean_comp : ∫ x, (1 - g x) ∂μ = 1 - ∫ x, g x ∂μ := by
    rw [integral_sub (integrable_const 1) (hint g hg hg01)]
    simp
  rw [hmean_comp,
    circleUpper_eq (hmean_mem f hf hf01) (hmean_mem h hh hh01)
      ⟨by linarith [(hmean_mem g hg hg01).2], by linarith [(hmean_mem g hg hg01).1]⟩,
    sub_sub_cancel] at hupper
  -- Expand `triplePairing G μ f h (1 - g) = (∫ f)(∫ h) - triplePairing G μ f h g`.
  have hconv_int : ∀ x, Integrable (fun y => f (x - y) * h y) μ := fun x =>
    ⟨((hf.comp (measurable_const.sub measurable_id)).mul hh).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 _).1, abs_of_nonneg (hh01 _).1]
        nlinarith [(hf01 (x - y)).1, (hf01 (x - y)).2, (hh01 y).1, (hh01 y).2])⟩
  have hconv_meas : Measurable (fun x => ∫ y, f (x - y) * h y ∂μ) :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : G × G => f (p.1 - p.2) * h p.2)
      (((hf.comp (measurable_fst.sub measurable_snd)).mul (hh.comp measurable_snd)).stronglyMeasurable)).measurable
  have hconv_bd : ∀ x, |∫ y, f (x - y) * h y ∂μ| ≤ 1 := fun x => by
    rw [abs_of_nonneg (integral_nonneg fun y => mul_nonneg (hf01 _).1 (hh01 _).1)]
    calc ∫ y, f (x - y) * h y ∂μ ≤ ∫ _ : G, (1 : ℝ) ∂μ :=
          integral_mono (hconv_int x) (integrable_const 1)
            (fun y => by nlinarith [(hf01 (x - y)).1, (hf01 (x - y)).2, (hh01 y).1, (hh01 y).2])
      _ = 1 := by simp
  have hconv_intG : Integrable (fun x => ∫ y, f (x - y) * h y ∂μ) μ :=
    ⟨hconv_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hconv_bd x)⟩
  have hconv_g_intG : Integrable (fun x => (∫ y, f (x - y) * h y ∂μ) * g x) μ :=
    ⟨(hconv_meas.mul hg).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg01 x).1]
        nlinarith [hconv_bd x, (hg01 x).1, (hg01 x).2])⟩
  have hexpand : triplePairing G μ f h (fun x => 1 - g x) =
      (∫ x, (∫ y, f (x - y) * h y ∂μ) ∂μ) - triplePairing G μ f h g := by
    unfold triplePairing
    have hfun : (fun x => (∫ y, f (x - y) * h y ∂μ) * (1 - g x)) =
        fun x => (∫ y, f (x - y) * h y ∂μ) - (∫ y, f (x - y) * h y ∂μ) * g x := by
      ext x; ring
    rw [hfun, integral_sub hconv_intG hconv_g_intG]
  have hprod_eq : ∫ x, (∫ y, f (x - y) * h y ∂μ) ∂μ = (∫ x, f x ∂μ) * (∫ y, h y ∂μ) := by
    have hjoint : Integrable (Function.uncurry fun x y : G => f (x - y) * h y) (μ.prod μ) :=
      ⟨((hf.comp (measurable_fst.sub measurable_snd)).mul (hh.comp measurable_snd)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
          change |f (p.1 - p.2) * h p.2| ≤ 1
          rw [abs_mul, abs_of_nonneg (hf01 _).1, abs_of_nonneg (hh01 _).1]
          nlinarith [(hf01 (p.1 - p.2)).1, (hf01 (p.1 - p.2)).2, (hh01 p.2).1, (hh01 p.2).2])⟩
    rw [MeasureTheory.integral_integral_swap hjoint]
    have hshift : ∀ y : G, ∫ x, f (x - y) * h y ∂μ = (∫ x, f x ∂μ) * h y := fun y => by
      rw [integral_mul_const]
      congr 1
      exact MeasureTheory.integral_sub_right_eq_self f y
    simp_rw [hshift, integral_const_mul]
  rw [hexpand, hprod_eq] at hupper
  rw [arcL_comm_bc]
  linarith

#print axioms arcL_continuous
#print axioms arcL_comm_ab
#print axioms arcL_comm_bc
#print axioms arcL_eq_zero_iff_Phi_eq_zero
#print axioms arcL_eq_integral
#print axioms arcL_convex_first
#print axioms arcL_convex_second
#print axioms arcL_convex_third
#print axioms circleUpper_eq
#print axioms tripleCount_ge_arcL

end Graham.ArcOverlap
