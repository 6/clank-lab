import ArcOverlap
import FourierDecay
import PathLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Part I Smooth Mollification, Scale-Energy Sum, Triangle Motion, and Telescoping

This module formalizes the core geometric and analytic building blocks of Part I:

1. **Smooth mollification `smoothArcL` of `ArcOverlap.arcL`**:
   using the explicit probability density `betaDensity t = 30 t² (1 - t)²` on `[0, 1]`,
   `smoothArcL ε` retains nonnegativity and separate convexity in all three variables,
   and converges uniformly to `arcL` at rate `O(ε)`. Combined with `PathLimit.compact_zero_transfer`
   and `ArcOverlap.arcL_eq_zero_iff_Phi_eq_zero`, vanishing in mean of `Φ` and `arcL` are equivalent
   (`arcL_zero_iff_Phi_zero_transfer`).
2. **Uniform scale-energy sum and Eq. (4) (`single_freq_E_sum_le`, `exists_shift_U_and_E_bounds`)**:
   with `Q = H^(1/20)` and `r_j = R Q^(-j-θ)`, the per-frequency sum
   `∑_{j=0}^{N-1} min(1, (H² r_j ρ)²) exp(-(r_{j+1} ρ)²)` is bounded uniformly by `83`
   for all `H ≥ 2, R > 0, θ ∈ [0, 1], ρ ≥ 0, N : ℕ`. Averaging `FourierDecay.log_shift_U_integral`
   over `θ ∈ [0, 1]` produces a single shift `θ ∈ [0, 1]` satisfying both
   `∑_{j=1}^N U_j(θ) ≤ 9 / log Q` and `∑_{j=0}^{N-1} E_j(θ) ≤ 249` (Eq. (4)).
3. **Genuine triangle motion `S`**:
   the motion `(x', t') = (x + r u i Rot_{rw/2} t, Rot_{rw} t)` is inverted by `(u, v) ↦ (-u, -v)`
   (`motion_involution`) and approximates the three linearized line positions
   `x + r u i t`, `x + t + r v i t`, `x + Z t + r w Z i t` with exact discrepancies
   `r² |u| |w| / 2`, `r² (|u| |w| + w²) / 2`, and `r |u| + H r² w² / 2`
   (`motion_discrepancy_bounds`).
4. **Cauchy–Schwarz telescoping**:
   summing the per-scale relative lower bounds gives `partI_telescope_lower_bound`.
-/

noncomputable section

namespace Graham.TriangleMotion

open MeasureTheory Filter Topology Set Real
open Graham.ArcOverlap (arcL arcL_continuous arcL_convex_first arcL_convex_second
  arcL_convex_third arcL_eq_zero_iff_Phi_eq_zero)
open Graham.FourierDecay (weightW log_shift_U_integral)
open Graham.PathLimit (Phi Phi_continuous Phi_nonneg compact_zero_transfer)

/-! ### 1. Smooth mollification of `arcL` and uniform approximation -/

/-- Explicit continuous probability density `30 t² (1 - t)²` on `[0, 1]`. -/
def betaDensity (t : ℝ) : ℝ := 30 * t ^ 2 * (1 - t) ^ 2

lemma betaDensity_nonneg (t : ℝ) : 0 ≤ betaDensity t := by
  unfold betaDensity; positivity

lemma betaDensity_continuous : Continuous betaDensity := by
  unfold betaDensity; fun_prop

lemma integral_betaDensity : ∫ t in (0 : ℝ)..1, betaDensity t = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) (betaDensity x) x := fun x _ => by
    unfold betaDensity
    have hd1 : HasDerivAt (fun t : ℝ => 10 * t ^ 3) (10 * (3 * x ^ 2)) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul (10 : ℝ))
    have hd2 : HasDerivAt (fun t : ℝ => 15 * t ^ 4) (15 * (4 * x ^ 3)) x := by
      simpa using ((hasDerivAt_pow 4 x).const_mul (15 : ℝ))
    have hd3 : HasDerivAt (fun t : ℝ => 6 * t ^ 5) (6 * (5 * x ^ 4)) x := by
      simpa using ((hasDerivAt_pow 5 x).const_mul (6 : ℝ))
    exact ((hd1.sub hd2).add hd3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (betaDensity_continuous.intervalIntegrable 0 1)]
  norm_num

/-- `arcL` is nonnegative on `[0, 1]³`. -/
theorem arcL_nonneg {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ arcL a b c := by
  rw [Graham.ArcOverlap.arcL_eq_integral ha hb hc]
  have hle : (1 - c) / 2 ≤ 1 / 2 := by linarith [hc.1]
  have hcont := Graham.ArcOverlap.arcConv_continuous_z a b
  have hnn : 0 ≤ ∫ z in ((1 - c) / 2)..(1 / 2), Graham.ArcOverlap.arcConv a b z := by
    refine intervalIntegral.integral_nonneg hle fun z _ => ?_
    unfold Graham.ArcOverlap.arcConv
    split_ifs with hab
    · exact le_max_left _ _
    · have : 0 ≤ max 0 (min (1 - a) (min (1 - b) (1 - (a + b) / 2 - z))) := le_max_left _ _
      linarith
  linarith

/-- Global Lipschitz bound for `arcL` on `[0, 1]³`:
`|arcL a' b' c' - arcL a b c| ≤ 6 * (|a' - a| + |b' - b| + |c' - c|)`. -/
theorem arcL_lipschitz {a b c a' b' c' : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |arcL a' b' c' - arcL a b c| ≤ 6 * (|a' - a| + |b' - b| + |c' - c|) := by
  have hsq_lip (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
    rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    have hsum : |x + y| ≤ 2 := (abs_add_le x y).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hmax_lip (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  set s := max 0 ((a + b + c - 1) / 2)
  set s' := max 0 ((a' + b' + c' - 1) / 2)
  have hs_le : |s| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [ha.2, hb.2, hc.2])
  have hs'_le : |s'| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [ha'.2, hb'.2, hc'.2])
  have hds : |s' - s| ≤ (|a' - a| + |b' - b| + |c' - c|) / 2 := by
    calc |s' - s| ≤ |(a' + b' + c' - 1) / 2 - (a + b + c - 1) / 2| := hmax_lip _ _
      _ = |((a' - a) + (b' - b) + (c' - c)) / 2| := by congr 1; ring
      _ = |(a' - a) + (b' - b) + (c' - c)| / 2 := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ (|a' - a| + |b' - b| + |c' - c|) / 2 := by
          have h1 := abs_add_le ((a' - a) + (b' - b)) (c' - c)
          have h2 := abs_add_le (a' - a) (b' - b)
          linarith
  have hterm_lip (x x' : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
      |max 0 (s' - x') ^ 2 - max 0 (s - x) ^ 2| ≤ 2 * (|s' - s| + |x' - x|) := by
    have h1 : |max 0 (s' - x')| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [(abs_le.mp hs'_le).2, hx'.1])
    have h2 : |max 0 (s - x)| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [(abs_le.mp hs_le).2, hx.1])
    calc |max 0 (s' - x') ^ 2 - max 0 (s - x) ^ 2|
        ≤ 2 * |max 0 (s' - x') - max 0 (s - x)| := hsq_lip _ _ h1 h2
      _ ≤ 2 * |(s' - x') - (s - x)| := mul_le_mul_of_nonneg_left (hmax_lip _ _) zero_le_two
      _ = 2 * |(s' - s) - (x' - x)| := by congr 2; ring
      _ ≤ 2 * (|s' - s| + |x' - x|) := mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two
  unfold arcL
  dsimp only
  have hsplit : (s' ^ 2 - max 0 (s' - a') ^ 2 - max 0 (s' - b') ^ 2 - max 0 (s' - c') ^ 2) -
      (s ^ 2 - max 0 (s - a) ^ 2 - max 0 (s - b) ^ 2 - max 0 (s - c) ^ 2) =
      (s' ^ 2 - s ^ 2) - (max 0 (s' - a') ^ 2 - max 0 (s - a) ^ 2) -
      (max 0 (s' - b') ^ 2 - max 0 (s - b) ^ 2) - (max 0 (s' - c') ^ 2 - max 0 (s - c) ^ 2) := by
    ring
  rw [hsplit]
  have ht1 := abs_sub ((s' ^ 2 - s ^ 2) - (max 0 (s' - a') ^ 2 - max 0 (s - a) ^ 2) -
    (max 0 (s' - b') ^ 2 - max 0 (s - b) ^ 2)) (max 0 (s' - c') ^ 2 - max 0 (s - c) ^ 2)
  have ht2 := abs_sub ((s' ^ 2 - s ^ 2) - (max 0 (s' - a') ^ 2 - max 0 (s - a) ^ 2))
    (max 0 (s' - b') ^ 2 - max 0 (s - b) ^ 2)
  have ht3 := abs_sub (s' ^ 2 - s ^ 2) (max 0 (s' - a') ^ 2 - max 0 (s - a) ^ 2)
  have h0 := hsq_lip s' s hs'_le hs_le
  have ha_l := hterm_lip a a' ha ha'
  have hb_l := hterm_lip b b' hb hb'
  have hc_l := hterm_lip c c' hc hc'
  linarith

/-- mollified approximation `Ψ_ε` to `arcL` obtained by
averaging `arcL ((1 - ε)a + εs, (1 - ε)b + εt, (1 - ε)c + εz)` against `betaDensity`. -/
def smoothArcL (ε a b c : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (∫ t in (0 : ℝ)..1,
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
          betaDensity z) * betaDensity t) * betaDensity s

/-- `smoothArcL ε` retains nonnegativity on `[0, 1]³` for `ε ∈ [0, 1]`. -/
theorem smoothArcL_nonneg {ε a b c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ smoothArcL ε a b c := by
  unfold smoothArcL
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  refine mul_nonneg ?_ (betaDensity_nonneg s)
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
  refine mul_nonneg ?_ (betaDensity_nonneg t)
  refine intervalIntegral.integral_nonneg zero_le_one fun z hz => ?_
  refine mul_nonneg ?_ (betaDensity_nonneg z)
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  exact arcL_nonneg (hmem a s ha hs) (hmem b t hb ht) (hmem c z hc hz)

private lemma smoothArcL_inner_cont (ε a b c s t : ℝ) : Continuous (fun z =>
    arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * betaDensity z) := by
  have hmap : Continuous (fun z : ℝ =>
      (((1 - ε) * a + ε * s), ((1 - ε) * b + ε * t), ((1 - ε) * c + ε * z))) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
  exact (arcL_continuous.comp hmap).mul betaDensity_continuous

private lemma smoothArcL_mid_cont (ε a b c s : ℝ) : Continuous (fun t =>
    (∫ z in (0 : ℝ)..1,
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * betaDensity z) *
      betaDensity t) := by
  refine Continuous.mul ?_ betaDensity_continuous
  have hmap : Continuous (fun p : ℝ × ℝ =>
      (((1 - ε) * a + ε * s), ((1 - ε) * b + ε * p.1), ((1 - ε) * c + ε * p.2))) :=
    continuous_const.prodMk
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
       (continuous_const.add (continuous_const.mul continuous_snd)))
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * p.1) ((1 - ε) * c + ε * p.2) *
        betaDensity p.2) :=
    (arcL_continuous.comp hmap).mul (betaDensity_continuous.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private lemma smoothArcL_out_cont (ε a b c : ℝ) : Continuous (fun s =>
    (∫ t in (0 : ℝ)..1,
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
          betaDensity z) * betaDensity t) * betaDensity s) := by
  refine Continuous.mul ?_ betaDensity_continuous
  have hmap3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (((1 - ε) * a + ε * q.1.1), ((1 - ε) * b + ε * q.1.2), ((1 - ε) * c + ε * q.2))) :=
    (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_fst))).prodMk
       (continuous_const.add (continuous_const.mul continuous_snd)))
  have h3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      arcL ((1 - ε) * a + ε * q.1.1) ((1 - ε) * b + ε * q.1.2) ((1 - ε) * c + ε * q.2) *
        betaDensity q.2) :=
    (arcL_continuous.comp hmap3).mul (betaDensity_continuous.comp continuous_snd)
  have hmid_joint : Continuous (fun p : ℝ × ℝ =>
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * p.1) ((1 - ε) * b + ε * p.2) ((1 - ε) * c + ε * z) *
          betaDensity z) * betaDensity p.2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1).mul
      (betaDensity_continuous.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hmid_joint 0 1

/-- Uniform approximation `|smoothArcL ε a b c - arcL a b c| ≤ 18 * ε` on `[0, 1]³`. -/
theorem smoothArcL_approx_arcL {ε a b c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |smoothArcL ε a b c - arcL a b c| ≤ 18 * ε := by
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      |arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) - arcL a b c| ≤
        18 * ε := by
    intro s hs t ht z hz
    have hlip := arcL_lipschitz ha hb hc (hmem a s ha hs) (hmem b t hb ht) (hmem c z hc hz)
    have hdiff (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
        |((1 - ε) * x + ε * u) - x| ≤ ε := by
      rw [show (1 - ε) * x + ε * u - x = ε * (u - x) by ring, abs_mul, abs_of_nonneg hε.1]
      have hux : |u - x| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1]⟩
      nlinarith [hε.1]
    linarith [hdiff a s ha hs, hdiff b t hb ht, hdiff c z hc hz]
  rw [abs_le]
  constructor
  · have hlo : arcL a b c - 18 * ε ≤ smoothArcL ε a b c := by
      have hc_lo : arcL a b c - 18 * ε =
          ∫ s in (0 : ℝ)..1,
            (∫ t in (0 : ℝ)..1,
              (∫ z in (0 : ℝ)..1, (arcL a b c - 18 * ε) * betaDensity z) * betaDensity t) *
              betaDensity s := by
        simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
      rw [hc_lo]; unfold smoothArcL
      refine intervalIntegral.integral_mono_on zero_le_one
        (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
            exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1)
        ((smoothArcL_out_cont ε a b c).intervalIntegrable 0 1) fun s hs => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg s)
      refine intervalIntegral.integral_mono_on zero_le_one
        (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
            exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1)
        ((smoothArcL_mid_cont ε a b c s).intervalIntegrable 0 1) fun t ht => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg t)
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1)
        ((smoothArcL_inner_cont ε a b c s t).intervalIntegrable 0 1) fun z hz => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg z)
      linarith [(abs_le.mp (hpt s hs t ht z hz)).1]
    linarith
  · have hhi : smoothArcL ε a b c ≤ arcL a b c + 18 * ε := by
      have hc_hi : arcL a b c + 18 * ε =
          ∫ s in (0 : ℝ)..1,
            (∫ t in (0 : ℝ)..1,
              (∫ z in (0 : ℝ)..1, (arcL a b c + 18 * ε) * betaDensity z) * betaDensity t) *
              betaDensity s := by
        simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
      rw [hc_hi]; unfold smoothArcL
      refine intervalIntegral.integral_mono_on zero_le_one
        ((smoothArcL_out_cont ε a b c).intervalIntegrable 0 1)
        (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
            exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1)
        fun s hs => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg s)
      refine intervalIntegral.integral_mono_on zero_le_one
        ((smoothArcL_mid_cont ε a b c s).intervalIntegrable 0 1)
        (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
            exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1)
        fun t ht => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg t)
      refine intervalIntegral.integral_mono_on zero_le_one
        ((smoothArcL_inner_cont ε a b c s t).intervalIntegrable 0 1)
        ((continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1) fun z hz => ?_
      refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg z)
      linarith [(abs_le.mp (hpt s hs t ht z hz)).2]
    linarith

/-- `smoothArcL ε` retains separate convexity in the third variable. -/
theorem smoothArcL_convex_third {ε a b : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun c => smoothArcL ε a b c) := by
  refine ⟨convex_Icc 0 1, fun c₁ hc₁ c₂ hc₂ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
  simp only [smul_eq_mul]
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  unfold smoothArcL
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      (((smoothArcL_out_cont ε a b c₁).intervalIntegrable 0 1).const_mul t₁)
      (((smoothArcL_out_cont ε a b c₂).intervalIntegrable 0 1).const_mul t₂)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((smoothArcL_out_cont ε a b (t₁ * c₁ + t₂ * c₂)).intervalIntegrable 0 1)
    ((((smoothArcL_out_cont ε a b c₁).intervalIntegrable 0 1).const_mul t₁).add
      (((smoothArcL_out_cont ε a b c₂).intervalIntegrable 0 1).const_mul t₂))
    fun s hs => ?_
  have hfact_s : ∀ A B : ℝ, t₁ * (A * betaDensity s) + t₂ * (B * betaDensity s) =
      (t₁ * A + t₂ * B) * betaDensity s := fun _ _ => by ring
  rw [hfact_s]
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg s)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      (((smoothArcL_mid_cont ε a b c₁ s).intervalIntegrable 0 1).const_mul t₁)
      (((smoothArcL_mid_cont ε a b c₂ s).intervalIntegrable 0 1).const_mul t₂)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((smoothArcL_mid_cont ε a b (t₁ * c₁ + t₂ * c₂) s).intervalIntegrable 0 1)
    ((((smoothArcL_mid_cont ε a b c₁ s).intervalIntegrable 0 1).const_mul t₁).add
      (((smoothArcL_mid_cont ε a b c₂ s).intervalIntegrable 0 1).const_mul t₂))
    fun t ht => ?_
  have hfact_t : ∀ A B : ℝ, t₁ * (A * betaDensity t) + t₂ * (B * betaDensity t) =
      (t₁ * A + t₂ * B) * betaDensity t := fun _ _ => by ring
  rw [hfact_t]
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg t)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      (((smoothArcL_inner_cont ε a b c₁ s t).intervalIntegrable 0 1).const_mul t₁)
      (((smoothArcL_inner_cont ε a b c₂ s t).intervalIntegrable 0 1).const_mul t₂)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((smoothArcL_inner_cont ε a b (t₁ * c₁ + t₂ * c₂) s t).intervalIntegrable 0 1)
    ((((smoothArcL_inner_cont ε a b c₁ s t).intervalIntegrable 0 1).const_mul t₁).add
      (((smoothArcL_inner_cont ε a b c₂ s t).intervalIntegrable 0 1).const_mul t₂))
    fun z hz => ?_
  have hfact_z : ∀ A B : ℝ, t₁ * (A * betaDensity z) + t₂ * (B * betaDensity z) =
      (t₁ * A + t₂ * B) * betaDensity z := fun _ _ => by ring
  rw [hfact_z]
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg z)
  have hconv := (arcL_convex_third (hmem a s ha hs) (hmem b t hb ht)).2
    (hmem c₁ z hc₁ hz) (hmem c₂ z hc₂ hz) ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hconv
  have hlin : (1 - ε) * (t₁ * c₁ + t₂ * c₂) + ε * z =
      t₁ * ((1 - ε) * c₁ + ε * z) + t₂ * ((1 - ε) * c₂ + ε * z) := by
    have : t₁ + t₂ = 1 := hsum
    calc (1 - ε) * (t₁ * c₁ + t₂ * c₂) + ε * z
        = (1 - ε) * (t₁ * c₁ + t₂ * c₂) + (t₁ + t₂) * (ε * z) := by rw [this, one_mul]
      _ = t₁ * ((1 - ε) * c₁ + ε * z) + t₂ * ((1 - ε) * c₂ + ε * z) := by ring
  rw [hlin]
  exact hconv

/-- on `[0, 1]³`, vanishing in mean of `Φ` is equivalent to
vanishing in mean of `arcL` (linear upper-bound transfer via `PathLimit.compact_zero_transfer`). -/
theorem arcL_zero_iff_Phi_zero_transfer :
    (∀ ε > 0, ∃ C ≥ 0, ∀ a b c : ℝ,
      a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      arcL a b c ≤ ε + C * Phi a b c) ∧
    (∀ ε > 0, ∃ C ≥ 0, ∀ a b c : ℝ,
      a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      Phi a b c ≤ ε + C * arcL a b c) := by
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  constructor
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := compact_zero_transfer hK Phi_continuous arcL_continuous
      (fun p hp => Phi_nonneg hp.1.1 hp.2.1.1 hp.2.2.1)
      (fun p hp h0 => le_of_eq ((arcL_eq_zero_iff_Phi_eq_zero hp.1 hp.2.1 hp.2.2).mpr h0)) hε
    exact ⟨C, hC0, fun a b c ha hb hc => hC (a, b, c) ⟨ha, hb, hc⟩⟩
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := compact_zero_transfer hK arcL_continuous Phi_continuous
      (fun p hp => arcL_nonneg hp.1 hp.2.1 hp.2.2)
      (fun p hp h0 => le_of_eq ((arcL_eq_zero_iff_Phi_eq_zero hp.1 hp.2.1 hp.2.2).mp h0)) hε
    exact ⟨C, hC0, fun a b c ha hb hc => hC (a, b, c) ⟨ha, hb, hc⟩⟩

/-! ### 2. Uniform scale-energy sum and Eq. (4) -/

/-- The dyadic-like scale sequence `r_0 = R`, `r_j = R * Q^(-j - θ)` for `j ≥ 1`. -/
def rScale (R Q θ : ℝ) : ℕ → ℝ
  | 0 => R
  | j + 1 => R * Q ^ (-((j + 1 : ℕ) : ℝ) - θ)

lemma rScale_pos {R Q θ : ℝ} (hR : 0 < R) (hQ : 0 < Q) (j : ℕ) : 0 < rScale R Q θ j := by
  cases j with
  | zero => exact hR
  | succ j => exact mul_pos hR (Real.rpow_pos_of_pos hQ _)

/-- Elementary geometric tail bound: `∑_{m=0}^{n-1} Q^(-2*m) ≤ 20` whenever `Q^20 ≥ 2` (`Q > 0`). -/
private lemma rpow_neg_two_sum_le {Q : ℝ} (hQ : 0 < Q) (hQ20 : (2 : ℝ) ≤ Q ^ (20 : ℝ)) (n : ℕ) :
    ∑ m ∈ Finset.range n, Q ^ (-(2 * (m : ℝ))) ≤ 20 := by
  have hQ1 : 1 ≤ Q := by
    by_contra hlt
    push Not at hlt
    have : Q ^ (20 : ℝ) ≤ 1 := Real.rpow_le_one hQ.le hlt.le (by norm_num)
    linarith
  -- Group `m = 10 * q + r` with `0 ≤ r < 10`: `Q^(-2m) ≤ Q^(-20q) ≤ (1/2)^q`.
  have hterm (m : ℕ) : Q ^ (-(2 * (m : ℝ))) ≤ ((1 / 2 : ℝ)) ^ (m / 10) := by
    have hdiv : 10 * (m / 10) ≤ m := Nat.mul_div_le m 10
    have h1 : (20 * ((m / 10 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) := by
      have : (10 : ℝ) * ((m / 10 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdiv
      linarith
    have h2 : Q ^ (-(2 * (m : ℝ))) ≤ Q ^ (-(20 * ((m / 10 : ℕ) : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have h3 : Q ^ (-(20 * ((m / 10 : ℕ) : ℝ))) = (Q ^ (20 : ℝ)) ^ (-((m / 10 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hQ.le]
      congr 1; ring
    have h4 : (Q ^ (20 : ℝ)) ^ (-((m / 10 : ℕ) : ℝ)) = ((Q ^ (20 : ℝ))⁻¹) ^ (m / 10) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    have h5 : ((Q ^ (20 : ℝ))⁻¹) ^ (m / 10) ≤ ((1 / 2 : ℝ)) ^ (m / 10) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [one_div]
      exact inv_anti₀ two_pos hQ20
    linarith
  calc ∑ m ∈ Finset.range n, Q ^ (-(2 * (m : ℝ)))
      ≤ ∑ m ∈ Finset.range n, ((1 / 2 : ℝ)) ^ (m / 10) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ ≤ ∑ m ∈ Finset.range (10 * (n / 10 + 1)), ((1 / 2 : ℝ)) ^ (m / 10) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
    _ = 10 * ∑ q ∈ Finset.range (n / 10 + 1), ((1 / 2 : ℝ)) ^ q := by
        -- Group by quotient `q = m / 10` and remainder `r = m % 10`.
        have hsum_grp : ∀ k : ℕ, ∑ m ∈ Finset.range (10 * k), ((1 / 2 : ℝ)) ^ (m / 10) =
            10 * ∑ q ∈ Finset.range k, ((1 / 2 : ℝ)) ^ q := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show 10 * (k + 1) = 10 * k + 10 by ring, Finset.sum_range_add, ih]
            conv_rhs => rw [Finset.sum_range_succ, mul_add]
            congr 1
            have hblock : ∀ r ∈ Finset.range 10, ((1 / 2 : ℝ)) ^ ((10 * k + r) / 10) =
                ((1 / 2 : ℝ)) ^ k := fun r hr => by
              rw [Finset.mem_range] at hr
              congr 1
              omega
            rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            norm_num
        exact hsum_grp (n / 10 + 1)
    _ ≤ 10 * 2 := by
        gcongr
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 10 + 1) := by positivity
        have hrew : ((1 / 2 : ℝ) ^ (n / 10 + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (n / 10 + 1) := by ring
        linarith
    _ = 20 := by norm_num

/-- uniform per-frequency bound on `∑ E_j`.
For `H ≥ 2`, `Q = H^(1/20)`, `R > 0`, `θ ∈ [0, 1]`, `ρ ≥ 0`, and any `N : ℕ`,
`∑_{j=0}^{N-1} min(1, (H² r_j ρ)²) exp(-(r_{j+1} ρ)²) ≤ 83`. -/
theorem single_freq_E_sum_le {H R θ ρ : ℝ} (hH : 2 ≤ H) (hR : 0 < R)
    (_hθ : θ ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (N : ℕ) :
    let Q := H ^ ((1 : ℝ) / 20)
    ∑ j ∈ Finset.range N,
      min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
        Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2)) ≤ 83 := by
  intro Q
  have hHpos : 0 < H := by linarith
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hHpos _
  have hQ20 : Q ^ (20 : ℝ) = H := by
    dsimp only [Q]
    rw [← Real.rpow_mul hHpos.le]
    norm_num
  have hQ20_ge : (2 : ℝ) ≤ Q ^ (20 : ℝ) := by rw [hQ20]; exact hH
  have hQ1 : 1 < Q := by
    have : (1 : ℝ) < H := by linarith
    exact Real.one_lt_rpow this (by norm_num)
  let term (j : ℕ) : ℝ :=
    min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) * Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2))
  have hterm_nonneg (j : ℕ) : 0 ≤ term j :=
    mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
  have hterm_le_one (j : ℕ) : term j ≤ 1 := by
    calc term j ≤ 1 * 1 := mul_le_mul (min_le_left _ _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
          (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  -- Separate `j = 0` from `j ≥ 1`.
  cases N with
  | zero => simp
  | succ N' =>
    rw [Finset.sum_range_succ']
    have h0 : term 0 ≤ 1 := hterm_le_one 0
    let u (k : ℕ) : ℝ := rScale R Q θ (k + 1) * ρ
    have hu_step (k : ℕ) : u (k + 1) = u k * Q ^ (-(1 : ℝ)) := by
      dsimp only [u, rScale]
      rw [show (-((k + 1 + 1 : ℕ) : ℝ) - θ) = (-((k + 1 : ℕ) : ℝ) - θ) + (-(1 : ℝ)) by
            push_cast; ring,
          Real.rpow_add hQpos]
      ring
    have hu_shift (k m : ℕ) : u (k + m) = u k * Q ^ (-(m : ℝ)) := by
      dsimp only [u, rScale]
      rw [show (-((k + m + 1 : ℕ) : ℝ) - θ) = (-((k + 1 : ℕ) : ℝ) - θ) + (-(m : ℝ)) by
            push_cast; ring,
          Real.rpow_add hQpos]
      ring
    let S_lo := (Finset.range N').filter (fun k => u k ≤ H ^ (-(2 : ℝ)))
    let S_mid := (Finset.range N').filter (fun k => H ^ (-(2 : ℝ)) < u k ∧ u k < Q ^ (2 : ℝ))
    let S_hi := (Finset.range N').filter (fun k => Q ^ (2 : ℝ) ≤ u k)
    have hpart : ∑ k ∈ Finset.range N', term (k + 1) ≤
        (∑ k ∈ S_lo, term (k + 1)) + (∑ k ∈ S_mid, term (k + 1)) + (∑ k ∈ S_hi, term (k + 1)) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun k _ h1 h2 => not_lt.mpr h1 h2.1),
        ← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
          simp only [Finset.mem_union, Finset.mem_filter, S_hi] at hk1 hk2
          rcases hk1 with ⟨_, hlo⟩ | ⟨_, _, hmid⟩
          · have hlt : H ^ (-(2 : ℝ)) < Q ^ (2 : ℝ) := by
              have h1 : H ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
              have h2 : 1 < Q ^ (2 : ℝ) := Real.one_lt_rpow hQ1 (by norm_num)
              linarith
            linarith [hk2.2]
          · linarith [hk2.2])]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hterm_nonneg (k + 1))
      simp only [Finset.mem_union, Finset.mem_filter, S_hi]
      by_cases h1 : u k ≤ H ^ (-(2 : ℝ))
      · exact Or.inl (Or.inl ⟨hk, h1⟩)
      · push Not at h1
        by_cases h2 : u k < Q ^ (2 : ℝ)
        · exact Or.inl (Or.inr ⟨hk, h1, h2⟩)
        · push Not at h2
          exact Or.inr ⟨hk, h2⟩
    -- 1. Low sum `≤ 20`.
    have hsum_lo : ∑ k ∈ S_lo, term (k + 1) ≤ 20 := by
      by_cases hne : S_lo.Nonempty
      · let k₀ := S_lo.min' hne
        have hk₀_mem : k₀ ∈ S_lo := Finset.min'_mem S_lo hne
        have hk₀_le : u k₀ ≤ H ^ (-(2 : ℝ)) := (Finset.mem_filter.mp hk₀_mem).2
        have hle_term : ∀ k ∈ S_lo, term (k + 1) ≤ Q ^ (-(2 * ((k - k₀ : ℕ) : ℝ))) := fun k hk => by
          have hk_ge : k₀ ≤ k := Finset.min'_le S_lo k hk
          have hshift : u k = u k₀ * Q ^ (-((k - k₀ : ℕ) : ℝ)) := by
            have := hu_shift k₀ (k - k₀)
            rwa [Nat.add_sub_of_le hk_ge] at this
          have hprod : H ^ 2 * u k ≤ Q ^ (-((k - k₀ : ℕ) : ℝ)) := by
            rw [hshift, ← mul_assoc]
            have hH2 : H ^ 2 * u k₀ ≤ 1 := by
              calc H ^ 2 * u k₀ ≤ H ^ 2 * H ^ (-(2 : ℝ)) := by gcongr
                _ = 1 := by
                    rw [Real.rpow_neg hHpos.le, show H ^ (2 : ℝ) = H ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast H 2]
                    field_simp
            have hq_nn : 0 ≤ Q ^ (-((k - k₀ : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hQpos _).le
            nlinarith
          have hu_nn : 0 ≤ H ^ 2 * u k := mul_nonneg (sq_nonneg H) (mul_nonneg (rScale_pos hR hQpos _).le hρ)
          calc term (k + 1) ≤ (H ^ 2 * u k) ^ 2 * 1 := by
                refine mul_le_mul (by simp [u, mul_assoc])
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
                  (Real.exp_pos _).le (sq_nonneg _)
            _ = (H ^ 2 * u k) ^ 2 := mul_one _
            _ ≤ (Q ^ (-((k - k₀ : ℕ) : ℝ))) ^ 2 := by gcongr
            _ = Q ^ (-(2 * ((k - k₀ : ℕ) : ℝ))) := by
                rw [← Real.rpow_natCast (Q ^ _) 2, ← Real.rpow_mul hQpos.le]
                congr 1; push_cast; ring
        calc ∑ k ∈ S_lo, term (k + 1)
            ≤ ∑ k ∈ S_lo, Q ^ (-(2 * ((k - k₀ : ℕ) : ℝ))) := Finset.sum_le_sum hle_term
          _ = ∑ m ∈ S_lo.image (· - k₀), Q ^ (-(2 * (m : ℝ))) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              have ha' := Finset.min'_le S_lo a ha
              have hb' := Finset.min'_le S_lo b hb
              omega
          _ ≤ ∑ m ∈ Finset.range N', Q ^ (-(2 * (m : ℝ))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
                (fun _ _ _ => (Real.rpow_pos_of_pos hQpos _).le)
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              exact Finset.mem_range.mpr (by omega)
          _ ≤ 20 := rpow_neg_two_sum_le hQpos hQ20_ge N'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
    -- 2. Middle sum `≤ 42`: at most 42 indices in `S_mid` since `Q^2 / H^(-2) = Q^42`!
    have hsum_mid : ∑ k ∈ S_mid, term (k + 1) ≤ 42 := by
      by_cases hne : S_mid.Nonempty
      · let k₀ := S_mid.min' hne
        have hk₀_mem := Finset.min'_mem S_mid hne
        have hk₀_hi : u k₀ < Q ^ (2 : ℝ) := (Finset.mem_filter.mp hk₀_mem).2.2
        have hsub : S_mid ⊆ Finset.Ico k₀ (k₀ + 42) := by
          intro k hk
          have hk_ge : k₀ ≤ k := Finset.min'_le S_mid k hk
          have hk_lo : H ^ (-(2 : ℝ)) < u k := (Finset.mem_filter.mp hk).2.1
          refine Finset.mem_Ico.mpr ⟨hk_ge, ?_⟩
          by_contra hge42
          push Not at hge42
          have hdiff : (42 : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) := by exact_mod_cast (show 42 ≤ k - k₀ by omega)
          have hshift : u k = u k₀ * Q ^ (-((k - k₀ : ℕ) : ℝ)) := by
            have := hu_shift k₀ (k - k₀)
            rwa [Nat.add_sub_of_le hk_ge] at this
          have hq42 : Q ^ (-((k - k₀ : ℕ) : ℝ)) ≤ Q ^ (-(42 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
          have huk_le : u k < H ^ (-(2 : ℝ)) := by
            have h1 : u k ≤ u k₀ * Q ^ (-(42 : ℝ)) := by
              rw [hshift]
              exact mul_le_mul_of_nonneg_left hq42 (mul_nonneg (rScale_pos hR hQpos _).le hρ)
            have h2 : u k₀ * Q ^ (-(42 : ℝ)) < Q ^ (2 : ℝ) * Q ^ (-(42 : ℝ)) :=
              mul_lt_mul_of_pos_right hk₀_hi (Real.rpow_pos_of_pos hQpos _)
            have h3 : Q ^ (2 : ℝ) * Q ^ (-(42 : ℝ)) = H ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_add hQpos, ← hQ20, ← Real.rpow_mul hQpos.le]
              congr 1; ring
            linarith
          linarith
        have hcard : S_mid.card ≤ 42 := by
          calc S_mid.card ≤ (Finset.Ico k₀ (k₀ + 42)).card := Finset.card_le_card hsub
            _ = 42 := by rw [Nat.card_Ico]; omega
        calc ∑ k ∈ S_mid, term (k + 1) ≤ ∑ _k ∈ S_mid, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => hterm_le_one (k + 1)
          _ = (S_mid.card : ℝ) := by simp
          _ ≤ 42 := by exact_mod_cast hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
    -- 3. High sum `≤ 20`: for `k ∈ S_hi`, `u (k + 1) = u k / Q ≥ Q^(k_hi - k + 1) ≥ Q^(k_hi - k)`.
    have hsum_hi : ∑ k ∈ S_hi, term (k + 1) ≤ 20 := by
      by_cases hne : S_hi.Nonempty
      · let k₁ := S_hi.max' hne
        have hk₁_mem := Finset.max'_mem S_hi hne
        have hk₁_ge : Q ^ (2 : ℝ) ≤ u k₁ := (Finset.mem_filter.mp hk₁_mem).2
        have hle_term : ∀ k ∈ S_hi, term (k + 1) ≤ Q ^ (-(2 * ((k₁ - k : ℕ) : ℝ))) := fun k hk => by
          have hk_le : k ≤ k₁ := Finset.le_max' S_hi k hk
          have hshift : u k₁ = u k * Q ^ (-((k₁ - k : ℕ) : ℝ)) := by
            have := hu_shift k (k₁ - k)
            rwa [Nat.add_sub_of_le hk_le] at this
          have hu_next : Q ^ ((k₁ - k : ℕ) : ℝ) ≤ u (k + 1) := by
            have h1 : u k = u k₁ * Q ^ ((k₁ - k : ℕ) : ℝ) := by
              rw [hshift, mul_assoc, ← Real.rpow_add hQpos, neg_add_cancel, Real.rpow_zero, mul_one]
            rw [hu_step k, h1]
            have h2 : Q ^ (2 : ℝ) * Q ^ ((k₁ - k : ℕ) : ℝ) * Q ^ (-(1 : ℝ)) =
                Q ^ (((k₁ - k : ℕ) : ℝ) + 1) := by
              rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
              congr 1; ring
            have h3 : Q ^ ((k₁ - k : ℕ) : ℝ) ≤ Q ^ (((k₁ - k : ℕ) : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
            have h4 : Q ^ (2 : ℝ) * Q ^ ((k₁ - k : ℕ) : ℝ) * Q ^ (-(1 : ℝ)) ≤
                u k₁ * Q ^ ((k₁ - k : ℕ) : ℝ) * Q ^ (-(1 : ℝ)) := by
              have hq1 : 0 ≤ Q ^ ((k₁ - k : ℕ) : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
              have hq2 : 0 ≤ Q ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos hQpos _).le
              gcongr
            linarith
          have hu_pos : 0 < u (k + 1) := lt_of_lt_of_le (Real.rpow_pos_of_pos hQpos _) hu_next
          -- `exp(-x²) ≤ 1 / x²` since `x² < x² + 1 ≤ exp(x²)`.
          have hexp_inv : Real.exp (-(u (k + 1) ^ 2)) ≤ (u (k + 1) ^ 2)⁻¹ := by
            rw [Real.exp_neg]
            refine inv_anti₀ (sq_pos_of_pos hu_pos) ?_
            linarith [Real.add_one_le_exp (u (k + 1) ^ 2)]
          calc term (k + 1) ≤ 1 * Real.exp (-(u (k + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
            _ = Real.exp (-(u (k + 1) ^ 2)) := one_mul _
            _ ≤ (u (k + 1) ^ 2)⁻¹ := hexp_inv
            _ ≤ ((Q ^ ((k₁ - k : ℕ) : ℝ)) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hQpos _))
                  (pow_le_pow_left₀ (Real.rpow_pos_of_pos hQpos _).le hu_next 2)
            _ = Q ^ (-(2 * ((k₁ - k : ℕ) : ℝ))) := by
                rw [← Real.rpow_natCast (Q ^ _) 2, ← Real.rpow_mul hQpos.le,
                  ← Real.rpow_neg hQpos.le]
                congr 1; push_cast; ring
        calc ∑ k ∈ S_hi, term (k + 1)
            ≤ ∑ k ∈ S_hi, Q ^ (-(2 * ((k₁ - k : ℕ) : ℝ))) := Finset.sum_le_sum hle_term
          _ = ∑ m ∈ S_hi.image (fun k => k₁ - k), Q ^ (-(2 * (m : ℝ))) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              have ha' := Finset.le_max' S_hi a ha
              have hb' := Finset.le_max' S_hi b hb
              omega
          _ ≤ ∑ m ∈ Finset.range N', Q ^ (-(2 * (m : ℝ))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
                (fun _ _ _ => (Real.rpow_pos_of_pos hQpos _).le)
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hk₁lt := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1
              exact Finset.mem_range.mpr (by omega)
          _ ≤ 20 := rpow_neg_two_sum_le hQpos hQ20_ge N'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
    linarith

/-- Eq. (4): for any finite spectral measure `μ`
supported on `[0, ∞)` with total mass `≤ 3`, `H ≥ 2`, `Q = H^(1/20)`, `R > 0`, and `N : ℕ`,
there exists a shift `θ ∈ [0, 1]` simultaneously achieving
`∑_{j=1}^N U_j(θ) ≤ 9 / log Q` and `∑_{j=0}^{N-1} E_j(θ) ≤ 249`. -/
theorem exists_shift_U_and_E_bounds (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ_mass : (μ Set.univ).toReal ≤ 3) (hμ_supp : μ (Iio 0) = 0)
    {H R : ℝ} (hH : 2 ≤ H) (hR : 0 < R) (N : ℕ) :
    let Q := H ^ ((1 : ℝ) / 20)
    ∃ θ ∈ Icc (0 : ℝ) 1,
      (∑ j ∈ Finset.range N, ∫ ρ, weightW (rScale R Q θ (j + 1) * ρ) ∂μ) ≤ 9 / Real.log Q ∧
      (∑ j ∈ Finset.range N,
        ∫ ρ, min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ) ≤ 249 := by
  intro Q
  have hHpos : 0 < H := by linarith
  have hQ1 : 1 < Q := Real.one_lt_rpow (by linarith : (1 : ℝ) < H) (by norm_num)
  have hQpos : 0 < Q := by linarith
  -- Part A: Uniform `E` bound holds for EVERY `θ ∈ [0, 1]`!
  have hE_all : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∑ j ∈ Finset.range N,
        ∫ ρ, min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ) ≤ 249 := by
    intro θ hθ
    have hint (j : ℕ) : Integrable (fun ρ =>
        min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2))) μ := by
      have hcont : Continuous (fun ρ : ℝ =>
          min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
            Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2))) := by fun_prop
      refine ⟨hcont.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
        (Eventually.of_forall fun ρ => ?_)⟩
      have hnn : 0 ≤ min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2)) :=
        mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
              (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    rw [← integral_finsetSum (Finset.range N) (fun j _ => hint j)]
    have hae : ∀ᵐ ρ ∂μ, (∑ j ∈ Finset.range N,
        min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2))) ≤ 83 := by
      have hmem : ∀ᵐ ρ ∂μ, ρ ∉ Iio (0 : ℝ) := by
        rw [ae_iff]
        have : {a : ℝ | ¬a ∉ Iio (0 : ℝ)} = Iio (0 : ℝ) := by ext a; simp
        rw [this]; exact hμ_supp
      filter_upwards [hmem] with ρ hρ
      exact single_freq_E_sum_le hH hR hθ (not_lt.mp hρ) N
    calc ∫ ρ, (∑ j ∈ Finset.range N,
          min 1 ((H ^ 2 * rScale R Q θ j * ρ) ^ 2) *
            Real.exp (-((rScale R Q θ (j + 1) * ρ) ^ 2))) ∂μ
        ≤ ∫ _ : ℝ, (83 : ℝ) ∂μ :=
          integral_mono_ae (integrable_finsetSum (Finset.range N) fun j _ => hint j)
            (integrable_const 83) hae
      _ = 83 * (μ Set.univ).toReal := by rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ 83 * 3 := by gcongr
      _ = 249 := by norm_num
  -- Part B: Average `F(θ) = ∑_{j=1}^N ∫ weightW(r_j(θ) ρ) dμ` over `θ ∈ [0, 1]`.
  let F : ℝ → ℝ := fun θ => ∑ j ∈ Finset.range N, ∫ ρ, weightW (rScale R Q θ (j + 1) * ρ) ∂μ
  have hW_cont : Continuous (fun z : ℝ => weightW z) := by
    unfold weightW
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hev : (fun x => if x ≤ 0 then (0 : ℝ) else min x (x ^ (-(1 : ℝ) / 2))) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hz] with x hx
        simp [le_of_lt (Set.mem_Iio.mp hx)]
      exact continuousAt_const.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun x hx => ?_⟩
      simp only [le_refl, ↓reduceIte, Real.dist_eq, sub_zero] at hx ⊢
      split_ifs with hx0
      · simpa using hε
      · push Not at hx0
        have hnn : 0 ≤ min x (x ^ (-(1 : ℝ) / 2)) :=
          le_min hx0.le (Real.rpow_pos_of_pos hx0 _).le
        rw [abs_of_nonneg hnn]
        exact lt_of_le_of_lt (min_le_left _ _) (by rwa [abs_of_pos hx0] at hx)
    · have hev : (fun x => if x ≤ 0 then (0 : ℝ) else min x (x ^ (-(1 : ℝ) / 2))) =ᶠ[𝓝 z]
          fun x => min x (x ^ (-(1 : ℝ) / 2)) := by
        filter_upwards [Ioi_mem_nhds hz] with x hx
        simp [not_le.mpr (Set.mem_Ioi.mp hx)]
      have hc : ContinuousAt (fun x : ℝ => min x (x ^ (-(1 : ℝ) / 2))) z :=
        continuousAt_id.min (continuousAt_id.rpow continuousAt_const (Or.inl hz.ne'))
      exact hc.congr hev.symm
  have hW_bd (z : ℝ) : ‖weightW z‖ ≤ 1 := by
    have hnn : 0 ≤ weightW z := by
      unfold weightW; split_ifs with h
      · exact le_rfl
      · push Not at h; exact le_min h.le (Real.rpow_pos_of_pos h _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold weightW; split_ifs with h
    · exact zero_le_one
    · push Not at h
      rcases le_total z 1 with h1 | h1
      · exact (min_le_left _ _).trans h1
      · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
  -- Apply Fubini to `∫ θ in (0:ℝ)..1, F θ`.
  have hF_int_le : ∫ θ in (0 : ℝ)..1, F θ ≤ 9 / Real.log Q := by
    have hterm_int (j : ℕ) : Integrable (fun p : ℝ × ℝ => weightW (rScale R Q p.1 (j + 1) * p.2))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
      have hcont : Continuous (fun p : ℝ × ℝ => weightW (rScale R Q p.1 (j + 1) * p.2)) := by
        refine hW_cont.comp (Continuous.mul ?_ continuous_snd)
        unfold rScale
        exact continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_fst)
          (fun _ => Or.inl hQpos.ne'))
      exact ⟨hcont.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
        (Eventually.of_forall fun p => hW_bd _)⟩
    have hF_term_eq (j : ℕ) : ∫ θ in (0 : ℝ)..1, (∫ ρ, weightW (rScale R Q θ (j + 1) * ρ) ∂μ) =
        ∫ ρ, (∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ)) ∂μ := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap (hterm_int j)
    have hF_cont (j : ℕ) : Continuous (fun θ : ℝ => ∫ ρ, weightW (rScale R Q θ (j + 1) * ρ) ∂μ) := by
      refine continuous_of_dominated
        (bound := fun _ => (1 : ℝ))
        (fun θ => (hW_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (fun θ => Eventually.of_forall fun ρ => hW_bd _)
        (integrable_const 1)
        (Eventually.of_forall fun ρ => ?_)
      refine hW_cont.comp (Continuous.mul ?_ continuous_const)
      unfold rScale
      exact continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
        (fun _ => Or.inl hQpos.ne'))
    have hsum_swap : ∫ θ in (0 : ℝ)..1, F θ =
        ∫ ρ, (∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ)) ∂μ := by
      dsimp only [F]
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hF_cont j).intervalIntegrable 0 1)]
      simp_rw [hF_term_eq]
      rw [← integral_finsetSum (Finset.range N) (fun j _ => by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact (hterm_int j).integral_prod_right)]
    rw [hsum_swap]
    have hae_rho : ∀ᵐ ρ ∂μ,
        (∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ)) ≤
          3 / Real.log Q := by
      have hmem : ∀ᵐ ρ ∂μ, ρ ∉ Iio (0 : ℝ) := by
        rw [ae_iff]
        have : {a : ℝ | ¬a ∉ Iio (0 : ℝ)} = Iio (0 : ℝ) := by ext a; simp
        rw [this]; exact hμ_supp
      filter_upwards [hmem] with ρ hρ
      have hρ0 : 0 ≤ ρ := not_lt.mp hρ
      rcases eq_or_lt_of_le hρ0 with rfl | hρpos
      · have hzero : ∀ j : ℕ, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * 0) = 0 := fun j => by
          simp [weightW]
        simp_rw [hzero, Finset.sum_const_zero]
        exact div_nonneg (by norm_num) (Real.log_pos hQ1).le
      · have hshift_eq : ∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ) =
            ∫ θ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 N, weightW (R * Q ^ (-(j : ℝ) - θ) * ρ) := by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro a _ b _ hab; dsimp only at hab; omega
            · intro k hk
              rw [Finset.mem_coe, Finset.mem_Icc] at hk
              exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
            · intro j _; rfl
          · intro j _
            have hc : Continuous (fun θ : ℝ => weightW (R * Q ^ (-(j : ℝ) - θ) * ρ)) :=
              hW_cont.comp ((continuous_const.mul (continuous_const.rpow
                (continuous_const.sub continuous_id) (fun _ => Or.inl hQpos.ne'))).mul continuous_const)
            exact hc.intervalIntegrable 0 1
        rw [hshift_eq]
        exact log_shift_U_integral hR hQ1 hρpos N
    have hsum_int : Integrable (fun ρ => ∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ)) μ :=
      integrable_finsetSum (Finset.range N) fun j _ => by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact (hterm_int j).integral_prod_right
    calc ∫ ρ, (∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..1, weightW (rScale R Q θ (j + 1) * ρ)) ∂μ
        ≤ ∫ _ : ℝ, (3 / Real.log Q) ∂μ := integral_mono_ae hsum_int (integrable_const _) hae_rho
      _ = (3 / Real.log Q) * (μ Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ (3 / Real.log Q) * 3 := by
          exact mul_le_mul_of_nonneg_left hμ_mass (div_nonneg (by norm_num) (Real.log_pos hQ1).le)
      _ = 9 / Real.log Q := by ring
  -- Since `∫_0^1 F(θ) dθ ≤ 9 / log Q` and `F` is continuous on `[0, 1]`, some `θ ∈ [0, 1]` has `F(θ) ≤ 9 / log Q`!
  have hF_continuous : Continuous F := by
    refine continuous_finsetSum (Finset.range N) fun j _ => ?_
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun θ => (hW_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (fun θ => Eventually.of_forall fun ρ => hW_bd _)
      (integrable_const 1)
      (Eventually.of_forall fun ρ => ?_)
    refine hW_cont.comp (Continuous.mul ?_ continuous_const)
    unfold rScale
    exact continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
      (fun _ => Or.inl hQpos.ne'))
  obtain ⟨θ, hθ, hθ_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    hF_continuous.continuousOn
  refine ⟨θ, hθ, ?_, hE_all θ hθ⟩
  have hle_int : F θ ≤ ∫ s in (0 : ℝ)..1, F s := by
    have h1 : F θ = ∫ _ in (0 : ℝ)..1, F θ := by simp
    rw [h1]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hF_continuous.intervalIntegrable 0 1) fun s hs => hθ_min hs
  linarith

/-! ### 3. Genuine triangle motion `S` and Taylor discrepancy bounds -/

/-- Counterclockwise rotation by angle `α` in `ℂ`. -/
def rot (α : ℝ) (t : ℂ) : ℂ := Complex.exp (Complex.I * α) * t

/-- Genuine triangle motion `t' = Rot_{rw} t`. -/
def motionT (r w : ℝ) (t : ℂ) : ℂ := rot (r * w) t

/-- Genuine triangle motion `x' = x + r u i Rot_{rw/2} t`. -/
def motionX (r u w : ℝ) (x t : ℂ) : ℂ :=
  x + (r * u : ℂ) * Complex.I * rot (r * w / 2) t

/-- changing the signs of `u` and `v` (hence `w = v - u`)
is the exact inverse of the genuine triangle motion `(x, t) ↦ (x', t')`. -/
theorem motion_involution (r u w : ℝ) (x t : ℂ) :
    motionX r (-u) (-w) (motionX r u w x t) (motionT r w t) = x ∧
    motionT r (-w) (motionT r w t) = t := by
  have hrot_add (α β : ℝ) (z : ℂ) : rot α (rot β z) = rot (α + β) z := by
    unfold rot
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hrot_zero (z : ℂ) : rot 0 z = z := by
    unfold rot; simp
  constructor
  · unfold motionX motionT
    rw [hrot_add]
    have hangle : r * -w / 2 + r * w = r * w / 2 := by ring
    rw [hangle]
    push_cast
    ring
  · unfold motionT
    rw [hrot_add, show r * -w + r * w = 0 by ring, hrot_zero]

/-- Elementary complex exponential Lipschitz bound `‖e^{iα} - 1‖ ≤ |α|`. -/
lemma norm_exp_I_mul_sub_one_le (α : ℝ) :
    ‖Complex.exp (Complex.I * α) - 1‖ ≤ |α| := by
  have hftc : Complex.exp (Complex.I * α) - 1 =
      ∫ s in (0 : ℝ)..α, Complex.I * Complex.exp (Complex.I * s) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * t))
          (Complex.I * Complex.exp (Complex.I * s)) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => Complex.I * Complex.exp (Complex.I * s)).intervalIntegrable 0 α)]
    simp
  rw [hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) α, ‖Complex.I * Complex.exp (Complex.I * s)‖ ≤ 1 := fun s _ => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Elementary second-order Taylor bound `‖e^{iα} - 1 - iα‖ ≤ α² / 2`. -/
lemma norm_exp_I_mul_sub_one_sub_I_mul_le (α : ℝ) :
    ‖Complex.exp (Complex.I * α) - 1 - Complex.I * α‖ ≤ α ^ 2 / 2 := by
  have hftc : Complex.exp (Complex.I * α) - 1 - Complex.I * α =
      ∫ s in (0 : ℝ)..α, Complex.I * (Complex.exp (Complex.I * s) - 1) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * t) - 1 - Complex.I * t)
          (Complex.I * (Complex.exp (Complex.I * s) - 1)) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      have h2 := (h1.cexp.sub_const 1).sub h1
      exact h2.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ =>
        Complex.I * (Complex.exp (Complex.I * s) - 1)).intervalIntegrable 0 α)]
    simp
  rw [hftc]
  have h_id (a b : ℝ) : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
    have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := fun x _ =>
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
    ring
  rcases le_total 0 α with hα | hα
  · calc ‖∫ s in (0 : ℝ)..α, Complex.I * (Complex.exp (Complex.I * s) - 1)‖
        ≤ ∫ s in (0 : ℝ)..α, s :=
          intervalIntegral.norm_integral_le_of_norm_le hα
            (Eventually.of_forall fun s hs => by
              rw [norm_mul, Complex.norm_I, one_mul]
              exact (norm_exp_I_mul_sub_one_le s).trans (by rw [abs_of_nonneg hs.1.le]))
            (continuous_id.intervalIntegrable 0 α)
      _ = α ^ 2 / 2 := by rw [h_id]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ s in α..0, Complex.I * (Complex.exp (Complex.I * s) - 1)‖
        ≤ ∫ s in α..0, (-s) :=
          intervalIntegral.norm_integral_le_of_norm_le hα
            (Eventually.of_forall fun s hs => by
              rw [norm_mul, Complex.norm_I, one_mul]
              exact (norm_exp_I_mul_sub_one_le s).trans (by rw [abs_of_nonpos hs.2]))
            (continuous_neg.intervalIntegrable α 0)
      _ = α ^ 2 / 2 := by rw [intervalIntegral.integral_neg, h_id]; ring

/-- exact discrepancy bounds between the genuine triangle
motion `(x', x' + t', x' + Z t')` and the three linearized line positions
`(x + r u i t, x + t + r v i t, x + Z t + r w Z i t)` where `w = v - u`, `‖t‖ = 1`, `‖Z‖ = H`. -/
theorem motion_discrepancy_bounds {r u v H : ℝ} (hr : 0 ≤ r) {t x Z : ℂ}
    (ht : ‖t‖ = 1) (hZ : ‖Z‖ = H) :
    let w := v - u
    ‖motionX r u w x t - (x + (r * u : ℂ) * Complex.I * t)‖ ≤ r ^ 2 * |u| * |w| / 2 ∧
    ‖(motionX r u w x t + motionT r w t) - (x + t + (r * v : ℂ) * Complex.I * t)‖ ≤
      r ^ 2 * (|u| * |w| / 2 + w ^ 2 / 2) ∧
    ‖(motionX r u w x t + Z * motionT r w t) - (x + Z * t + (r * w : ℂ) * Z * Complex.I * t)‖ ≤
      r * |u| + H * r ^ 2 * w ^ 2 / 2 := by
  intro w
  -- Vertex 1 discrepancy: `r u i (e^{i rw/2} - 1) t`.
  have hv1 : ‖motionX r u w x t - (x + (r * u : ℂ) * Complex.I * t)‖ ≤ r ^ 2 * |u| * |w| / 2 := by
    unfold motionX rot
    have hfactor : x + (r * u : ℂ) * Complex.I * (Complex.exp (Complex.I * ↑(r * w / 2)) * t) -
        (x + (r * u : ℂ) * Complex.I * t) =
        (r * u : ℂ) * Complex.I * (Complex.exp (Complex.I * ↑(r * w / 2)) - 1) * t := by ring
    rw [hfactor, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, ht, mul_one]
    have hru : ‖(r * u : ℂ)‖ = r * |u| := by
      rw [show (r * u : ℂ) = ((r * u : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    rw [hru]
    have hlip := norm_exp_I_mul_sub_one_le (r * w / 2)
    have habs : |r * w / 2| = r * |w| / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hr, show |(2 : ℝ)| = 2 by norm_num]
    rw [habs] at hlip
    calc r * |u| * ‖Complex.exp (Complex.I * ↑(r * w / 2)) - 1‖
        ≤ r * |u| * (r * |w| / 2) := mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = r ^ 2 * |u| * |w| / 2 := by ring
  -- Helper for `‖(e^{i rw} - 1 - i rw) t‖ ≤ r² w² / 2`.
  have hrot2 : ‖(motionT r w t - t - (r * w : ℂ) * Complex.I * t)‖ ≤ r ^ 2 * w ^ 2 / 2 := by
    unfold motionT rot
    have hfactor : Complex.exp (Complex.I * ↑(r * w)) * t - t - (r * w : ℂ) * Complex.I * t =
        (Complex.exp (Complex.I * ↑(r * w)) - 1 - Complex.I * ↑(r * w)) * t := by
      push_cast; ring
    rw [hfactor, norm_mul, ht, mul_one]
    calc ‖Complex.exp (Complex.I * ↑(r * w)) - 1 - Complex.I * ↑(r * w)‖
        ≤ (r * w) ^ 2 / 2 := norm_exp_I_mul_sub_one_sub_I_mul_le (r * w)
      _ = r ^ 2 * w ^ 2 / 2 := by ring
  -- Vertex 2 discrepancy: sum of Vertex 1 discrepancy and `hrot2` (since `u + w = v`).
  have hv2 : ‖(motionX r u w x t + motionT r w t) - (x + t + (r * v : ℂ) * Complex.I * t)‖ ≤
      r ^ 2 * (|u| * |w| / 2 + w ^ 2 / 2) := by
    have hdecomp : (motionX r u w x t + motionT r w t) - (x + t + (r * v : ℂ) * Complex.I * t) =
        (motionX r u w x t - (x + (r * u : ℂ) * Complex.I * t)) +
        (motionT r w t - t - (r * w : ℂ) * Complex.I * t) := by
      have hv_eq : (v : ℂ) = (u : ℂ) + (w : ℂ) := by dsimp only [w]; push_cast; ring
      rw [hv_eq]; ring
    rw [hdecomp]
    calc ‖_ + _‖ ≤ ‖motionX r u w x t - (x + (r * u : ℂ) * Complex.I * t)‖ +
            ‖motionT r w t - t - (r * w : ℂ) * Complex.I * t‖ := norm_add_le _ _
      _ ≤ r ^ 2 * |u| * |w| / 2 + r ^ 2 * w ^ 2 / 2 := add_le_add hv1 hrot2
      _ = r ^ 2 * (|u| * |w| / 2 + w ^ 2 / 2) := by ring
  -- Vertex 3 discrepancy: `x' - x` (norm `r |u|`) plus `Z * (t' - t - i rw t)` (norm `≤ H r² w² / 2`).
  have hv3 : ‖(motionX r u w x t + Z * motionT r w t) - (x + Z * t + (r * w : ℂ) * Z * Complex.I * t)‖ ≤
      r * |u| + H * r ^ 2 * w ^ 2 / 2 := by
    have hdecomp : (motionX r u w x t + Z * motionT r w t) - (x + Z * t + (r * w : ℂ) * Z * Complex.I * t) =
        (motionX r u w x t - x) + Z * (motionT r w t - t - (r * w : ℂ) * Complex.I * t) := by
      ring
    rw [hdecomp]
    have hshift_x : ‖motionX r u w x t - x‖ = r * |u| := by
      unfold motionX rot
      rw [add_sub_cancel_left, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, ht, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr]
    calc ‖_ + _‖ ≤ ‖motionX r u w x t - x‖ + ‖Z * (motionT r w t - t - (r * w : ℂ) * Complex.I * t)‖ :=
            norm_add_le _ _
      _ = r * |u| + H * ‖motionT r w t - t - (r * w : ℂ) * Complex.I * t‖ := by
            rw [hshift_x, norm_mul, hZ]
      _ ≤ r * |u| + H * (r ^ 2 * w ^ 2 / 2) := by
            have hHnn : 0 ≤ H := hZ ▸ norm_nonneg Z
            gcongr
      _ = r * |u| + H * r ^ 2 * w ^ 2 / 2 := by ring
  exact ⟨hv1, hv2, hv3⟩

/-! ### 4. Telescoping conclusion of Part I -/

/-- summing the per-scale lower bounds
`Ψ(j+1) - Ψ(j) ≥ -(C λ + δ) E_j - C_λ (U_j + √(U_j E_j))` via Cauchy–Schwarz yields
a global lower bound in terms of `∑ E_j` and `∑ U_j`. -/
theorem partI_telescope_lower_bound {C C_lam lam δ : ℝ}
    (hClam : 0 ≤ C_lam)
    (Ψ U E : ℕ → ℝ) (hU : ∀ j, 0 ≤ U j) (hE : ∀ j, 0 ≤ E j)
    (N : ℕ)
    (hstep : ∀ j ∈ Finset.range N,
      -(C * lam + δ) * E j - C_lam * (U j + Real.sqrt (U j * E j)) ≤ Ψ (j + 1) - Ψ j) :
    -(C * lam + δ) * (∑ j ∈ Finset.range N, E j) -
      C_lam * ((∑ j ∈ Finset.range N, U j) +
        Real.sqrt (∑ j ∈ Finset.range N, U j) * Real.sqrt (∑ j ∈ Finset.range N, E j)) ≤
      Ψ N - Ψ 0 := by
  -- 1. Telescope `Ψ N - Ψ 0 = ∑_{j=0}^{N-1} (Ψ(j+1) - Ψ(j))`.
  have htel : Ψ N - Ψ 0 = ∑ j ∈ Finset.range N, (Ψ (j + 1) - Ψ j) :=
    (Finset.sum_range_sub Ψ N).symm
  -- 2. Cauchy–Schwarz for `∑ √(U_j E_j)`.
  have hcs : ∑ j ∈ Finset.range N, Real.sqrt (U j * E j) ≤
      Real.sqrt (∑ j ∈ Finset.range N, U j) * Real.sqrt (∑ j ∈ Finset.range N, E j) := by
    have hsq : (∑ j ∈ Finset.range N, Real.sqrt (U j * E j)) ^ 2 ≤
        (∑ j ∈ Finset.range N, U j) * (∑ j ∈ Finset.range N, E j) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun j => Real.sqrt (U j)) (fun j => Real.sqrt (E j))
      have hcongr1 : (∑ j ∈ Finset.range N, Real.sqrt (U j) * Real.sqrt (E j)) =
          ∑ j ∈ Finset.range N, Real.sqrt (U j * E j) :=
        Finset.sum_congr rfl fun j _ => (Real.sqrt_mul (hU j) (E j)).symm
      have hcongr2 : (∑ j ∈ Finset.range N, Real.sqrt (U j) ^ 2) = ∑ j ∈ Finset.range N, U j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hU j)
      have hcongr3 : (∑ j ∈ Finset.range N, Real.sqrt (E j) ^ 2) = ∑ j ∈ Finset.range N, E j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hE j)
      rwa [hcongr1, hcongr2, hcongr3] at h1
    have hUsum : 0 ≤ ∑ j ∈ Finset.range N, U j := Finset.sum_nonneg fun j _ => hU j
    have hEsum : 0 ≤ ∑ j ∈ Finset.range N, E j := Finset.sum_nonneg fun j _ => hE j
    calc ∑ j ∈ Finset.range N, Real.sqrt (U j * E j)
        ≤ Real.sqrt ((∑ j ∈ Finset.range N, Real.sqrt (U j * E j)) ^ 2) := by
            rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt ((∑ j ∈ Finset.range N, U j) * (∑ j ∈ Finset.range N, E j)) :=
            Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ j ∈ Finset.range N, U j) * Real.sqrt (∑ j ∈ Finset.range N, E j) :=
            Real.sqrt_mul hUsum _
  -- 3. Sum `hstep` over `range N`.
  have hsum := Finset.sum_le_sum hstep
  rw [← htel] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hCcs : C_lam * ∑ j ∈ Finset.range N, Real.sqrt (U j * E j) ≤
      C_lam * (Real.sqrt (∑ j ∈ Finset.range N, U j) * Real.sqrt (∑ j ∈ Finset.range N, E j)) :=
    mul_le_mul_of_nonneg_left hcs hClam
  linarith

/-! ### 5. Involution symmetrization for the linear term Eq. (5) -/

/-- for any measure-preserving involution `S` on `(Ω, μ)`,
`∫ F (a ∘ S - a) = -(1/2) ∫ (F ∘ S - F)(a ∘ S - a)`. -/
theorem involution_symmetrization_identity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → Ω}
    (hS_mp : MeasurePreserving S μ μ) (hS_inv : Function.Involutive S)
    {F a : Ω → ℝ}
    (hFa : Integrable (fun ω => F ω * a ω) μ)
    (hFSa : Integrable (fun ω => F ω * a (S ω)) μ) :
    ∫ ω, F ω * (a (S ω) - a ω) ∂μ =
      -(1 / 2 : ℝ) * ∫ ω, (F (S ω) - F ω) * (a (S ω) - a ω) ∂μ := by
  let hS_measEquiv : MeasurableEquiv Ω Ω :=
    { toFun := S
      invFun := S
      left_inv := hS_inv
      right_inv := hS_inv
      measurable_toFun := hS_mp.measurable
      measurable_invFun := hS_mp.measurable }
  have hS_emb : MeasurableEmbedding S := hS_measEquiv.measurableEmbedding
  have hcomp_eq : ∀ g : Ω → ℝ, ∫ ω, g (S ω) ∂μ = ∫ ω, g ω ∂μ := fun g =>
    hS_mp.integral_comp hS_emb g
  have h1 : ∫ ω, F (S ω) * a ω ∂μ = ∫ ω, F ω * a (S ω) ∂μ := by
    have h := hcomp_eq (fun ω => F ω * a (S ω))
    simpa [hS_inv.eq_iff, Function.Involutive.comp_self, hS_inv _] using h
  have h2 : ∫ ω, F (S ω) * a (S ω) ∂μ = ∫ ω, F ω * a ω ∂μ :=
    hcomp_eq (fun ω => F ω * a ω)
  have hFSa_int : Integrable (fun ω => F (S ω) * a ω) μ := by
    have := hS_mp.integrable_comp_of_integrable hFSa
    simpa [Function.comp_def, hS_inv _] using this
  have hFSaS_int : Integrable (fun ω => F (S ω) * a (S ω)) μ :=
    hS_mp.integrable_comp_of_integrable hFa
  have hLHS : ∫ ω, F ω * (a (S ω) - a ω) ∂μ =
      (∫ ω, F ω * a (S ω) ∂μ) - ∫ ω, F ω * a ω ∂μ := by
    have heq : (fun ω => F ω * (a (S ω) - a ω)) = fun ω => F ω * a (S ω) - F ω * a ω := by
      ext ω; ring
    rw [heq, integral_sub hFSa hFa]
  have hsub1 : Integrable (fun ω => F (S ω) * a (S ω) - F (S ω) * a ω) μ := hFSaS_int.sub hFSa_int
  have hsub2 : Integrable (fun ω => F ω * a (S ω) - F ω * a ω) μ := hFSa.sub hFa
  have hRHS : ∫ ω, (F (S ω) - F ω) * (a (S ω) - a ω) ∂μ =
      2 * ((∫ ω, F ω * a ω ∂μ) - ∫ ω, F ω * a (S ω) ∂μ) := by
    have heq : (fun ω => (F (S ω) - F ω) * (a (S ω) - a ω)) =
        fun ω => (F (S ω) * a (S ω) - F (S ω) * a ω) - (F ω * a (S ω) - F ω * a ω) := by
      ext ω; ring
    rw [heq, integral_sub hsub1 hsub2,
      integral_sub hFSaS_int hFSa_int, integral_sub hFSa hFa, h1, h2]
    ring
  rw [hLHS, hRHS]
  ring

/-- decomposition of the linear term `∫ F (a' ∘ S - a)` for a
measure-preserving involution `S`, writing `Δ = a' - a`:
`∫ F (a' ∘ S - a) = -(1/2) ∫ (F ∘ S - F)(a ∘ S - a) + ∫ (F ∘ S - F) Δ + ∫ F Δ`. -/
theorem linear_term_symmetrization_reduction {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → Ω}
    (hS_mp : MeasurePreserving S μ μ) (hS_inv : Function.Involutive S)
    {F a a' : Ω → ℝ}
    (hFa : Integrable (fun ω => F ω * a ω) μ)
    (hFSa : Integrable (fun ω => F ω * a (S ω)) μ)
    (hFa' : Integrable (fun ω => F ω * a' ω) μ)
    (hFSa' : Integrable (fun ω => F ω * a' (S ω)) μ) :
    ∫ ω, F ω * (a' (S ω) - a ω) ∂μ =
      -(1 / 2 : ℝ) * ∫ ω, (F (S ω) - F ω) * (a (S ω) - a ω) ∂μ +
      ∫ ω, (F (S ω) - F ω) * (a' ω - a ω) ∂μ +
      ∫ ω, F ω * (a' ω - a ω) ∂μ := by
  let hS_measEquiv : MeasurableEquiv Ω Ω :=
    { toFun := S
      invFun := S
      left_inv := hS_inv
      right_inv := hS_inv
      measurable_toFun := hS_mp.measurable
      measurable_invFun := hS_mp.measurable }
  have hS_emb : MeasurableEmbedding S := hS_measEquiv.measurableEmbedding
  have hcomp_eq : ∀ g : Ω → ℝ, ∫ ω, g (S ω) ∂μ = ∫ ω, g ω ∂μ := fun g =>
    hS_mp.integral_comp hS_emb g
  have hFS_Δ : Integrable (fun ω => F (S ω) * (a' ω - a ω)) μ := by
    have h1 : Integrable (fun ω => F (S ω) * a' ω) μ := by
      have := hS_mp.integrable_comp_of_integrable hFSa'
      simpa [Function.comp_def, hS_inv _] using this
    have h2 : Integrable (fun ω => F (S ω) * a ω) μ := by
      have := hS_mp.integrable_comp_of_integrable hFSa
      simpa [Function.comp_def, hS_inv _] using this
    have heq : (fun ω => F (S ω) * (a' ω - a ω)) = fun ω => F (S ω) * a' ω - F (S ω) * a ω := by
      ext ω; ring
    rw [heq]; exact h1.sub h2
  have hF_Δ : Integrable (fun ω => F ω * (a' ω - a ω)) μ := by
    have heq : (fun ω => F ω * (a' ω - a ω)) = fun ω => F ω * a' ω - F ω * a ω := by ext ω; ring
    rw [heq]; exact hFa'.sub hFa
  have hF_SΔ : Integrable (fun ω => F ω * (a' (S ω) - a (S ω))) μ := by
    have heq : (fun ω => F ω * (a' (S ω) - a (S ω))) = fun ω => F ω * a' (S ω) - F ω * a (S ω) := by
      ext ω; ring
    rw [heq]; exact hFSa'.sub hFSa
  have hF_Sa_a : Integrable (fun ω => F ω * (a (S ω) - a ω)) μ := by
    have heq : (fun ω => F ω * (a (S ω) - a ω)) = fun ω => F ω * a (S ω) - F ω * a ω := by
      ext ω; ring
    rw [heq]; exact hFSa.sub hFa
  have hsplit : ∫ ω, F ω * (a' (S ω) - a ω) ∂μ =
      (∫ ω, F ω * (a (S ω) - a ω) ∂μ) + ∫ ω, F ω * (a' (S ω) - a (S ω)) ∂μ := by
    have heq : (fun ω => F ω * (a' (S ω) - a ω)) =
        fun ω => F ω * (a (S ω) - a ω) + F ω * (a' (S ω) - a (S ω)) := by ext ω; ring
    rw [heq, integral_add hF_Sa_a hF_SΔ]
  have hshift : ∫ ω, F ω * (a' (S ω) - a (S ω)) ∂μ = ∫ ω, F (S ω) * (a' ω - a ω) ∂μ := by
    have h := hcomp_eq (fun ω => F ω * (a' (S ω) - a (S ω)))
    simpa [hS_inv _] using h.symm
  have hdiff : ∫ ω, (F (S ω) - F ω) * (a' ω - a ω) ∂μ =
      (∫ ω, F (S ω) * (a' ω - a ω) ∂μ) - ∫ ω, F ω * (a' ω - a ω) ∂μ := by
    have heq : (fun ω => (F (S ω) - F ω) * (a' ω - a ω)) =
        fun ω => F (S ω) * (a' ω - a ω) - F ω * (a' ω - a ω) := by ext ω; ring
    rw [heq, integral_sub hFS_Δ hF_Δ]
  rw [hsplit, involution_symmetrization_identity hS_mp hS_inv hFa hFSa, hshift, hdiff]
  ring

#print axioms arcL_nonneg
#print axioms arcL_lipschitz
#print axioms smoothArcL_nonneg
#print axioms smoothArcL_approx_arcL
#print axioms smoothArcL_convex_third
#print axioms arcL_zero_iff_Phi_zero_transfer
#print axioms single_freq_E_sum_le
#print axioms exists_shift_U_and_E_bounds
#print axioms motion_involution
#print axioms motion_discrepancy_bounds
#print axioms partI_telescope_lower_bound
#print axioms involution_symmetrization_identity
#print axioms linear_term_symmetrization_reduction

end Graham.TriangleMotion
