import ArcOverlap
import CompactFourierLimit
import DiskAvg
import PathLimit
import Periodization
import RelativeError
import TorusFourier
import TriangleMotion
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Part I, Eq. (1): Torus Smoothing at Unequal Scales and Local Planar Corollary

This module formalizes Part I, Eq. (1) together
with its sequential local planar smoothing corollary via `Periodization`:

1. **Bridge `CompactFourierLimit.eq2_tendsto_smoothArcL` → `RelativeError.eq3_relative_error`**.
2. **Parseval shift-gradient bounds and second partial derivatives of `smoothArcL ε`**.
3. **Genuine triangle motion `S` on `T2 × UnitAddCircle × domainD`**, measure-preserving
   involution, symmetrization reduction, and the linear-term bound Eq. (5).
4. **Line-to-triangle replacement and single-step `smoothArcL` lower bound**.
5. **Telescoping, `M → ∞`, `λ → 0`, `ε → 0`, disk comparison, and `Φ ↔ arcL` transfer**
   yielding `eq1_torus_smoothing` and `local_smoothing_seq`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate ENNReal Interval Classical

namespace Graham.TorusSmoothing

open Graham.TorusFourier
open Graham.TriangleMotion (smoothArcL smoothArcL_nonneg smoothArcL_approx_arcL
  arcL_zero_iff_Phi_zero_transfer rScale rScale_pos rot motionT motionX
  motion_involution motion_discrepancy_bounds partI_telescope_lower_bound
  involution_symmetrization_identity linear_term_symmetrization_reduction
  betaDensity betaDensity_nonneg betaDensity_continuous integral_betaDensity
  arcL_nonneg arcL_lipschitz)
open Graham.RelativeError (intervalI domainD nuAvg subInterval Eq2SmoothProp
  d1SmoothArcL d2SmoothArcL d3SmoothArcL d12SmoothArcL d13SmoothArcL d23SmoothArcL
  d1SmoothArcL_bound d2SmoothArcL_bound d3SmoothArcL_bound
  d12SmoothArcL_bound d13SmoothArcL_bound d23SmoothArcL_bound
  lipConst1 lipConst2
  d1SmoothArcL_lipschitz d2SmoothArcL_lipschitz d3SmoothArcL_lipschitz
  smoothArcL_second_order_taylor nuAvg_const
  smoothArcL_continuous d1SmoothArcL_continuous d2SmoothArcL_continuous d3SmoothArcL_continuous
  betaDensity' betaDensity'_continuous hasDerivAt_betaDensity
  betaDensity_zero betaDensity_one betaDensity'_zero betaDensity'_one
  abs_betaDensity_le abs_betaDensity'_le weightedArcL
  weightedArcL_comm_ab weightedArcL_comm_bc weightedArcL_comm_ac
  weightedArcL_outer_arg_cont abs_weightedArcL_le
  hasDerivAt_smoothArcL_1 hasDerivAt_smoothArcL_2 hasDerivAt_smoothArcL_3
  hasDerivAt_d1SmoothArcL_2 hasDerivAt_d1SmoothArcL_3 hasDerivAt_d2SmoothArcL_3
  smoothArcL_le_one)
open Graham.PathLimit (Phi Phi_continuous Phi_nonneg)
open Graham.ArcOverlap (arcL arcL_continuous)

/-! ### 1. Angle Parametrization on `UnitAddCircle` and Basic Integral Bridges -/

/-- Unit complex direction `e^{iθ}`. -/
def dir (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

/-- Unit complex direction indexed by `UnitAddCircle = AddCircle (1 : ℝ)`. -/
def uVec (φ : UnitAddCircle) : ℂ := (AddCircle.toCircle φ : ℂ)

lemma dir_norm (θ : ℝ) : ‖dir θ‖ = 1 := by
  unfold dir
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma uVec_norm (φ : UnitAddCircle) : ‖uVec φ‖ = 1 := by
  unfold uVec
  exact Circle.norm_coe _

lemma uVec_continuous : Continuous uVec :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle)

lemma uVec_measurable : Measurable uVec :=
  uVec_continuous.measurable

lemma uVec_coe (t : ℝ) : uVec (t : UnitAddCircle) = dir (2 * Real.pi * t) := by
  unfold uVec dir
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := t)
  simp only [fourier_apply, one_zsmul, Int.cast_one] at h
  rw [h]
  congr 1
  push_cast
  ring

lemma uVec_add (φ₁ φ₂ : UnitAddCircle) : uVec (φ₁ + φ₂) = uVec φ₁ * uVec φ₂ := by
  unfold uVec
  rw [AddCircle.toCircle_add, Circle.coe_mul]

/-- Angle rotation offset on `UnitAddCircle` corresponding to radians `α`. -/
def rotOff (α : ℝ) : UnitAddCircle := ((α / (2 * Real.pi) : ℝ) : UnitAddCircle)

lemma uVec_add_rotOff (φ : UnitAddCircle) (α : ℝ) :
    uVec (φ + rotOff α) = rot α (uVec φ) := by
  rw [uVec_add, rotOff, uVec_coe]
  unfold rot dir
  have h : 2 * Real.pi * (α / (2 * Real.pi)) = α := by
    field_simp [Real.pi_ne_zero]
  rw [h, mul_comm]

lemma rotOff_add (α β : ℝ) : rotOff (α + β) = rotOff α + rotOff β := by
  unfold rotOff
  rw [add_div, QuotientAddGroup.mk_add]

lemma rotOff_zero : rotOff 0 = 0 := by
  unfold rotOff
  simp

lemma rotOff_neg (α : ℝ) : rotOff (-α) = -rotOff α := by
  unfold rotOff
  rw [neg_div, QuotientAddGroup.mk_neg]

lemma continuous_rotOff : Continuous rotOff :=
  QuotientAddGroup.continuous_mk.comp (continuous_id.div_const _)

lemma integral_Ioo_two_pi_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Equivalence between Haar average on `UnitAddCircle` and normalized integral on `(0, 2π)`. -/
lemma integral_uVec_eq_intervalIntegral (g : ℂ → ℝ) :
    ∫ φ : UnitAddCircle, g (uVec φ) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (dir θ) := by
  have hpre : ∫ φ : UnitAddCircle, g (uVec φ) = ∫ t in (0 : ℝ)..1, g (uVec (t : UnitAddCircle)) := by
    have h := @AddCircle.integral_preimage 1 ⟨one_pos⟩ _ _ _ (0 : ℝ) (fun φ : UnitAddCircle => g (uVec φ))
    simp only [zero_add] at h
    rw [intervalIntegral.integral_of_le zero_le_one]
    change ∫ φ : AddCircle (1 : ℝ), g (uVec φ) ∂AddCircle.haarAddCircle = _
    have hvol : (@MeasureTheory.volume (AddCircle (1 : ℝ)) (AddCircle.measureSpace 1)) =
        AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol]
    exact h.symm
  rw [hpre]
  simp_rw [uVec_coe]
  have hcomp := intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ => g (dir θ))
    (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi) (by positivity)
  simp only [mul_zero, mul_one, smul_eq_mul, one_div] at hcomp ⊢
  exact hcomp

lemma integral_uVec_eq_Ioo (g : ℂ → ℝ) :
    ∫ φ : UnitAddCircle, g (uVec φ) =
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (dir θ) := by
  rw [integral_Ioo_two_pi_eq_intervalIntegral, integral_uVec_eq_intervalIntegral]

lemma integral_uVec_eq_intervalIntegral_add (g : ℂ → ℝ) (α : ℝ) :
    ∫ φ : UnitAddCircle, g (uVec (φ + rotOff α)) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (dir (θ + α)) := by
  have h1 : (fun φ : UnitAddCircle => g (uVec (φ + rotOff α))) =
      fun φ => g (rot α (uVec φ)) := funext fun φ => by rw [uVec_add_rotOff]
  rw [h1, integral_uVec_eq_intervalIntegral (fun z => g (rot α z))]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  unfold rot dir
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Elementary Cauchy–Schwarz inequality for integrals of bounded measurable functions. -/
lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * (∫ x, f x * g x ∂μ) + B := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by
      ext x; ring
    have hint1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have hint2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hint12 : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := hint1.add hint2
    rw [hexp, integral_add hint12 hg2, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : (∫ x, f x * g x ∂μ) ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      have hI_ne : ∫ x, f x * g x ∂μ ≠ 0 := by
        intro h0; rw [h0, hA0] at hgt; norm_num at hgt
      have hq := hquad (-(B + 1) / (2 * ∫ x, f x * g x ∂μ))
      rw [hA0, mul_zero, zero_add] at hq
      have hsimp : 2 * (-(B + 1) / (2 * ∫ x, f x * g x ∂μ)) * (∫ x, f x * g x ∂μ) + B = -1 := by
        field_simp [hI_ne]; ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (-(∫ x, f x * g x ∂μ) / A)
      have hmul : A * ((-(∫ x, f x * g x ∂μ) / A) ^ 2 * A +
          2 * (-(∫ x, f x * g x ∂μ) / A) * (∫ x, f x * g x ∂μ) + B) =
          A * B - (∫ x, f x * g x ∂μ) ^ 2 := by
        field_simp [hApos.ne']; ring
      have hnn := mul_nonneg hApos.le hq
      linarith
  calc |∫ x, f x * g x ∂μ|
      = Real.sqrt ((∫ x, f x * g x ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-! ### 2. Bridge from `ChristIliopoulouThm1_5` to `RelativeError.eq3_relative_error` -/

/-- Discharges `RelativeError.Eq2SmoothProp ε` from `CompactFourierLimit.eq2_tendsto_smoothArcL`. -/
lemma eq2SmoothProp_of_CI (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Eq2SmoothProp ε := by
  intro a_n b_n c_n a b c L ha_m hb_m hc_m ha01 hb01 hc01 ha hb hc ha_lim hb_lim hc_lim hL
  exact Graham.CompactFourierLimit.eq2_tendsto_smoothArcL hCI
    ⟨hε.1.le, by linarith [hε.2]⟩ a_n b_n c_n a b c L
    ha_m hb_m hc_m ha01 hb01 hc01 ha hb hc ha_lim hb_lim hc_lim hL

/-- Eq. (3) directly from `ChristIliopoulouThm1_5`. -/
theorem eq3_from_CI (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {ε lam : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hlam : 0 < lam) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧
      ∀ (A₁ A₂ A₃ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ),
        Measurable A₁ → Measurable A₂ → Measurable A₃ →
        (∀ u, A₁ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₂ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₃ u ∈ Set.Icc (0 : ℝ) 1) →
        a₁ ∈ Set.Icc (0 : ℝ) 1 → a₂ ∈ Set.Icc (0 : ℝ) 1 → a₃ ∈ Set.Icc (0 : ℝ) 1 →
        -lam * ((∫ u in intervalI, (A₁ u - a₁) ^ 2) +
                (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
                (∫ u in intervalI, (A₃ u - a₃) ^ 2))
        - C * ∑ k : Fin N, ((∫ u in subInterval N k, (A₁ u - a₁)) ^ 2 +
                            (∫ u in subInterval N k, (A₂ u - a₂)) ^ 2 +
                            (∫ u in subInterval N k, (A₃ u - a₃)) ^ 2)
        ≤ nuAvg (fun p =>
            smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
            - smoothArcL ε a₁ a₂ a₃
            - d1SmoothArcL ε a₁ a₂ a₃ * (A₁ p.1 - a₁)
            - d2SmoothArcL ε a₁ a₂ a₃ * (A₂ p.2 - a₂)
            - d3SmoothArcL ε a₁ a₂ a₃ * (A₃ (p.2 - p.1) - a₃)) :=
  Graham.RelativeError.eq3_relative_error hε hlam (eq2SmoothProp_of_CI hCI hε)

/-! ### 3. Parseval General Shift Bounds and Annulus Control of `specU` -/

/-- Exact Parseval identity for `∫ x : T2, (gaussAvg L σ f (shiftL L δ x) - gaussAvg L σ f x)^2`. -/
lemma gaussAvg_shift_L2_eq_tsum {L σ : ℝ} (hσ : 0 < σ) (δ : ℂ)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L σ f (shiftL L δ x) - gaussAvg L σ f x) ^ 2 =
      ∑' k : Fin 2 → ℤ,
        ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
          Real.exp (-2 * (σ * freqNorm L k) ^ 2) * energy f k := by
  have hg_meas : Measurable (gaussAvg L σ f) := gaussAvg_measurable hf
  have hg_mem : ∀ x, gaussAvg L σ f x ∈ Set.Icc 0 1 := gaussAvg_mem_Icc hσ hf hf01
  have hsh_meas : Measurable (fun x : T2 => gaussAvg L σ f (shiftL L δ x)) :=
    hg_meas.comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id))
  have hsh_mem : ∀ x, gaussAvg L σ f (shiftL L δ x) ∈ Set.Icc 0 1 := fun x => hg_mem _
  have hdiff_memLp : MemLp (fun x : T2 => gaussAvg L σ f (shiftL L δ x) - gaussAvg L σ f x) 2 MeasureTheory.volume :=
    (memLp_of_Icc hsh_meas hsh_mem).sub (memLp_of_Icc hg_meas hg_mem)
  rw [← tsum_energy_eq hdiff_memLp]
  congr 1; ext k
  unfold energy
  rw [fCoeff_sub ((memLp_of_Icc hsh_meas hsh_mem).integrable one_le_two)
      ((memLp_of_Icc hg_meas hg_mem).integrable one_le_two),
    fCoeff_shiftL, mFourierCoeff_gaussAvg hσ hf hf01]
  have hfact : Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) *
      ((Real.exp (-(σ * freqNorm L k) ^ 2) : ℂ) * fCoeff f k) -
      (Real.exp (-(σ * freqNorm L k) ^ 2) : ℂ) * fCoeff f k =
      (Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1) *
      (Real.exp (-(σ * freqNorm L k) ^ 2) : ℂ) * fCoeff f k := by ring
  rw [hfact, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

/-- Arbitrary-displacement `L²` bound for `gaussAvg L (D * s) f` controlled by `(‖δ‖ / (D * s))² * specE`. -/
theorem gaussAvg_shift_L2_le_E_general {L D H r s : ℝ} (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (δ : ℂ)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * s) f (shiftL L δ x) - gaussAvg L (D * s) f x) ^ 2 ≤
      (‖δ‖ / (D * s)) ^ 2 * specE L D H r s f := by
  have hDs : 0 < D * s := mul_pos hD hs
  rw [gaussAvg_shift_L2_eq_tsum hDs δ hf hf01]
  unfold specE Graham.FourierDecay.gaussM
  rw [← tsum_mul_left]
  have hsum_rhs : Summable (fun k : Fin 2 → ℤ =>
      (‖δ‖ / (D * s)) ^ 2 *
        (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Real.exp (-(s * D * freqNorm L k) ^ 2) * energy f k)) :=
    (summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left _
  have hpt : ∀ k : Fin 2 → ℤ,
      ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
        Real.exp (-2 * (D * s * freqNorm L k) ^ 2) * energy f k ≤
      (‖δ‖ / (D * s)) ^ 2 *
        (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Real.exp (-(s * D * freqNorm L k) ^ 2) * energy f k) := by
    intro k
    set ρ := freqNorm L k
    have hρ : 0 ≤ ρ := freqNorm_nonneg L k
    have hexp_lip : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 ≤
        (‖δ‖ * ρ) ^ 2 := by
      have h1 : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ≤
          |innerR (freqVec L k) δ| := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le _
      have h2 : |innerR (freqVec L k) δ| ≤ ρ * ‖δ‖ := abs_innerR_le (freqVec L k) δ
      have h3 : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ≤ ‖δ‖ * ρ := by
        linarith
      nlinarith [norm_nonneg (Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1)]
    have hmain : (D * s * ρ) ^ 2 * Real.exp (-(D * s * ρ) ^ 2) ≤
        min 1 ((H ^ 2 * r * D * ρ) ^ 2) := by
      refine le_min ?_ ?_
      · have h1 : (D * s * ρ) ^ 2 ≤ Real.exp ((D * s * ρ) ^ 2) := by
          linarith [Real.add_one_le_exp ((D * s * ρ) ^ 2)]
        have hpos : 0 < Real.exp ((D * s * ρ) ^ 2) := Real.exp_pos _
        rw [Real.exp_neg]
        calc (D * s * ρ) ^ 2 * (Real.exp ((D * s * ρ) ^ 2))⁻¹
            ≤ Real.exp ((D * s * ρ) ^ 2) * (Real.exp ((D * s * ρ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      · have hH2 : (1 : ℝ) ≤ H ^ 2 := by nlinarith
        have hle : D * s * ρ ≤ H ^ 2 * r * D * ρ := by
          have h1 : s ≤ H ^ 2 * r := by nlinarith [hs.le]
          have h2 : D * ρ * s ≤ D * ρ * (H ^ 2 * r) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hD.le hρ)
          linarith
        have hsq : (D * s * ρ) ^ 2 ≤ (H ^ 2 * r * D * ρ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
        have hexp1 : Real.exp (-(D * s * ρ) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        exact (mul_le_of_le_one_right (sq_nonneg _) hexp1).trans hsq
    have hcomb : (‖δ‖ * ρ) ^ 2 * Real.exp (-2 * (D * s * ρ) ^ 2) ≤
        (‖δ‖ / (D * s)) ^ 2 *
          (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2)) := by
      have hexp2 : Real.exp (-2 * (D * s * ρ) ^ 2) =
          Real.exp (-(D * s * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      have hident : (‖δ‖ * ρ) ^ 2 * (Real.exp (-(D * s * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2)) =
          (‖δ‖ / (D * s)) ^ 2 * (((D * s * ρ) ^ 2 * Real.exp (-(D * s * ρ) ^ 2)) *
            Real.exp (-(s * D * ρ) ^ 2)) := by
        field_simp [hDs.ne']
      rw [hident]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le) (sq_nonneg _)
    have hstep1 : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
          Real.exp (-2 * (D * s * ρ) ^ 2) ≤
        (‖δ‖ * ρ) ^ 2 * Real.exp (-2 * (D * s * ρ) ^ 2) :=
      mul_le_mul_of_nonneg_right hexp_lip (Real.exp_pos _).le
    have hstep := (hstep1.trans hcomb)
    calc ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
            Real.exp (-2 * (D * s * ρ) ^ 2) * energy f k
        ≤ ((‖δ‖ / (D * s)) ^ 2 *
            (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2))) * energy f k :=
          mul_le_mul_of_nonneg_right hstep (energy_nonneg f k)
      _ = (‖δ‖ / (D * s)) ^ 2 *
            (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2) * energy f k) := by
          ring
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
        Real.exp (-2 * (D * s * freqNorm L k) ^ 2) * energy f k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (energy_nonneg f k))
      hpt hsum_rhs
  exact hsum_lhs.tsum_le_tsum hpt hsum_rhs

/-- Arbitrary-displacement `L²` bound for `gaussAvg L (D * H^2 * r) f` controlled by
`(‖δ‖ / (D * H^2 * r))² * specE`. -/
theorem gaussAvg_shift_H2_L2_le_E_general {L D H r s : ℝ} (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (δ : ℂ)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * H ^ 2 * r) f (shiftL L δ x) - gaussAvg L (D * H ^ 2 * r) f x) ^ 2 ≤
      (‖δ‖ / (D * H ^ 2 * r)) ^ 2 * specE L D H r s f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hσ : 0 < D * H ^ 2 * r := by positivity
  rw [gaussAvg_shift_L2_eq_tsum hσ δ hf hf01]
  unfold specE Graham.FourierDecay.gaussM
  rw [← tsum_mul_left]
  have hsum_rhs : Summable (fun k : Fin 2 → ℤ =>
      (‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
        (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Real.exp (-(s * D * freqNorm L k) ^ 2) * energy f k)) :=
    (summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left _
  have hpt : ∀ k : Fin 2 → ℤ,
      ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
        Real.exp (-2 * (D * H ^ 2 * r * freqNorm L k) ^ 2) * energy f k ≤
      (‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
        (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Real.exp (-(s * D * freqNorm L k) ^ 2) * energy f k) := by
    intro k
    set ρ := freqNorm L k
    have hρ : 0 ≤ ρ := freqNorm_nonneg L k
    have hexp_lip : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 ≤
        (‖δ‖ * ρ) ^ 2 := by
      have h1 : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ≤
          |innerR (freqVec L k) δ| := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le _
      have h2 : |innerR (freqVec L k) δ| ≤ ρ * ‖δ‖ := abs_innerR_le (freqVec L k) δ
      have h3 : ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ≤ ‖δ‖ * ρ := by
        linarith
      nlinarith [norm_nonneg (Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1)]
    have hmain : (D * H ^ 2 * r * ρ) ^ 2 * Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) ≤
        min 1 ((H ^ 2 * r * D * ρ) ^ 2) := by
      refine le_min ?_ ?_
      · have h1 : (D * H ^ 2 * r * ρ) ^ 2 ≤ Real.exp ((D * H ^ 2 * r * ρ) ^ 2) := by
          linarith [Real.add_one_le_exp ((D * H ^ 2 * r * ρ) ^ 2)]
        have hpos : 0 < Real.exp ((D * H ^ 2 * r * ρ) ^ 2) := Real.exp_pos _
        rw [Real.exp_neg]
        calc (D * H ^ 2 * r * ρ) ^ 2 * (Real.exp ((D * H ^ 2 * r * ρ) ^ 2))⁻¹
            ≤ Real.exp ((D * H ^ 2 * r * ρ) ^ 2) * (Real.exp ((D * H ^ 2 * r * ρ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      · have hexp1 : Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have heq : (D * H ^ 2 * r * ρ) ^ 2 = (H ^ 2 * r * D * ρ) ^ 2 := by ring
        rw [heq] at hexp1 ⊢
        exact mul_le_of_le_one_right (sq_nonneg _) hexp1
    have hexp_mono : Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) ≤ Real.exp (-(s * D * ρ) ^ 2) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hH2 : (1 : ℝ) ≤ H ^ 2 := by nlinarith
      have h1 : s ≤ H ^ 2 * r := by nlinarith [hs.le]
      have h2 : s * D * ρ ≤ D * H ^ 2 * r * ρ := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hD.le hρ)
        linarith
      exact pow_le_pow_left₀ (by positivity) h2 2
    have hcomb : (‖δ‖ * ρ) ^ 2 * Real.exp (-2 * (D * H ^ 2 * r * ρ) ^ 2) ≤
        (‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
          (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2)) := by
      have hexp2 : Real.exp (-2 * (D * H ^ 2 * r * ρ) ^ 2) =
          Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) * Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      have hident : (‖δ‖ * ρ) ^ 2 *
            (Real.exp (-(D * H ^ 2 * r * ρ) ^ 2) * Real.exp (-(D * H ^ 2 * r * ρ) ^ 2)) =
          (‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
            (((D * H ^ 2 * r * ρ) ^ 2 * Real.exp (-(D * H ^ 2 * r * ρ) ^ 2)) *
              Real.exp (-(D * H ^ 2 * r * ρ) ^ 2)) := by
        field_simp [hσ.ne']
      rw [hident]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hmain hexp_mono (Real.exp_pos _).le (le_min zero_le_one (sq_nonneg _)))
        (sq_nonneg _)
    have hstep := (mul_le_mul_of_nonneg_right hexp_lip (Real.exp_pos _).le).trans hcomb
    calc ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
            Real.exp (-2 * (D * H ^ 2 * r * ρ) ^ 2) * energy f k
        ≤ ((‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
            (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2))) * energy f k :=
          mul_le_mul_of_nonneg_right hstep (energy_nonneg f k)
      _ = (‖δ‖ / (D * H ^ 2 * r)) ^ 2 *
            (min 1 ((H ^ 2 * r * D * ρ) ^ 2) * Real.exp (-(s * D * ρ) ^ 2) * energy f k) := by
          ring
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      ‖Complex.exp (Complex.I * (innerR (freqVec L k) δ : ℂ)) - 1‖ ^ 2 *
        Real.exp (-2 * (D * H ^ 2 * r * freqNorm L k) ^ 2) * energy f k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (energy_nonneg f k))
      hpt hsum_rhs
  exact hsum_lhs.tsum_le_tsum hpt hsum_rhs

/-- Bounding `specU L D r f` by `1 / √K` plus the spectral energy in the closed annulus
`1 / K ≤ (D * r) * freqNorm L k ≤ K`. -/
theorem specU_le_annulus {L D r K : ℝ} (hK : 1 < K)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    specU L D r f ≤
      1 / Real.sqrt K +
        ∑' k : Fin 2 → ℤ,
          if 1 / K ≤ (D * r) * freqNorm L k ∧ (D * r) * freqNorm L k ≤ K then energy f k else 0 := by
  have hKpos : 0 < K := by linarith
  have hsqrtK : 1 ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK.le
  have hinv_le : 1 / K ≤ 1 / Real.sqrt K := by
    have hle : Real.sqrt K ≤ K := by
      have h1 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hle
  unfold specU
  have hsum_e : Summable (energy f) := summable_energy (memLp_of_Icc hf hf01)
  have hsum_ann : Summable (fun k : Fin 2 → ℤ =>
      if 1 / K ≤ (D * r) * freqNorm L k ∧ (D * r) * freqNorm L k ≤ K then energy f k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact energy_nonneg f k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact energy_nonneg f k]) hsum_e
  have hpt : ∀ k : Fin 2 → ℤ,
      Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k ≤
        (1 / Real.sqrt K) * energy f k +
          (if 1 / K ≤ (D * r) * freqNorm L k ∧ (D * r) * freqNorm L k ≤ K then energy f k else 0) := by
    intro k
    set z := r * D * freqNorm L k
    have hz_eq : (D * r) * freqNorm L k = z := by dsimp [z]; ring
    rw [hz_eq]
    by_cases hmem : 1 / K ≤ z ∧ z ≤ K
    · simp only [hmem, and_self, ↓reduceIte]
      have h1 : Graham.FourierDecay.weightW z * energy f k ≤ 1 * energy f k :=
        mul_le_mul_of_nonneg_right (weightW_le_one z) (energy_nonneg f k)
      have h2 : 0 ≤ (1 / Real.sqrt K) * energy f k :=
        mul_nonneg (by positivity) (energy_nonneg f k)
      linarith
    · simp only [hmem, ↓reduceIte, add_zero]
      refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg f k)
      unfold Graham.FourierDecay.weightW
      split_ifs with hz0
      · positivity
      · push Not at hz0
        by_cases hlo : z < 1 / K
        · exact (min_le_left _ _).trans (hlo.le.trans hinv_le)
        · push Not at hlo
          have hhi : K < z := lt_of_not_ge fun hle => hmem ⟨hlo, hle⟩
          refine (min_le_right _ _).trans ?_
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hz0.le,
            ← Real.sqrt_eq_rpow, ← one_div]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (Real.sqrt_le_sqrt hhi.le)
  have hsum_lhs := summable_specU L D r (memLp_of_Icc hf hf01)
  have hle := hsum_lhs.tsum_le_tsum hpt ((hsum_e.mul_left (1 / Real.sqrt K)).add hsum_ann)
  rw [Summable.tsum_add (hsum_e.mul_left _) hsum_ann, tsum_mul_left] at hle
  have h1 : (1 / Real.sqrt K) * (∑' k : Fin 2 → ℤ, energy f k) ≤ 1 / Real.sqrt K :=
    mul_le_of_le_one_right (by positivity) (tsum_energy_le_one hf hf01)
  linarith

/-! ### 4. Full Second Partial Derivatives of `smoothArcL` and Coarse Inverse-Gradient Pairing -/

/-- Second derivative of `betaDensity t = 30 t² (1 - t)²`. -/
def betaDensity'' (t : ℝ) : ℝ := 60 * (1 - 6 * t + 6 * t ^ 2)

lemma betaDensity''_continuous : Continuous betaDensity'' := by
  unfold betaDensity''; fun_prop

lemma hasDerivAt_betaDensity' (t : ℝ) : HasDerivAt betaDensity' (betaDensity'' t) t := by
  unfold betaDensity' betaDensity''
  have h1 : HasDerivAt (fun x : ℝ => 60 * x) 60 t := by
    simpa using (hasDerivAt_id t).const_mul (60 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  exact ((h1.mul h2).mul h3).congr_deriv (by simp only [Pi.mul_apply]; ring)

lemma abs_betaDensity''_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |betaDensity'' t| ≤ 60 := by
  unfold betaDensity''
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (t - 1 / 2 : ℝ)]
  · nlinarith [ht.1, ht.2]

private def betaDensity'Ext (t : ℝ) : ℝ := if t ∈ Set.Icc (0 : ℝ) 1 then betaDensity' t else 0
private def betaDensity''Ext (t : ℝ) : ℝ := if t ∈ Set.Icc (0 : ℝ) 1 then betaDensity'' t else 0

private lemma integral_betaDensity''Ext_zero (q : ℝ) :
    ∫ t in (0 : ℝ)..q, betaDensity''Ext t = betaDensity'Ext q := by
  rcases le_or_gt q 0 with hq0 | hq0
  · have hzero : ∫ t in (0 : ℝ)..q, betaDensity''Ext t = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hq0]
      have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc q 0)), betaDensity''Ext t = 0 := by
        have hsing : MeasureTheory.volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        have hmem : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc q 0)), t ∈ Set.Ioc q 0 ∧ t ≠ 0 := by
          refine (ae_restrict_mem measurableSet_Ioc).and ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne : ∀ᵐ t ∂MeasureTheory.volume, t ∉ ({(0 : ℝ)} : Set ℝ) := by
            rw [ae_iff]; simp [hsing]
          filter_upwards [hne] with t ht _
          exact ht
        filter_upwards [hmem] with t ⟨ht, ht0⟩
        have hlt : t < 0 := lt_of_le_of_ne ht.2 ht0
        simp [betaDensity''Ext, not_le.mpr hlt]
      rw [integral_congr_ae hae, integral_zero, neg_zero]
    rw [hzero]
    rcases eq_or_lt_of_le hq0 with rfl | hlt
    · simp [betaDensity'Ext, betaDensity'_zero]
    · simp [betaDensity'Ext, not_le.mpr hlt]
  · rcases le_or_gt q 1 with hq1 | hq1
    · have hmemq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.le, hq1⟩
      have heq : ∫ t in (0 : ℝ)..q, betaDensity''Ext t = ∫ t in (0 : ℝ)..q, betaDensity'' t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hq0.le] at ht
        have htm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hq1⟩
        simp [betaDensity''Ext, htm]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_betaDensity' t) (betaDensity''_continuous.intervalIntegrable 0 q),
        betaDensity'_zero, sub_zero]
      simp [betaDensity'Ext, hmemq]
    · have hint1 : IntervalIntegrable betaDensity''Ext MeasureTheory.volume 0 1 := by
        refine (betaDensity''_continuous.intervalIntegrable 0 1).congr ?_
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        simp [betaDensity''Ext, htm]
      have hint2 : IntervalIntegrable betaDensity''Ext MeasureTheory.volume 1 q := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        intro t ht
        rw [Set.uIoc_of_le hq1.le] at ht
        simp [betaDensity''Ext, not_le.mpr ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpart1 : ∫ t in (0 : ℝ)..1, betaDensity''Ext t = 0 := by
        have heq : ∫ t in (0 : ℝ)..1, betaDensity''Ext t = ∫ t in (0 : ℝ)..1, betaDensity'' t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le zero_le_one] at ht
          simp [betaDensity''Ext, ht]
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hasDerivAt_betaDensity' t) (betaDensity''_continuous.intervalIntegrable 0 1),
          betaDensity'_one, betaDensity'_zero, sub_self]
      have hpart2 : ∫ t in (1 : ℝ)..q, betaDensity''Ext t = 0 := by
        rw [intervalIntegral.integral_of_le hq1.le]
        have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 1 q)), betaDensity''Ext t = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp [betaDensity''Ext, not_le.mpr ht.1]
        rw [integral_congr_ae hae, integral_zero]
      rw [hpart1, hpart2, add_zero]
      simp [betaDensity'Ext, not_le.mpr hq1]

private lemma integral_betaDensity''Ext (p q : ℝ) :
    ∫ t in p..q, betaDensity''Ext t = betaDensity'Ext q - betaDensity'Ext p := by
  have hint_all : ∀ a b : ℝ, IntervalIntegrable betaDensity''Ext MeasureTheory.volume a b := by
    intro a b
    have hmeas : Measurable betaDensity''Ext :=
      Measurable.ite measurableSet_Icc betaDensity''_continuous.measurable measurable_const
    have hbd : ∀ t, ‖betaDensity''Ext t‖ ≤ 60 := fun t => by
      rw [Real.norm_eq_abs]; unfold betaDensity''Ext
      split_ifs with hm
      · exact abs_betaDensity''_le t hm
      · norm_num
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    exact ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 60)
      (Eventually.of_forall hbd)⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 p) (hint_all p q)
  rw [integral_betaDensity''Ext_zero q, integral_betaDensity''Ext_zero p] at hsplit
  linarith

/-- Core 1D differentiation of `x ↦ ∫₀¹ G((1-ε)x + εs) β'(s) ds` via Fubini + FTC on `β''Ext`. -/
lemma hasDerivAt_mollify_beta' {G : ℝ → ℝ} (hG : Continuous G) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity' s)
      (-((1 - ε) / ε) * ∫ s in (0 : ℝ)..1, G ((1 - ε) * x₀ + ε * s) * betaDensity'' s) x₀ := by
  let I : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity' s
  let J : ℝ → ℝ := fun x => -((1 - ε) / ε) * ∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity'' s
  have hJ_cont : Continuous J := by
    refine continuous_const.mul ?_
    have hjoint : Continuous (fun p : ℝ × ℝ => G ((1 - ε) * p.1 + ε * p.2) * betaDensity'' p.2) :=
      (hG.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).mul
        (betaDensity''_continuous.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  -- Show `I x - I 0 = ∫ t in 0..x, J t` for every `x : ℝ`.
  have hFTC : ∀ x : ℝ, I x - I 0 = ∫ t in (0 : ℝ)..x, J t := by
    intro x
    let M : ℝ := |1 - ε| * (|x| + 1) + ε + 1
    let A : ℝ := -M
    let B : ℝ := M
    have hAB : A ≤ B := by
      dsimp [A, B, M]
      have : 0 ≤ |1 - ε| * (|x| + 1) := by positivity
      linarith [hε.1]
    have hcontain : ∀ t ∈ Set.uIcc (0 : ℝ) x, A ≤ (1 - ε) * t ∧ (1 - ε) * t + ε ≤ B := by
      intro t ht
      have htabs : |t| ≤ |x| + 1 := by
        rcases le_total 0 x with hx | hx
        · rw [Set.uIcc_of_le hx] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hx]; linarith [ht.2]
        · rw [Set.uIcc_of_ge hx] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hx]; linarith [ht.1]
      have hmul : |(1 - ε) * t| ≤ |1 - ε| * (|x| + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left htabs (abs_nonneg _)
      have hmul' := abs_le.mp hmul
      constructor <;> dsimp [A, B, M] <;> linarith [hmul'.1, hmul'.2, hε.1]
    -- Rewrite `I t` and `J t` as fixed-limit `A..B` integrals for `t ∈ uIcc 0 x`.
    have hI_rew : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        I t = ε⁻¹ * ∫ u in A..B, G u * betaDensity'Ext ((u - (1 - ε) * t) / ε) := by
      intro t ht
      have hABt := hcontain t ht
      have hsubst : I t = ε⁻¹ * ∫ u in ((1 - ε) * t)..((1 - ε) * t + ε),
          G u * betaDensity'Ext ((u - (1 - ε) * t) / ε) := by
        have hcomp := intervalIntegral.integral_comp_mul_add
          (f := fun u => G u * betaDensity'Ext ((u - (1 - ε) * t) / ε))
          (a := (0 : ℝ)) (b := 1) (c := ε) (d := (1 - ε) * t) hε.1.ne'
        have harg : (fun s : ℝ => G (ε * s + (1 - ε) * t) *
            betaDensity'Ext ((ε * s + (1 - ε) * t - (1 - ε) * t) / ε)) =
            fun s => G ((1 - ε) * t + ε * s) * betaDensity'Ext s := by
          ext s
          have h1 : ε * s + (1 - ε) * t = (1 - ε) * t + ε * s := by ring
          have h2 : (ε * s + (1 - ε) * t - (1 - ε) * t) / ε = s := by field_simp [hε.1.ne']; ring
          rw [h2, h1]
        rw [harg, smul_eq_mul] at hcomp
        have hlo : ε * (0 : ℝ) + (1 - ε) * t = (1 - ε) * t := by ring
        have hhi : ε * (1 : ℝ) + (1 - ε) * t = (1 - ε) * t + ε := by ring
        rw [hlo, hhi] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        simp [betaDensity'Ext, hs]
      rw [hsubst]; congr 1
      have hint_AB : ∀ p q : ℝ, IntervalIntegrable
          (fun u => G u * betaDensity'Ext ((u - (1 - ε) * t) / ε)) MeasureTheory.volume p q := by
        intro p q
        have hmeas : Measurable (fun u => G u * betaDensity'Ext ((u - (1 - ε) * t) / ε)) :=
          hG.measurable.mul ((Measurable.ite measurableSet_Icc betaDensity'_continuous.measurable
            measurable_const).comp ((measurable_id.sub measurable_const).div_const ε))
        obtain ⟨KG, hKG⟩ := isCompact_uIcc.exists_bound_of_continuousOn hG.continuousOn
        rw [intervalIntegrable_iff]
        have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc p q)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
        refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 KG * 60) ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |G u| ≤ max 0 KG := by
          have h0 : |G u| ≤ KG := by simpa [Real.norm_eq_abs] using hKG u (Set.Ioc_subset_Icc_self hu)
          exact h0.trans (le_max_right _ _)
        have h2 : |betaDensity'Ext ((u - (1 - ε) * t) / ε)| ≤ 60 := by
          unfold betaDensity'Ext; split_ifs with hm
          · exact abs_betaDensity'_le _ hm
          · norm_num
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_AB A ((1 - ε) * t)) (hint_AB ((1 - ε) * t) B)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_AB ((1 - ε) * t) ((1 - ε) * t + ε)) (hint_AB ((1 - ε) * t + ε) B)
      have hleft : ∫ u in A..((1 - ε) * t), G u * betaDensity'Ext ((u - (1 - ε) * t) / ε) = 0 := by
        rw [← intervalIntegral.integral_zero (a := A) (b := (1 - ε) * t)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hABt.1] at hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · simp [betaDensity'Ext, betaDensity'_zero]
        · have hneg : (u - (1 - ε) * t) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε.1
          simp [betaDensity'Ext, not_le.mpr hneg]
      have hright : ∫ u in ((1 - ε) * t + ε)..B, G u * betaDensity'Ext ((u - (1 - ε) * t) / ε) = 0 := by
        rw [← intervalIntegral.integral_zero (a := (1 - ε) * t + ε) (b := B)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hABt.2] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · have harg1 : ((1 - ε) * t + ε - (1 - ε) * t) / ε = 1 := by field_simp [hε.1.ne']; ring
          rw [harg1]; simp [betaDensity'Ext, betaDensity'_one]
        · have hgt1 : 1 < (u - (1 - ε) * t) / ε := by rw [one_lt_div hε.1]; linarith
          simp [betaDensity'Ext, not_le.mpr hgt1]
      linarith
    have hJ_rew : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        J t = -((1 - ε) / ε) * (ε⁻¹ * ∫ u in A..B, G u * betaDensity''Ext ((u - (1 - ε) * t) / ε)) := by
      intro t ht
      have hABt := hcontain t ht
      dsimp only [J]; congr 1
      have hsubst : (∫ s in (0 : ℝ)..1, G ((1 - ε) * t + ε * s) * betaDensity'' s) =
          ε⁻¹ * ∫ u in ((1 - ε) * t)..((1 - ε) * t + ε),
            G u * betaDensity''Ext ((u - (1 - ε) * t) / ε) := by
        have hcomp := intervalIntegral.integral_comp_mul_add
          (f := fun u => G u * betaDensity''Ext ((u - (1 - ε) * t) / ε))
          (a := (0 : ℝ)) (b := 1) (c := ε) (d := (1 - ε) * t) hε.1.ne'
        have harg : (fun s : ℝ => G (ε * s + (1 - ε) * t) *
            betaDensity''Ext ((ε * s + (1 - ε) * t - (1 - ε) * t) / ε)) =
            fun s => G ((1 - ε) * t + ε * s) * betaDensity''Ext s := by
          ext s
          have h1 : ε * s + (1 - ε) * t = (1 - ε) * t + ε * s := by ring
          have h2 : (ε * s + (1 - ε) * t - (1 - ε) * t) / ε = s := by field_simp [hε.1.ne']; ring
          rw [h2, h1]
        rw [harg, smul_eq_mul] at hcomp
        have hlo : ε * (0 : ℝ) + (1 - ε) * t = (1 - ε) * t := by ring
        have hhi : ε * (1 : ℝ) + (1 - ε) * t = (1 - ε) * t + ε := by ring
        rw [hlo, hhi] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        simp [betaDensity''Ext, hs]
      rw [hsubst]; congr 1
      have hint_AB : ∀ p q : ℝ, IntervalIntegrable
          (fun u => G u * betaDensity''Ext ((u - (1 - ε) * t) / ε)) MeasureTheory.volume p q := by
        intro p q
        have hmeas : Measurable (fun u => G u * betaDensity''Ext ((u - (1 - ε) * t) / ε)) :=
          hG.measurable.mul ((Measurable.ite measurableSet_Icc betaDensity''_continuous.measurable
            measurable_const).comp ((measurable_id.sub measurable_const).div_const ε))
        obtain ⟨KG, hKG⟩ := isCompact_uIcc.exists_bound_of_continuousOn hG.continuousOn
        rw [intervalIntegrable_iff]
        have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc p q)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
        refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 KG * 60) ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |G u| ≤ max 0 KG := by
          have h0 : |G u| ≤ KG := by simpa [Real.norm_eq_abs] using hKG u (Set.Ioc_subset_Icc_self hu)
          exact h0.trans (le_max_right _ _)
        have h2 : |betaDensity''Ext ((u - (1 - ε) * t) / ε)| ≤ 60 := by
          unfold betaDensity''Ext; split_ifs with hm
          · exact abs_betaDensity''_le _ hm
          · norm_num
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_AB A ((1 - ε) * t)) (hint_AB ((1 - ε) * t) B)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_AB ((1 - ε) * t) ((1 - ε) * t + ε)) (hint_AB ((1 - ε) * t + ε) B)
      have hleft : ∫ u in A..((1 - ε) * t), G u * betaDensity''Ext ((u - (1 - ε) * t) / ε) = 0 := by
        rw [intervalIntegral.integral_of_le hABt.1]
        have hae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc A ((1 - ε) * t))),
            G u * betaDensity''Ext ((u - (1 - ε) * t) / ε) = 0 := by
          have hsing : MeasureTheory.volume ({(1 - ε) * t} : Set ℝ) = 0 := Real.volume_singleton
          have hmem : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc A ((1 - ε) * t))),
              u ∈ Set.Ioc A ((1 - ε) * t) ∧ u ≠ (1 - ε) * t := by
            refine (ae_restrict_mem measurableSet_Ioc).and ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            have hne : ∀ᵐ u ∂MeasureTheory.volume, u ∉ ({(1 - ε) * t} : Set ℝ) := by
              rw [ae_iff]; simp [hsing]
            filter_upwards [hne] with u hu _; exact hu
          filter_upwards [hmem] with u ⟨hu, hne⟩
          have hneg : (u - (1 - ε) * t) / ε < 0 :=
            div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne hu.2 hne)) hε.1
          simp [betaDensity''Ext, not_le.mpr hneg]
        rw [integral_congr_ae hae, integral_zero]
      have hright : ∫ u in ((1 - ε) * t + ε)..B, G u * betaDensity''Ext ((u - (1 - ε) * t) / ε) = 0 := by
        rw [intervalIntegral.integral_of_le hABt.2]
        have hae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc ((1 - ε) * t + ε) B)),
            G u * betaDensity''Ext ((u - (1 - ε) * t) / ε) = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hgt1 : 1 < (u - (1 - ε) * t) / ε := by rw [one_lt_div hε.1]; linarith [hu.1]
          simp [betaDensity''Ext, not_le.mpr hgt1]
        rw [integral_congr_ae hae, integral_zero]
      linarith
    -- Swap `∫ t in 0..x` and `∫ u in A..B` by Fubini!
    have hswap : ∫ t in (0 : ℝ)..x, (∫ u in A..B, G u * betaDensity''Ext ((u - (1 - ε) * t) / ε)) =
        ∫ u in A..B, G u * (∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε)) := by
      let F : ℝ × ℝ → ℝ := fun p => G p.2 * betaDensity''Ext ((p.2 - (1 - ε) * p.1) / ε)
      have hF_meas : Measurable F :=
        (hG.measurable.comp measurable_snd).mul
          ((Measurable.ite measurableSet_Icc betaDensity''_continuous.measurable measurable_const).comp
            ((measurable_snd.sub (measurable_const.mul measurable_fst)).div_const ε))
      obtain ⟨KG, hKG⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn hG.continuousOn
      have hF_int : ∀ a₁ b₁ : ℝ, Integrable F
          ((MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)).prod
            (MeasureTheory.volume.restrict (Set.Ioc A B))) := by
        intro a₁ b₁
        have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc A B)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine ⟨hF_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 KG * 60) ?_⟩
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul]
        have h1 : |G p.2| ≤ max 0 KG := by
          have h0 : |G p.2| ≤ KG := by simpa [Real.norm_eq_abs] using hKG p.2 (Set.Ioc_subset_Icc_self hp.2)
          exact h0.trans (le_max_right _ _)
        have h2 : |betaDensity''Ext ((p.2 - (1 - ε) * p.1) / ε)| ≤ 60 := by
          unfold betaDensity''Ext; split_ifs with hm
          · exact abs_betaDensity''_le _ hm
          · norm_num
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)
      rcases le_total 0 x with hx | hx
      · simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hAB]
        rw [MeasureTheory.integral_integral_swap (hF_int 0 x)]
        congr 1; ext u; rw [integral_const_mul]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
        simp_rw [intervalIntegral.integral_of_le hAB]
        rw [MeasureTheory.integral_integral_swap (hF_int x 0), ← integral_neg]
        congr 1; ext u
        rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_of_le hx,
          integral_const_mul, mul_neg]
    -- Compute inner integral via substitution `s = (u - (1 - ε) t) / ε`.
    have hinner : ∀ u : ℝ,
        -((1 - ε) / ε) * (∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε)) =
          betaDensity'Ext ((u - (1 - ε) * x) / ε) - betaDensity'Ext ((u - (1 - ε) * 0) / ε) := by
      intro u
      have hc_ne : -((1 - ε) / ε) ≠ 0 := by
        have h1 : 0 < 1 - ε := by linarith [hε.2]
        have h2 : 0 < (1 - ε) / ε := div_pos h1 hε.1
        linarith
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := betaDensity''Ext) (a := (0 : ℝ)) (b := x) (c := -((1 - ε) / ε)) (d := u / ε) hc_ne
      have harg : (fun t : ℝ => betaDensity''Ext (-((1 - ε) / ε) * t + u / ε)) =
          fun t => betaDensity''Ext ((u - (1 - ε) * t) / ε) := by
        ext t; congr 1; field_simp [hε.1.ne']; ring
      rw [harg, smul_eq_mul] at hcomp
      have hmul : -((1 - ε) / ε) * ∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε) =
          ∫ s in (-((1 - ε) / ε) * 0 + u / ε)..(-((1 - ε) / ε) * x + u / ε), betaDensity''Ext s := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      rw [hmul, integral_betaDensity''Ext]
      congr 2 <;> (field_simp [hε.1.ne']; ring)
    -- Assemble!
    have hJ_congr : ∫ t in (0 : ℝ)..x, J t =
        ∫ t in (0 : ℝ)..x, -((1 - ε) / ε) * (ε⁻¹ * ∫ u in A..B, G u * betaDensity''Ext ((u - (1 - ε) * t) / ε)) :=
      intervalIntegral.integral_congr hJ_rew
    rw [hJ_congr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hswap]
    have hpull_eq : -((1 - ε) / ε) * (ε⁻¹ * ∫ u in A..B, G u * ∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε)) =
        ε⁻¹ * ∫ u in A..B, G u * (-((1 - ε) / ε) * ∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε)) := by
      have hcomm : (∫ u in A..B, G u * (-((1 - ε) / ε) * ∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε))) =
          -((1 - ε) / ε) * ∫ u in A..B, G u * ∫ t in (0 : ℝ)..x, betaDensity''Ext ((u - (1 - ε) * t) / ε) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hcomm]; ring
    rw [hpull_eq]
    simp_rw [hinner, mul_sub]
    have hIntTerm : ∀ t ∈ Set.uIcc (0 : ℝ) x, IntervalIntegrable
        (fun u => G u * betaDensity'Ext ((u - (1 - ε) * t) / ε)) MeasureTheory.volume A B := by
      intro t _
      have hmeas : Measurable (fun u => G u * betaDensity'Ext ((u - (1 - ε) * t) / ε)) :=
        hG.measurable.mul ((Measurable.ite measurableSet_Icc betaDensity'_continuous.measurable
          measurable_const).comp ((measurable_id.sub measurable_const).div_const ε))
      obtain ⟨KG, hKG⟩ := isCompact_uIcc.exists_bound_of_continuousOn hG.continuousOn
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc A B)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 KG * 60) ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |G u| ≤ max 0 KG := by
        have h0 : |G u| ≤ KG := by simpa [Real.norm_eq_abs] using hKG u (Set.Ioc_subset_Icc_self hu)
        exact h0.trans (le_max_right _ _)
      have h2 : |betaDensity'Ext ((u - (1 - ε) * t) / ε)| ≤ 60 := by
        unfold betaDensity'Ext; split_ifs with hm
        · exact abs_betaDensity'_le _ hm
        · norm_num
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)
    rw [intervalIntegral.integral_sub (hIntTerm x Set.right_mem_uIcc) (hIntTerm 0 Set.left_mem_uIcc),
      mul_sub, ← hI_rew x Set.right_mem_uIcc, ← hI_rew 0 Set.left_mem_uIcc]
  have hI_eq : I = fun x => I 0 + ∫ t in (0 : ℝ)..x, J t := funext fun x => by
    linarith [hFTC x]
  change HasDerivAt I (J x₀) x₀
  rw [hI_eq]
  simpa using (intervalIntegral.integral_hasDerivAt_right
    (hJ_cont.intervalIntegrable 0 x₀)
    (hJ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x₀))
    hJ_cont.continuousAt).const_add (I 0)

/-- Diagonal second partial derivatives of `smoothArcL`. -/
def d11SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity'' betaDensity betaDensity ε a b c

def d22SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity betaDensity'' betaDensity ε a b c

def d33SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity betaDensity betaDensity'' ε a b c

lemma weightedArcL_continuous_triple {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => weightedArcL w₁ w₂ w₃ ε p.1 p.2.1 p.2.2) := by
  unfold weightedArcL
  have h3 : Continuous (fun q : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
      arcL ((1 - ε) * q.1.1.1 + ε * q.1.2.1)
           ((1 - ε) * q.1.1.2.1 + ε * q.1.2.2)
           ((1 - ε) * q.1.1.2.2 + ε * q.2) * w₃ q.2) := by
    have hmap : Continuous (fun q : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
        (((1 - ε) * q.1.1.1 + ε * q.1.2.1),
         ((1 - ε) * q.1.1.2.1 + ε * q.1.2.2),
         ((1 - ε) * q.1.1.2.2 + ε * q.2))) := by fun_prop
    exact (arcL_continuous.comp hmap).mul (hw₃.comp continuous_snd)
  have h2 : Continuous (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * q.1.1.1 + ε * q.1.2)
             ((1 - ε) * q.1.1.2.1 + ε * q.2)
             ((1 - ε) * q.1.1.2.2 + ε * z) * w₃ z) * w₂ q.2) := by
    have hpar := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) (z : ℝ) =>
        arcL ((1 - ε) * p.1.1 + ε * p.2.1)
             ((1 - ε) * p.1.2.1 + ε * p.2.2)
             ((1 - ε) * p.1.2.2 + ε * z) * w₃ z) h3 0 1
    have hreassoc : Continuous (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) := by
      fun_prop
    exact (hpar.comp hreassoc).mul (hw₂.comp continuous_snd)
  have h1 : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
      (∫ t in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1,
          arcL ((1 - ε) * q.1.1 + ε * q.2)
               ((1 - ε) * q.1.2.1 + ε * t)
               ((1 - ε) * q.1.2.2 + ε * z) * w₃ z) * w₂ t) * w₁ q.2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1).mul
      (hw₁.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1

lemma hasDerivAt_d1SmoothArcL_1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d1SmoothArcL ε x b c) (d11SmoothArcL ε a b c) a := by
  unfold d1SmoothArcL d11SmoothArcL
  have hd := (hasDerivAt_mollify_beta' (weightedArcL_outer_arg_cont betaDensity_continuous
    betaDensity_continuous ε b c) hε a).const_mul (-((1 - ε) / ε))
  exact hd.congr_deriv (by unfold weightedArcL; ring)

lemma hasDerivAt_d2SmoothArcL_1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d2SmoothArcL ε x b c) (d12SmoothArcL ε a b c) a := by
  unfold d2SmoothArcL d12SmoothArcL
  have hd := (Graham.RelativeError.hasDerivAt_weightedArcL_1 betaDensity'_continuous
    betaDensity_continuous hε.1 a b c).const_mul (-((1 - ε) / ε))
  exact hd.congr_deriv (by ring)

lemma hasDerivAt_d2SmoothArcL_2 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d2SmoothArcL ε a x c) (d22SmoothArcL ε a b c) b := by
  have heq : (fun x => d2SmoothArcL ε a x c) = fun x => d1SmoothArcL ε x a c := by
    ext x; unfold d2SmoothArcL d1SmoothArcL
    rw [weightedArcL_comm_ab betaDensity_continuous betaDensity'_continuous betaDensity_continuous]
  rw [heq]
  refine (hasDerivAt_d1SmoothArcL_1 hε b a c).congr_deriv ?_
  unfold d11SmoothArcL d22SmoothArcL
  rw [weightedArcL_comm_ab betaDensity''_continuous betaDensity_continuous betaDensity_continuous]

lemma hasDerivAt_d3SmoothArcL_1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d3SmoothArcL ε x b c) (d13SmoothArcL ε a b c) a := by
  unfold d3SmoothArcL d13SmoothArcL
  have hd := (Graham.RelativeError.hasDerivAt_weightedArcL_1 betaDensity_continuous
    betaDensity'_continuous hε.1 a b c).const_mul (-((1 - ε) / ε))
  exact hd.congr_deriv (by ring)

lemma hasDerivAt_d3SmoothArcL_2 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d3SmoothArcL ε a x c) (d23SmoothArcL ε a b c) b := by
  have heq : (fun x => d3SmoothArcL ε a x c) = fun x => d3SmoothArcL ε x a c := by
    ext x; unfold d3SmoothArcL
    rw [weightedArcL_comm_ab betaDensity_continuous betaDensity_continuous betaDensity'_continuous]
  rw [heq]
  refine (hasDerivAt_d3SmoothArcL_1 hε b a c).congr_deriv ?_
  unfold d13SmoothArcL d23SmoothArcL
  rw [weightedArcL_comm_ab betaDensity'_continuous betaDensity_continuous betaDensity'_continuous]

lemma hasDerivAt_d3SmoothArcL_3 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d3SmoothArcL ε a b x) (d33SmoothArcL ε a b c) c := by
  have heq : (fun x => d3SmoothArcL ε a b x) = fun x => d1SmoothArcL ε x b a := by
    ext x; unfold d3SmoothArcL d1SmoothArcL
    rw [weightedArcL_comm_ac betaDensity_continuous betaDensity_continuous betaDensity'_continuous]
  rw [heq]
  refine (hasDerivAt_d1SmoothArcL_1 hε c b a).congr_deriv ?_
  unfold d11SmoothArcL d33SmoothArcL
  rw [weightedArcL_comm_ac betaDensity''_continuous betaDensity_continuous betaDensity_continuous]

lemma d11SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |d11SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d11SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity''_continuous betaDensity_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity''_le abs_betaDensity_le abs_betaDensity_le
    ⟨hε.1.le, hε.2.le⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

lemma d22SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |d22SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d22SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity_continuous betaDensity''_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity_le abs_betaDensity''_le abs_betaDensity_le
    ⟨hε.1.le, hε.2.le⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

lemma d33SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |d33SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d33SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity_continuous betaDensity_continuous betaDensity''_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity_le abs_betaDensity_le abs_betaDensity''_le
    ⟨hε.1.le, hε.2.le⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

/-- Elementary 3-variable chain rule from continuous partial derivatives via the Mean Value Theorem. -/
lemma hasDerivAt_comp_triple {H H₁ H₂ H₃ : ℝ → ℝ → ℝ → ℝ}
    (hH₁_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₁ p.1 p.2.1 p.2.2))
    (hH₂_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₂ p.1 p.2.1 p.2.2))
    (hH₃_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₃ p.1 p.2.1 p.2.2))
    (hd₁ : ∀ a b c, HasDerivAt (fun x => H x b c) (H₁ a b c) a)
    (hd₂ : ∀ a b c, HasDerivAt (fun y => H a y c) (H₂ a b c) b)
    (hd₃ : ∀ a b c, HasDerivAt (fun z => H a b z) (H₃ a b c) c)
    {c₁ c₂ c₃ : ℝ → ℝ} {c₁' c₂' c₃' t₀ : ℝ}
    (hc₁ : HasDerivAt c₁ c₁' t₀) (hc₂ : HasDerivAt c₂ c₂' t₀) (hc₃ : HasDerivAt c₃ c₃' t₀) :
    HasDerivAt (fun t => H (c₁ t) (c₂ t) (c₃ t))
      (H₁ (c₁ t₀) (c₂ t₀) (c₃ t₀) * c₁' +
       H₂ (c₁ t₀) (c₂ t₀) (c₃ t₀) * c₂' +
       H₃ (c₁ t₀) (c₂ t₀) (c₃ t₀) * c₃') t₀ := by
  -- Helper: MVT quotient along one coordinate.
  have hmvt : ∀ (g g' : ℝ → ℝ), (∀ x, HasDerivAt g (g' x) x) → ∀ x y : ℝ,
      ∃ ξ : ℝ, min x y ≤ ξ ∧ ξ ≤ max x y ∧ g y - g x = g' ξ * (y - x) := by
    intro g g' hg x y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun z _ => (hg z).continuousAt.continuousWithinAt) (fun z _ => hg z)
      refine ⟨ξ, by rw [min_eq_left hlt.le]; exact hξ.1.le,
        by rw [max_eq_right hlt.le]; exact hξ.2.le, ?_⟩
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith
    · exact ⟨x, by simp, by simp, by ring⟩
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
        (fun z _ => (hg z).continuousAt.continuousWithinAt) (fun z _ => hg z)
      refine ⟨ξ, by rw [min_eq_right hgt.le]; exact hξ.1.le,
        by rw [max_eq_left hgt.le]; exact hξ.2.le, ?_⟩
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne] at hslope
      linarith
  choose ξ₁ hξ₁_lo hξ₁_hi hξ₁_eq using fun t =>
    hmvt (fun x => H x (c₂ t) (c₃ t)) (fun x => H₁ x (c₂ t) (c₃ t))
      (fun x => hd₁ x (c₂ t) (c₃ t)) (c₁ t₀) (c₁ t)
  choose ξ₂ hξ₂_lo hξ₂_hi hξ₂_eq using fun t =>
    hmvt (fun y => H (c₁ t₀) y (c₃ t)) (fun y => H₂ (c₁ t₀) y (c₃ t))
      (fun y => hd₂ (c₁ t₀) y (c₃ t)) (c₂ t₀) (c₂ t)
  choose ξ₃ hξ₃_lo hξ₃_hi hξ₃_eq using fun t =>
    hmvt (fun z => H (c₁ t₀) (c₂ t₀) z) (fun z => H₃ (c₁ t₀) (c₂ t₀) z)
      (fun z => hd₃ (c₁ t₀) (c₂ t₀) z) (c₃ t₀) (c₃ t)
  have hlim_mid : ∀ {f ξ : ℝ → ℝ}, ContinuousAt f t₀ →
      (∀ t, min (f t₀) (f t) ≤ ξ t) → (∀ t, ξ t ≤ max (f t₀) (f t)) →
      Tendsto ξ (𝓝[≠] t₀) (𝓝 (f t₀)) := by
    intro f ξ hf hlo hhi
    have hft : Tendsto f (𝓝[≠] t₀) (𝓝 (f t₀)) := hf.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := f t₀)).min hft)
      (by simpa using (tendsto_const_nhds (x := f t₀)).max hft) hlo hhi
  have hξ₁_lim := hlim_mid hc₁.continuousAt hξ₁_lo hξ₁_hi
  have hξ₂_lim := hlim_mid hc₂.continuousAt hξ₂_lo hξ₂_hi
  have hξ₃_lim := hlim_mid hc₃.continuousAt hξ₃_lo hξ₃_hi
  have hc₁_lim : Tendsto c₁ (𝓝[≠] t₀) (𝓝 (c₁ t₀)) := hc₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc₂_lim : Tendsto c₂ (𝓝[≠] t₀) (𝓝 (c₂ t₀)) := hc₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc₃_lim : Tendsto c₃ (𝓝[≠] t₀) (𝓝 (c₃ t₀)) := hc₃.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hH₁_lim : Tendsto (fun t => H₁ (ξ₁ t) (c₂ t) (c₃ t)) (𝓝[≠] t₀) (𝓝 (H₁ (c₁ t₀) (c₂ t₀) (c₃ t₀))) :=
    (hH₁_cont.tendsto (c₁ t₀, c₂ t₀, c₃ t₀)).comp (hξ₁_lim.prodMk_nhds (hc₂_lim.prodMk_nhds hc₃_lim))
  have hH₂_lim : Tendsto (fun t => H₂ (c₁ t₀) (ξ₂ t) (c₃ t)) (𝓝[≠] t₀) (𝓝 (H₂ (c₁ t₀) (c₂ t₀) (c₃ t₀))) :=
    (hH₂_cont.tendsto (c₁ t₀, c₂ t₀, c₃ t₀)).comp (tendsto_const_nhds.prodMk_nhds (hξ₂_lim.prodMk_nhds hc₃_lim))
  have hH₃_lim : Tendsto (fun t => H₃ (c₁ t₀) (c₂ t₀) (ξ₃ t)) (𝓝[≠] t₀) (𝓝 (H₃ (c₁ t₀) (c₂ t₀) (c₃ t₀))) :=
    (hH₃_cont.tendsto (c₁ t₀, c₂ t₀, c₃ t₀)).comp (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hξ₃_lim))
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl₁ := hasDerivAt_iff_tendsto_slope.mp hc₁
  have hsl₂ := hasDerivAt_iff_tendsto_slope.mp hc₂
  have hsl₃ := hasDerivAt_iff_tendsto_slope.mp hc₃
  have hsum_lim := ((hH₁_lim.mul hsl₁).add (hH₂_lim.mul hsl₂)).add (hH₃_lim.mul hsl₃)
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  simp only [slope_def_field]
  have htel : H (c₁ t) (c₂ t) (c₃ t) - H (c₁ t₀) (c₂ t₀) (c₃ t₀) =
      (H (c₁ t) (c₂ t) (c₃ t) - H (c₁ t₀) (c₂ t) (c₃ t)) +
      (H (c₁ t₀) (c₂ t) (c₃ t) - H (c₁ t₀) (c₂ t₀) (c₃ t)) +
      (H (c₁ t₀) (c₂ t₀) (c₃ t) - H (c₁ t₀) (c₂ t₀) (c₃ t₀)) := by ring
  rw [htel, hξ₁_eq t, hξ₂_eq t, hξ₃_eq t]
  field_simp [hne]

/-- Explicit directional derivative of `gaussAvg L σ f` in direction `u : ℂ`. -/
noncomputable def gaussDirDeriv (L σ : ℝ) (u : ℂ) (f : T2 → ℝ) (x : T2) : ℝ :=
  ∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w

lemma hasDerivAt_gaussAvg_dirDeriv {L σ : ℝ} (hσ : 0 < σ) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (u : ℂ) (x : T2) (t₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x))
      (gaussDirDeriv L σ u f (shiftL L (t₀ • u) x)) t₀ := by
  have hd := hasDerivAt_gaussAvg_shiftL (L := L) hσ hf hf01 u x t₀
  refine hd.congr_deriv ?_
  unfold gaussDirDeriv
  congr 1; ext w
  rw [shiftL_add]

lemma gaussDirDeriv_eq_deriv_zero {L σ : ℝ} (hσ : 0 < σ) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (u : ℂ) (x : T2) :
    gaussDirDeriv L σ u f x = deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0 := by
  have hd := hasDerivAt_gaussAvg_dirDeriv (L := L) hσ hf hf01 u x 0
  simp only [zero_smul, shiftL_zero] at hd
  exact hd.deriv.symm

lemma gaussDirDeriv_measurable {L σ : ℝ} (u : ℂ) {f : T2 → ℝ} (hf : Measurable f) :
    Measurable (gaussDirDeriv L σ u f) := by
  unfold gaussDirDeriv
  have hprod : Measurable (fun p : T2 × ℂ =>
      f (shiftL L p.2 p.1) * (innerR p.2 u / (2 * σ ^ 2)) * gaussKernel σ p.2) := by
    have h1 : Measurable (fun p : T2 × ℂ => f (shiftL L p.2 p.1)) :=
      hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)
    have h2 : Measurable (fun p : T2 × ℂ => innerR p.2 u / (2 * σ ^ 2)) := by
      unfold innerR; fun_prop
    have h3 : Measurable (fun p : T2 × ℂ => gaussKernel σ p.2) := by
      unfold gaussKernel; fun_prop
    exact (h1.mul h2).mul h3
  exact (StronglyMeasurable.integral_prod_right' hprod.stronglyMeasurable).measurable

lemma abs_gaussDirDeriv_le {L σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : ‖u‖ = 1)
    {f : T2 → ℝ} (_hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    |gaussDirDeriv L σ u f x| ≤ 2 / σ := by
  unfold gaussDirDeriv
  have hσ2 : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have hdom : ∀ w : ℂ, ‖f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w‖ ≤
      (2 / σ) * gaussKernel (Real.sqrt 2 * σ) w := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf01 _).1,
      abs_of_nonneg (gaussKernel_nonneg σ w), abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2)]
    have hf1 : f (shiftL L w x) ≤ 1 := (hf01 _).2
    have hin : |innerR w u| ≤ ‖w‖ := by
      have := abs_innerR_le w u; rw [hu, mul_one] at this; exact this
    -- `‖w‖ ≤ 2 σ exp(‖w‖² / (8 σ²))` since `t ≤ 1 + t²/2 ≤ exp(t²/2)` for `t = ‖w‖ / (2 σ) ≥ 0`.
    have hw_exp : ‖w‖ ≤ 2 * σ * Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) := by
      set t := ‖w‖ / (2 * σ)
      have ht : 0 ≤ t := by positivity
      have h1 : t ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
      have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      have h3 : t ≤ Real.exp (t ^ 2 / 2) := h1.trans h2
      have harg : t ^ 2 / 2 = ‖w‖ ^ 2 / (8 * σ ^ 2) := by
        dsimp [t]; field_simp [hσ.ne']; ring
      rw [harg] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * σ)
      have hsimp : 2 * σ * t = ‖w‖ := by dsimp [t]; field_simp [hσ.ne']
      rwa [hsimp] at hmul
    have hk_eq : 2 * σ * Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) / (2 * σ ^ 2) * gaussKernel σ w =
        (2 / σ) * gaussKernel (Real.sqrt 2 * σ) w := by
      unfold gaussKernel
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hexp : Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) * Real.exp (-(‖w‖ ^ 2) / (4 * σ ^ 2)) =
          Real.exp (-(‖w‖ ^ 2) / (4 * (2 * σ ^ 2))) := by
        rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
      calc 2 * σ * Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) / (2 * σ ^ 2) *
              (1 / (4 * Real.pi * σ ^ 2) * Real.exp (-(‖w‖ ^ 2) / (4 * σ ^ 2)))
          = (2 / σ) * (1 / (4 * Real.pi * (2 * σ ^ 2))) *
              (Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) * Real.exp (-(‖w‖ ^ 2) / (4 * σ ^ 2))) := by
            field_simp [hσ.ne', Real.pi_ne_zero]
        _ = (2 / σ) * (1 / (4 * Real.pi * (2 * σ ^ 2)) *
              Real.exp (-(‖w‖ ^ 2) / (4 * (2 * σ ^ 2)))) := by rw [hexp]; ring
    calc f (shiftL L w x) * (|innerR w u| / (2 * σ ^ 2)) * gaussKernel σ w
        ≤ 1 * (‖w‖ / (2 * σ ^ 2)) * gaussKernel σ w := by
          refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg σ w)
          exact mul_le_mul hf1 (div_le_div_of_nonneg_right hin (by positivity))
            (by positivity) zero_le_one
      _ = ‖w‖ / (2 * σ ^ 2) * gaussKernel σ w := by ring
      _ ≤ 2 * σ * Real.exp (‖w‖ ^ 2 / (8 * σ ^ 2)) / (2 * σ ^ 2) * gaussKernel σ w := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hw_exp (by positivity)) (gaussKernel_nonneg σ w)
      _ = (2 / σ) * gaussKernel (Real.sqrt 2 * σ) w := hk_eq
  calc |∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w|
      = ‖∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : ℂ, ‖f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℂ, (2 / σ) * gaussKernel (Real.sqrt 2 * σ) w := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((gaussKernel_integrable hσ2).const_mul (2 / σ)) (Eventually.of_forall hdom)
    _ = (2 / σ) * 1 := by rw [integral_const_mul, integral_gaussKernel hσ2]
    _ = 2 / σ := mul_one _

/-- Unified coarse inverse-gradient pairing bound for any `C¹` function `H` of the three coarse
averages `(g₁(H²r), g₂(H²r), g₃(H²r))` paired with `gaussAvg L (D * s) f - gaussAvg L (D * r) f`. -/
lemma coarse_pairing_triple {L D H r s M₁ M₂ : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Hfun H₁ H₂ H₃ : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH₁_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₁ p.1 p.2.1 p.2.2))
    (hH₂_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₂ p.1 p.2.1 p.2.2))
    (hH₃_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₃ p.1 p.2.1 p.2.2))
    (hd₁ : ∀ a b c, HasDerivAt (fun x => Hfun x b c) (H₁ a b c) a)
    (hd₂ : ∀ a b c, HasDerivAt (fun y => Hfun a y c) (H₂ a b c) b)
    (hd₃ : ∀ a b c, HasDerivAt (fun z => Hfun a b z) (H₃ a b c) c)
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH₁_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₁ a b c| ≤ M₂)
    (hH₂_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₂ a b c| ≤ M₂)
    (hH₃_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₃ a b c| ≤ M₂)
    (w₁ w₂ w₃ : ℂ)
    {f₁ f₂ f₃ f : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    |∫ x : T2,
      Hfun (gaussAvg L (H ^ 2 * r) f₁ (shiftL L w₁ x))
           (gaussAvg L (H ^ 2 * r) f₂ (shiftL L w₂ x))
           (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L w₃ x)) *
        (gaussAvg L (D * s) f x - gaussAvg L (D * r) f x)| ≤
      (9 * M₂ * D / H ^ 2) * Real.sqrt E * Real.sqrt (specE L D H r s f) := by
  intro E
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hσ₁ : 0 < H ^ 2 * r := by positivity
  have hσ₃ : 0 < H * H ^ 2 * r := by positivity
  have h1σ₁ : (1 : ℝ) * H ^ 2 * r = H ^ 2 * r := by ring
  let g₁ : T2 → ℝ := fun x => gaussAvg L (H ^ 2 * r) f₁ (shiftL L w₁ x)
  let g₂ : T2 → ℝ := fun x => gaussAvg L (H ^ 2 * r) f₂ (shiftL L w₂ x)
  let g₃ : T2 → ℝ := fun x => gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L w₃ x)
  have hg₁_m : Measurable g₁ :=
    (gaussAvg_measurable hf₁).comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id))
  have hg₂_m : Measurable g₂ :=
    (gaussAvg_measurable hf₂).comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id))
  have hg₃_m : Measurable g₃ :=
    (gaussAvg_measurable hf₃).comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id))
  have hg₁_01 : ∀ x, g₁ x ∈ Set.Icc 0 1 := fun x => gaussAvg_mem_Icc hσ₁ hf₁ hf₁01 _
  have hg₂_01 : ∀ x, g₂ x ∈ Set.Icc 0 1 := fun x => gaussAvg_mem_Icc hσ₁ hf₂ hf₂01 _
  have hg₃_01 : ∀ x, g₃ x ∈ Set.Icc 0 1 := fun x => gaussAvg_mem_Icc hσ₃ hf₃ hf₃01 _
  let F₀ : T2 → ℝ := fun x => Hfun (g₁ x) (g₂ x) (g₃ x)
  let d_dir : ℂ → T2 → ℝ := fun u x =>
    H₁ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) +
    H₂ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) +
    H₃ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x)
  have hF₀_memLp : MemLp F₀ 2 MeasureTheory.volume :=
    memLp_of_measurable_bounded (hH_cont.measurable.comp (hg₁_m.prodMk (hg₂_m.prodMk hg₃_m)))
      (fun x => hH_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x))
  have hd_memLp : ∀ u : ℂ, ‖u‖ = 1 → MemLp (d_dir u) 2 MeasureTheory.volume := by
    intro u hu
    have hm : Measurable (d_dir u) := by
      have hm1 : Measurable (fun x : T2 => H₁ (g₁ x) (g₂ x) (g₃ x) *
          gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x)) :=
        (hH₁_cont.measurable.comp (hg₁_m.prodMk (hg₂_m.prodMk hg₃_m))).mul
          ((gaussDirDeriv_measurable (L := L) (σ := H ^ 2 * r) u hf₁).comp
            ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
      have hm2 : Measurable (fun x : T2 => H₂ (g₁ x) (g₂ x) (g₃ x) *
          gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x)) :=
        (hH₂_cont.measurable.comp (hg₁_m.prodMk (hg₂_m.prodMk hg₃_m))).mul
          ((gaussDirDeriv_measurable (L := L) (σ := H ^ 2 * r) u hf₂).comp
            ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
      have hm3 : Measurable (fun x : T2 => H₃ (g₁ x) (g₂ x) (g₃ x) *
          gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x)) :=
        (hH₃_cont.measurable.comp (hg₁_m.prodMk (hg₂_m.prodMk hg₃_m))).mul
          ((gaussDirDeriv_measurable (L := L) (σ := H * H ^ 2 * r) u hf₃).comp
            ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
      exact (hm1.add hm2).add hm3
    refine memLp_of_measurable_bounded hm
      (M := M₂ * (2 / (H ^ 2 * r)) + M₂ * (2 / (H ^ 2 * r)) + M₂ * (2 / (H * H ^ 2 * r))) fun x => ?_
    dsimp only [d_dir]
    have ht1 : |H₁ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x)| ≤
        M₂ * (2 / (H ^ 2 * r)) := by
      rw [abs_mul]
      exact mul_le_mul (hH₁_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x))
        (abs_gaussDirDeriv_le hσ₁ hu hf₁ hf₁01 _) (abs_nonneg _) hM₂
    have ht2 : |H₂ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x)| ≤
        M₂ * (2 / (H ^ 2 * r)) := by
      rw [abs_mul]
      exact mul_le_mul (hH₂_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x))
        (abs_gaussDirDeriv_le hσ₁ hu hf₂ hf₂01 _) (abs_nonneg _) hM₂
    have ht3 : |H₃ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x)| ≤
        M₂ * (2 / (H * H ^ 2 * r)) := by
      rw [abs_mul]
      exact mul_le_mul (hH₃_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x))
        (abs_gaussDirDeriv_le hσ₃ hu hf₃ hf₃01 _) (abs_nonneg _) hM₂
    have ha1 := abs_add_le
      (H₁ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) +
       H₂ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x))
      (H₃ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x))
    have ha2 := abs_add_le
      (H₁ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x))
      (H₂ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x))
    linarith
  have hderiv : ∀ u : ℂ, ∀ x : T2, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => F₀ (shiftL L (τ • u) x)) (d_dir u (shiftL L (t • u) x)) t := by
    intro u x t
    have hc1 : HasDerivAt (fun τ : ℝ => g₁ (shiftL L (τ • u) x))
        (gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ (shiftL L (t • u) x))) t := by
      have heq : (fun τ : ℝ => g₁ (shiftL L (τ • u) x)) =
          fun τ : ℝ => gaussAvg L (H ^ 2 * r) f₁ (shiftL L (τ • u) (shiftL L w₁ x)) := by
        ext τ; dsimp only [g₁]; rw [← shiftL_add, ← shiftL_add, add_comm]
      rw [heq]
      have hd := hasDerivAt_gaussAvg_dirDeriv (L := L) hσ₁ hf₁ hf₁01 u (shiftL L w₁ x) t
      refine hd.congr_deriv ?_
      rw [← shiftL_add, ← shiftL_add, add_comm]
    have hc2 : HasDerivAt (fun τ : ℝ => g₂ (shiftL L (τ • u) x))
        (gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ (shiftL L (t • u) x))) t := by
      have heq : (fun τ : ℝ => g₂ (shiftL L (τ • u) x)) =
          fun τ : ℝ => gaussAvg L (H ^ 2 * r) f₂ (shiftL L (τ • u) (shiftL L w₂ x)) := by
        ext τ; dsimp only [g₂]; rw [← shiftL_add, ← shiftL_add, add_comm]
      rw [heq]
      have hd := hasDerivAt_gaussAvg_dirDeriv (L := L) hσ₁ hf₂ hf₂01 u (shiftL L w₂ x) t
      refine hd.congr_deriv ?_
      rw [← shiftL_add, ← shiftL_add, add_comm]
    have hc3 : HasDerivAt (fun τ : ℝ => g₃ (shiftL L (τ • u) x))
        (gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ (shiftL L (t • u) x))) t := by
      have heq : (fun τ : ℝ => g₃ (shiftL L (τ • u) x)) =
          fun τ : ℝ => gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (τ • u) (shiftL L w₃ x)) := by
        ext τ; dsimp only [g₃]; rw [← shiftL_add, ← shiftL_add, add_comm]
      rw [heq]
      have hd := hasDerivAt_gaussAvg_dirDeriv (L := L) hσ₃ hf₃ hf₃01 u (shiftL L w₃ x) t
      refine hd.congr_deriv ?_
      rw [← shiftL_add, ← shiftL_add, add_comm]
    exact hasDerivAt_comp_triple hH₁_cont hH₂_cont hH₃_cont hd₁ hd₂ hd₃ hc1 hc2 hc3
  have hd_L2 : ∀ u : ℂ, ‖u‖ = 1 →
      ∫ x : T2, d_dir u x ^ 2 ≤ (12 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E := by
    intro u hu
    have hpt : ∀ x : T2, d_dir u x ^ 2 ≤
        3 * M₂ ^ 2 * (gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2 +
                      gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2 +
                      gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2) := by
      intro x
      set a := H₁ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x)
      set b := H₂ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x)
      set c := H₃ (g₁ x) (g₂ x) (g₃ x) * gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x)
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have ha2 : a ^ 2 ≤ M₂ ^ 2 * gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2 := by
        dsimp only [a]; rw [mul_pow]
        have h1 : H₁ (g₁ x) (g₂ x) (g₃ x) ^ 2 ≤ M₂ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH₁_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x)) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hb2 : b ^ 2 ≤ M₂ ^ 2 * gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2 := by
        dsimp only [b]; rw [mul_pow]
        have h1 : H₂ (g₁ x) (g₂ x) (g₃ x) ^ 2 ≤ M₂ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH₂_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x)) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hc2 : c ^ 2 ≤ M₂ ^ 2 * gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2 := by
        dsimp only [c]; rw [mul_pow]
        have h1 : H₃ (g₁ x) (g₂ x) (g₃ x) ^ 2 ≤ M₂ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH₃_bd _ _ _ (hg₁_01 x) (hg₂_01 x) (hg₃_01 x)) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      change (a + b + c) ^ 2 ≤ _
      linarith
    have hi1 : Integrable (fun x : T2 => gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2) MeasureTheory.volume :=
      (memLp_of_measurable_bounded ((gaussDirDeriv_measurable (L := L) (σ := H ^ 2 * r) u hf₁).comp
        ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
        (fun x => abs_gaussDirDeriv_le hσ₁ hu hf₁ hf₁01 _)).integrable_sq
    have hi2 : Integrable (fun x : T2 => gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2) MeasureTheory.volume :=
      (memLp_of_measurable_bounded ((gaussDirDeriv_measurable (L := L) (σ := H ^ 2 * r) u hf₂).comp
        ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
        (fun x => abs_gaussDirDeriv_le hσ₁ hu hf₂ hf₂01 _)).integrable_sq
    have hi3 : Integrable (fun x : T2 => gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2) MeasureTheory.volume :=
      (memLp_of_measurable_bounded ((gaussDirDeriv_measurable (L := L) (σ := H * H ^ 2 * r) u hf₃).comp
        ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
        (fun x => abs_gaussDirDeriv_le hσ₃ hu hf₃ hf₃01 _)).integrable_sq
    have hi12 : Integrable (fun x : T2 =>
        gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2 +
        gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2) MeasureTheory.volume := hi1.add hi2
    have hi123 : Integrable (fun x : T2 =>
        gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2 +
        gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2 +
        gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2) MeasureTheory.volume := hi12.add hi3
    have hmono := integral_mono (hd_memLp u hu).integrable_sq (hi123.const_mul (3 * M₂ ^ 2)) hpt
    rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2] at hmono
    have hb1 : ∫ x : T2, gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2 ≤
        (4 / (H ^ 2 * r) ^ 2) * specE L 1 H r s f₁ := by
      rw [integral_shiftL L w₁ (fun x => gaussDirDeriv L (H ^ 2 * r) u f₁ x ^ 2)]
      simp_rw [gaussDirDeriv_eq_deriv_zero hσ₁ hf₁ hf₁01 u]
      have h := (gaussAvg_dirDeriv_L2_le hL zero_lt_one hH hs hsr hu hf₁ hf₁01).2.2
      simpa only [one_mul] using h
    have hb2 : ∫ x : T2, gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2 ≤
        (4 / (H ^ 2 * r) ^ 2) * specE L 1 H r s f₂ := by
      rw [integral_shiftL L w₂ (fun x => gaussDirDeriv L (H ^ 2 * r) u f₂ x ^ 2)]
      simp_rw [gaussDirDeriv_eq_deriv_zero hσ₁ hf₂ hf₂01 u]
      have h := (gaussAvg_dirDeriv_L2_le hL zero_lt_one hH hs hsr hu hf₂ hf₂01).2.2
      simpa only [one_mul] using h
    have hb3 : ∫ x : T2, gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2 ≤
        (4 / (H ^ 2 * r) ^ 2) * specE L H H r s f₃ := by
      rw [integral_shiftL L w₃ (fun x => gaussDirDeriv L (H * H ^ 2 * r) u f₃ x ^ 2)]
      simp_rw [gaussDirDeriv_eq_deriv_zero hσ₃ hf₃ hf₃01 u]
      have h := (gaussAvg_dirDeriv_L2_le hL hHpos hH hs hsr hu hf₃ hf₃01).2.2
      have hH1 : (H ^ 2 * r) ^ 2 ≤ (H * H ^ 2 * r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have hdiv : 4 / (H * H ^ 2 * r) ^ 2 ≤ 4 / (H ^ 2 * r) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hH1
      exact h.trans (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
    have hsum_le : (∫ x : T2, gaussDirDeriv L (H ^ 2 * r) u f₁ (shiftL L w₁ x) ^ 2) +
        (∫ x : T2, gaussDirDeriv L (H ^ 2 * r) u f₂ (shiftL L w₂ x) ^ 2) +
        (∫ x : T2, gaussDirDeriv L (H * H ^ 2 * r) u f₃ (shiftL L w₃ x) ^ 2) ≤
        (4 / (H ^ 2 * r) ^ 2) * E := by
      dsimp only [E]; linarith
    calc ∫ x : T2, d_dir u x ^ 2
        ≤ 3 * M₂ ^ 2 * ((4 / (H ^ 2 * r) ^ 2) * E) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = (12 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E := by ring
  -- Apply `TorusFourier.coarse_inv_grad_pairing`!
  have hpair := coarse_inv_grad_pairing hL hD hH hs hsr hf hf01 hF₀_memLp
    (hd_memLp 1 (by simp)) (hd_memLp Complex.I Complex.norm_I)
    (hderiv 1) (hderiv Complex.I)
  have hgrad_le : ∫ x : T2, d_dir 1 x ^ 2 + d_dir Complex.I x ^ 2 ≤
      (81 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E := by
    rw [integral_add (hd_memLp 1 (by simp)).integrable_sq (hd_memLp Complex.I Complex.norm_I).integrable_sq]
    have h1 := hd_L2 1 (by simp)
    have h2 := hd_L2 Complex.I Complex.norm_I
    have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _))
      (specE_nonneg _ _ _ _ _ _)
    have hcoeff : (24 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E ≤ (81 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) hE_nn
    have h12 : 12 * M₂ ^ 2 / (H ^ 2 * r) ^ 2 * E + 12 * M₂ ^ 2 / (H ^ 2 * r) ^ 2 * E =
        24 * M₂ ^ 2 / (H ^ 2 * r) ^ 2 * E := by ring
    linarith
  have hsqrt_le : Real.sqrt (∫ x : T2, d_dir 1 x ^ 2 + d_dir Complex.I x ^ 2) ≤
      (9 * M₂ / (H ^ 2 * r)) * Real.sqrt E := by
    calc Real.sqrt (∫ x : T2, d_dir 1 x ^ 2 + d_dir Complex.I x ^ 2)
        ≤ Real.sqrt ((81 * M₂ ^ 2 / (H ^ 2 * r) ^ 2) * E) := Real.sqrt_le_sqrt hgrad_le
      _ = Real.sqrt ((9 * M₂ / (H ^ 2 * r)) ^ 2 * E) := by congr 1; ring
      _ = Real.sqrt ((9 * M₂ / (H ^ 2 * r)) ^ 2) * Real.sqrt E := Real.sqrt_mul (sq_nonneg _) E
      _ = (9 * M₂ / (H ^ 2 * r)) * Real.sqrt E := by rw [Real.sqrt_sq (by positivity)]
  calc |∫ x : T2, F₀ x * (gaussAvg L (D * s) f x - gaussAvg L (D * r) f x)|
      ≤ Real.sqrt (∫ x : T2, d_dir 1 x ^ 2 + d_dir Complex.I x ^ 2) *
          (D * r * Real.sqrt (specE L D H r s f)) := hpair
    _ ≤ ((9 * M₂ / (H ^ 2 * r)) * Real.sqrt E) * (D * r * Real.sqrt (specE L D H r s f)) :=
        mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    _ = (9 * M₂ * D / H ^ 2) * Real.sqrt E * Real.sqrt (specE L D H r s f) := by
        field_simp [hHpos.ne', hr.ne']

/-! ### 5. Measure-Preserving Triangle Motion Involution and Linear-Term Bound Eq. (5) -/

/-- Fiberwise measure-preserving map `(a, b) ↦ (g b a, b)` preserves a product measure `μ.prod ν`. -/
lemma measurePreserving_prod_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : β → α → α} (hg_meas : Measurable (fun p : α × β => g p.2 p.1))
    (hg_mp : ∀ b : β, MeasurePreserving (g b) μ μ) :
    MeasurePreserving (fun p : α × β => (g p.2 p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hf_meas : Measurable (fun p : α × β => (g p.2 p.1, p.2)) := hg_meas.prodMk measurable_snd
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.prod_apply_symm (hf_meas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun b => ?_
  have hs_b : MeasurableSet ((fun a : α => (a, b)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  have hpre : ((fun a : α => (a, b)) ⁻¹' ((fun p : α × β => (g p.2 p.1, p.2)) ⁻¹' s)) =
      (g b) ⁻¹' ((fun a : α => (a, b)) ⁻¹' s) := rfl
  change μ ((fun a : α => (a, b)) ⁻¹' ((fun p : α × β => (g p.2 p.1, p.2)) ⁻¹' s)) =
      μ ((fun a : α => (a, b)) ⁻¹' s)
  rw [hpre, ← Measure.map_apply (hg_mp b).measurable hs_b, (hg_mp b).map_eq]

/-- Genuine triangle motion `(x, φ) ↦ (x', φ')` at fixed `(u, v) = p` on `T2 × UnitAddCircle`. -/
def motionStep (L r : ℝ) (p : ℝ × ℝ) (q : T2 × UnitAddCircle) : T2 × UnitAddCircle :=
  (shiftL L ((r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec q.2)) q.1,
   q.2 + rotOff (r * (p.2 - p.1)))

/-- Full triangle motion involution `S` on `(T2 × UnitAddCircle) × (ℝ × ℝ)`. -/
def motionMap (L r : ℝ) (ω : (T2 × UnitAddCircle) × (ℝ × ℝ)) :
    (T2 × UnitAddCircle) × (ℝ × ℝ) :=
  (motionStep L r ω.2 ω.1, (-ω.2.1, -ω.2.2))

/-- Product measure on `(T2 × UnitAddCircle) × domainD`. -/
noncomputable def muOmega : Measure ((T2 × UnitAddCircle) × (ℝ × ℝ)) :=
  ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)).prod
    (MeasureTheory.volume.restrict domainD)

lemma measurableSet_domainD' : MeasurableSet domainD := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ intervalI} := measurableSet_Ioo.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ intervalI} := measurableSet_Ioo.preimage measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ intervalI} :=
    measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst)
  exact h1.inter (h2.inter h3)

lemma volume_domainD_lt_top' : MeasureTheory.volume domainD < ⊤ :=
  Graham.CompactFourierLimit.volume_domainD_lt_top

instance : IsFiniteMeasure (MeasureTheory.volume.restrict domainD) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_domainD_lt_top'⟩

instance : IsFiniteMeasure muOmega := by
  unfold muOmega; infer_instance

lemma continuous_shiftL_right (L : ℝ) (v : ℂ) : Continuous (shiftL L v) :=
  (continuous_shiftL_uncurry L).comp (continuous_const.prodMk continuous_id)

lemma continuous_motionStep (L r : ℝ) (p : ℝ × ℝ) : Continuous (motionStep L r p) := by
  unfold motionStep rot
  refine Continuous.prodMk ?_ (continuous_snd.add continuous_const)
  refine (continuous_shiftL_uncurry L).comp (Continuous.prodMk ?_ continuous_fst)
  exact continuous_const.mul (continuous_const.mul (uVec_continuous.comp continuous_snd))

lemma continuous_motionStep_uncurry (L r : ℝ) :
    Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) => motionStep L r ω.2 ω.1) := by
  unfold motionStep rot
  refine Continuous.prodMk ?_ ?_
  · refine (continuous_shiftL_uncurry L).comp (Continuous.prodMk ?_ (continuous_fst.comp continuous_fst))
    have hc1 : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
        ((r : ℂ) * (ω.2.1 : ℂ)) * Complex.I) := by fun_prop
    have hc2 : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
        Complex.exp (Complex.I * ((r * (ω.2.2 - ω.2.1) / 2 : ℝ) : ℂ))) := by fun_prop
    have hc3 : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) => uVec ω.1.2) :=
      uVec_continuous.comp (continuous_snd.comp continuous_fst)
    exact hc1.mul (hc2.mul hc3)
  · exact (continuous_snd.comp continuous_fst).add
      (continuous_rotOff.comp (continuous_const.mul
        ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd))))

lemma measurePreserving_motionStep (L r : ℝ) (p : ℝ × ℝ) :
    MeasurePreserving (motionStep L r p)
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle))
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)) := by
  let f1 : T2 × UnitAddCircle → T2 × UnitAddCircle := fun q =>
    (shiftL L ((r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec q.2)) q.1, q.2)
  let f2 : T2 × UnitAddCircle → T2 × UnitAddCircle := fun q =>
    (q.1, q.2 + rotOff (r * (p.2 - p.1)))
  have hcomp : motionStep L r p = f2 ∘ f1 := rfl
  rw [hcomp]
  have hf1 : MeasurePreserving f1
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle))
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)) := by
    refine measurePreserving_prod_fiber
      (g := fun (φ : UnitAddCircle) (x : T2) =>
        shiftL L ((r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec φ)) x) ?_ ?_
    · have hc : Continuous (fun q : T2 × UnitAddCircle =>
          shiftL L ((r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec q.2)) q.1) := by
        refine (continuous_shiftL_uncurry L).comp (Continuous.prodMk ?_ continuous_fst)
        unfold rot
        exact continuous_const.mul (continuous_const.mul (uVec_continuous.comp continuous_snd))
      exact hc.measurable
    · intro φ; exact measurePreserving_shiftL L _
  have hf2 : MeasurePreserving f2
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle))
      ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)) :=
    (MeasurePreserving.id _).prod (measurePreserving_add_right _ (rotOff (r * (p.2 - p.1))))
  exact hf2.comp hf1

lemma measurePreserving_neg_domainD :
    MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2))
      (MeasureTheory.volume.restrict domainD) (MeasureTheory.volume.restrict domainD) := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => -p) MeasureTheory.volume MeasureTheory.volume :=
    Measure.measurePreserving_neg MeasureTheory.volume
  have heq : (fun p : ℝ × ℝ => (-p.1, -p.2)) = fun p : ℝ × ℝ => -p := rfl
  rw [heq]
  have hpre : (fun p : ℝ × ℝ => -p) ⁻¹' domainD = domainD := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, domainD, intervalI, Set.mem_ofPred_eq, Set.mem_Ioo,
      Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨hmp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, Measure.restrict_apply (hmp.measurable hs),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply hmp.measurable (hs.inter measurableSet_domainD'), hmp.map_eq, hpre]

lemma measurePreserving_motionMap (L r : ℝ) :
    MeasurePreserving (motionMap L r) muOmega muOmega := by
  let f1 : (T2 × UnitAddCircle) × (ℝ × ℝ) → (T2 × UnitAddCircle) × (ℝ × ℝ) := fun ω =>
    (motionStep L r ω.2 ω.1, ω.2)
  let f2 : (T2 × UnitAddCircle) × (ℝ × ℝ) → (T2 × UnitAddCircle) × (ℝ × ℝ) := fun ω =>
    (ω.1, (-ω.2.1, -ω.2.2))
  have hcomp : motionMap L r = f2 ∘ f1 := rfl
  rw [hcomp]
  have hf1 : MeasurePreserving f1 muOmega muOmega :=
    measurePreserving_prod_fiber (continuous_motionStep_uncurry L r).measurable
      (measurePreserving_motionStep L r)
  have hf2 : MeasurePreserving f2 muOmega muOmega :=
    (MeasurePreserving.id _).prod measurePreserving_neg_domainD
  exact hf2.comp hf1

lemma involutive_motionMap (L r : ℝ) : Function.Involutive (motionMap L r) := by
  rintro ⟨⟨x, φ⟩, ⟨u, v⟩⟩
  unfold motionMap motionStep
  dsimp only
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (neg_neg u) (neg_neg v))
  · rw [← shiftL_add, uVec_add_rotOff]
    have hrot : rot (r * (-v - -u) / 2) (rot (r * (v - u)) (uVec φ)) =
        rot (r * (v - u) / 2) (uVec φ) := by
      unfold rot
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hrot]
    have hzero : ((r : ℂ) * ((-u : ℝ) : ℂ)) * Complex.I * rot (r * (v - u) / 2) (uVec φ) +
        ((r : ℂ) * (u : ℂ)) * Complex.I * rot (r * (v - u) / 2) (uVec φ) = 0 := by
      push_cast; ring
    dsimp only
    rw [hzero, shiftL_zero]
  · rw [add_assoc, ← rotOff_add, show r * (v - u) + r * (-v - -u) = 0 by ring,
      rotOff_zero, add_zero]

/-- Evaluate the three scale-`σ` Gaussian averages at the triangle `(x, x + t, x + i H t)`. -/
def triVal (L H σ : ℝ) (f₁ f₂ f₃ : T2 → ℝ) (i : Fin 3) (q : T2 × UnitAddCircle) : ℝ :=
  match i with
  | ⟨0, _⟩ => gaussAvg L σ f₁ q.1
  | ⟨1, _⟩ => gaussAvg L σ f₂ (shiftL L (uVec q.2) q.1)
  | ⟨2, _⟩ => gaussAvg L (H * σ) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec q.2) q.1)

lemma triVal_mem_Icc {L H σ : ℝ} (hH : 0 < H) (hσ : 0 < σ)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (i : Fin 3) (q : T2 × UnitAddCircle) :
    triVal L H σ f₁ f₂ f₃ i q ∈ Set.Icc 0 1 := by
  fin_cases i
  · exact gaussAvg_mem_Icc hσ hf₁ hf₁01 _
  · exact gaussAvg_mem_Icc hσ hf₂ hf₂01 _
  · exact gaussAvg_mem_Icc (mul_pos hH hσ) hf₃ hf₃01 _

lemma triVal_continuous {L H σ : ℝ} (hL : 0 < L) (hH : 0 < H) (hσ : 0 < σ)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) (i : Fin 3) :
    Continuous (triVal L H σ f₁ f₂ f₃ i) := by
  fin_cases i
  · exact (gaussAvg_continuous hL hσ hf₁ hf₁01).comp continuous_fst
  · exact (gaussAvg_continuous hL hσ hf₂ hf₂01).comp
      ((continuous_shiftL_uncurry L).comp ((uVec_continuous.comp continuous_snd).prodMk continuous_fst))
  · exact (gaussAvg_continuous hL (mul_pos hH hσ) hf₃ hf₃01).comp
      ((continuous_shiftL_uncurry L).comp
        ((continuous_const.mul (uVec_continuous.comp continuous_snd)).prodMk continuous_fst))

/-- `L²` shift bound for `triVal` under `motionStep L r p` when `p ∈ domainD`: bounded by `80 * U`. -/
lemma triVal_motionStep_L2_le_U {L H r : ℝ} (hL : 0 < L) (hH : 2 ≤ H) (hr : 0 < r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {p : ℝ × ℝ} (hp : p ∈ domainD) (φ : UnitAddCircle) (i : Fin 3) :
    ∫ x : T2, (triVal L H r f₁ f₂ f₃ i (motionStep L r p (x, φ)) -
      triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2 ≤
      80 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) := by
  have hHpos : 0 < H := by linarith
  have hu_le : |p.1| ≤ 1 := by
    have h := hp.1; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hw_le : |p.2 - p.1| ≤ 1 := by
    have h := hp.2.2; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  set dx : ℂ := (r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec φ)
  have hdx_norm : ‖dx‖ ≤ r := by
    dsimp only [dx, rot]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, uVec_norm, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hu_le
  have hdt_norm : ‖rot (r * (p.2 - p.1)) (uVec φ) - uVec φ‖ ≤ r := by
    unfold rot
    rw [show Complex.exp (Complex.I * ↑(r * (p.2 - p.1))) * uVec φ - uVec φ =
        (Complex.exp (Complex.I * ↑(r * (p.2 - p.1))) - 1) * uVec φ by ring,
      norm_mul, uVec_norm, mul_one]
    have h1 := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le (r * (p.2 - p.1))
    rw [abs_mul, abs_of_pos hr] at h1
    exact h1.trans (mul_le_of_le_one_right hr.le hw_le)
  have hU1 : 0 ≤ specU L 1 r f₁ := specU_nonneg _ _ _ _
  have hU2 : 0 ≤ specU L 1 r f₂ := specU_nonneg _ _ _ _
  have hU3 : 0 ≤ specU L H r f₃ := specU_nonneg _ _ _ _
  fin_cases i
  · dsimp only [triVal, motionStep]
    have h := gaussAvg_shift_L2_le_U hL zero_lt_one hr (C₀ := 1) zero_le_one
      (v := dx) (by simpa using hdx_norm) hf₁ hf₁01
    simp only [one_mul] at h
    linarith
  · dsimp only [triVal, motionStep]
    simp_rw [uVec_add_rotOff, ← shiftL_add]
    have hrew : (fun x : T2 =>
        (gaussAvg L r f₂ (shiftL L (rot (r * (p.2 - p.1)) (uVec φ) + dx) x) -
         gaussAvg L r f₂ (shiftL L (uVec φ) x)) ^ 2) =
        fun x : T2 =>
        (gaussAvg L r f₂ (shiftL L ((rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx) (shiftL L (uVec φ) x)) -
         gaussAvg L r f₂ (shiftL L (uVec φ) x)) ^ 2 := by
      ext x; rw [← shiftL_add]; congr 4; ring
    change ∫ x : T2, (gaussAvg L r f₂ (shiftL L (rot (r * (p.2 - p.1)) (uVec φ) + dx) x) -
        gaussAvg L r f₂ (shiftL L (uVec φ) x)) ^ 2 ≤ _
    rw [hrew]
    rw [integral_shiftL L (uVec φ) (fun y =>
      (gaussAvg L r f₂ (shiftL L ((rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx) y) -
       gaussAvg L r f₂ y) ^ 2)]
    have hv_norm : ‖(rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx‖ ≤ 2 * 1 * r := by
      calc ‖(rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx‖
          ≤ ‖rot (r * (p.2 - p.1)) (uVec φ) - uVec φ‖ + ‖dx‖ := norm_add_le _ _
        _ ≤ r + r := add_le_add hdt_norm hdx_norm
        _ = 2 * 1 * r := by ring
    have h := gaussAvg_shift_L2_le_U hL zero_lt_one hr (C₀ := 2) zero_le_two hv_norm hf₂ hf₂01
    simp only [one_mul] at h
    linarith
  · dsimp only [triVal, motionStep]
    simp_rw [uVec_add_rotOff, ← shiftL_add]
    set Z : ℂ := Complex.I * (H : ℂ)
    have hZ_norm : ‖Z‖ = H := by
      dsimp only [Z]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hHpos]
    have hrew : (fun x : T2 =>
        (gaussAvg L (H * r) f₃ (shiftL L (Z * rot (r * (p.2 - p.1)) (uVec φ) + dx) x) -
         gaussAvg L (H * r) f₃ (shiftL L (Z * uVec φ) x)) ^ 2) =
        fun x : T2 =>
        (gaussAvg L (H * r) f₃ (shiftL L (Z * (rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx) (shiftL L (Z * uVec φ) x)) -
         gaussAvg L (H * r) f₃ (shiftL L (Z * uVec φ) x)) ^ 2 := by
      ext x; rw [← shiftL_add]; congr 4; ring
    change ∫ x : T2, (gaussAvg L (H * r) f₃ (shiftL L (Z * rot (r * (p.2 - p.1)) (uVec φ) + dx) x) -
        gaussAvg L (H * r) f₃ (shiftL L (Z * uVec φ) x)) ^ 2 ≤ _
    rw [hrew]
    rw [integral_shiftL L (Z * uVec φ) (fun y =>
      (gaussAvg L (H * r) f₃ (shiftL L (Z * (rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx) y) -
       gaussAvg L (H * r) f₃ y) ^ 2)]
    have hv_norm : ‖Z * (rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx‖ ≤ 2 * H * r := by
      calc ‖Z * (rot (r * (p.2 - p.1)) (uVec φ) - uVec φ) + dx‖
          ≤ ‖Z * (rot (r * (p.2 - p.1)) (uVec φ) - uVec φ)‖ + ‖dx‖ := norm_add_le _ _
        _ = H * ‖rot (r * (p.2 - p.1)) (uVec φ) - uVec φ‖ + ‖dx‖ := by rw [norm_mul, hZ_norm]
        _ ≤ H * r + r := add_le_add (mul_le_mul_of_nonneg_left hdt_norm hHpos.le) hdx_norm
        _ ≤ 2 * H * r := by nlinarith
    have h := gaussAvg_shift_L2_le_U hL hHpos hr (C₀ := 2) zero_le_two hv_norm hf₃ hf₃01
    linarith

/-- `L²` bound for `triVal(s) - triVal(r)` at any vertex `i`: bounded by `3 * E`. -/
lemma triVal_diff_sr_L2_le_E {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (φ : UnitAddCircle) (i : Fin 3) :
    ∫ x : T2, (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2 ≤
      3 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hHpos : 0 < H := by linarith
  have hE1 := specE_nonneg L 1 H r s f₁
  have hE2 := specE_nonneg L 1 H r s f₂
  have hE3 := specE_nonneg L H H r s f₃
  fin_cases i
  · dsimp only [triVal]
    have h := gaussAvg_diff_sr_L2_le_E hL zero_lt_one hH hs hsr hf₁ hf₁01
    simp only [one_mul] at h; linarith
  · dsimp only [triVal]
    rw [integral_shiftL L (uVec φ) (fun y => (gaussAvg L s f₂ y - gaussAvg L r f₂ y) ^ 2)]
    have h := gaussAvg_diff_sr_L2_le_E hL zero_lt_one hH hs hsr hf₂ hf₂01
    simp only [one_mul] at h; linarith
  · dsimp only [triVal]
    rw [integral_shiftL L (Complex.I * (H : ℂ) * uVec φ)
      (fun y => (gaussAvg L (H * s) f₃ y - gaussAvg L (H * r) f₃ y) ^ 2)]
    have h := gaussAvg_diff_sr_L2_le_E hL hHpos hH hs hsr hf₃ hf₃01
    linarith

/-- `L²` bound for `triVal(r) - triVal(H^2 r)` at any vertex `i`: bounded by `3 * E`. -/
lemma triVal_diff_rH_L2_le_E {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (φ : UnitAddCircle) (i : Fin 3) :
    ∫ x : T2, (triVal L H r f₁ f₂ f₃ i (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ i (x, φ)) ^ 2 ≤
      3 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hHpos : 0 < H := by linarith
  have hE1 := specE_nonneg L 1 H r s f₁
  have hE2 := specE_nonneg L 1 H r s f₂
  have hE3 := specE_nonneg L H H r s f₃
  fin_cases i
  · dsimp only [triVal]
    have h := gaussAvg_diff_rH_L2_le_E hL zero_lt_one hH hs hsr hf₁ hf₁01
    simp only [one_mul] at h; linarith
  · dsimp only [triVal]
    rw [integral_shiftL L (uVec φ) (fun y => (gaussAvg L r f₂ y - gaussAvg L (H ^ 2 * r) f₂ y) ^ 2)]
    have h := gaussAvg_diff_rH_L2_le_E hL zero_lt_one hH hs hsr hf₂ hf₂01
    simp only [one_mul] at h; linarith
  · dsimp only [triVal]
    rw [show H * (H ^ 2 * r) = H * H ^ 2 * r by ring]
    rw [integral_shiftL L (Complex.I * (H : ℂ) * uVec φ)
      (fun y => (gaussAvg L (H * r) f₃ y - gaussAvg L (H * H ^ 2 * r) f₃ y) ^ 2)]
    have h := gaussAvg_diff_rH_L2_le_E hL hHpos hH hs hsr hf₃ hf₃01
    linarith

/-- Pointwise shift cost for  paired with  at vertex 1 ( 10:32:51 up 1 day,  8:32,  0 users,  load average: 6.29, 7.40, 8.01
USER     TTY      FROM             LOGIN@   IDLE   JCPU   PCPU  WHAT). -/
lemma abs_integral_G_delta_v0_shift_pt {L H r s L₁ : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hL₁ : 0 ≤ L₁)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (φ : UnitAddCircle) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F : T2 → ℝ := fun x => Hfun (triVal L H r f₁ f₂ f₃ 0 (x, φ))
      (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ))
    let F₀ : T2 → ℝ := fun x => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ))
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ))
    let Δ : T2 → ℝ := fun x => gaussAvg L s f₁ x - gaussAvg L r f₁ x
    |∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)| ≤
      21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
  intro U E F F₀ Δ
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hF_cont : Continuous F := hH_cont.comp
    (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const)).prodMk
     (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const)).prodMk
      ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const))))
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const)).prodMk
     (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const)).prodMk
      ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const))))
  have hΔ_cont : Continuous Δ := (gaussAvg_continuous hL hs hf₁ hf₁01).sub (gaussAvg_continuous hL hr hf₁ hf₁01)
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hΔ_L2 : ∫ x : T2, Δ (shiftL L w x) ^ 2 ≤ 3 * E := by
    rw [integral_shiftL L w (fun x => Δ x ^ 2)]
    have h := gaussAvg_diff_sr_L2_le_E hL zero_lt_one hH hs hsr hf₁ hf₁01
    simp only [one_mul] at h
    have hE2 := specE_nonneg L 1 H r s f₂; have hE3 := specE_nonneg L H H r s f₃
    dsimp only [E, Δ] at *; linarith
  have hF_sh_L2 : ∫ x : T2, (F (shiftL L w x) - F x) ^ 2 ≤ 96 * L₁ ^ 2 * U := by
    have hpt : ∀ x : T2, (F (shiftL L w x) - F x) ^ 2 ≤
        3 * L₁ ^ 2 * ((triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
      intro x
      have hlip := hH_lip _ _ _ _ _ _
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (shiftL L w x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (shiftL L w x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (shiftL L w x, φ))
      set d0 := triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)
      set d1 := triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)
      set d2 := triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)
      have hsq : (F (shiftL L w x) - F x) ^ 2 ≤ (L₁ * (|d0| + |d1| + |d2|)) ^ 2 := by
        rw [← sq_abs (F (shiftL L w x) - F x)]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h3 : (|d0| + |d1| + |d2|) ^ 2 ≤ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
        nlinarith [sq_nonneg (|d0| - |d1|), sq_nonneg (|d1| - |d2|), sq_nonneg (|d2| - |d0|),
          sq_abs d0, sq_abs d1, sq_abs d2]
      calc (F (shiftL L w x) - F x) ^ 2 ≤ L₁ ^ 2 * (|d0| + |d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ L₁ ^ 2 * (3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg L₁)
        _ = 3 * L₁ ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
    have hb0 : ∫ x : T2, (triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 ≤
        32 * specU L 1 r f₁ := by
      dsimp only [triVal]
      have h := gaussAvg_shift_L2_le_U hL zero_lt_one hr (C₀ := 1) zero_le_one (v := w) (by simpa using hw.le) hf₁ hf₁01
      simp only [one_mul] at h; linarith
    have hb1 : ∫ x : T2, (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
        32 * specU L 1 r f₂ := by
      dsimp only [triVal]
      have hcomm : ∀ x : T2, shiftL L (uVec φ) (shiftL L w x) = shiftL L w (shiftL L (uVec φ) x) := fun x => by
        rw [← shiftL_add, ← shiftL_add, add_comm]
      simp_rw [hcomm]
      rw [integral_shiftL L (uVec φ) (fun y => (gaussAvg L r f₂ (shiftL L w y) - gaussAvg L r f₂ y) ^ 2)]
      have h := gaussAvg_shift_L2_le_U hL zero_lt_one hr (C₀ := 1) zero_le_one (v := w) (by simpa using hw.le) hf₂ hf₂01
      simp only [one_mul] at h; linarith
    have hb2 : ∫ x : T2, (triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
        32 * specU L H r f₃ := by
      dsimp only [triVal]
      have hcomm : ∀ x : T2, shiftL L (Complex.I * (H : ℂ) * uVec φ) (shiftL L w x) =
          shiftL L w (shiftL L (Complex.I * (H : ℂ) * uVec φ) x) := fun x => by
        rw [← shiftL_add, ← shiftL_add, add_comm]
      simp_rw [hcomm]
      rw [integral_shiftL L (Complex.I * (H : ℂ) * uVec φ)
        (fun y => (gaussAvg L (H * r) f₃ (shiftL L w y) - gaussAvg L (H * r) f₃ y) ^ 2)]
      have hw_le : ‖w‖ ≤ 1 * H * r := by
        have : r ≤ H * r := le_mul_of_one_le_left hr.le (by linarith)
        linarith
      have h := gaussAvg_shift_L2_le_U hL hHpos hr (C₀ := 1) zero_le_one (v := w) hw_le hf₃ hf₃01
      linarith
    have hmap1 : Continuous (fun x : T2 => (shiftL L w x, φ)) :=
      (continuous_shiftL_right L w).prodMk continuous_const
    have hmap0 : Continuous (fun x : T2 => (x, φ)) :=
      continuous_id.prodMk continuous_const
    have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ j (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap1).sub
       ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap0)).pow 2
       |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h01 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume :=
      (hci 0).add (hci 1)
    have h012 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
      h01.add (hci 2)
    have hmono := integral_mono
      (((hF_cont.comp (continuous_shiftL_right L w)).sub hF_cont).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h012.const_mul (3 * L₁ ^ 2)) hpt
    have hrew : ∫ x : T2, 3 * L₁ ^ 2 *
        ((triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
         (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
         (triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) =
        3 * L₁ ^ 2 * ((∫ x : T2, (triVal L H r f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H r f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H r f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2)) := by
      rw [integral_const_mul, integral_add h01 (hci 2), integral_add (hci 0) (hci 1)]
    rw [hrew] at hmono
    calc ∫ x : T2, (F (shiftL L w x) - F x) ^ 2
        ≤ 3 * L₁ ^ 2 * (32 * U) := hmono.trans (mul_le_mul_of_nonneg_left (by dsimp only [U]; linarith) (by positivity))
      _ = 96 * L₁ ^ 2 * U := by ring
  have hF₀_sh_L2 : ∫ x : T2, (F₀ (shiftL L w x) - F₀ x) ^ 2 ≤ 3 * L₁ ^ 2 * (1 / H ^ 4) * E := by
    have hpt : ∀ x : T2, (F₀ (shiftL L w x) - F₀ x) ^ 2 ≤
        3 * L₁ ^ 2 * ((triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
                      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
      intro x
      have hlip := hH_lip _ _ _ _ _ _
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (shiftL L w x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (shiftL L w x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (shiftL L w x, φ))
      set d0 := triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)
      set d1 := triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)
      set d2 := triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)
      have hsq : (F₀ (shiftL L w x) - F₀ x) ^ 2 ≤ (L₁ * (|d0| + |d1| + |d2|)) ^ 2 := by
        rw [← sq_abs (F₀ (shiftL L w x) - F₀ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h3 : (|d0| + |d1| + |d2|) ^ 2 ≤ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
        nlinarith [sq_nonneg (|d0| - |d1|), sq_nonneg (|d1| - |d2|), sq_nonneg (|d2| - |d0|),
          sq_abs d0, sq_abs d1, sq_abs d2]
      calc (F₀ (shiftL L w x) - F₀ x) ^ 2 ≤ L₁ ^ 2 * (|d0| + |d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ L₁ ^ 2 * (3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg L₁)
        _ = 3 * L₁ ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
    have hw_div1 : (‖w‖ / (1 * H ^ 2 * r)) ^ 2 ≤ 1 / H ^ 4 := by
      have h1 : ‖w‖ / (1 * H ^ 2 * r) ≤ 1 / H ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hw.le, hHpos]
      calc (‖w‖ / (1 * H ^ 2 * r)) ^ 2 ≤ (1 / H ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / H ^ 4 := by ring
    have hw_div3 : (‖w‖ / (H * H ^ 2 * r)) ^ 2 ≤ 1 / H ^ 4 := by
      have h1 : ‖w‖ / (H * H ^ 2 * r) ≤ 1 / H ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ‖w‖ ≤ H * r := by nlinarith [hw.le, hr]
        nlinarith [sq_nonneg H]
      calc (‖w‖ / (H * H ^ 2 * r)) ^ 2 ≤ (1 / H ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / H ^ 4 := by ring
    have hb0 : ∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 ≤
        (1 / H ^ 4) * specE L 1 H r s f₁ := by
      dsimp only [triVal]
      have h := gaussAvg_shift_H2_L2_le_E_general (L := L) zero_lt_one hH hs hsr w hf₁ hf₁01
      simp only [one_mul] at h hw_div1
      exact h.trans (mul_le_mul_of_nonneg_right hw_div1 (specE_nonneg _ _ _ _ _ _))
    have hb1 : ∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
        (1 / H ^ 4) * specE L 1 H r s f₂ := by
      dsimp only [triVal]
      have hcomm : ∀ x : T2, shiftL L (uVec φ) (shiftL L w x) = shiftL L w (shiftL L (uVec φ) x) := fun x => by
        rw [← shiftL_add, ← shiftL_add, add_comm]
      simp_rw [hcomm]
      rw [integral_shiftL L (uVec φ) (fun y => (gaussAvg L (H ^ 2 * r) f₂ (shiftL L w y) - gaussAvg L (H ^ 2 * r) f₂ y) ^ 2)]
      have h := gaussAvg_shift_H2_L2_le_E_general (L := L) zero_lt_one hH hs hsr w hf₂ hf₂01
      simp only [one_mul] at h hw_div1
      exact h.trans (mul_le_mul_of_nonneg_right hw_div1 (specE_nonneg _ _ _ _ _ _))
    have hb2 : ∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
        (1 / H ^ 4) * specE L H H r s f₃ := by
      dsimp only [triVal]
      rw [show H * (H ^ 2 * r) = H * H ^ 2 * r by ring]
      have hcomm : ∀ x : T2, shiftL L (Complex.I * (H : ℂ) * uVec φ) (shiftL L w x) =
          shiftL L w (shiftL L (Complex.I * (H : ℂ) * uVec φ) x) := fun x => by
        rw [← shiftL_add, ← shiftL_add, add_comm]
      simp_rw [hcomm]
      rw [integral_shiftL L (Complex.I * (H : ℂ) * uVec φ)
        (fun y => (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L w y) - gaussAvg L (H * H ^ 2 * r) f₃ y) ^ 2)]
      have h := gaussAvg_shift_H2_L2_le_E_general (L := L) hHpos hH hs hsr w hf₃ hf₃01
      exact h.trans (mul_le_mul_of_nonneg_right hw_div3 (specE_nonneg _ _ _ _ _ _))
    have hmap1 : Continuous (fun x : T2 => (shiftL L w x, φ)) :=
      (continuous_shiftL_right L w).prodMk continuous_const
    have hmap0 : Continuous (fun x : T2 => (x, φ)) :=
      continuous_id.prodMk continuous_const
    have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H (H ^ 2 * r) f₁ f₂ f₃ j (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap1).sub
       ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap0)).pow 2
       |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h01 : Integrable (fun x : T2 =>
        (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume :=
      (hci 0).add (hci 1)
    have h012 : Integrable (fun x : T2 =>
        (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
        (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
      h01.add (hci 2)
    have hmono := integral_mono
      (((hF₀_cont.comp (continuous_shiftL_right L w)).sub hF₀_cont).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h012.const_mul (3 * L₁ ^ 2)) hpt
    have hrew : ∫ x : T2, 3 * L₁ ^ 2 *
        ((triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
         (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
         (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) =
        3 * L₁ ^ 2 * ((∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (shiftL L w x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2)) := by
      rw [integral_const_mul, integral_add h01 (hci 2), integral_add (hci 0) (hci 1)]
    rw [hrew] at hmono
    calc ∫ x : T2, (F₀ (shiftL L w x) - F₀ x) ^ 2
        ≤ 3 * L₁ ^ 2 * ((1 / H ^ 4) * E) := hmono.trans (mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith) (by positivity))
      _ = 3 * L₁ ^ 2 * (1 / H ^ 4) * E := by ring
  -- Split `((F(sh) - F₀(sh)) - (F - F₀)) * Δ(sh) = (F(sh) - F) * Δ(sh) - (F₀(sh) - F₀) * Δ(sh)`.
  have hF_sh_c : Continuous (fun x : T2 => F (shiftL L w x) - F x) :=
    (hF_cont.comp (continuous_shiftL_right L w)).sub hF_cont
  have hF₀_sh_c : Continuous (fun x : T2 => F₀ (shiftL L w x) - F₀ x) :=
    (hF₀_cont.comp (continuous_shiftL_right L w)).sub hF₀_cont
  have hΔ_sh_c : Continuous (fun x : T2 => Δ (shiftL L w x)) :=
    hΔ_cont.comp (continuous_shiftL_right L w)
  have hsplit : ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x) =
      (∫ x : T2, (F (shiftL L w x) - F x) * Δ (shiftL L w x)) -
      (∫ x : T2, (F₀ (shiftL L w x) - F₀ x) * Δ (shiftL L w x)) := by
    have hiF : Integrable (fun x : T2 => (F (shiftL L w x) - F x) * Δ (shiftL L w x)) MeasureTheory.volume :=
      (hF_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiF₀ : Integrable (fun x : T2 => (F₀ (shiftL L w x) - F₀ x) * Δ (shiftL L w x)) MeasureTheory.volume :=
      (hF₀_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hiF hiF₀]; congr 1; ext x; ring
  rw [hsplit]
  have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt (μ := MeasureTheory.volume)
    ((hF_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hΔ_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt (μ := MeasureTheory.volume)
    ((hF₀_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hΔ_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF₀_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hbF : |∫ x : T2, (F (shiftL L w x) - F x) * Δ (shiftL L w x)| ≤ 21 * L₁ * Real.sqrt (U * E) := by
    have hs1 : Real.sqrt (∫ x : T2, (F (shiftL L w x) - F x) ^ 2) ≤ 10 * L₁ * Real.sqrt U := by
      calc _ ≤ Real.sqrt (96 * L₁ ^ 2 * U) := Real.sqrt_le_sqrt hF_sh_L2
        _ ≤ Real.sqrt ((10 * L₁) ^ 2 * U) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L₁, hU_nn])
        _ = Real.sqrt ((10 * L₁) ^ 2) * Real.sqrt U := Real.sqrt_mul (sq_nonneg _) U
        _ = 10 * L₁ * Real.sqrt U := by rw [Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ x : T2, Δ (shiftL L w x) ^ 2) ≤ 2 * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * E) := Real.sqrt_le_sqrt hΔ_L2
        _ ≤ Real.sqrt (2 ^ 2 * E) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    calc _ ≤ (10 * L₁ * Real.sqrt U) * (2 * Real.sqrt E) :=
          hcs1.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = 20 * L₁ * Real.sqrt (U * E) := by rw [Real.sqrt_mul hU_nn E]; ring
      _ ≤ 21 * L₁ * Real.sqrt (U * E) := by nlinarith [Real.sqrt_nonneg (U * E)]
  have hbF₀ : |∫ x : T2, (F₀ (shiftL L w x) - F₀ x) * Δ (shiftL L w x)| ≤ 9 * L₁ * E / H ^ 2 := by
    have hs1 : Real.sqrt (∫ x : T2, (F₀ (shiftL L w x) - F₀ x) ^ 2) ≤ (3 * L₁ / H ^ 2) * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * L₁ ^ 2 * (1 / H ^ 4) * E) := Real.sqrt_le_sqrt hF₀_sh_L2
        _ ≤ Real.sqrt ((3 * L₁ / H ^ 2) ^ 2 * E) := by
            refine Real.sqrt_le_sqrt ?_
            have h1 : 3 * L₁ ^ 2 * (1 / H ^ 4) ≤ (3 * L₁ / H ^ 2) ^ 2 := by
              rw [show (3 * L₁ / H ^ 2) ^ 2 = 9 * L₁ ^ 2 * (1 / H ^ 4) by ring]
              have : 0 ≤ L₁ ^ 2 * (1 / H ^ 4) := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right h1 hE_nn
        _ = (3 * L₁ / H ^ 2) * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ x : T2, Δ (shiftL L w x) ^ 2) ≤ 3 * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * E) := Real.sqrt_le_sqrt hΔ_L2
        _ ≤ Real.sqrt (3 ^ 2 * E) := Real.sqrt_le_sqrt (by linarith)
        _ = 3 * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    calc _ ≤ ((3 * L₁ / H ^ 2) * Real.sqrt E) * (3 * Real.sqrt E) :=
          hcs2.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = (9 * L₁ / H ^ 2) * (Real.sqrt E * Real.sqrt E) := by ring
      _ = (9 * L₁ / H ^ 2) * E := by rw [Real.mul_self_sqrt hE_nn]
      _ = 9 * L₁ * E / H ^ 2 := by ring
  exact (abs_sub _ _).trans (add_le_add hbF hbF₀)

/-- Fine-remainder bound `|∫ φ, ∫ x, (F - F₀) * Δ|` at vertex 1 (`i = 0`) via disk averaging
(`TorusFourier.disk_avg_diff_L2_le_U`). -/
lemma abs_integral_G_delta_v0 {L H r s M₁ L₁ : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (_hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (φ : UnitAddCircle) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F : T2 → ℝ := fun x => Hfun (triVal L H r f₁ f₂ f₃ 0 (x, φ))
      (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ))
    let F₀ : T2 → ℝ := fun x => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ))
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ))
    let Δ : T2 → ℝ := fun x => gaussAvg L s f₁ x - gaussAvg L r f₁ x
    |∫ x : T2, (F x - F₀ x) * Δ x| ≤ 125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
  intro U E F F₀ Δ
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hF_cont : Continuous F := hH_cont.comp
    (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const)).prodMk
     (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const)).prodMk
      ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const))))
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const)).prodMk
     (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const)).prodMk
      ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const))))
  have hΔ_cont : Continuous Δ := (gaussAvg_continuous hL hs hf₁ hf₁01).sub (gaussAvg_continuous hL hr hf₁ hf₁01)
  have hG_bd : ∀ x : T2, |F x - F₀ x| ≤ 2 * M₁ := fun x => by
    have h1 : |F x| ≤ M₁ := hH_bd _ _ _
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
    have h2 : |F₀ x| ≤ M₁ := hH_bd _ _ _
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
    have := abs_sub (F x) (F₀ x); linarith
  have hΔ_bd : ∀ x : T2, |Δ x| ≤ 1 := fun x => by
    have h1 := gaussAvg_mem_Icc (L := L) hs hf₁ hf₁01 x
    have h2 := gaussAvg_mem_Icc (L := L) hr hf₁ hf₁01 x
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- L² bound on `G = F - F₀`: `≤ 27 * L₁² * E`.
  have hG_L2 : ∫ x : T2, (F x - F₀ x) ^ 2 ≤ 27 * L₁ ^ 2 * E := by
    have hpt : ∀ x : T2, (F x - F₀ x) ^ 2 ≤
        3 * L₁ ^ 2 * ((triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
      intro x
      have hlip := hH_lip _ _ _ _ _ _
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
      set d0 := triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)
      set d1 := triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)
      set d2 := triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)
      have hsq : (F x - F₀ x) ^ 2 ≤ (L₁ * (|d0| + |d1| + |d2|)) ^ 2 := by
        rw [← sq_abs (F x - F₀ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h3 : (|d0| + |d1| + |d2|) ^ 2 ≤ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
        nlinarith [sq_nonneg (|d0| - |d1|), sq_nonneg (|d1| - |d2|), sq_nonneg (|d2| - |d0|),
          sq_abs d0, sq_abs d1, sq_abs d2]
      calc (F x - F₀ x) ^ 2 ≤ L₁ ^ 2 * (|d0| + |d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ L₁ ^ 2 * (3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg L₁)
        _ = 3 * L₁ ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
    have hi0 : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const)).sub
       ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).comp (continuous_id.prodMk continuous_const))).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const)).sub
       ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).comp (continuous_id.prodMk continuous_const))).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const)).sub
       ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2).comp (continuous_id.prodMk continuous_const))).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi01 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume := hi0.add hi1
    have hi012 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume := hi01.add hi2
    have hmono := integral_mono ((hF_cont.sub hF₀_cont).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hi012.const_mul (3 * L₁ ^ 2)) hpt
    have hrew_add : ∫ x : T2, 3 * L₁ ^ 2 *
        ((triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
         (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
         (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) =
        3 * L₁ ^ 2 * ((∫ x : T2, (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
          (∫ x : T2, (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2)) := by
      rw [integral_const_mul, integral_add hi01 hi2, integral_add hi0 hi1]
    rw [hrew_add] at hmono
    have hb0 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 0
    have hb1 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 1
    have hb2 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 2
    have hsum : (∫ x : T2, (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
        (∫ x : T2, (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
        (∫ x : T2, (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) ≤ 9 * E := by
      dsimp only [E]; linarith
    calc ∫ x : T2, (F x - F₀ x) ^ 2
        ≤ 3 * L₁ ^ 2 * (9 * E) := hmono.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = 27 * L₁ ^ 2 * E := by ring
  -- Disk averaging identity:
  -- `∫ x, (F x - F₀ x) * Δ x = (π r²)⁻¹ ∫_{w ∈ B(0, r)} ∫ x, ((F - F₀)(shift w x) - (F - F₀) x) * Δ (shift w x)
  --                           + ∫ x, (F x - F₀ x) * torusDiskAvg L r Δ x`.
  have hvol_ball : (MeasureTheory.volume (Metric.ball (0 : ℂ) r)).toReal = Real.pi * r ^ 2 :=
    Graham.DiskAvg.volume_ball_complex_toReal 0 hr
  have hdecomp : ∫ x : T2, (F x - F₀ x) * Δ x =
      (1 / (Real.pi * r ^ 2)) * (∫ w in Metric.ball (0 : ℂ) r,
        ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)) +
      ∫ x : T2, (F x - F₀ x) * torusDiskAvg L r Δ x := by
    have hconst : ∫ x : T2, (F x - F₀ x) * Δ x =
        (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball (0 : ℂ) r,
          ∫ x : T2, (F (shiftL L w x) - F₀ (shiftL L w x)) * Δ (shiftL L w x) := by
      have hinner : ∀ w : ℂ,
          (∫ x : T2, (F (shiftL L w x) - F₀ (shiftL L w x)) * Δ (shiftL L w x)) =
            ∫ x : T2, (F x - F₀ x) * Δ x := fun w =>
        integral_shiftL L w (fun x => (F x - F₀ x) * Δ x)
      simp_rw [hinner]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball, ← mul_assoc,
        one_div_mul_cancel (by positivity), one_mul]
    have hswap : (1 / (Real.pi * r ^ 2)) * (∫ w in Metric.ball (0 : ℂ) r,
          ∫ x : T2, (F x - F₀ x) * Δ (shiftL L w x)) =
        ∫ x : T2, (F x - F₀ x) * torusDiskAvg L r Δ x := by
      have hprod_int : Integrable (fun p : ℂ × T2 => (F p.2 - F₀ p.2) * Δ (shiftL L p.1 p.2))
          ((MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)).prod MeasureTheory.volume) := by
        have : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        have hc : Continuous (fun p : ℂ × T2 => (F p.2 - F₀ p.2) * Δ (shiftL L p.1 p.2)) :=
          ((hF_cont.sub hF₀_cont).comp continuous_snd).mul
            (hΔ_cont.comp (continuous_shiftL_uncurry L))
        refine ⟨hc.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2 * M₁)
          (Eventually.of_forall fun p => ?_)⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |F p.2 - F₀ p.2| * |Δ (shiftL L p.1 p.2)|
            ≤ (2 * M₁) * 1 := mul_le_mul (hG_bd p.2) (hΔ_bd _) (abs_nonneg _) (by positivity)
          _ = 2 * M₁ := mul_one _
      rw [MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul]
      congr 1; ext x
      unfold torusDiskAvg
      rw [integral_const_mul]; ring
    rw [← hswap, hconst, ← mul_add]
    have hint1 : IntegrableOn (fun w : ℂ =>
        ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x))
        (Metric.ball (0 : ℂ) r) MeasureTheory.volume := by
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hm : Measurable (fun p : ℂ × T2 =>
          ((F (shiftL L p.1 p.2) - F₀ (shiftL L p.1 p.2)) - (F p.2 - F₀ p.2)) * Δ (shiftL L p.1 p.2)) :=
        ((((hF_cont.sub hF₀_cont).comp (continuous_shiftL_uncurry L)).sub
          ((hF_cont.sub hF₀_cont).comp continuous_snd)).mul
          (hΔ_cont.comp (continuous_shiftL_uncurry L))).measurable
      refine ⟨(StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 4 * M₁) (Eventually.of_forall fun w => ?_)⟩
      rw [Real.norm_eq_abs]
      calc |∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)|
          = ‖∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : T2, ‖((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : T2, (4 * M₁) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x => ?_)
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            have h1 : |(F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)| ≤ 4 * M₁ := by
              have := abs_sub (F (shiftL L w x) - F₀ (shiftL L w x)) (F x - F₀ x)
              linarith [hG_bd (shiftL L w x), hG_bd x]
            calc _ ≤ (4 * M₁) * 1 := mul_le_mul h1 (hΔ_bd _) (abs_nonneg _) (by positivity)
              _ = 4 * M₁ := mul_one _
        _ = 4 * M₁ := by simp
    have hint2 : IntegrableOn (fun w : ℂ => ∫ x : T2, (F x - F₀ x) * Δ (shiftL L w x))
        (Metric.ball (0 : ℂ) r) MeasureTheory.volume := by
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hm : Measurable (fun p : ℂ × T2 => (F p.2 - F₀ p.2) * Δ (shiftL L p.1 p.2)) :=
        (((hF_cont.sub hF₀_cont).comp continuous_snd).mul
          (hΔ_cont.comp (continuous_shiftL_uncurry L))).measurable
      refine ⟨(StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 2 * M₁) (Eventually.of_forall fun w => ?_)⟩
      rw [Real.norm_eq_abs]
      calc |∫ x : T2, (F x - F₀ x) * Δ (shiftL L w x)|
          = ‖∫ x : T2, (F x - F₀ x) * Δ (shiftL L w x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : T2, ‖(F x - F₀ x) * Δ (shiftL L w x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : T2, (2 * M₁) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x => ?_)
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            calc _ ≤ (2 * M₁) * 1 := mul_le_mul (hG_bd x) (hΔ_bd _) (abs_nonneg _) (by positivity)
              _ = 2 * M₁ := mul_one _
        _ = 2 * M₁ := by simp
    rw [← integral_add hint1 hint2]
    congr 1; refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
    have hi_a : Integrable (fun x : T2 => ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)) MeasureTheory.volume :=
      ((((hF_cont.sub hF₀_cont).comp ((continuous_shiftL_uncurry L).comp (continuous_const.prodMk continuous_id))).sub
        (hF_cont.sub hF₀_cont)).mul (hΔ_cont.comp ((continuous_shiftL_uncurry L).comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_b : Integrable (fun x : T2 => (F x - F₀ x) * Δ (shiftL L w x)) MeasureTheory.volume :=
      ((hF_cont.sub hF₀_cont).mul (hΔ_cont.comp ((continuous_shiftL_uncurry L).comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hi_a hi_b]
    congr 1; ext x; ring
  -- Bound Term 2 (disk average of Δ): `≤ 104 * L₁ * √(U * E)`.
  have hterm2 : |∫ x : T2, (F x - F₀ x) * torusDiskAvg L r Δ x| ≤ 104 * L₁ * Real.sqrt (U * E) := by
    have hDA_m : Measurable (torusDiskAvg L r Δ) := torusDiskAvg_measurable hΔ_cont.measurable
    have hDA_bd : ∀ x : T2, |torusDiskAvg L r Δ x| ≤ 1 := fun x => by
      unfold torusDiskAvg
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Real.pi * r ^ 2))]
      have h1 : |∫ w in Metric.ball (0 : ℂ) r, Δ (shiftL L w x)| ≤ Real.pi * r ^ 2 := by
        calc |∫ w in Metric.ball (0 : ℂ) r, Δ (shiftL L w x)|
            = ‖∫ w in Metric.ball (0 : ℂ) r, Δ (shiftL L w x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ w in Metric.ball (0 : ℂ) r, ‖Δ (shiftL L w x)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Metric.ball (0 : ℂ) r, (1 : ℝ) :=
              setIntegral_mono_on
                ((hΔ_cont.comp ((continuous_shiftL_uncurry L).comp (continuous_id.prodMk continuous_const))).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r) |>.mono_set Metric.ball_subset_closedBall)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                fun w _ => by rw [Real.norm_eq_abs]; exact hΔ_bd _
          _ = Real.pi * r ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hvol_ball]
      calc (1 / (Real.pi * r ^ 2)) * |∫ w in Metric.ball (0 : ℂ) r, Δ (shiftL L w x)|
          ≤ (1 / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt
      ((hF_cont.sub hF₀_cont).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (memLp_of_measurable_bounded hDA_m hDA_bd).integrable_sq
      ((memLp_of_measurable_bounded (hF_cont.sub hF₀_cont).measurable hG_bd).integrable_mul
        (memLp_of_measurable_bounded hDA_m hDA_bd))
    have hDA_L2 : ∫ x : T2, (torusDiskAvg L r Δ x) ^ 2 ≤ 400 * U := by
      have h := disk_avg_diff_L2_le_U hL hs hsr hf₁ hf₁01
      have hU2 := specU_nonneg L 1 r f₂; have hU3 := specU_nonneg L H r f₃
      dsimp only [U, Δ] at *; linarith
    have hsq1 : Real.sqrt (∫ x : T2, (F x - F₀ x) ^ 2) ≤ 5.2 * L₁ * Real.sqrt E := by
      calc Real.sqrt (∫ x : T2, (F x - F₀ x) ^ 2)
          ≤ Real.sqrt (27 * L₁ ^ 2 * E) := Real.sqrt_le_sqrt hG_L2
        _ ≤ Real.sqrt ((5.2 * L₁) ^ 2 * E) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L₁, hE_nn])
        _ = Real.sqrt ((5.2 * L₁) ^ 2) * Real.sqrt E := Real.sqrt_mul (sq_nonneg _) E
        _ = 5.2 * L₁ * Real.sqrt E := by rw [Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt (∫ x : T2, (torusDiskAvg L r Δ x) ^ 2) ≤ 20 * Real.sqrt U := by
      calc Real.sqrt (∫ x : T2, (torusDiskAvg L r Δ x) ^ 2)
          ≤ Real.sqrt (400 * U) := Real.sqrt_le_sqrt hDA_L2
        _ = Real.sqrt (20 ^ 2 * U) := by norm_num
        _ = Real.sqrt (20 ^ 2) * Real.sqrt U := Real.sqrt_mul (sq_nonneg _) U
        _ = 20 * Real.sqrt U := by rw [Real.sqrt_sq (by norm_num)]
    calc |∫ x : T2, (F x - F₀ x) * torusDiskAvg L r Δ x|
        ≤ (5.2 * L₁ * Real.sqrt E) * (20 * Real.sqrt U) :=
          hcs.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity))
      _ = 104 * L₁ * (Real.sqrt U * Real.sqrt E) := by ring
      _ = 104 * L₁ * Real.sqrt (U * E) := by rw [Real.sqrt_mul hU_nn E]
  have hterm1_pt : ∀ w ∈ Metric.ball (0 : ℂ) r,
      |∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)| ≤
        21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 :=
    fun w hw => abs_integral_G_delta_v0_shift_pt hL hH hs hsr hL₁ hH_cont hH_lip
      hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ hw
  -- Average `hterm1_pt` over `w ∈ ball 0 r` and combine with `hterm2`!
  have hterm1 : |(1 / (Real.pi * r ^ 2)) * (∫ w in Metric.ball (0 : ℂ) r,
        ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x))| ≤
      21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
    set B := 21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Real.pi * r ^ 2))]
    have hint_norm : IntegrableOn (fun w : ℂ =>
        ‖∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖)
        (Metric.ball (0 : ℂ) r) MeasureTheory.volume := by
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hm : Measurable (fun p : ℂ × T2 =>
          ((F (shiftL L p.1 p.2) - F₀ (shiftL L p.1 p.2)) - (F p.2 - F₀ p.2)) * Δ (shiftL L p.1 p.2)) :=
        ((((hF_cont.sub hF₀_cont).comp (continuous_shiftL_uncurry L)).sub
          ((hF_cont.sub hF₀_cont).comp continuous_snd)).mul
          (hΔ_cont.comp (continuous_shiftL_uncurry L))).measurable
      refine ⟨(StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable).norm.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 4 * M₁) (Eventually.of_forall fun w => ?_)⟩
      rw [norm_norm]
      calc ‖∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖
          ≤ ∫ x : T2, ‖((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : T2, (4 * M₁) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x => ?_)
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            have h1 : |(F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)| ≤ 4 * M₁ := by
              have := abs_sub (F (shiftL L w x) - F₀ (shiftL L w x)) (F x - F₀ x)
              linarith [hG_bd (shiftL L w x), hG_bd x]
            calc _ ≤ (4 * M₁) * 1 := mul_le_mul h1 (hΔ_bd _) (abs_nonneg _) (by positivity)
              _ = 4 * M₁ := mul_one _
        _ = 4 * M₁ := by simp
    have hle_ball : |∫ w in Metric.ball (0 : ℂ) r,
          ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)| ≤
        (Real.pi * r ^ 2) * B := by
      calc _ = ‖∫ w in Metric.ball (0 : ℂ) r,
                ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∫ w in Metric.ball (0 : ℂ) r,
              ‖∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Metric.ball (0 : ℂ) r, B :=
              setIntegral_mono_on hint_norm (integrableOn_const (hs := measure_ball_lt_top.ne))
                measurableSet_ball fun w hw => by rw [Real.norm_eq_abs]; exact hterm1_pt w hw
        _ = (Real.pi * r ^ 2) * B := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball]
    calc (1 / (Real.pi * r ^ 2)) * |∫ w in Metric.ball (0 : ℂ) r, _|
        ≤ (1 / (Real.pi * r ^ 2)) * ((Real.pi * r ^ 2) * B) :=
          mul_le_mul_of_nonneg_left hle_ball (by positivity)
      _ = B := by field_simp [Real.pi_ne_zero, hr.ne']
  rw [hdecomp]
  calc _ ≤ |(1 / (Real.pi * r ^ 2)) * (∫ w in Metric.ball (0 : ℂ) r,
              ∫ x : T2, ((F (shiftL L w x) - F₀ (shiftL L w x)) - (F x - F₀ x)) * Δ (shiftL L w x))| +
            |∫ x : T2, (F x - F₀ x) * torusDiskAvg L r Δ x| := abs_add_le _ _
    _ ≤ (21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2) + 104 * L₁ * Real.sqrt (U * E) :=
          add_le_add hterm1 hterm2
    _ = 125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by ring

/-- L² bound on the coarse-scale rotation difference `F₀(x, φ + rotOff(r τ)) - F₀(x, φ)`. -/
lemma rot_F0_shift_L2_le {L H r s L₁ : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (_hL₁ : 0 ≤ L₁)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (φ : UnitAddCircle) :
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F₀ : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 q)
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 q) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 q)
    ∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2 ≤ 3 * L₁ ^ 2 * (1 / H ^ 4) * E := by
  intro E F₀
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hτ_abs : |τ| ≤ 1 := abs_le.mpr hτ
  set dt : ℂ := rot (r * τ) (uVec φ) - uVec φ
  have hdt_norm : ‖dt‖ ≤ r := by
    dsimp only [dt, rot]
    rw [show Complex.exp (Complex.I * ↑(r * τ)) * uVec φ - uVec φ =
        (Complex.exp (Complex.I * ↑(r * τ)) - 1) * uVec φ by ring,
      norm_mul, uVec_norm, mul_one]
    have h1 := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le (r * τ)
    rw [abs_mul, abs_of_pos hr] at h1
    exact h1.trans (mul_le_of_le_one_right hr.le hτ_abs)
  have hpt : ∀ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2 ≤
      2 * L₁ ^ 2 * ((triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                    (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
    intro x
    have hlip := hH_lip _ _ _ _ _ _
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ + rotOff (r * τ)))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ + rotOff (r * τ)))
      (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ + rotOff (r * τ)))
    have hd0 : triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ) = 0 := by
      simp [triVal]
    rw [hd0, abs_zero, zero_add] at hlip
    set d1 := triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)
    set d2 := triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)
    have hsq : (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2 ≤ (L₁ * (|d1| + |d2|)) ^ 2 := by
      rw [← sq_abs (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ))]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have h2 : (|d1| + |d2|) ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
      nlinarith [sq_nonneg (|d1| - |d2|), sq_abs d1, sq_abs d2]
    calc _ ≤ L₁ ^ 2 * (|d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
      _ ≤ L₁ ^ 2 * (2 * (d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L₁)
      _ = 2 * L₁ ^ 2 * (d1 ^ 2 + d2 ^ 2) := by ring
  have hb1 : ∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
      (1 / H ^ 4) * specE L 1 H r s f₂ := by
    dsimp only [triVal]; simp_rw [uVec_add_rotOff]
    have hrew : (fun x : T2 => (gaussAvg L (H ^ 2 * r) f₂ (shiftL L (rot (r * τ) (uVec φ)) x) - gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ) x)) ^ 2) =
        fun x => (gaussAvg L (H ^ 2 * r) f₂ (shiftL L dt (shiftL L (uVec φ) x)) - gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ) x)) ^ 2 := by
      ext x; rw [← shiftL_add]; congr 4; dsimp only [dt]; ring
    rw [hrew, integral_shiftL L (uVec φ) (fun y => (gaussAvg L (H ^ 2 * r) f₂ (shiftL L dt y) - gaussAvg L (H ^ 2 * r) f₂ y) ^ 2)]
    have h := gaussAvg_shift_H2_L2_le_E_general (L := L) zero_lt_one hH hs hsr dt hf₂ hf₂01
    simp only [one_mul] at h
    have hdiv : (‖dt‖ / (H ^ 2 * r)) ^ 2 ≤ 1 / H ^ 4 := by
      have h1 : ‖dt‖ / (H ^ 2 * r) ≤ 1 / H ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hdt_norm, hHpos]
      calc _ ≤ (1 / H ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / H ^ 4 := by ring
    exact h.trans (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
  have hb2 : ∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
      (1 / H ^ 4) * specE L H H r s f₃ := by
    dsimp only [triVal]; simp_rw [uVec_add_rotOff]
    rw [show H * (H ^ 2 * r) = H * H ^ 2 * r by ring]
    set ZH : ℂ := Complex.I * (H : ℂ)
    have hrew : (fun x : T2 => (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (ZH * rot (r * τ) (uVec φ)) x) - gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (ZH * uVec φ) x)) ^ 2) =
        fun x => (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (ZH * dt) (shiftL L (ZH * uVec φ) x)) - gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (ZH * uVec φ) x)) ^ 2 := by
      ext x; rw [← shiftL_add]; congr 4; dsimp only [dt]; ring
    rw [hrew, integral_shiftL L (ZH * uVec φ) (fun y => (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (ZH * dt) y) - gaussAvg L (H * H ^ 2 * r) f₃ y) ^ 2)]
    have h := gaussAvg_shift_H2_L2_le_E_general (L := L) hHpos hH hs hsr (ZH * dt) hf₃ hf₃01
    have hdiv : (‖ZH * dt‖ / (H * H ^ 2 * r)) ^ 2 ≤ 1 / H ^ 4 := by
      have hZH : ‖ZH‖ = H := by
        dsimp only [ZH]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
      have h1 : ‖ZH * dt‖ / (H * H ^ 2 * r) ≤ 1 / H ^ 2 := by
        rw [norm_mul, hZH, div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod : H * ‖dt‖ ≤ H * r := mul_le_mul_of_nonneg_left hdt_norm hHpos.le
        have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg H)
        linarith
      calc _ ≤ (1 / H ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / H ^ 4 := by ring
    exact h.trans (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
  have hmap1 : Continuous (fun x : T2 => (x, φ + rotOff (r * τ))) := continuous_id.prodMk continuous_const
  have hmap0 : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
  have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H (H ^ 2 * r) f₁ f₂ f₃ j (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
    (((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap1).sub
     ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap0)).pow 2
     |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h12 : Integrable (fun x : T2 =>
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
    (hci 1).add (hci 2)
  have hmono := integral_mono
    ((((hF₀_cont.comp hmap1).sub (hF₀_cont.comp hmap0)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h12.const_mul (2 * L₁ ^ 2)) hpt
  rw [integral_const_mul, integral_add (hci 1) (hci 2)] at hmono
  have hE1 := specE_nonneg L 1 H r s f₁
  have hsum_le : (∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
      (∫ x : T2, (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) ≤
      (1 / H ^ 4) * E := by
    have : 0 ≤ (1 / H ^ 4) * specE L 1 H r s f₁ := by positivity
    dsimp only [E]; linarith
  calc ∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2
      ≤ 2 * L₁ ^ 2 * ((1 / H ^ 4) * E) := hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ ≤ 3 * L₁ ^ 2 * (1 / H ^ 4) * E := by
        have : 0 ≤ L₁ ^ 2 * (1 / H ^ 4) * E := by positivity
        linarith

/-- Pointwise rotation cost for `(F - F₀)` paired with `Δ` at vertices 2 and 3 (`τ ∈ [-1, 1]`). -/
lemma abs_integral_G_delta_v12_rot_pt {L D H r s L₁ : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hL₁ : 0 ≤ L₁) (Z : ℂ)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ f : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hEf : specE L D H r s f ≤ specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (φ : UnitAddCircle) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H r f₁ f₂ f₃ 0 q)
      (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)
    let F₀ : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 q)
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 q) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 q)
    let Δ : T2 × UnitAddCircle → ℝ := fun q =>
      gaussAvg L (D * s) f (shiftL L (Z * uVec q.2) q.1) -
      gaussAvg L (D * r) f (shiftL L (Z * uVec q.2) q.1)
    |∫ x : T2, ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
        Δ (x, φ + rotOff (r * τ))| ≤
      21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
  intro U E F F₀ Δ
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hF_cont : Continuous F := hH_cont.comp
    ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hΔ_cont : Continuous Δ :=
    ((gaussAvg_continuous hL hDs hf hf01).comp
      ((continuous_shiftL_uncurry L).comp ((continuous_const.mul (uVec_continuous.comp continuous_snd)).prodMk continuous_fst))).sub
    ((gaussAvg_continuous hL hDr hf hf01).comp
      ((continuous_shiftL_uncurry L).comp ((continuous_const.mul (uVec_continuous.comp continuous_snd)).prodMk continuous_fst)))
  have hτ_abs : |τ| ≤ 1 := abs_le.mpr hτ
  set dt : ℂ := rot (r * τ) (uVec φ) - uVec φ
  have hdt_norm : ‖dt‖ ≤ r := by
    dsimp only [dt, rot]
    rw [show Complex.exp (Complex.I * ↑(r * τ)) * uVec φ - uVec φ =
        (Complex.exp (Complex.I * ↑(r * τ)) - 1) * uVec φ by ring,
      norm_mul, uVec_norm, mul_one]
    have h1 := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le (r * τ)
    rw [abs_mul, abs_of_pos hr] at h1
    exact h1.trans (mul_le_of_le_one_right hr.le hτ_abs)
  have hΔ_L2 : ∫ x : T2, Δ (x, φ + rotOff (r * τ)) ^ 2 ≤ 3 * E := by
    dsimp only [Δ]
    rw [integral_shiftL L (Z * uVec (φ + rotOff (r * τ)))
      (fun y => (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y) ^ 2)]
    exact (gaussAvg_diff_sr_L2_le_E hL hD hH hs hsr hf hf01).trans (by linarith)
  have hF_sh_L2 : ∫ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) ^ 2 ≤ 96 * L₁ ^ 2 * U := by
    have hpt : ∀ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) ^ 2 ≤
        2 * L₁ ^ 2 * ((triVal L H r f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
      intro x
      have hlip := hH_lip _ _ _ _ _ _
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ + rotOff (r * τ)))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ + rotOff (r * τ)))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ + rotOff (r * τ)))
      have hd0 : triVal L H r f₁ f₂ f₃ 0 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ) = 0 := by
        simp [triVal]
      rw [hd0, abs_zero, zero_add] at hlip
      set d1 := triVal L H r f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)
      set d2 := triVal L H r f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)
      have hsq : (F (x, φ + rotOff (r * τ)) - F (x, φ)) ^ 2 ≤ (L₁ * (|d1| + |d2|)) ^ 2 := by
        rw [← sq_abs (F (x, φ + rotOff (r * τ)) - F (x, φ))]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h2 : (|d1| + |d2|) ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
        nlinarith [sq_nonneg (|d1| - |d2|), sq_abs d1, sq_abs d2]
      calc _ ≤ L₁ ^ 2 * (|d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ L₁ ^ 2 * (2 * (d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L₁)
        _ = 2 * L₁ ^ 2 * (d1 ^ 2 + d2 ^ 2) := by ring
    have hb1 : ∫ x : T2, (triVal L H r f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
        32 * specU L 1 r f₂ := by
      dsimp only [triVal]; simp_rw [uVec_add_rotOff]
      have hrew : (fun x : T2 => (gaussAvg L r f₂ (shiftL L (rot (r * τ) (uVec φ)) x) - gaussAvg L r f₂ (shiftL L (uVec φ) x)) ^ 2) =
          fun x => (gaussAvg L r f₂ (shiftL L dt (shiftL L (uVec φ) x)) - gaussAvg L r f₂ (shiftL L (uVec φ) x)) ^ 2 := by
        ext x; rw [← shiftL_add]; congr 4; dsimp only [dt]; ring
      rw [hrew, integral_shiftL L (uVec φ) (fun y => (gaussAvg L r f₂ (shiftL L dt y) - gaussAvg L r f₂ y) ^ 2)]
      have h := gaussAvg_shift_L2_le_U hL zero_lt_one hr (C₀ := 1) zero_le_one (v := dt) (by simpa using hdt_norm) hf₂ hf₂01
      simp only [one_mul] at h; linarith
    have hb2 : ∫ x : T2, (triVal L H r f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
        32 * specU L H r f₃ := by
      dsimp only [triVal]; simp_rw [uVec_add_rotOff]
      set ZH : ℂ := Complex.I * (H : ℂ)
      have hrew : (fun x : T2 => (gaussAvg L (H * r) f₃ (shiftL L (ZH * rot (r * τ) (uVec φ)) x) - gaussAvg L (H * r) f₃ (shiftL L (ZH * uVec φ) x)) ^ 2) =
          fun x => (gaussAvg L (H * r) f₃ (shiftL L (ZH * dt) (shiftL L (ZH * uVec φ) x)) - gaussAvg L (H * r) f₃ (shiftL L (ZH * uVec φ) x)) ^ 2 := by
        ext x; rw [← shiftL_add]; congr 4; dsimp only [dt]; ring
      rw [hrew, integral_shiftL L (ZH * uVec φ) (fun y => (gaussAvg L (H * r) f₃ (shiftL L (ZH * dt) y) - gaussAvg L (H * r) f₃ y) ^ 2)]
      have hv : ‖ZH * dt‖ ≤ 1 * H * r := by
        have hZH : ‖ZH‖ = H := by
          dsimp only [ZH]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
        rw [norm_mul, hZH, one_mul]; exact mul_le_mul_of_nonneg_left hdt_norm hHpos.le
      have h := gaussAvg_shift_L2_le_U hL hHpos hr (C₀ := 1) zero_le_one hv hf₃ hf₃01
      linarith
    have hmap1 : Continuous (fun x : T2 => (x, φ + rotOff (r * τ))) := continuous_id.prodMk continuous_const
    have hmap0 : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
    have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ j (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap1).sub
       ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap0)).pow 2
       |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 1 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 2 (x, φ + rotOff (r * τ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
      (hci 1).add (hci 2)
    have hmono := integral_mono
      ((((hF_cont.comp hmap1).sub (hF_cont.comp hmap0)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h12.const_mul (2 * L₁ ^ 2)) hpt
    rw [integral_const_mul, integral_add (hci 1) (hci 2)] at hmono
    have hU1 := specU_nonneg L 1 r f₁
    calc ∫ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) ^ 2
        ≤ 2 * L₁ ^ 2 * (32 * U) := hmono.trans (mul_le_mul_of_nonneg_left (by dsimp only [U]; linarith) (by positivity))
      _ ≤ 96 * L₁ ^ 2 * U := by nlinarith [sq_nonneg L₁, hU_nn]
  have hF₀_sh_L2 : ∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2 ≤ 3 * L₁ ^ 2 * (1 / H ^ 4) * E :=
    rot_F0_shift_L2_le hL hH hs hsr hL₁ hH_cont hH_lip hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hτ φ
  have hmap1 : Continuous (fun x : T2 => (x, φ + rotOff (r * τ))) := continuous_id.prodMk continuous_const
  have hmap0 : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
  have hF_sh_c : Continuous (fun x : T2 => F (x, φ + rotOff (r * τ)) - F (x, φ)) :=
    (hF_cont.comp hmap1).sub (hF_cont.comp hmap0)
  have hF₀_sh_c : Continuous (fun x : T2 => F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) :=
    (hF₀_cont.comp hmap1).sub (hF₀_cont.comp hmap0)
  have hΔ_sh_c : Continuous (fun x : T2 => Δ (x, φ + rotOff (r * τ))) :=
    hΔ_cont.comp hmap1
  have hsplit : ∫ x : T2, ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
        Δ (x, φ + rotOff (r * τ)) =
      (∫ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) * Δ (x, φ + rotOff (r * τ))) -
      (∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) := by
    have hi1 : Integrable (fun x : T2 => (F (x, φ + rotOff (r * τ)) - F (x, φ)) * Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      (hF_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : T2 => (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      (hF₀_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]; congr 1; ext x; ring
  rw [hsplit]
  have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt (μ := MeasureTheory.volume)
    ((hF_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hΔ_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt (μ := MeasureTheory.volume)
    ((hF₀_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hΔ_sh_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF₀_sh_c.mul hΔ_sh_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hbF : |∫ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) * Δ (x, φ + rotOff (r * τ))| ≤ 21 * L₁ * Real.sqrt (U * E) := by
    have hs1 : Real.sqrt (∫ x : T2, (F (x, φ + rotOff (r * τ)) - F (x, φ)) ^ 2) ≤ 10 * L₁ * Real.sqrt U := by
      calc _ ≤ Real.sqrt (96 * L₁ ^ 2 * U) := Real.sqrt_le_sqrt hF_sh_L2
        _ ≤ Real.sqrt ((10 * L₁) ^ 2 * U) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L₁, hU_nn])
        _ = 10 * L₁ * Real.sqrt U := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ x : T2, Δ (x, φ + rotOff (r * τ)) ^ 2) ≤ 2 * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * E) := Real.sqrt_le_sqrt hΔ_L2
        _ ≤ Real.sqrt (2 ^ 2 * E) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    calc _ ≤ (10 * L₁ * Real.sqrt U) * (2 * Real.sqrt E) :=
          hcs1.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = 20 * L₁ * Real.sqrt (U * E) := by rw [Real.sqrt_mul hU_nn E]; ring
      _ ≤ 21 * L₁ * Real.sqrt (U * E) := by nlinarith [Real.sqrt_nonneg (U * E)]
  have hbF₀ : |∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))| ≤ 9 * L₁ * E / H ^ 2 := by
    have hs1 : Real.sqrt (∫ x : T2, (F₀ (x, φ + rotOff (r * τ)) - F₀ (x, φ)) ^ 2) ≤ (3 * L₁ / H ^ 2) * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * L₁ ^ 2 * (1 / H ^ 4) * E) := Real.sqrt_le_sqrt hF₀_sh_L2
        _ ≤ Real.sqrt ((3 * L₁ / H ^ 2) ^ 2 * E) := by
            refine Real.sqrt_le_sqrt ?_
            have h1 : 3 * L₁ ^ 2 * (1 / H ^ 4) ≤ (3 * L₁ / H ^ 2) ^ 2 := by
              rw [show (3 * L₁ / H ^ 2) ^ 2 = 9 * L₁ ^ 2 * (1 / H ^ 4) by ring]
              have : 0 ≤ L₁ ^ 2 * (1 / H ^ 4) := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right h1 hE_nn
        _ = (3 * L₁ / H ^ 2) * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ x : T2, Δ (x, φ + rotOff (r * τ)) ^ 2) ≤ 3 * Real.sqrt E := by
      calc _ ≤ Real.sqrt (3 * E) := Real.sqrt_le_sqrt hΔ_L2
        _ ≤ Real.sqrt (3 ^ 2 * E) := Real.sqrt_le_sqrt (by linarith)
        _ = 3 * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    calc _ ≤ ((3 * L₁ / H ^ 2) * Real.sqrt E) * (3 * Real.sqrt E) :=
          hcs2.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = (9 * L₁ / H ^ 2) * (Real.sqrt E * Real.sqrt E) := by ring
      _ = (9 * L₁ / H ^ 2) * E := by rw [Real.mul_self_sqrt hE_nn]
      _ = 9 * L₁ * E / H ^ 2 := by ring
  exact (abs_sub _ _).trans (add_le_add hbF hbF₀)

/-- Fine-remainder bound `|∫ φ, ∫ x, (F - F₀) * Δ|` at vertices 2 and 3 via rotational arc
averaging (`TorusFourier.arc_avg_diff_L2_le_U`). -/
lemma abs_integral_G_delta_v12 {L D H r s M₁ L₁ : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) (_hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    {Z : ℂ} (hZ : ‖Z‖ = D)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ f : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hUf : specU L D r f ≤ specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃)
    (hEf : specE L D H r s f ≤ specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H r f₁ f₂ f₃ 0 q)
      (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)
    let F₀ : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 q)
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 q) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 q)
    let Δ : T2 × UnitAddCircle → ℝ := fun q =>
      gaussAvg L (D * s) f (shiftL L (Z * uVec q.2) q.1) -
      gaussAvg L (D * r) f (shiftL L (Z * uVec q.2) q.1)
    |∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ)| ≤
      125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
  intro U E F F₀ Δ
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hF_cont : Continuous F := hH_cont.comp
    ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hΔ_cont : Continuous Δ :=
    ((gaussAvg_continuous hL hDs hf hf01).comp
      ((continuous_shiftL_uncurry L).comp ((continuous_const.mul (uVec_continuous.comp continuous_snd)).prodMk continuous_fst))).sub
    ((gaussAvg_continuous hL hDr hf hf01).comp
      ((continuous_shiftL_uncurry L).comp ((continuous_const.mul (uVec_continuous.comp continuous_snd)).prodMk continuous_fst)))
  -- Helper: L² bound on `G = F - F₀` at each fixed `φ`.
  have hG_L2_φ : ∀ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) ^ 2 ≤ 27 * L₁ ^ 2 * E := by
    intro φ
    have hpt : ∀ x : T2, (F (x, φ) - F₀ (x, φ)) ^ 2 ≤
        3 * L₁ ^ 2 * ((triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                      (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
      intro x
      have hlip := hH_lip _ _ _ _ _ _
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
        (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
      set d0 := triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)
      set d1 := triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)
      set d2 := triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)
      have hsq : (F (x, φ) - F₀ (x, φ)) ^ 2 ≤ (L₁ * (|d0| + |d1| + |d2|)) ^ 2 := by
        rw [← sq_abs (F (x, φ) - F₀ (x, φ))]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h3 : (|d0| + |d1| + |d2|) ^ 2 ≤ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
        nlinarith [sq_nonneg (|d0| - |d1|), sq_nonneg (|d1| - |d2|), sq_nonneg (|d2| - |d0|),
          sq_abs d0, sq_abs d1, sq_abs d2]
      calc (F (x, φ) - F₀ (x, φ)) ^ 2 ≤ L₁ ^ 2 * (|d0| + |d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ L₁ ^ 2 * (3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg L₁)
        _ = 3 * L₁ ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
    have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ j (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
      (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp (continuous_id.prodMk continuous_const)).sub
       ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp (continuous_id.prodMk continuous_const))).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h01 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume := (hci 0).add (hci 1)
    have h012 : Integrable (fun x : T2 =>
        (triVal L H r f₁ f₂ f₃ 0 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 1 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
        (triVal L H r f₁ f₂ f₃ 2 (x, φ) - triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume := h01.add (hci 2)
    have hmono := integral_mono
      ((((hF_cont.sub hF₀_cont).comp (continuous_id.prodMk continuous_const)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h012.const_mul (3 * L₁ ^ 2)) hpt
    rw [integral_const_mul, integral_add h01 (hci 2), integral_add (hci 0) (hci 1)] at hmono
    have hb0 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 0
    have hb1 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 1
    have hb2 := triVal_diff_rH_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ 2
    calc ∫ x : T2, (F (x, φ) - F₀ (x, φ)) ^ 2
        ≤ 3 * L₁ ^ 2 * (9 * E) := hmono.trans (mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith) (by positivity))
      _ = 27 * L₁ ^ 2 * E := by ring
  -- Rotational arc averaging identity on `T2 × UnitAddCircle`:
  let arcΔ : T2 × UnitAddCircle → ℝ := fun q =>
    (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, Δ (q.1, q.2 + rotOff (r * τ))
  have harcΔ_cont : Continuous arcΔ := by
    refine continuous_const.mul ?_
    have hjoint : Continuous (fun p : (T2 × UnitAddCircle) × ℝ => Δ (p.1.1, p.1.2 + rotOff (r * p.2))) :=
      hΔ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add (continuous_rotOff.comp (continuous_const.mul continuous_snd))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (q : T2 × UnitAddCircle) (τ : ℝ) => Δ (q.1, q.2 + rotOff (r * τ))) hjoint (-1) 1
  have hdecomp :
      (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ)) =
      (1 / 2 : ℝ) * (∫ τ in (-1 : ℝ)..1,
        ∫ φ : UnitAddCircle, ∫ x : T2,
          ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
            Δ (x, φ + rotOff (r * τ))) +
      ∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * arcΔ (x, φ) := by
    have hrot_inv : ∀ τ : ℝ,
        (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) *
            Δ (x, φ + rotOff (r * τ))) =
          ∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ) := fun τ =>
      MeasureTheory.integral_add_right_eq_self
        (fun φ : UnitAddCircle => ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ)) (rotOff (r * τ))
    have hconst : (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ)) =
        (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          ∫ φ : UnitAddCircle, ∫ x : T2,
            (F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) * Δ (x, φ + rotOff (r * τ)) := by
      simp_rw [hrot_inv]
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hswap : (1 / 2 : ℝ) * (∫ τ in (-1 : ℝ)..1,
          ∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) =
        ∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * arcΔ (x, φ) := by
      have hcont_all : Continuous (fun p : ℝ × (UnitAddCircle × T2) =>
          (F (p.2.2, p.2.1) - F₀ (p.2.2, p.2.1)) * Δ (p.2.2, p.2.1 + rotOff (r * p.1))) :=
        ((hF_cont.sub hF₀_cont).comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).mul
          (hΔ_cont.comp ((continuous_snd.comp continuous_snd).prodMk
            ((continuous_fst.comp continuous_snd).add (continuous_rotOff.comp (continuous_const.mul continuous_fst)))))
      have hprod_int : Integrable (fun p : ℝ × (UnitAddCircle × T2) =>
          (F (p.2.2, p.2.1) - F₀ (p.2.2, p.2.1)) * Δ (p.2.2, p.2.1 + rotOff (r * p.1)))
          ((MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
            ((MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2))) := by
        have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (UnitAddCircle × T2))) :=
          isCompact_Icc.prod isCompact_univ
        have hi := (hcont_all.continuousOn.integrableOn_compact
          (μ := (MeasureTheory.volume : Measure ℝ).prod
            ((MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2)))
          hcomp).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
        rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
        exact hi
      have h1 : ∀ τ : ℝ,
          (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) =
            ∫ p : UnitAddCircle × T2, (F (p.2, p.1) - F₀ (p.2, p.1)) * Δ (p.2, p.1 + rotOff (r * τ)) := by
        intro τ
        have hc : Continuous (fun p : UnitAddCircle × T2 =>
            (F (p.2, p.1) - F₀ (p.2, p.1)) * Δ (p.2, p.1 + rotOff (r * τ))) :=
          hcont_all.comp (continuous_const.prodMk continuous_id)
        exact (MeasureTheory.integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
      simp_rw [h1]
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul]
      have hprod2 : Integrable (fun p : UnitAddCircle × T2 =>
          (F (p.2, p.1) - F₀ (p.2, p.1)) * arcΔ (p.2, p.1))
          ((MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2)) :=
        (((hF_cont.sub hF₀_cont).mul harcΔ_cont).comp continuous_swap).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.integral_prod _ hprod2]
      congr 1; ext ⟨φ, x⟩
      dsimp only [arcΔ]
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_const_mul]; ring
    rw [← hswap, hconst, ← mul_add]
    have hc1 : Continuous (fun τ : ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
        ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
          Δ (x, φ + rotOff (r * τ))) := by
      have hjoint : Continuous (fun p : ℝ × (UnitAddCircle × T2) =>
          ((F (p.2.2, p.2.1 + rotOff (r * p.1)) - F₀ (p.2.2, p.2.1 + rotOff (r * p.1))) -
           (F (p.2.2, p.2.1) - F₀ (p.2.2, p.2.1))) * Δ (p.2.2, p.2.1 + rotOff (r * p.1))) :=
        (((hF_cont.sub hF₀_cont).comp ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_fst.comp continuous_snd).add (continuous_rotOff.comp (continuous_const.mul continuous_fst))))).sub
         ((hF_cont.sub hF₀_cont).comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd)))).mul
        (hΔ_cont.comp ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_fst.comp continuous_snd).add (continuous_rotOff.comp (continuous_const.mul continuous_fst)))))
      have heq : (fun τ : ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
          ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
            Δ (x, φ + rotOff (r * τ))) =
          fun τ : ℝ => ∫ p : UnitAddCircle × T2,
            ((F (p.2, p.1 + rotOff (r * τ)) - F₀ (p.2, p.1 + rotOff (r * τ))) -
             (F (p.2, p.1) - F₀ (p.2, p.1))) * Δ (p.2, p.1 + rotOff (r * τ)) := funext fun τ =>
        (MeasureTheory.integral_prod _
          ((hjoint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [heq]
      obtain ⟨K, hK⟩ := (isCompact_univ : IsCompact (Set.univ : Set (UnitAddCircle × T2))).exists_bound_of_continuousOn
        (continuous_const : Continuous fun _ : UnitAddCircle × T2 => (0 : ℝ)).continuousOn
      exact continuous_of_dominated
        (fun τ => (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun τ => Eventually.of_forall fun p => by
          have : ∃ C : ℝ, ∀ q : ℝ × (UnitAddCircle × T2),
              ‖((F (q.2.2, q.2.1 + rotOff (r * q.1)) - F₀ (q.2.2, q.2.1 + rotOff (r * q.1))) -
                (F (q.2.2, q.2.1) - F₀ (q.2.2, q.2.1))) * Δ (q.2.2, q.2.1 + rotOff (r * q.1))‖ ≤ C :=
            ⟨4 * M₁, fun q => by
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : |F (q.2.2, q.2.1 + rotOff (r * q.1))| ≤ M₁ := hH_bd _ _ _
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
              have h2 : |F₀ (q.2.2, q.2.1 + rotOff (r * q.1))| ≤ M₁ := hH_bd _ _ _
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
              have h3 : |F (q.2.2, q.2.1)| ≤ M₁ := hH_bd _ _ _
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
                (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
              have h4 : |F₀ (q.2.2, q.2.1)| ≤ M₁ := hH_bd _ _ _
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
                (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
              have h5 : |Δ (q.2.2, q.2.1 + rotOff (r * q.1))| ≤ 1 := by
                have ha := gaussAvg_mem_Icc (L := L) hDs hf hf01 (shiftL L (Z * uVec (q.2.1 + rotOff (r * q.1))) q.2.2)
                have hb := gaussAvg_mem_Icc (L := L) hDr hf hf01 (shiftL L (Z * uVec (q.2.1 + rotOff (r * q.1))) q.2.2)
                rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
              have hA := abs_sub (F (q.2.2, q.2.1 + rotOff (r * q.1)) - F₀ (q.2.2, q.2.1 + rotOff (r * q.1)))
                (F (q.2.2, q.2.1) - F₀ (q.2.2, q.2.1))
              have hB := abs_sub (F (q.2.2, q.2.1 + rotOff (r * q.1))) (F₀ (q.2.2, q.2.1 + rotOff (r * q.1)))
              have hC := abs_sub (F (q.2.2, q.2.1)) (F₀ (q.2.2, q.2.1))
              have hsum : |(F (q.2.2, q.2.1 + rotOff (r * q.1)) - F₀ (q.2.2, q.2.1 + rotOff (r * q.1))) -
                  (F (q.2.2, q.2.1) - F₀ (q.2.2, q.2.1))| ≤ 4 * M₁ := by linarith
              calc _ ≤ (4 * M₁) * 1 := mul_le_mul hsum h5 (abs_nonneg _) (by positivity)
                _ = 4 * M₁ := mul_one _⟩
          exact this.choose_spec (τ, p) |> fun h => by
            -- Actually bound directly by `4 * M₁`:
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |F (p.2, p.1 + rotOff (r * τ))| ≤ M₁ := hH_bd _ _ _
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
            have h2 : |F₀ (p.2, p.1 + rotOff (r * τ))| ≤ M₁ := hH_bd _ _ _
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
            have h3 : |F (p.2, p.1)| ≤ M₁ := hH_bd _ _ _
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
              (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
            have h4 : |F₀ (p.2, p.1)| ≤ M₁ := hH_bd _ _ _
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
              (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
            have h5 : |Δ (p.2, p.1 + rotOff (r * τ))| ≤ 1 := by
              have ha := gaussAvg_mem_Icc (L := L) hDs hf hf01 (shiftL L (Z * uVec (p.1 + rotOff (r * τ))) p.2)
              have hb := gaussAvg_mem_Icc (L := L) hDr hf hf01 (shiftL L (Z * uVec (p.1 + rotOff (r * τ))) p.2)
              rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
            have hA := abs_sub (F (p.2, p.1 + rotOff (r * τ)) - F₀ (p.2, p.1 + rotOff (r * τ)))
              (F (p.2, p.1) - F₀ (p.2, p.1))
            have hB := abs_sub (F (p.2, p.1 + rotOff (r * τ))) (F₀ (p.2, p.1 + rotOff (r * τ)))
            have hC := abs_sub (F (p.2, p.1)) (F₀ (p.2, p.1))
            have hsum : |(F (p.2, p.1 + rotOff (r * τ)) - F₀ (p.2, p.1 + rotOff (r * τ))) -
                (F (p.2, p.1) - F₀ (p.2, p.1))| ≤ 4 * M₁ := by linarith
            calc _ ≤ (4 * M₁) * 1 := mul_le_mul hsum h5 (abs_nonneg _) (by positivity)
              _ = 4 * M₁ := mul_one _)
        (integrable_const (4 * M₁))
        (Eventually.of_forall fun p => hjoint.comp (continuous_id.prodMk continuous_const))
    have hc2 : Continuous (fun τ : ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
        (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) := by
      have hjoint : Continuous (fun p : ℝ × (UnitAddCircle × T2) =>
          (F (p.2.2, p.2.1) - F₀ (p.2.2, p.2.1)) * Δ (p.2.2, p.2.1 + rotOff (r * p.1))) :=
        ((hF_cont.sub hF₀_cont).comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd))).mul
        (hΔ_cont.comp ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_fst.comp continuous_snd).add (continuous_rotOff.comp (continuous_const.mul continuous_fst)))))
      have heq : (fun τ : ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
          (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) =
          fun τ : ℝ => ∫ p : UnitAddCircle × T2,
            (F (p.2, p.1) - F₀ (p.2, p.1)) * Δ (p.2, p.1 + rotOff (r * τ)) := funext fun τ =>
        (MeasureTheory.integral_prod _
          ((hjoint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [heq]
      exact continuous_of_dominated
        (fun τ => (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun τ => Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          have h3 : |F (p.2, p.1)| ≤ M₁ := hH_bd _ _ _
            (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
            (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
            (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
          have h4 : |F₀ (p.2, p.1)| ≤ M₁ := hH_bd _ _ _
            (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
            (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
            (triVal_mem_Icc (L := L) hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
          have h5 : |Δ (p.2, p.1 + rotOff (r * τ))| ≤ 1 := by
            have ha := gaussAvg_mem_Icc (L := L) hDs hf hf01 (shiftL L (Z * uVec (p.1 + rotOff (r * τ))) p.2)
            have hb := gaussAvg_mem_Icc (L := L) hDr hf hf01 (shiftL L (Z * uVec (p.1 + rotOff (r * τ))) p.2)
            rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
          have hC := abs_sub (F (p.2, p.1)) (F₀ (p.2, p.1))
          calc _ ≤ (2 * M₁) * 1 := mul_le_mul (by linarith) h5 (abs_nonneg _) (by positivity)
            _ = 2 * M₁ := mul_one _)
        (integrable_const (2 * M₁))
        (Eventually.of_forall fun p => hjoint.comp (continuous_id.prodMk continuous_const))
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)]
    congr 1; refine intervalIntegral.integral_congr fun τ _ => ?_
    have hi_φ1 : Integrable (fun φ : UnitAddCircle => ∫ x : T2,
        ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
          Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      (((hF_cont.sub hF₀_cont).comp (continuous_snd.prodMk (continuous_fst.add continuous_const))).sub
       ((hF_cont.sub hF₀_cont).comp continuous_swap)).mul
       (hΔ_cont.comp (continuous_snd.prodMk (continuous_fst.add continuous_const)))
       |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.integral_prod_left
    have hi_φ2 : Integrable (fun φ : UnitAddCircle => ∫ x : T2,
        (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      (((hF_cont.sub hF₀_cont).comp continuous_swap).mul
       (hΔ_cont.comp (continuous_snd.prodMk (continuous_fst.add continuous_const))))
       |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.integral_prod_left
    rw [← integral_add hi_φ1 hi_φ2]
    congr 1; ext φ
    have hi_x1 : Integrable (fun x : T2 =>
        ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
          Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      ((((hF_cont.sub hF₀_cont).comp (continuous_id.prodMk continuous_const)).sub
        ((hF_cont.sub hF₀_cont).comp (continuous_id.prodMk continuous_const))).mul
        (hΔ_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_x2 : Integrable (fun x : T2 => (F (x, φ) - F₀ (x, φ)) * Δ (x, φ + rotOff (r * τ))) MeasureTheory.volume :=
      (((hF_cont.sub hF₀_cont).comp (continuous_id.prodMk continuous_const)).mul
        (hΔ_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hi_x1 hi_x2]; congr 1; ext x; ring
  -- Bound Term 2 (arc average of Δ): `≤ 50 * L₁ * √(U * E)`.
  have hterm2 : |∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * arcΔ (x, φ)| ≤
      50 * L₁ * Real.sqrt (U * E) := by
    have hprod_eq : (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * arcΔ (x, φ)) =
        ∫ p : UnitAddCircle × T2, (F (p.2, p.1) - F₀ (p.2, p.1)) * arcΔ (p.2, p.1) :=
      (MeasureTheory.integral_prod _
        ((((hF_cont.sub hF₀_cont).mul harcΔ_cont).comp continuous_swap).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).symm
    rw [hprod_eq]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt
      (μ := (MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2))
      ((((hF_cont.sub hF₀_cont).comp continuous_swap).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((harcΔ_cont.comp continuous_swap).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((((hF_cont.sub hF₀_cont).mul harcΔ_cont).comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hG_tot : ∫ p : UnitAddCircle × T2, (F (p.2, p.1) - F₀ (p.2, p.1)) ^ 2 ≤ 27 * L₁ ^ 2 * E := by
      have hiG : Integrable (fun p : UnitAddCircle × T2 => (F (p.2, p.1) - F₀ (p.2, p.1)) ^ 2)
          ((MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2)) :=
        (((hF_cont.sub hF₀_cont).comp continuous_swap).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hiG]
      calc ∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) ^ 2
          ≤ ∫ _ : UnitAddCircle, (27 * L₁ ^ 2 * E) :=
            integral_mono hiG.integral_prod_left (integrable_const _) hG_L2_φ
        _ = 27 * L₁ ^ 2 * E := by simp
    have harc_tot : ∫ p : UnitAddCircle × T2, arcΔ (p.2, p.1) ^ 2 ≤ 80 * U := by
      have hiA : Integrable (fun p : UnitAddCircle × T2 => arcΔ (p.2, p.1) ^ 2)
          ((MeasureTheory.volume : Measure UnitAddCircle).prod (MeasureTheory.volume : Measure T2)) :=
        ((harcΔ_cont.comp continuous_swap).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hiA]
      have hbridge : (∫ φ : UnitAddCircle, ∫ x : T2, arcΔ (x, φ) ^ 2) =
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ x : T2, ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
              (gaussAvg L (D * s) f (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x) -
               gaussAvg L (D * r) f (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x))) ^ 2 := by
        let Gvec : ℂ → ℝ := fun t => ∫ x : T2, ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          (gaussAvg L (D * s) f (shiftL L (Z * (rot (r * τ) t)) x) -
           gaussAvg L (D * r) f (shiftL L (Z * (rot (r * τ) t)) x))) ^ 2
        have hL : (fun φ : UnitAddCircle => ∫ x : T2, arcΔ (x, φ) ^ 2) = fun φ => Gvec (uVec φ) := by
          ext φ; dsimp only [Gvec, arcΔ, Δ]
          congr 1; ext x; congr 2
          refine intervalIntegral.integral_congr fun τ _ => ?_
          rw [uVec_add_rotOff]
        rw [hL, integral_uVec_eq_intervalIntegral Gvec]
        congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
        dsimp only [Gvec]; congr 1; ext x; congr 2
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have hrot_dir : rot (r * τ) (dir θ) = Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ)) := by
          unfold rot dir; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hrot_dir]
      rw [hbridge]
      exact (arc_avg_diff_L2_le_U hL hD hs hsr hr1 hZ hf hf01).trans (by linarith)
    have hs1 : Real.sqrt (∫ p : UnitAddCircle × T2, (F (p.2, p.1) - F₀ (p.2, p.1)) ^ 2) ≤ 5.2 * L₁ * Real.sqrt E := by
      calc _ ≤ Real.sqrt (27 * L₁ ^ 2 * E) := Real.sqrt_le_sqrt hG_tot
        _ ≤ Real.sqrt ((5.2 * L₁) ^ 2 * E) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg L₁, hE_nn])
        _ = 5.2 * L₁ * Real.sqrt E := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (∫ p : UnitAddCircle × T2, arcΔ (p.2, p.1) ^ 2) ≤ 9 * Real.sqrt U := by
      calc _ ≤ Real.sqrt (80 * U) := Real.sqrt_le_sqrt harc_tot
        _ ≤ Real.sqrt (9 ^ 2 * U) := Real.sqrt_le_sqrt (by linarith)
        _ = 9 * Real.sqrt U := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    calc _ ≤ (5.2 * L₁ * Real.sqrt E) * (9 * Real.sqrt U) :=
          hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = 46.8 * L₁ * Real.sqrt (U * E) := by rw [Real.sqrt_mul hU_nn E]; ring
      _ ≤ 50 * L₁ * Real.sqrt (U * E) := by nlinarith [Real.sqrt_nonneg (U * E)]
  have hterm1_pt : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : UnitAddCircle,
      |∫ x : T2, ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
          Δ (x, φ + rotOff (r * τ))| ≤
        21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 :=
    fun τ hτ φ => abs_integral_G_delta_v12_rot_pt hL hD hH hs hsr hL₁ Z hH_cont hH_lip
      hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf hf01 hEf hτ φ
  -- Average `hterm1_pt` over `φ` and `τ ∈ [-1, 1]`, and combine with `hterm2`!
  set B := 21 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2
  have hterm1 : |(1 / 2 : ℝ) * (∫ τ in (-1 : ℝ)..1,
        ∫ φ : UnitAddCircle, ∫ x : T2,
          ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
            Δ (x, φ + rotOff (r * τ)))| ≤ B := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hτ_bd : ∀ τ ∈ Set.uIoc (-1 : ℝ) 1,
        ‖∫ φ : UnitAddCircle, ∫ x : T2,
          ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
            Δ (x, φ + rotOff (r * τ))‖ ≤ B := by
      intro τ hτ
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
      have hτc : τ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hτ
      calc ‖∫ φ : UnitAddCircle, ∫ x : T2,
              ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
                Δ (x, φ + rotOff (r * τ))‖
          ≤ ∫ φ : UnitAddCircle, ‖∫ x : T2,
              ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
                Δ (x, φ + rotOff (r * τ))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : UnitAddCircle, B :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const B)
              (Eventually.of_forall fun φ => by dsimp only; rw [Real.norm_eq_abs]; exact hterm1_pt τ hτc φ)
        _ = B := by simp
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hτ_bd
    rw [Real.norm_eq_abs] at hint_le
    norm_num at hint_le
    linarith
  rw [hdecomp]
  calc _ ≤ |(1 / 2 : ℝ) * (∫ τ in (-1 : ℝ)..1,
              ∫ φ : UnitAddCircle, ∫ x : T2,
                ((F (x, φ + rotOff (r * τ)) - F₀ (x, φ + rotOff (r * τ))) - (F (x, φ) - F₀ (x, φ))) *
                  Δ (x, φ + rotOff (r * τ)))| +
            |∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * arcΔ (x, φ)| := abs_add_le _ _
    _ ≤ B + 50 * L₁ * Real.sqrt (U * E) := add_le_add hterm1 hterm2
    _ ≤ 125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by
        dsimp only [B]; nlinarith [Real.sqrt_nonneg (U * E)]

/-- Bounded continuous functions on `(T2 × UnitAddCircle) × (ℝ × ℝ)` are integrable w.r.t. `muOmega`. -/
lemma integrable_muOmega_of_bounded {g : (T2 × UnitAddCircle) × (ℝ × ℝ) → ℝ} (C : ℝ)
    (hg : Continuous g) (hC : ∀ ω, |g ω| ≤ C) : Integrable g muOmega :=
  ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)⟩

/-- `L²(muOmega)` bound for `F(S ω) - F(ω)`. -/
lemma muOmega_F_motion_L2_le {L H r M₁ L₁ : ℝ} (hL : 0 < L) (hH : 2 ≤ H) (hr : 0 < r)
    (_hM₁ : 0 ≤ M₁) (_hL₁ : 0 ≤ L₁)
    {Hfun : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let F : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H r f₁ f₂ f₃ 0 q)
      (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)
    ∫ ω, (F (motionStep L r ω.2 ω.1) - F ω.1) ^ 2 ∂muOmega ≤ (3 / 100 : ℝ) * (720 * L₁ ^ 2 * U) := by
  intro U F
  have hHpos : 0 < H := by linarith
  have hF_cont : Continuous F := hH_cont.comp
    ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hF_bd : ∀ q, |F q| ≤ M₁ := fun q => hH_bd _ _ _
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 q)
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 q)
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 q)
  have hcont : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
      (F (motionStep L r ω.2 ω.1) - F ω.1) ^ 2) :=
    ((hF_cont.comp (continuous_motionStep_uncurry L r)).sub (hF_cont.comp continuous_fst)).pow 2
  have hint : Integrable (fun ω => (F (motionStep L r ω.2 ω.1) - F ω.1) ^ 2) muOmega :=
    integrable_muOmega_of_bounded ((2 * M₁) ^ 2) hcont fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hF_bd (motionStep L r ω.2 ω.1), hF_bd ω.1])) 2
  rw [muOmega, MeasureTheory.integral_prod_symm _ hint]
  have hpt_p : ∀ p ∈ domainD,
      ∫ q : T2 × UnitAddCircle, (F (motionStep L r p q) - F q) ^ 2 ≤ 720 * L₁ ^ 2 * U := by
    intro p hp
    have hc_p : Continuous (fun q : T2 × UnitAddCircle => (F (motionStep L r p q) - F q) ^ 2) :=
      ((hF_cont.comp (continuous_motionStep L r p)).sub hF_cont).pow 2
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hpt_φ : ∀ φ : UnitAddCircle, ∫ x : T2, (F (motionStep L r p (x, φ)) - F (x, φ)) ^ 2 ≤ 720 * L₁ ^ 2 * U := by
      intro φ
      have hpt_x : ∀ x : T2, (F (motionStep L r p (x, φ)) - F (x, φ)) ^ 2 ≤
          3 * L₁ ^ 2 * ((triVal L H r f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
                        (triVal L H r f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
                        (triVal L H r f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) := by
        intro x
        have hlip := hH_lip _ _ _ _ _ _
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ))
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ))
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ))
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (motionStep L r p (x, φ)))
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (motionStep L r p (x, φ)))
          (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (motionStep L r p (x, φ)))
        set d0 := triVal L H r f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)
        set d1 := triVal L H r f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)
        set d2 := triVal L H r f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)
        have hsq : (F (motionStep L r p (x, φ)) - F (x, φ)) ^ 2 ≤ (L₁ * (|d0| + |d1| + |d2|)) ^ 2 := by
          rw [← sq_abs (F (motionStep L r p (x, φ)) - F (x, φ))]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have h3 : (|d0| + |d1| + |d2|) ^ 2 ≤ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
          nlinarith [sq_nonneg (|d0| - |d1|), sq_nonneg (|d1| - |d2|), sq_nonneg (|d2| - |d0|),
            sq_abs d0, sq_abs d1, sq_abs d2]
        calc _ ≤ L₁ ^ 2 * (|d0| + |d1| + |d2|) ^ 2 := by simpa [mul_pow] using hsq
          _ ≤ L₁ ^ 2 * (3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg L₁)
          _ = 3 * L₁ ^ 2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring
      have hmap_φ : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
      have hmap_φp : Continuous (fun x : T2 => ((x, φ), p)) := hmap_φ.prodMk continuous_const
      have hci (j : Fin 3) : Integrable (fun x : T2 => (triVal L H r f₁ f₂ f₃ j (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ j (x, φ)) ^ 2) MeasureTheory.volume :=
        (((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp
          ((continuous_motionStep_uncurry L r).comp hmap_φp)).sub
         ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j).comp hmap_φ)).pow 2
         |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h01 : Integrable (fun x : T2 =>
          (triVal L H r f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
          (triVal L H r f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume := (hci 0).add (hci 1)
      have h012 : Integrable (fun x : T2 =>
          (triVal L H r f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
          (triVal L H r f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
          (triVal L H r f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume := h01.add (hci 2)
      have hmono := integral_mono
        ((hc_p.comp hmap_φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h012.const_mul (3 * L₁ ^ 2)) hpt_x
      rw [integral_const_mul, integral_add h01 (hci 2), integral_add (hci 0) (hci 1)] at hmono
      have hb0 := triVal_motionStep_L2_le_U hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ 0
      have hb1 := triVal_motionStep_L2_le_U hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ 1
      have hb2 := triVal_motionStep_L2_le_U hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ 2
      calc _ ≤ 3 * L₁ ^ 2 * (240 * U) := hmono.trans (mul_le_mul_of_nonneg_left (by dsimp only [U]; linarith) (by positivity))
        _ = 720 * L₁ ^ 2 * U := by ring
    calc ∫ φ : UnitAddCircle, ∫ x : T2, (F (motionStep L r p (x, φ)) - F (x, φ)) ^ 2
        ≤ ∫ _ : UnitAddCircle, (720 * L₁ ^ 2 * U) :=
          integral_mono ((hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_right)
            (integrable_const _) hpt_φ
      _ = 720 * L₁ ^ 2 * U := by simp
  calc ∫ p in domainD, ∫ q : T2 × UnitAddCircle, (F (motionStep L r p q) - F q) ^ 2
      ≤ ∫ _ in domainD, (720 * L₁ ^ 2 * U) :=
        setIntegral_mono_on hint.integral_prod_right (integrableOn_const volume_domainD_lt_top'.ne)
          measurableSet_domainD' hpt_p
    _ = (3 / 100 : ℝ) * (720 * L₁ ^ 2 * U) := by
        have hvolD : MeasureTheory.volume.real domainD = 3 / 100 := Graham.CompactFourierLimit.volume_domainD
        rw [setIntegral_const, smul_eq_mul, hvolD]

/-- `L²(muOmega)` bound for `a_i(r)(S ω) - a_i(r)(ω)`. -/
lemma muOmega_triVal_motion_L2_le {L H r : ℝ} (hL : 0 < L) (hH : 2 ≤ H) (hr : 0 < r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) (i : Fin 3) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    ∫ ω, (triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2 ∂muOmega ≤
      (3 / 100 : ℝ) * (80 * U) := by
  intro U
  have hHpos : 0 < H := by linarith
  have hai_r_cont := triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hcont : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
      (triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2) :=
    ((hai_r_cont.comp (continuous_motionStep_uncurry L r)).sub (hai_r_cont.comp continuous_fst)).pow 2
  have hint : Integrable (fun ω =>
      (triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2) muOmega :=
    integrable_muOmega_of_bounded 1 hcont fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have ha := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (motionStep L r ω.2 ω.1)
      have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
      have h1 : |triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      nlinarith [abs_nonneg (triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1)]
  rw [muOmega, MeasureTheory.integral_prod_symm _ hint]
  have hpt_p : ∀ p ∈ domainD, ∫ q : T2 × UnitAddCircle,
      (triVal L H r f₁ f₂ f₃ i (motionStep L r p q) - triVal L H r f₁ f₂ f₃ i q) ^ 2 ≤ 80 * U := by
    intro p hp
    have hc_p : Continuous (fun q : T2 × UnitAddCircle =>
        (triVal L H r f₁ f₂ f₃ i (motionStep L r p q) - triVal L H r f₁ f₂ f₃ i q) ^ 2) :=
      ((hai_r_cont.comp (continuous_motionStep L r p)).sub hai_r_cont).pow 2
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ∫ φ : UnitAddCircle, ∫ x : T2,
            (triVal L H r f₁ f₂ f₃ i (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2
        ≤ ∫ _ : UnitAddCircle, (80 * U) :=
          integral_mono ((hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_right)
            (integrable_const _) (fun φ => triVal_motionStep_L2_le_U hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ i)
      _ = 80 * U := by simp
  calc ∫ p in domainD, ∫ q : T2 × UnitAddCircle,
        (triVal L H r f₁ f₂ f₃ i (motionStep L r p q) - triVal L H r f₁ f₂ f₃ i q) ^ 2
      ≤ ∫ _ in domainD, (80 * U) :=
        setIntegral_mono_on hint.integral_prod_right (integrableOn_const volume_domainD_lt_top'.ne)
          measurableSet_domainD' hpt_p
    _ = (3 / 100 : ℝ) * (80 * U) := by
        have hvolD : MeasureTheory.volume.real domainD = 3 / 100 := Graham.CompactFourierLimit.volume_domainD
        rw [setIntegral_const, smul_eq_mul, hvolD]

/-- `L²(muOmega)` bound for `a_i(s)(ω) - a_i(r)(ω)`. -/
lemma muOmega_triVal_diff_L2_le {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H) (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) (i : Fin 3) :
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    ∫ ω, (triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2 ∂muOmega ≤
      (3 / 100 : ℝ) * (3 * E) := by
  intro E
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hai_s_cont := triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hai_r_cont := triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hcont : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
      (triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2) :=
    ((hai_s_cont.comp continuous_fst).sub (hai_r_cont.comp continuous_fst)).pow 2
  have hint : Integrable (fun ω =>
      (triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1) ^ 2) muOmega :=
    integrable_muOmega_of_bounded 1 hcont fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
      have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
      have h1 : |triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      nlinarith [abs_nonneg (triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1)]
  rw [muOmega, MeasureTheory.integral_prod_symm _ hint]
  have hpt_p : ∀ p ∈ domainD, ∫ q : T2 × UnitAddCircle,
      (triVal L H s f₁ f₂ f₃ i q - triVal L H r f₁ f₂ f₃ i q) ^ 2 ≤ 3 * E := by
    intro p _
    have hc_p : Continuous (fun q : T2 × UnitAddCircle =>
        (triVal L H s f₁ f₂ f₃ i q - triVal L H r f₁ f₂ f₃ i q) ^ 2) :=
      (hai_s_cont.sub hai_r_cont).pow 2
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ∫ φ : UnitAddCircle, ∫ x : T2, (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2
        ≤ ∫ _ : UnitAddCircle, (3 * E) :=
          integral_mono ((hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_right)
            (integrable_const _) (fun φ => triVal_diff_sr_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ i)
      _ = 3 * E := by simp
  calc ∫ p in domainD, ∫ q : T2 × UnitAddCircle,
        (triVal L H s f₁ f₂ f₃ i q - triVal L H r f₁ f₂ f₃ i q) ^ 2
      ≤ ∫ _ in domainD, (3 * E) :=
        setIntegral_mono_on hint.integral_prod_right (integrableOn_const volume_domainD_lt_top'.ne)
          measurableSet_domainD' hpt_p
    _ = (3 / 100 : ℝ) * (3 * E) := by
        have hvolD : MeasureTheory.volume.real domainD = 3 / 100 := Graham.CompactFourierLimit.volume_domainD
        rw [setIntegral_const, smul_eq_mul, hvolD]

/-- Coarse pairing bound `|∫ φ, ∫ x, F₀ * Δ| ≤ 9 * M₂ * (E / H)` for all three vertices `i : Fin 3`. -/
lemma abs_integral_F0_delta_all {L H r s M₁ M₂ : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Hfun H₁ H₂ H₃ : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH₁_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₁ p.1 p.2.1 p.2.2))
    (hH₂_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₂ p.1 p.2.1 p.2.2))
    (hH₃_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₃ p.1 p.2.1 p.2.2))
    (hd₁ : ∀ a b c, HasDerivAt (fun x => Hfun x b c) (H₁ a b c) a)
    (hd₂ : ∀ a b c, HasDerivAt (fun y => Hfun a y c) (H₂ a b c) b)
    (hd₃ : ∀ a b c, HasDerivAt (fun z => Hfun a b z) (H₃ a b c) c)
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH₁_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₁ a b c| ≤ M₂)
    (hH₂_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₂ a b c| ≤ M₂)
    (hH₃_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₃ a b c| ≤ M₂)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (i : Fin 3) :
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F₀ : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 q)
      (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 q) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 q)
    |∫ φ : UnitAddCircle, ∫ x : T2, F₀ (x, φ) *
        (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))| ≤
      9 * M₂ * (E / H) := by
  intro E F₀
  have hHpos : 0 < H := by linarith
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hpt_φ : ∀ φ : UnitAddCircle,
      |∫ x : T2, F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))| ≤
        9 * M₂ * (E / H) := by
    intro φ
    have hE1 := specE_nonneg L 1 H r s f₁
    have hE2 := specE_nonneg L 1 H r s f₂
    have hE3 := specE_nonneg L H H r s f₃
    have hH_le_H2 : H ≤ H ^ 2 := by nlinarith
    fin_cases i
    · dsimp only [F₀, triVal]
      have h := coarse_pairing_triple hL zero_lt_one hH hs hsr hM₁ hM₂
        hH_cont hH₁_cont hH₂_cont hH₃_cont hd₁ hd₂ hd₃ hH_bd hH₁_bd hH₂_bd hH₃_bd
        0 (uVec φ) (Complex.I * (H : ℂ) * uVec φ) hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf₁ hf₁01
      simp only [one_mul, shiftL_zero, show H * (H ^ 2 * r) = H * H ^ 2 * r by ring] at h ⊢
      have hsq : Real.sqrt E * Real.sqrt (specE L 1 H r s f₁) ≤ E := by
        calc _ ≤ Real.sqrt E * Real.sqrt E :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp only [E]; linarith)) (Real.sqrt_nonneg _)
          _ = E := Real.mul_self_sqrt hE_nn
      have hdiv : 9 * M₂ * 1 / H ^ 2 ≤ 9 * M₂ / H := by
        rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) hHpos hH_le_H2
      calc _ ≤ (9 * M₂ * 1 / H ^ 2) * E := by
            have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * M₂ * 1 / H ^ 2)
            linarith [h]
        _ ≤ (9 * M₂ / H) * E := mul_le_mul_of_nonneg_right hdiv hE_nn
        _ = 9 * M₂ * (E / H) := by ring
    · dsimp only [F₀, triVal]
      have hshift : (∫ x : T2, Hfun (gaussAvg L (H ^ 2 * r) f₁ x)
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ) x))
            (gaussAvg L (H * (H ^ 2 * r)) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) *
            (gaussAvg L s f₂ (shiftL L (uVec φ) x) - gaussAvg L r f₂ (shiftL L (uVec φ) x))) =
          ∫ y : T2, Hfun (gaussAvg L (H ^ 2 * r) f₁ (shiftL L (-uVec φ) y))
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L 0 y))
            (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ - uVec φ) y)) *
            (gaussAvg L s f₂ y - gaussAvg L r f₂ y) := by
        rw [← integral_shiftL L (uVec φ) (fun y =>
          Hfun (gaussAvg L (H ^ 2 * r) f₁ (shiftL L (-uVec φ) y))
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L 0 y))
            (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ - uVec φ) y)) *
            (gaussAvg L s f₂ y - gaussAvg L r f₂ y))]
        congr 1; ext x
        simp only [← shiftL_add, neg_add_cancel, sub_add_cancel, zero_add, shiftL_zero,
          show H * (H ^ 2 * r) = H * H ^ 2 * r by ring]
      rw [hshift]
      have h := coarse_pairing_triple hL zero_lt_one hH hs hsr hM₁ hM₂
        hH_cont hH₁_cont hH₂_cont hH₃_cont hd₁ hd₂ hd₃ hH_bd hH₁_bd hH₂_bd hH₃_bd
        (-uVec φ) 0 (Complex.I * (H : ℂ) * uVec φ - uVec φ) hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf₂ hf₂01
      simp only [one_mul] at h
      have hsq : Real.sqrt E * Real.sqrt (specE L 1 H r s f₂) ≤ E := by
        calc _ ≤ Real.sqrt E * Real.sqrt E :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp only [E]; linarith)) (Real.sqrt_nonneg _)
          _ = E := Real.mul_self_sqrt hE_nn
      have hdiv : 9 * M₂ * 1 / H ^ 2 ≤ 9 * M₂ / H := by
        rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) hHpos hH_le_H2
      calc _ ≤ (9 * M₂ * 1 / H ^ 2) * E := by
            have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * M₂ * 1 / H ^ 2)
            linarith [h]
        _ ≤ (9 * M₂ / H) * E := mul_le_mul_of_nonneg_right hdiv hE_nn
        _ = 9 * M₂ * (E / H) := by ring
    · dsimp only [F₀, triVal]
      set ZH : ℂ := Complex.I * (H : ℂ)
      have hshift : (∫ x : T2, Hfun (gaussAvg L (H ^ 2 * r) f₁ x)
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ) x))
            (gaussAvg L (H * (H ^ 2 * r)) f₃ (shiftL L (ZH * uVec φ) x)) *
            (gaussAvg L (H * s) f₃ (shiftL L (ZH * uVec φ) x) - gaussAvg L (H * r) f₃ (shiftL L (ZH * uVec φ) x))) =
          ∫ y : T2, Hfun (gaussAvg L (H ^ 2 * r) f₁ (shiftL L (-(ZH * uVec φ)) y))
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ - ZH * uVec φ) y))
            (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L 0 y)) *
            (gaussAvg L (H * s) f₃ y - gaussAvg L (H * r) f₃ y) := by
        rw [← integral_shiftL L (ZH * uVec φ) (fun y =>
          Hfun (gaussAvg L (H ^ 2 * r) f₁ (shiftL L (-(ZH * uVec φ)) y))
            (gaussAvg L (H ^ 2 * r) f₂ (shiftL L (uVec φ - ZH * uVec φ) y))
            (gaussAvg L (H * H ^ 2 * r) f₃ (shiftL L 0 y)) *
            (gaussAvg L (H * s) f₃ y - gaussAvg L (H * r) f₃ y))]
        congr 1; ext x
        simp only [← shiftL_add, neg_add_cancel, sub_add_cancel, zero_add, shiftL_zero,
          show H * (H ^ 2 * r) = H * H ^ 2 * r by ring]
      rw [hshift]
      have h := coarse_pairing_triple hL hHpos hH hs hsr hM₁ hM₂
        hH_cont hH₁_cont hH₂_cont hH₃_cont hd₁ hd₂ hd₃ hH_bd hH₁_bd hH₂_bd hH₃_bd
        (-(ZH * uVec φ)) (uVec φ - ZH * uVec φ) 0 hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf₃ hf₃01
      have hsq : Real.sqrt E * Real.sqrt (specE L H H r s f₃) ≤ E := by
        calc _ ≤ Real.sqrt E * Real.sqrt E :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp only [E]; linarith)) (Real.sqrt_nonneg _)
          _ = E := Real.mul_self_sqrt hE_nn
      have hsimp : 9 * M₂ * H / H ^ 2 * E = 9 * M₂ * (E / H) := by field_simp [hHpos.ne']
      calc _ ≤ (9 * M₂ * H / H ^ 2) * E := by
            have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * M₂ * H / H ^ 2)
            linarith [h]
        _ = 9 * M₂ * (E / H) := hsimp
  calc _ = ‖∫ φ : UnitAddCircle, ∫ x : T2, F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ φ : UnitAddCircle, ‖∫ x : T2, F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddCircle, (9 * M₂ * (E / H)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
            (Eventually.of_forall fun φ => by dsimp only; rw [Real.norm_eq_abs]; exact hpt_φ φ)
    _ = 9 * M₂ * (E / H) := by simp

/-- Unified Eq. (5) linear-term bound for any `C¹` weight
`Hfun` and any vertex `i : Fin 3`. -/
theorem linear_term_bound_general {L H r s M₁ M₂ L₁ : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁)
    {Hfun H₁ H₂ H₃ : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ × ℝ => Hfun p.1 p.2.1 p.2.2))
    (hH₁_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₁ p.1 p.2.1 p.2.2))
    (hH₂_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₂ p.1 p.2.1 p.2.2))
    (hH₃_cont : Continuous (fun p : ℝ × ℝ × ℝ => H₃ p.1 p.2.1 p.2.2))
    (hd₁ : ∀ a b c, HasDerivAt (fun x => Hfun x b c) (H₁ a b c) a)
    (hd₂ : ∀ a b c, HasDerivAt (fun y => Hfun a y c) (H₂ a b c) b)
    (hd₃ : ∀ a b c, HasDerivAt (fun z => Hfun a b z) (H₃ a b c) c)
    (hH_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Hfun a b c| ≤ M₁)
    (hH₁_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₁ a b c| ≤ M₂)
    (hH₂_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₂ a b c| ≤ M₂)
    (hH₃_bd : ∀ a b c, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |H₃ a b c| ≤ M₂)
    (hH_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc 0 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |Hfun a' b' c' - Hfun a b c| ≤ L₁ * (|a' - a| + |b' - b| + |c' - c|))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (i : Fin 3) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let F : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H r f₁ f₂ f₃ 0 q)
      (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)
    |nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        F (x, φ) * (triVal L H s f₁ f₂ f₃ i (motionStep L r p (x, φ)) -
                    triVal L H r f₁ f₂ f₃ i (x, φ)))| ≤
      120 * L₁ * U + 175 * L₁ * Real.sqrt (U * E) + (9 * M₂ + 9 * L₁) * (E / H) := by
  intro U E F
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH2r : 0 < H ^ 2 * r := by positivity
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  let F₀ : T2 × UnitAddCircle → ℝ := fun q => Hfun (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 0 q)
    (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 1 q) (triVal L H (H ^ 2 * r) f₁ f₂ f₃ 2 q)
  have hF_cont : Continuous F := hH_cont.comp
    ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hF₀_cont : Continuous F₀ := hH_cont.comp
    ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0).prodMk
     ((triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1).prodMk
      (triVal_continuous hL hHpos hH2r hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)))
  have hai_r_cont := triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hai_s_cont := triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hF_bd : ∀ q, |F q| ≤ M₁ := fun q => hH_bd _ _ _
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 q)
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 q)
    (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 q)
  have hvolD : MeasureTheory.volume.real domainD = 3 / 100 := Graham.CompactFourierLimit.volume_domainD
  let Fω : (T2 × UnitAddCircle) × (ℝ × ℝ) → ℝ := fun ω => F ω.1
  let aω : (T2 × UnitAddCircle) × (ℝ × ℝ) → ℝ := fun ω => triVal L H r f₁ f₂ f₃ i ω.1
  let a'ω : (T2 × UnitAddCircle) × (ℝ × ℝ) → ℝ := fun ω => triVal L H s f₁ f₂ f₃ i ω.1
  let S := motionMap L r
  -- Rewrite `nuAvg` as `(100 / 3) * ∫ ω, Fω ω * (a'ω (S ω) - aω ω) ∂muOmega`.
  have hnu_eq : nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        F (x, φ) * (triVal L H s f₁ f₂ f₃ i (motionStep L r p (x, φ)) -
                    triVal L H r f₁ f₂ f₃ i (x, φ))) =
      (100 / 3 : ℝ) * ∫ ω, Fω ω * (a'ω (S ω) - aω ω) ∂muOmega := by
    unfold nuAvg muOmega
    congr 1
    have hcont : Continuous (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) => Fω ω * (a'ω (S ω) - aω ω)) :=
      (hF_cont.comp continuous_fst).mul
        ((hai_s_cont.comp (continuous_motionStep_uncurry L r)).sub (hai_r_cont.comp continuous_fst))
    have hint : Integrable (fun ω => Fω ω * (a'ω (S ω) - aω ω)) muOmega :=
      integrable_muOmega_of_bounded M₁ hcont fun ω => by
        rw [abs_mul]
        have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (S ω).1
        have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
        have h1 : |a'ω (S ω) - aω ω| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        exact (mul_le_mul (hF_bd ω.1) h1 (abs_nonneg _) hM₁).trans (by rw [mul_one])
    rw [MeasureTheory.integral_prod_symm _ hint]
    refine setIntegral_congr_fun measurableSet_domainD' fun p _ => ?_
    have hc_p : Continuous (fun q : T2 × UnitAddCircle =>
        F q * (triVal L H s f₁ f₂ f₃ i (motionStep L r p q) - triVal L H r f₁ f₂ f₃ i q)) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    exact (MeasureTheory.integral_prod_symm _
      (hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  -- Apply `linear_term_symmetrization_reduction`.
  have hFa : Integrable (fun ω => Fω ω * aω ω) muOmega :=
    integrable_muOmega_of_bounded M₁ ((hF_cont.comp continuous_fst).mul (hai_r_cont.comp continuous_fst)) fun ω => by
      rw [abs_mul]
      have ha := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
      rw [abs_of_nonneg ha.1]; exact (mul_le_mul (hF_bd ω.1) ha.2 ha.1 hM₁).trans (by rw [mul_one])
  have hFSa : Integrable (fun ω => Fω ω * aω (S ω)) muOmega :=
    integrable_muOmega_of_bounded M₁ ((hF_cont.comp continuous_fst).mul (hai_r_cont.comp (continuous_motionStep_uncurry L r))) fun ω => by
      rw [abs_mul]
      have ha := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (S ω).1
      rw [abs_of_nonneg ha.1]; exact (mul_le_mul (hF_bd ω.1) ha.2 ha.1 hM₁).trans (by rw [mul_one])
  have hFa' : Integrable (fun ω => Fω ω * a'ω ω) muOmega :=
    integrable_muOmega_of_bounded M₁ ((hF_cont.comp continuous_fst).mul (hai_s_cont.comp continuous_fst)) fun ω => by
      rw [abs_mul]
      have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
      rw [abs_of_nonneg ha.1]; exact (mul_le_mul (hF_bd ω.1) ha.2 ha.1 hM₁).trans (by rw [mul_one])
  have hFSa' : Integrable (fun ω => Fω ω * a'ω (S ω)) muOmega :=
    integrable_muOmega_of_bounded M₁ ((hF_cont.comp continuous_fst).mul (hai_s_cont.comp (continuous_motionStep_uncurry L r))) fun ω => by
      rw [abs_mul]
      have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (S ω).1
      rw [abs_of_nonneg ha.1]; exact (mul_le_mul (hF_bd ω.1) ha.2 ha.1 hM₁).trans (by rw [mul_one])
  rw [hnu_eq, linear_term_symmetrization_reduction (measurePreserving_motionMap L r)
    (involutive_motionMap L r) hFa hFSa hFa' hFSa']
  have hFS_F_L2 : ∫ ω, (Fω (S ω) - Fω ω) ^ 2 ∂muOmega ≤ (3 / 100 : ℝ) * (720 * L₁ ^ 2 * U) :=
    muOmega_F_motion_L2_le hL hH hr hM₁ hL₁ hH_cont hH_bd hH_lip hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  have haS_a_L2 : ∫ ω, (aω (S ω) - aω ω) ^ 2 ∂muOmega ≤ (3 / 100 : ℝ) * (80 * U) :=
    muOmega_triVal_motion_L2_le hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have hΔ_L2 : ∫ ω, (a'ω ω - aω ω) ^ 2 ∂muOmega ≤ (3 / 100 : ℝ) * (3 * E) :=
    muOmega_triVal_diff_L2_le hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  -- Bound Term 1.
  have hT1 : |(100 / 3 : ℝ) * (-(1 / 2 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (aω (S ω) - aω ω) ∂muOmega)| ≤
      120 * L₁ * U := by
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := muOmega)
      (f := fun ω => Fω (S ω) - Fω ω) (g := fun ω => aω (S ω) - aω ω)
      (integrable_muOmega_of_bounded ((2 * M₁) ^ 2)
        (((hF_cont.comp (continuous_motionStep_uncurry L r)).sub (hF_cont.comp continuous_fst)).pow 2) fun ω => by
          dsimp only [Fω, S]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hFd : |F (motionStep L r ω.2 ω.1) - F ω.1| ≤ 2 * M₁ :=
            (abs_sub _ _).trans (by linarith [hF_bd (motionStep L r ω.2 ω.1), hF_bd ω.1])
          exact pow_le_pow_left₀ (abs_nonneg _) hFd 2)
      (integrable_muOmega_of_bounded 1
        (((hai_r_cont.comp (continuous_motionStep_uncurry L r)).sub (hai_r_cont.comp continuous_fst)).pow 2) fun ω => by
          dsimp only [aω, S, motionMap]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have ha := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (motionStep L r ω.2 ω.1)
          have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have h1 : |triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
          nlinarith [abs_nonneg (triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1)])
      (integrable_muOmega_of_bounded (2 * M₁)
        (((hF_cont.comp (continuous_motionStep_uncurry L r)).sub (hF_cont.comp continuous_fst)).mul
          ((hai_r_cont.comp (continuous_motionStep_uncurry L r)).sub (hai_r_cont.comp continuous_fst))) fun ω => by
          dsimp only [Fω, aω, S]; rw [abs_mul]
          have ha := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i (motionStep L r ω.2 ω.1)
          have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have h1 : |triVal L H r f₁ f₂ f₃ i (motionStep L r ω.2 ω.1) - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
          have hFd : |F (motionStep L r ω.2 ω.1) - F ω.1| ≤ 2 * M₁ :=
            (abs_sub _ _).trans (by linarith [hF_bd (motionStep L r ω.2 ω.1), hF_bd ω.1])
          exact (mul_le_mul hFd h1 (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hprod_le : Real.sqrt (∫ ω, (Fω (S ω) - Fω ω) ^ 2 ∂muOmega) *
          Real.sqrt (∫ ω, (aω (S ω) - aω ω) ^ 2 ∂muOmega) ≤
        (3 / 100 : ℝ) * (240 * L₁ * U) := by
      calc _ ≤ Real.sqrt ((3 / 100 : ℝ) * (720 * L₁ ^ 2 * U)) * Real.sqrt ((3 / 100 : ℝ) * (80 * U)) :=
            mul_le_mul (Real.sqrt_le_sqrt hFS_F_L2) (Real.sqrt_le_sqrt haS_a_L2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (((3 / 100 : ℝ) * (720 * L₁ ^ 2 * U)) * ((3 / 100 : ℝ) * (80 * U))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (((3 / 100 : ℝ) * (240 * L₁ * U)) ^ 2) := by congr 1; ring
        _ = (3 / 100 : ℝ) * (240 * L₁ * U) := Real.sqrt_sq (by positivity)
    have hle := hcs.trans hprod_le
    linarith
  -- Bound Term 2.
  have hT2 : |(100 / 3 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (a'ω ω - aω ω) ∂muOmega| ≤
      50 * L₁ * Real.sqrt (U * E) := by
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := muOmega)
      (f := fun ω => Fω (S ω) - Fω ω) (g := fun ω => a'ω ω - aω ω)
      (integrable_muOmega_of_bounded ((2 * M₁) ^ 2)
        (((hF_cont.comp (continuous_motionStep_uncurry L r)).sub (hF_cont.comp continuous_fst)).pow 2) fun ω => by
          dsimp only [Fω, S]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hFd : |F (motionStep L r ω.2 ω.1) - F ω.1| ≤ 2 * M₁ :=
            (abs_sub _ _).trans (by linarith [hF_bd (motionStep L r ω.2 ω.1), hF_bd ω.1])
          exact pow_le_pow_left₀ (abs_nonneg _) hFd 2)
      (integrable_muOmega_of_bounded 1
        (((hai_s_cont.comp continuous_fst).sub (hai_r_cont.comp continuous_fst)).pow 2) fun ω => by
          dsimp only [a'ω, aω]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have h1 : |triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
          nlinarith [abs_nonneg (triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1)])
      (integrable_muOmega_of_bounded (2 * M₁)
        (((hF_cont.comp (continuous_motionStep_uncurry L r)).sub (hF_cont.comp continuous_fst)).mul
          ((hai_s_cont.comp continuous_fst).sub (hai_r_cont.comp continuous_fst))) fun ω => by
          dsimp only [Fω, a'ω, aω, S]; rw [abs_mul]
          have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
          have h1 : |triVal L H s f₁ f₂ f₃ i ω.1 - triVal L H r f₁ f₂ f₃ i ω.1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
          have hFd : |F (motionStep L r ω.2 ω.1) - F ω.1| ≤ 2 * M₁ :=
            (abs_sub _ _).trans (by linarith [hF_bd (motionStep L r ω.2 ω.1), hF_bd ω.1])
          exact (mul_le_mul hFd h1 (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100 / 3)]
    have hprod_le : Real.sqrt (∫ ω, (Fω (S ω) - Fω ω) ^ 2 ∂muOmega) *
          Real.sqrt (∫ ω, (a'ω ω - aω ω) ^ 2 ∂muOmega) ≤
        (3 / 100 : ℝ) * (50 * L₁ * Real.sqrt (U * E)) := by
      calc _ ≤ Real.sqrt ((3 / 100 : ℝ) * (720 * L₁ ^ 2 * U)) * Real.sqrt ((3 / 100 : ℝ) * (3 * E)) :=
            mul_le_mul (Real.sqrt_le_sqrt hFS_F_L2) (Real.sqrt_le_sqrt hΔ_L2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (((3 / 100 : ℝ) * (720 * L₁ ^ 2 * U)) * ((3 / 100 : ℝ) * (3 * E))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt (((3 / 100 : ℝ) * (50 * L₁)) ^ 2 * (U * E)) := by
            refine Real.sqrt_le_sqrt ?_
            have h1 : (3 / 100 : ℝ) * (720 * L₁ ^ 2 * U) * ((3 / 100 : ℝ) * (3 * E)) =
                ((3 / 100 : ℝ) ^ 2 * 2160 * L₁ ^ 2) * (U * E) := by ring
            have h2 : ((3 / 100 : ℝ) * (50 * L₁)) ^ 2 * (U * E) =
                ((3 / 100 : ℝ) ^ 2 * 2500 * L₁ ^ 2) * (U * E) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L₁]) (mul_nonneg hU_nn hE_nn)
        _ = (3 / 100 : ℝ) * (50 * L₁) * Real.sqrt (U * E) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ = (3 / 100 : ℝ) * (50 * L₁ * Real.sqrt (U * E)) := by ring
    have hle := hcs.trans hprod_le
    linarith
  -- Bound Term 3.
  have hT3 : |(100 / 3 : ℝ) * ∫ ω, Fω ω * (a'ω ω - aω ω) ∂muOmega| ≤
      125 * L₁ * Real.sqrt (U * E) + (9 * M₂ + 9 * L₁) * (E / H) := by
    have hdropD : (100 / 3 : ℝ) * ∫ ω, Fω ω * (a'ω ω - aω ω) ∂muOmega =
        ∫ φ : UnitAddCircle, ∫ x : T2, F (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ)) := by
      have hint : Integrable (fun ω => Fω ω * (a'ω ω - aω ω)) muOmega :=
        integrable_muOmega_of_bounded M₁
          ((hF_cont.comp continuous_fst).mul ((hai_s_cont.comp continuous_fst).sub (hai_r_cont.comp continuous_fst))) fun ω => by
            rw [abs_mul]
            have ha := triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
            have hb := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i ω.1
            have h1 : |a'ω ω - aω ω| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
            exact (mul_le_mul (hF_bd ω.1) h1 (abs_nonneg _) hM₁).trans (by rw [mul_one])
      rw [muOmega, MeasureTheory.integral_prod_symm _ hint]
      dsimp only [Fω, a'ω, aω]
      rw [setIntegral_const, smul_eq_mul, hvolD,
        ← mul_assoc, show (100 / 3 : ℝ) * (3 / 100) = 1 by norm_num, one_mul]
      exact MeasureTheory.integral_prod_symm _
        ((hF_cont.mul (hai_s_cont.sub hai_r_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hdropD]
    have hsplit : (∫ φ : UnitAddCircle, ∫ x : T2, F (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))) =
        (∫ φ : UnitAddCircle, ∫ x : T2, F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))) +
        (∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))) := by
      have hi1 : Integrable (fun q : T2 × UnitAddCircle => F₀ q * (triVal L H s f₁ f₂ f₃ i q - triVal L H r f₁ f₂ f₃ i q))
          ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)) :=
        (hF₀_cont.mul (hai_s_cont.sub hai_r_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun q : T2 × UnitAddCircle => (F q - F₀ q) * (triVal L H s f₁ f₂ f₃ i q - triVal L H r f₁ f₂ f₃ i q))
          ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume : Measure UnitAddCircle)) :=
        ((hF_cont.sub hF₀_cont).mul (hai_s_cont.sub hai_r_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_add hi1.integral_prod_right hi2.integral_prod_right]
      congr 1; ext φ
      have hmap : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
      have hj1 : Integrable (fun x : T2 => F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))) MeasureTheory.volume :=
        ((hF₀_cont.mul (hai_s_cont.sub hai_r_cont)).comp hmap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hj2 : Integrable (fun x : T2 => (F (x, φ) - F₀ (x, φ)) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))) MeasureTheory.volume :=
        (((hF_cont.sub hF₀_cont).mul (hai_s_cont.sub hai_r_cont)).comp hmap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_add hj1 hj2]; congr 1; ext x; ring
    rw [hsplit]
    have hcoarse := abs_integral_F0_delta_all hL hH hs hsr hM₁ hM₂
      hH_cont hH₁_cont hH₂_cont hH₃_cont hd₁ hd₂ hd₃ hH_bd hH₁_bd hH₂_bd hH₃_bd
      hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
    have hfine : |∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) *
          (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))| ≤
        125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * (E / H) := by
      have hH2_ge : H ≤ H ^ 2 := by nlinarith
      have hEH : 9 * L₁ * E / H ^ 2 ≤ 9 * L₁ * (E / H) := by
        rw [show 9 * L₁ * (E / H) = (9 * L₁ * E) / H by ring]
        exact div_le_div_of_nonneg_left (by positivity) hHpos hH2_ge
      fin_cases i
      · calc _ = ‖∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * (gaussAvg L s f₁ x - gaussAvg L r f₁ x)‖ :=
                (Real.norm_eq_abs _).symm
          _ ≤ ∫ φ : UnitAddCircle, ‖∫ x : T2, (F (x, φ) - F₀ (x, φ)) * (gaussAvg L s f₁ x - gaussAvg L r f₁ x)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _ : UnitAddCircle, (125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2) :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
                  (Eventually.of_forall fun φ => by
                    dsimp only; rw [Real.norm_eq_abs]
                    exact abs_integral_G_delta_v0 hL hH hs hsr hM₁ hL₁ hH_cont hH_bd hH_lip
                      hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ)
          _ = 125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * E / H ^ 2 := by simp
          _ ≤ 125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * (E / H) := by linarith
      · have h := abs_integral_G_delta_v12 hL zero_lt_one hH hs hsr hr1 hM₁ hL₁ (Z := 1) (by simp)
          hH_cont hH_bd hH_lip hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf₂ hf₂01
          (by have := specU_nonneg L 1 r f₁; have := specU_nonneg L H r f₃; linarith)
          (by have := specE_nonneg L 1 H r s f₁; have := specE_nonneg L H H r s f₃; linarith)
        simp only [one_mul] at h
        exact h.trans (by linarith)
      · have hZH : ‖Complex.I * (H : ℂ)‖ = H := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
        have h := abs_integral_G_delta_v12 hL hHpos hH hs hsr hr1 hM₁ hL₁ (Z := Complex.I * (H : ℂ)) hZH
          hH_cont hH_bd hH_lip hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hf₃ hf₃01
          (by have := specU_nonneg L 1 r f₁; have := specU_nonneg L 1 r f₂; linarith)
          (by have := specE_nonneg L 1 H r s f₁; have := specE_nonneg L 1 H r s f₂; linarith)
        exact h.trans (by linarith)
    calc _ ≤ |∫ φ : UnitAddCircle, ∫ x : T2, F₀ (x, φ) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))| +
             |∫ φ : UnitAddCircle, ∫ x : T2, (F (x, φ) - F₀ (x, φ)) * (triVal L H s f₁ f₂ f₃ i (x, φ) - triVal L H r f₁ f₂ f₃ i (x, φ))| :=
            abs_add_le _ _
      _ ≤ 9 * M₂ * (E / H) + (125 * L₁ * Real.sqrt (U * E) + 9 * L₁ * (E / H)) := add_le_add hcoarse hfine
      _ = 125 * L₁ * Real.sqrt (U * E) + (9 * M₂ + 9 * L₁) * (E / H) := by ring
  rw [mul_add, mul_add]
  have ha1 := abs_add_le
    ((100 / 3 : ℝ) * (-(1 / 2 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (aω (S ω) - aω ω) ∂muOmega) +
     (100 / 3 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (a'ω ω - aω ω) ∂muOmega)
    ((100 / 3 : ℝ) * ∫ ω, Fω ω * (a'ω ω - aω ω) ∂muOmega)
  have ha2 := abs_add_le
    ((100 / 3 : ℝ) * (-(1 / 2 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (aω (S ω) - aω ω) ∂muOmega))
    ((100 / 3 : ℝ) * ∫ ω, (Fω (S ω) - Fω ω) * (a'ω ω - aω ω) ∂muOmega)
  linarith

/-- Instantiates `linear_term_bound_general` for the three partial derivatives
`d1SmoothArcL ε, d2SmoothArcL ε, d3SmoothArcL ε`. -/
theorem linear_term_bound_smoothArcL {L H r s ε : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
    let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
    let M₂ := 108000 * ((1 - ε) / ε) ^ 2
    let L₁ := lipConst1 ε
    |nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)))| +
    |nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)))| +
    |nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)))| ≤
      360 * L₁ * U + 525 * L₁ * Real.sqrt (U * E) + 27 * (M₂ + L₁) * (E / H) := by
  intro U E M₂ L₁
  have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hM₁_nn : 0 ≤ 54000 * ((1 - ε) / ε) := by have := hε.1; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hL₁_nn : 0 ≤ L₁ := by dsimp only [L₁, lipConst1]; have := hε.1; positivity
  have hc11 : Continuous (fun p : ℝ × ℝ × ℝ => d11SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity''_continuous betaDensity_continuous betaDensity_continuous ε)
  have hc22 : Continuous (fun p : ℝ × ℝ × ℝ => d22SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity_continuous betaDensity''_continuous betaDensity_continuous ε)
  have hc33 : Continuous (fun p : ℝ × ℝ × ℝ => d33SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity_continuous betaDensity_continuous betaDensity''_continuous ε)
  have hc12 : Continuous (fun p : ℝ × ℝ × ℝ => d12SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity'_continuous betaDensity'_continuous betaDensity_continuous ε)
  have hc13 : Continuous (fun p : ℝ × ℝ × ℝ => d13SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity'_continuous betaDensity_continuous betaDensity'_continuous ε)
  have hc23 : Continuous (fun p : ℝ × ℝ × ℝ => d23SmoothArcL ε p.1 p.2.1 p.2.2) :=
    continuous_const.mul (weightedArcL_continuous_triple betaDensity_continuous betaDensity'_continuous betaDensity'_continuous ε)
  have h1 := linear_term_bound_general hL hH hs hsr hr1 hM₁_nn hM₂_nn hL₁_nn
    (d1SmoothArcL_continuous ε) hc11 hc12 hc13
    (hasDerivAt_d1SmoothArcL_1 hε) (hasDerivAt_d1SmoothArcL_2 hε) (hasDerivAt_d1SmoothArcL_3 hε)
    (fun a b c ha hb hc => d1SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d11SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d12SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d13SmoothArcL_bound hε ha hb hc)
    (fun a b c a' b' c' ha hb hc ha' hb' hc' => d1SmoothArcL_lipschitz hε ha hb hc ha' hb' hc')
    hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0
  have h2 := linear_term_bound_general hL hH hs hsr hr1 hM₁_nn hM₂_nn hL₁_nn
    (d2SmoothArcL_continuous ε) hc12 hc22 hc23
    (hasDerivAt_d2SmoothArcL_1 hε) (hasDerivAt_d2SmoothArcL_2 hε) (hasDerivAt_d2SmoothArcL_3 hε)
    (fun a b c ha hb hc => d2SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d12SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d22SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d23SmoothArcL_bound hε ha hb hc)
    (fun a b c a' b' c' ha hb hc ha' hb' hc' => d2SmoothArcL_lipschitz hε ha hb hc ha' hb' hc')
    hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1
  have h3 := linear_term_bound_general hL hH hs hsr hr1 hM₁_nn hM₂_nn hL₁_nn
    (d3SmoothArcL_continuous ε) hc13 hc23 hc33
    (hasDerivAt_d3SmoothArcL_1 hε) (hasDerivAt_d3SmoothArcL_2 hε) (hasDerivAt_d3SmoothArcL_3 hε)
    (fun a b c ha hb hc => d3SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d13SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d23SmoothArcL_bound hε ha hb hc)
    (fun a b c ha hb hc => d33SmoothArcL_bound hε ha hb hc)
    (fun a b c a' b' c' ha hb hc ha' hb' hc' => d3SmoothArcL_lipschitz hε ha hb hc ha' hb' hc')
    hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2
  dsimp only at h1 h2 h3
  linarith

/-! ### 6. Line-to-Triangle Motion and Single-Step `smoothArcL` Lower Bound -/

/-- Linearized line sample `A_i(u)` at `(x, φ)`. -/
def lineVal (L H r s : ℝ) (f₁ f₂ f₃ : T2 → ℝ) (i : Fin 3) (q : T2 × UnitAddCircle) (u : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => gaussAvg L s f₁ (shiftL L ((r * u : ℂ) * Complex.I * uVec q.2) q.1)
  | ⟨1, _⟩ => gaussAvg L s f₂ (shiftL L (uVec q.2 + (r * u : ℂ) * Complex.I * uVec q.2) q.1)
  | ⟨2, _⟩ => gaussAvg L (H * s) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec q.2 +
      (r * u : ℂ) * (Complex.I * (H : ℂ)) * Complex.I * uVec q.2) q.1)

lemma lineVal_mem_Icc {L H r s : ℝ} (hH : 0 < H) (hs : 0 < s)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (i : Fin 3) (q : T2 × UnitAddCircle) (u : ℝ) :
    lineVal L H r s f₁ f₂ f₃ i q u ∈ Set.Icc 0 1 := by
  fin_cases i
  · exact gaussAvg_mem_Icc (L := L) hs hf₁ hf₁01 _
  · exact gaussAvg_mem_Icc (L := L) hs hf₂ hf₂01 _
  · exact gaussAvg_mem_Icc (L := L) (mul_pos hH hs) hf₃ hf₃01 _

lemma lineVal_continuous {L H : ℝ} (r : ℝ) {s : ℝ} (hL : 0 < L) (hH : 0 < H) (hs : 0 < s)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) (i : Fin 3) :
    Continuous (fun p : (T2 × UnitAddCircle) × ℝ => lineVal L H r s f₁ f₂ f₃ i p.1 p.2) := by
  have hru : Continuous (fun p : (T2 × UnitAddCircle) × ℝ => (r * p.2 : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
  have hu : Continuous (fun p : (T2 × UnitAddCircle) × ℝ => uVec p.1.2) :=
    uVec_continuous.comp (continuous_snd.comp continuous_fst)
  have hx : Continuous (fun p : (T2 × UnitAddCircle) × ℝ => p.1.1) :=
    continuous_fst.comp continuous_fst
  fin_cases i
  · dsimp only [lineVal]
    exact (gaussAvg_continuous hL hs hf₁ hf₁01).comp
      ((continuous_shiftL_uncurry L).comp (((hru.mul continuous_const).mul hu).prodMk hx))
  · dsimp only [lineVal]
    exact (gaussAvg_continuous hL hs hf₂ hf₂01).comp
      ((continuous_shiftL_uncurry L).comp ((hu.add ((hru.mul continuous_const).mul hu)).prodMk hx))
  · dsimp only [lineVal]
    exact (gaussAvg_continuous hL (mul_pos hH hs) hf₃ hf₃01).comp
      ((continuous_shiftL_uncurry L).comp
        (((continuous_const.mul hu).add (((hru.mul continuous_const).mul continuous_const).mul hu)).prodMk hx))

/-- Shared `L²` bound on `gaussAvg L (D*s) f (shiftL (base + δ) x) - gaussAvg L (D*r) f (shiftL base x)`. -/
lemma gaussAvg_shift_sub_r_L2_le_E {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (base δ : ℂ) (hδ : ‖δ‖ ≤ 1 * D * r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * s) f (shiftL L (base + δ) x) -
        gaussAvg L (D * r) f (shiftL L base x)) ^ 2 ≤
      54 * specE L D H r s f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  have hrew : (fun x : T2 => (gaussAvg L (D * s) f (shiftL L (base + δ) x) -
        gaussAvg L (D * r) f (shiftL L base x)) ^ 2) =
      fun x => (gaussAvg L (D * s) f (shiftL L δ (shiftL L base x)) -
        gaussAvg L (D * r) f (shiftL L base x)) ^ 2 := by
    ext x; rw [← shiftL_add, add_comm δ base]
  rw [hrew, integral_shiftL L base (fun y => (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * r) f y) ^ 2)]
  have hpt : ∀ y : T2, (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * r) f y) ^ 2 ≤
      2 * (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * s) f y) ^ 2 +
      2 * (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y) ^ 2 := fun y => by
    nlinarith [sq_nonneg ((gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * s) f y) -
      (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y))]
  have hc1 : Continuous (fun y : T2 => (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * s) f y) ^ 2) :=
    (((gaussAvg_continuous hL hDs hf hf01).comp (continuous_shiftL_right L δ)).sub
      (gaussAvg_continuous hL hDs hf hf01)).pow 2
  have hc2 : Continuous (fun y : T2 => (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y) ^ 2) :=
    ((gaussAvg_continuous hL hDs hf hf01).sub (gaussAvg_continuous hL hDr hf hf01)).pow 2
  have hc0 : Continuous (fun y : T2 => (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * r) f y) ^ 2) :=
    (((gaussAvg_continuous hL hDs hf hf01).comp (continuous_shiftL_right L δ)).sub
      (gaussAvg_continuous hL hDr hf hf01)).pow 2
  have hi1 : Integrable (fun y : T2 => (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * s) f y) ^ 2) MeasureTheory.volume :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y : T2 => (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y) ^ 2) MeasureTheory.volume :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_int : Integrable (fun y : T2 =>
      2 * (gaussAvg L (D * s) f (shiftL L δ y) - gaussAvg L (D * s) f y) ^ 2 +
      2 * (gaussAvg L (D * s) f y - gaussAvg L (D * r) f y) ^ 2) MeasureTheory.volume :=
    (hi1.const_mul 2).add (hi2.const_mul 2)
  have hmono := integral_mono
    (hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hsum_int hpt
  rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
  have hb_sh := gaussAvg_shift_L2_le_E hL hD hH hs hsr zero_le_one hδ hf hf01
  have hb_df := gaussAvg_diff_sr_L2_le_E hL hD hH hs hsr hf hf01
  linarith

/-- Pointwise-in-`(φ, u)` `L²` bound on `lineVal i - triVal r i` controlled by `specE`. -/
lemma lineVal_sub_triVal_L2_le_E {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (φ : UnitAddCircle) {u : ℝ} (hu : |u| ≤ 1) :
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) ≤
      54 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hnorm_ru : ‖(r * u : ℂ) * Complex.I * uVec φ‖ ≤ 1 * 1 * r := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, uVec_norm, mul_one,
      show (r * u : ℂ) = ((r * u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    nlinarith
  have h0 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 ≤
      54 * specE L 1 H r s f₁ := by
    have h := gaussAvg_shift_sub_r_L2_le_E hL zero_lt_one hH hs hsr 0 ((r * u : ℂ) * Complex.I * uVec φ) hnorm_ru hf₁ hf₁01
    simpa [lineVal, triVal, one_mul, zero_add, shiftL_zero] using h
  have h1 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
      54 * specE L 1 H r s f₂ := by
    have h := gaussAvg_shift_sub_r_L2_le_E hL zero_lt_one hH hs hsr (uVec φ) ((r * u : ℂ) * Complex.I * uVec φ) hnorm_ru hf₂ hf₂01
    simpa [lineVal, triVal, one_mul] using h
  have h2 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
      54 * specE L H H r s f₃ := by
    have hnorm2 : ‖(r * u : ℂ) * (Complex.I * (H : ℂ)) * Complex.I * uVec φ‖ ≤ 1 * H * r := by
      rw [show (r * u : ℂ) = ((r * u : ℝ) : ℂ) by push_cast; rfl,
        norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, uVec_norm,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hHpos, abs_mul, abs_of_pos hr]
      have hru : r * |u| ≤ r := mul_le_of_le_one_right hr.le hu
      nlinarith
    exact gaussAvg_shift_sub_r_L2_le_E hL hHpos hH hs hsr (Complex.I * (H : ℂ) * uVec φ)
      ((r * u : ℂ) * (Complex.I * (H : ℂ)) * Complex.I * uVec φ) hnorm2 hf₃ hf₃01
  linarith

/-- Integrated variance bound `E_{φ, x}[V] ≤ 11 * E` on `intervalI = (-1/10, 1/10)`. -/
lemma lineVal_V_integral_le_E {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    ∫ φ : UnitAddCircle, ∫ x : T2,
      ((∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
       (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
       (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2)) ≤
      11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hE_nn : 0 ≤ specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃ :=
    add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hfinI : IsFiniteMeasure (MeasureTheory.volume.restrict intervalI) :=
    ⟨by rw [Measure.restrict_apply_univ]; unfold intervalI; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hvolI : MeasureTheory.volume.real intervalI = 1 / 5 := by
    rw [Measure.real_def]; unfold intervalI; rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hcont_d (i : Fin 3) : Continuous (fun p : (T2 × UnitAddCircle) × ℝ =>
      (lineVal L H r s f₁ f₂ f₃ i p.1 p.2 - triVal L H r f₁ f₂ f₃ i p.1) ^ 2) :=
    ((lineVal_continuous r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).sub
      ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst)).pow 2
  have hbd_d (i : Fin 3) (q : T2 × UnitAddCircle) (u : ℝ) :
      |(lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2| ≤ 1 := by
    have h1 := lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i q u
    have h2 := triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i q
    rw [abs_of_nonneg (sq_nonneg _)]
    have hd : |lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    nlinarith [sq_abs (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q),
      abs_nonneg (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q)]
  have hcont_int (i : Fin 3) : Continuous (fun q : T2 × UnitAddCircle =>
      ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2) := by
    have heq : ∀ q : T2 × UnitAddCircle,
        ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2 =
        ∫ u in (-(1 : ℝ) / 10)..(1 / 10),
          (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2 := fun q => by
      unfold intervalI
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc]
    simp_rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_d i) _ _
  have hint_phi : ∀ φ : UnitAddCircle,
      ∫ x : T2,
        ((∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
         (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
         (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2)) ≤
      11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
    intro φ
    have hprod_i (i : Fin 3) : Integrable (fun p : T2 × ℝ =>
        (lineVal L H r s f₁ f₂ f₃ i (p.1, φ) p.2 - triVal L H r f₁ f₂ f₃ i (p.1, φ)) ^ 2)
        ((MeasureTheory.volume : Measure T2).prod (MeasureTheory.volume.restrict intervalI)) := by
      have hm : Continuous (fun p : T2 × ℝ => ((p.1, φ), p.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      refine ⟨((hcont_d i).comp hm).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => ?_)⟩
      rw [Real.norm_eq_abs]; exact hbd_d i (p.1, φ) p.2
    have hswap (i : Fin 3) :
        ∫ x : T2, ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2 =
        ∫ u in intervalI, ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2 :=
      MeasureTheory.integral_integral_swap (hprod_i i)
    have hint_x (i : Fin 3) : Integrable (fun x : T2 =>
        ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2)
        MeasureTheory.volume := (hprod_i i).integral_prod_left
    have hint_x01 : Integrable (fun x : T2 =>
        (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
        (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2))
        MeasureTheory.volume := (hint_x 0).add (hint_x 1)
    have hint_u (i : Fin 3) : IntegrableOn (fun u : ℝ =>
        ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2)
        intervalI MeasureTheory.volume := (hprod_i i).integral_prod_right
    have hint_u01 : IntegrableOn (fun u : ℝ =>
        (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
        (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2))
        intervalI MeasureTheory.volume := (hint_u 0).add (hint_u 1)
    have hint_u012 : IntegrableOn (fun u : ℝ =>
        (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
        (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
        (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2))
        intervalI MeasureTheory.volume := hint_u01.add (hint_u 2)
    rw [integral_add hint_x01 (hint_x 2), integral_add (hint_x 0) (hint_x 1),
      hswap 0, hswap 1, hswap 2, ← integral_add (hint_u 0) (hint_u 1),
      ← integral_add hint_u01 (hint_u 2)]
    calc ∫ u in intervalI,
            ((∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
             (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
             (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2))
        ≤ ∫ _ in intervalI, (54 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃)) := by
          refine setIntegral_mono_on hint_u012
            (integrableOn_const (hs := by unfold intervalI; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioo fun u hu => ?_
          have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact lineVal_sub_triVal_L2_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 φ hu1
      _ = (1 / 5) * (54 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃)) := by
          rw [setIntegral_const, smul_eq_mul, hvolI]
      _ ≤ 11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by linarith
  have hint_outer : Integrable (fun φ : UnitAddCircle => ∫ x : T2,
      ((∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
       (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
       (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2)))
      MeasureTheory.volume := by
    have hsum_c : Continuous (fun q : UnitAddCircle × T2 =>
        (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 (q.2, q.1) u - triVal L H r f₁ f₂ f₃ 0 (q.2, q.1)) ^ 2) +
        (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 (q.2, q.1) u - triVal L H r f₁ f₂ f₃ 1 (q.2, q.1)) ^ 2) +
        (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 2 (q.2, q.1) u - triVal L H r f₁ f₂ f₃ 2 (q.2, q.1)) ^ 2)) :=
      (((hcont_int 0).comp continuous_swap).add ((hcont_int 1).comp continuous_swap)).add ((hcont_int 2).comp continuous_swap)
    exact (hsum_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
  calc ∫ φ : UnitAddCircle, _
      ≤ ∫ _ : UnitAddCircle, (11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃)) :=
        integral_mono hint_outer (integrable_const _) hint_phi
    _ = 11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by simp

/-- Interval-test `L²` bound on `subInterval N k` controlled by `162 * U`
(via `TorusFourier.interval_test_L2_le_U` and `interval_test_L2_le_U_shifted`). -/
lemma lineVal_interval_test_L2_le_U {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {N : ℕ} (hN : 0 < N) (k : Fin N) :
    ∫ φ : UnitAddCircle, ∫ x : T2,
      ((∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2 +
       (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2 +
       (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2) ≤
      162 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := -(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))
  set b : ℝ := -(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))
  have hsub_eq : subInterval N k = Set.Icc a b := rfl
  have hab : a ≤ b := by
    dsimp only [a, b]
    linarith [div_le_div_of_nonneg_right (by linarith : (k.1 : ℝ) ≤ (k.1 : ℝ) + 1) (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))]
  have hk1_le : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
  have ha_mem : a ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10) := by
    dsimp only [a]; constructor
    · have : 0 ≤ (k.1 : ℝ) / (5 * (N : ℝ)) := by positivity
      linarith
    · have h1 : (k.1 : ℝ) / (5 * (N : ℝ)) ≤ (N : ℝ) / (5 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (N : ℝ) / (5 * (N : ℝ)) = 1 / 5 := by field_simp [hNpos.ne']
      linarith
  have hb_mem : b ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10) := by
    dsimp only [b]; constructor
    · have : 0 ≤ ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) := by positivity
      linarith
    · have h1 : ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) ≤ (N : ℝ) / (5 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hk1_le (by positivity)
      have h2 : (N : ℝ) / (5 * (N : ℝ)) = 1 / 5 := by field_simp [hNpos.ne']
      linarith
  -- Integrability of each summand on `UnitAddCircle × T2`.
  have hcont_test (i : Fin 3) : Continuous (fun q : T2 × UnitAddCircle =>
      (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q)) ^ 2) := by
    have hce : Continuous (fun p : (T2 × UnitAddCircle) × ℝ =>
        lineVal L H r s f₁ f₂ f₃ i p.1 p.2 - triVal L H r f₁ f₂ f₃ i p.1) :=
      (lineVal_continuous r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).sub
        ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst)
    have heq : ∀ q : T2 × UnitAddCircle,
        ∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) =
        ∫ u in a..b, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) := fun q => by
      rw [hsub_eq, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    simp_rw [heq]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hce a b).pow 2
  have hint_phi (i : Fin 3) : Integrable (fun φ : UnitAddCircle =>
      ∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ))) ^ 2)
      MeasureTheory.volume := by
    have hprod : Integrable (fun q : UnitAddCircle × T2 =>
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i (q.2, q.1) u - triVal L H r f₁ f₂ f₃ i (q.2, q.1))) ^ 2)
        ((MeasureTheory.volume : Measure UnitAddCircle).prod MeasureTheory.volume) :=
      ((hcont_test i).comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hprod.integral_prod_left
  have hint_x (i : Fin 3) (φ : UnitAddCircle) : Integrable (fun x : T2 =>
      (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i (x, φ) u - triVal L H r f₁ f₂ f₃ i (x, φ))) ^ 2)
      MeasureTheory.volume :=
    ((hcont_test i).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit_int :
      ∫ φ : UnitAddCircle, ∫ x : T2,
        ((∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2 +
         (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2 +
         (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2) =
      (∫ φ : UnitAddCircle, ∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2) +
      (∫ φ : UnitAddCircle, ∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2) +
      (∫ φ : UnitAddCircle, ∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2) := by
    have hinner : ∀ φ : UnitAddCircle,
        ∫ x : T2,
          ((∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2 +
           (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2 +
           (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2) =
        (∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2) +
        (∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2) +
        (∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2) := fun φ => by
      have hx01 : Integrable (fun x : T2 =>
          (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2 +
          (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2)
          MeasureTheory.volume := (hint_x 0 φ).add (hint_x 1 φ)
      rw [integral_add hx01 (hint_x 2 φ), integral_add (hint_x 0 φ) (hint_x 1 φ)]
    simp_rw [hinner]
    have hphi01 : Integrable (fun φ : UnitAddCircle =>
        (∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2) +
        (∫ x : T2, (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2))
        MeasureTheory.volume := (hint_phi 0).add (hint_phi 1)
    rw [integral_add hphi01 (hint_phi 2), integral_add (hint_phi 0) (hint_phi 1)]
  rw [hsplit_int]
  -- Vertex 1 (`i = 0`).
  have hb0 : ∫ φ : UnitAddCircle, ∫ x : T2,
      (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2 ≤
      162 * specU L 1 r f₁ := by
    have hrew : (fun φ : UnitAddCircle => ∫ x : T2,
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H r f₁ f₂ f₃ 0 (x, φ))) ^ 2) =
      fun φ => ∫ x : T2, (∫ u in Set.Icc a b,
        (gaussAvg L (1 * s) f₁ (shiftL L ((u * 1 * r : ℝ) • (Complex.I * uVec φ)) x) -
         gaussAvg L (1 * r) f₁ x)) ^ 2 := by
      ext φ; congr 1; ext x; congr 1; rw [hsub_eq]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      dsimp only [lineVal, triVal]
      rw [one_mul, one_mul, Complex.real_smul]
      congr 3; push_cast; ring
    rw [hrew, integral_uVec_eq_intervalIntegral (fun z : ℂ => ∫ x : T2, (∫ u in Set.Icc a b,
      (gaussAvg L (1 * s) f₁ (shiftL L ((u * 1 * r : ℝ) • (Complex.I * z)) x) -
       gaussAvg L (1 * r) f₁ x)) ^ 2)]
    exact interval_test_L2_le_U hL zero_lt_one hs hsr hab ha_mem hb_mem hf₁ hf₁01
  -- Vertex 2 (`i = 1`).
  have hb1 : ∫ φ : UnitAddCircle, ∫ x : T2,
      (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2 ≤
      162 * specU L 1 r f₂ := by
    have hrew : (fun φ : UnitAddCircle => ∫ x : T2,
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u - triVal L H r f₁ f₂ f₃ 1 (x, φ))) ^ 2) =
      fun φ => ∫ x : T2, (∫ u in Set.Icc a b,
        (gaussAvg L (1 * s) f₂ (shiftL L ((u * 1 * r : ℝ) • (Complex.I * uVec φ) + uVec φ) x) -
         gaussAvg L (1 * r) f₂ (shiftL L (uVec φ) x))) ^ 2 := by
      ext φ; congr 1; ext x; congr 1; rw [hsub_eq]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      dsimp only [lineVal, triVal]
      rw [one_mul, one_mul, Complex.real_smul]
      congr 3; push_cast; ring
    rw [hrew, integral_uVec_eq_intervalIntegral (fun z : ℂ => ∫ x : T2, (∫ u in Set.Icc a b,
      (gaussAvg L (1 * s) f₂ (shiftL L ((u * 1 * r : ℝ) • (Complex.I * z) + z) x) -
       gaussAvg L (1 * r) f₂ (shiftL L z x))) ^ 2)]
    exact interval_test_L2_le_U_shifted hL zero_lt_one hs hsr hab ha_mem hb_mem dir hf₂ hf₂01
  -- Vertex 3 (`i = 2`): shift `φ ↦ φ + rotOff (-(π/2))` so `I * uVec (φ - π/2) = uVec φ`.
  have hb2 : ∫ φ : UnitAddCircle, ∫ x : T2,
      (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2 ≤
      162 * specU L H r f₃ := by
    have hrot_neg_pi2 : ∀ z : ℂ, rot (-(Real.pi / 2)) z = (-Complex.I) * z := fun z => by
      unfold rot
      rw [mul_comm Complex.I, Complex.ofReal_neg, Complex.exp_mul_I]
      simp
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun φ : UnitAddCircle => ∫ x : T2,
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ^ 2)
      (rotOff (-(Real.pi / 2)))]
    have hrew : (fun φ : UnitAddCircle => ∫ x : T2,
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ + rotOff (-(Real.pi / 2))) u -
          triVal L H r f₁ f₂ f₃ 2 (x, φ + rotOff (-(Real.pi / 2))))) ^ 2) =
      fun φ => ∫ x : T2, (∫ u in Set.Icc a b,
        (gaussAvg L (H * s) f₃ (shiftL L ((u * H * r : ℝ) • (Complex.I * uVec φ) + (H : ℂ) * uVec φ) x) -
         gaussAvg L (H * r) f₃ (shiftL L ((H : ℂ) * uVec φ) x))) ^ 2 := by
      ext φ; congr 1; ext x; congr 1; rw [hsub_eq]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      dsimp only [lineVal, triVal]
      rw [uVec_add_rotOff, hrot_neg_pi2, Complex.real_smul]
      have harg1 : Complex.I * (H : ℂ) * (-Complex.I * uVec φ) +
          (r * u : ℂ) * (Complex.I * (H : ℂ)) * Complex.I * (-Complex.I * uVec φ) =
          ((u * H * r : ℝ) : ℂ) * (Complex.I * uVec φ) + (H : ℂ) * uVec φ := by
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        calc Complex.I * (H : ℂ) * (-Complex.I * uVec φ) +
              (r : ℂ) * (u : ℂ) * (Complex.I * (H : ℂ)) * Complex.I * (-Complex.I * uVec φ)
            = -(Complex.I * Complex.I) * ((H : ℂ) * uVec φ) +
              -(Complex.I * Complex.I) * ((u : ℂ) * (H : ℂ) * (r : ℂ) * (Complex.I * uVec φ)) := by ring
          _ = (u : ℂ) * (H : ℂ) * (r : ℂ) * (Complex.I * uVec φ) + (H : ℂ) * uVec φ := by rw [hII]; ring
      have harg2 : Complex.I * (H : ℂ) * (-Complex.I * uVec φ) = (H : ℂ) * uVec φ := by
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc Complex.I * (H : ℂ) * (-Complex.I * uVec φ)
            = -(Complex.I * Complex.I) * ((H : ℂ) * uVec φ) := by ring
          _ = (H : ℂ) * uVec φ := by rw [hII]; ring
      rw [harg1, harg2]
    rw [hrew, integral_uVec_eq_intervalIntegral (fun z : ℂ => ∫ x : T2, (∫ u in Set.Icc a b,
      (gaussAvg L (H * s) f₃ (shiftL L ((u * H * r : ℝ) • (Complex.I * z) + (H : ℂ) * z) x) -
       gaussAvg L (H * r) f₃ (shiftL L ((H : ℂ) * z) x))) ^ 2)]
    exact interval_test_L2_le_U_shifted hL hHpos hs hsr hab ha_mem hb_mem
      (fun θ => (H : ℂ) * dir θ) hf₃ hf₃01
  linarith

/-- Discrepancy `L²` bound between linearized line samples `lineVal` and genuine triangle-motion
samples `triVal s ∘ motionStep`. -/
lemma lineVal_sub_motion_L2_le {L H r s : ℝ} (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    (hrH : r ≤ H ^ (-(1 : ℝ) / 5)) (hrsH : r / s ≤ H ^ ((1 : ℝ) / 10))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {p : ℝ × ℝ} (hp : p ∈ domainD) (φ : UnitAddCircle) :
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) p.1 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2) +
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) p.2 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2) +
    (∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) (p.2 - p.1) - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) ≤
      4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 *
        (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  set u := p.1
  set v := p.2
  set w := v - u
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have hw_sq : w ^ 2 ≤ 1 := by nlinarith [sq_abs w, abs_nonneg w]
  have hZnorm : ‖Complex.I * (H : ℂ)‖ = H := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
  obtain ⟨hd0, hd1, hd2⟩ := motion_discrepancy_bounds (r := r) (u := u) (v := v) (H := H)
    hr.le (x := (0 : ℂ)) (t := uVec φ) (Z := Complex.I * (H : ℂ)) (uVec_norm φ) hZnorm
  have hη_pos : 0 < H ^ (-(1 : ℝ) / 10) := Real.rpow_pos_of_pos hHpos _
  have hr2s : r ^ 2 / s ≤ H ^ (-(1 : ℝ) / 10) := by
    have hprod : r * (r / s) ≤ H ^ (-(1 : ℝ) / 5) * H ^ ((1 : ℝ) / 10) :=
      mul_le_mul hrH hrsH (by positivity) (by positivity)
    have hrpow : H ^ (-(1 : ℝ) / 5) * H ^ ((1 : ℝ) / 10) = H ^ (-(1 : ℝ) / 10) := by
      rw [← Real.rpow_add hHpos]; congr 1; norm_num
    rw [show r ^ 2 / s = r * (r / s) by ring]
    exact hprod.trans_eq hrpow
  have hrsH_div : r / (H * s) ≤ H ^ (-(1 : ℝ) / 10) := by
    have h1 : r / (H * s) = (r / s) * H ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; field_simp [hHpos.ne', hs.ne']
    rw [h1]
    have h2 : (r / s) * H ^ (-(1 : ℝ)) ≤ H ^ ((1 : ℝ) / 10) * H ^ (-(1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hrsH (Real.rpow_nonneg hHpos.le _)
    have h3 : H ^ ((1 : ℝ) / 10) * H ^ (-(1 : ℝ)) = H ^ (-(9 : ℝ) / 10) := by
      rw [← Real.rpow_add hHpos]; congr 1; norm_num
    have h4 : H ^ (-(9 : ℝ) / 10) ≤ H ^ (-(1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    linarith
  -- Vertex 1.
  have h0 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 ≤
      4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 * specE L 1 H r s f₁ := by
    set δ₀ : ℂ := motionX r u w 0 (uVec φ) - (0 + (r * u : ℂ) * Complex.I * uVec φ)
    have hrew : (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2) =
        fun x => (gaussAvg L (1 * s) f₁ (shiftL L δ₀ (shiftL L ((r * u : ℂ) * Complex.I * uVec φ) x)) -
          gaussAvg L (1 * s) f₁ (shiftL L ((r * u : ℂ) * Complex.I * uVec φ) x)) ^ 2 := by
      ext x
      have harg : shiftL L δ₀ (shiftL L ((r * u : ℂ) * Complex.I * uVec φ) x) =
          shiftL L ((r * u : ℂ) * Complex.I * rot (r * w / 2) (uVec φ)) x := by
        rw [← shiftL_add]; congr 1; dsimp only [δ₀, motionX]; ring
      rw [harg, one_mul]; dsimp only [lineVal, triVal, motionStep, u, w]; ring
    rw [hrew, integral_shiftL L ((r * u : ℂ) * Complex.I * uVec φ)
      (fun y => (gaussAvg L (1 * s) f₁ (shiftL L δ₀ y) - gaussAvg L (1 * s) f₁ y) ^ 2)]
    have hδ0 : ‖δ₀‖ ≤ r ^ 2 := by
      calc ‖δ₀‖ ≤ r ^ 2 * |u| * |w| / 2 := hd0
        _ ≤ r ^ 2 * 1 * 1 / 2 := by
          have : |u| * |w| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg w]
          nlinarith [sq_nonneg r]
        _ ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hdiv : (‖δ₀‖ / (1 * s)) ^ 2 ≤ 4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 := by
      have h1 : ‖δ₀‖ / (1 * s) ≤ H ^ (-(1 : ℝ) / 10) := by
        rw [one_mul]; exact (div_le_div_of_nonneg_right hδ0 hs.le).trans hr2s
      have h2 : (‖δ₀‖ / (1 * s)) ^ 2 ≤ (H ^ (-(1 : ℝ) / 10)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg (H ^ (-(1 : ℝ) / 10))]
    exact (gaussAvg_shift_L2_le_E_general (L := L) zero_lt_one hH hs hsr δ₀ hf₁ hf₁01).trans
      (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
  -- Vertex 2.
  have h1 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) v - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2 ≤
      4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 * specE L 1 H r s f₂ := by
    set δ₁ : ℂ := (motionX r u w 0 (uVec φ) + motionT r w (uVec φ)) -
      (0 + uVec φ + (r * v : ℂ) * Complex.I * uVec φ)
    have hrew : (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) v - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2) =
        fun x => (gaussAvg L (1 * s) f₂ (shiftL L δ₁ (shiftL L (uVec φ + (r * v : ℂ) * Complex.I * uVec φ) x)) -
          gaussAvg L (1 * s) f₂ (shiftL L (uVec φ + (r * v : ℂ) * Complex.I * uVec φ) x)) ^ 2 := by
      ext x
      have harg : shiftL L δ₁ (shiftL L (uVec φ + (r * v : ℂ) * Complex.I * uVec φ) x) =
          shiftL L (uVec (φ + rotOff (r * w))) (shiftL L ((r * u : ℂ) * Complex.I * rot (r * w / 2) (uVec φ)) x) := by
        rw [← shiftL_add, ← shiftL_add, uVec_add_rotOff]; congr 1
        dsimp only [δ₁, motionX, motionT]; ring
      rw [harg, one_mul]; dsimp only [lineVal, triVal, motionStep, u, v, w]; ring
    rw [hrew, integral_shiftL L (uVec φ + (r * v : ℂ) * Complex.I * uVec φ)
      (fun y => (gaussAvg L (1 * s) f₂ (shiftL L δ₁ y) - gaussAvg L (1 * s) f₂ y) ^ 2)]
    have hδ1 : ‖δ₁‖ ≤ r ^ 2 := by
      have : |u| * |w| / 2 + w ^ 2 / 2 ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg w]
      calc ‖δ₁‖ ≤ r ^ 2 * (|u| * |w| / 2 + w ^ 2 / 2) := hd1
        _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg r)
        _ = r ^ 2 := mul_one _
    have hdiv : (‖δ₁‖ / (1 * s)) ^ 2 ≤ 4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 := by
      have h1 : ‖δ₁‖ / (1 * s) ≤ H ^ (-(1 : ℝ) / 10) := by
        rw [one_mul]; exact (div_le_div_of_nonneg_right hδ1 hs.le).trans hr2s
      have h2 : (‖δ₁‖ / (1 * s)) ^ 2 ≤ (H ^ (-(1 : ℝ) / 10)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg (H ^ (-(1 : ℝ) / 10))]
    exact (gaussAvg_shift_L2_le_E_general (L := L) zero_lt_one hH hs hsr δ₁ hf₂ hf₂01).trans
      (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
  -- Vertex 3.
  have h2 : ∫ x : T2, (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) w - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2 ≤
      4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 * specE L H H r s f₃ := by
    set ZH : ℂ := Complex.I * (H : ℂ)
    set δ₂ : ℂ := (motionX r u w 0 (uVec φ) + ZH * motionT r w (uVec φ)) -
      (0 + ZH * uVec φ + (r * w : ℂ) * ZH * Complex.I * uVec φ)
    have hrew : (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) w - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) =
        fun x => (gaussAvg L (H * s) f₃ (shiftL L δ₂ (shiftL L (ZH * uVec φ + (r * w : ℂ) * ZH * Complex.I * uVec φ) x)) -
          gaussAvg L (H * s) f₃ (shiftL L (ZH * uVec φ + (r * w : ℂ) * ZH * Complex.I * uVec φ) x)) ^ 2 := by
      ext x
      have harg : shiftL L δ₂ (shiftL L (ZH * uVec φ + (r * w : ℂ) * ZH * Complex.I * uVec φ) x) =
          shiftL L (ZH * uVec (φ + rotOff (r * w))) (shiftL L ((r * u : ℂ) * Complex.I * rot (r * w / 2) (uVec φ)) x) := by
        rw [← shiftL_add, ← shiftL_add, uVec_add_rotOff]; congr 1
        dsimp only [δ₂, ZH, motionX, motionT]; ring
      rw [harg]; dsimp only [lineVal, triVal, motionStep, ZH, u, w]; ring
    rw [hrew, integral_shiftL L (ZH * uVec φ + (r * w : ℂ) * ZH * Complex.I * uVec φ)
      (fun y => (gaussAvg L (H * s) f₃ (shiftL L δ₂ y) - gaussAvg L (H * s) f₃ y) ^ 2)]
    have hδ2 : ‖δ₂‖ ≤ r + H * r ^ 2 := by
      calc ‖δ₂‖ ≤ r * |u| + H * r ^ 2 * w ^ 2 / 2 := hd2
        _ ≤ r * 1 + H * r ^ 2 * 1 / 2 := by
          have h1 : r * |u| ≤ r * 1 := mul_le_mul_of_nonneg_left hu_abs hr.le
          have h2 : H * r ^ 2 * w ^ 2 / 2 ≤ H * r ^ 2 * 1 / 2 := by
            have : 0 ≤ H * r ^ 2 := by positivity
            nlinarith
          linarith
        _ ≤ r + H * r ^ 2 := by nlinarith [mul_nonneg hHpos.le (sq_nonneg r)]
    have hdiv : (‖δ₂‖ / (H * s)) ^ 2 ≤ 4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 := by
      have h1 : ‖δ₂‖ / (H * s) ≤ 2 * H ^ (-(1 : ℝ) / 10) := by
        have hle := div_le_div_of_nonneg_right hδ2 (mul_pos hHpos hs).le
        have hsp : (r + H * r ^ 2) / (H * s) = r / (H * s) + r ^ 2 / s := by
          field_simp [hHpos.ne', hs.ne']
        linarith
      calc (‖δ₂‖ / (H * s)) ^ 2 ≤ (2 * H ^ (-(1 : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (H ^ (-(1 : ℝ) / 10)) ^ 2 := by ring
    exact (gaussAvg_shift_L2_le_E_general (L := L) hHpos hH hs hsr δ₂ hf₃ hf₃01).trans
      (mul_le_mul_of_nonneg_right hdiv (specE_nonneg _ _ _ _ _ _))
  linarith

/-- `L²` bound on `triVal s ∘ motionStep - triVal r` controlled by `54 * E`. -/
lemma triVal_s_motion_sub_r_L2_le {L H r s : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {p : ℝ × ℝ} (hp : p ∈ domainD) (φ : UnitAddCircle) :
    (∫ x : T2, (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2) +
    (∫ x : T2, (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) +
    (∫ x : T2, (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) ≤
      54 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hu : |p.1| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hw : |p.2 - p.1| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  set dx : ℂ := (r * p.1 : ℂ) * Complex.I * rot (r * (p.2 - p.1) / 2) (uVec φ)
  set dt : ℂ := rot (r * (p.2 - p.1)) (uVec φ) - uVec φ
  have hdx_norm : ‖dx‖ ≤ (1 / 10) * r := by
    dsimp only [dx, rot]
    rw [show (r * p.1 : ℂ) = ((r * p.1 : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, uVec_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    nlinarith
  have hdt_norm : ‖dt‖ ≤ (1 / 10) * r := by
    dsimp only [dt, rot]
    rw [show Complex.exp (Complex.I * ↑(r * (p.2 - p.1))) * uVec φ - uVec φ =
        (Complex.exp (Complex.I * ↑(r * (p.2 - p.1))) - 1) * uVec φ by ring,
      norm_mul, uVec_norm, mul_one]
    have h1 := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le (r * (p.2 - p.1))
    rw [abs_mul, abs_of_pos hr] at h1
    nlinarith
  have h0 : ∫ x : T2, (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 ≤
      54 * specE L 1 H r s f₁ := by
    have h := gaussAvg_shift_sub_r_L2_le_E hL zero_lt_one hH hs hsr 0 dx (by linarith) hf₁ hf₁01
    simpa [triVal, motionStep, dx, one_mul, zero_add, shiftL_zero] using h
  have h1 : ∫ x : T2, (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 ≤
      54 * specE L 1 H r s f₂ := by
    have hδ1 : ‖dx + dt‖ ≤ 1 * 1 * r := (norm_add_le dx dt).trans (by linarith)
    have h := gaussAvg_shift_sub_r_L2_le_E hL zero_lt_one hH hs hsr (uVec φ) (dx + dt) hδ1 hf₂ hf₂01
    have heq : (fun x : T2 => (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) =
        fun x => (gaussAvg L (1 * s) f₂ (shiftL L (uVec φ + (dx + dt)) x) - gaussAvg L (1 * r) f₂ (shiftL L (uVec φ) x)) ^ 2 := by
      ext x; dsimp only [triVal, motionStep]; rw [← shiftL_add, uVec_add_rotOff, one_mul, one_mul]
      congr 4; dsimp only [dx, dt]; ring
    rw [heq]; exact h
  have h2 : ∫ x : T2, (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2 ≤
      54 * specE L H H r s f₃ := by
    set ZH : ℂ := Complex.I * (H : ℂ)
    have hZH : ‖ZH‖ = H := by
      dsimp only [ZH]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
    have hδ2 : ‖dx + ZH * dt‖ ≤ 1 * H * r := by
      calc ‖dx + ZH * dt‖ ≤ ‖dx‖ + ‖ZH‖ * ‖dt‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ (1 / 10) * r + H * ((1 / 10) * r) := add_le_add hdx_norm (by rw [hZH]; exact mul_le_mul_of_nonneg_left hdt_norm hHpos.le)
        _ ≤ 1 * H * r := by nlinarith
    have h := gaussAvg_shift_sub_r_L2_le_E hL hHpos hH hs hsr (ZH * uVec φ) (dx + ZH * dt) hδ2 hf₃ hf₃01
    have heq : (fun x : T2 => (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) =
        fun x => (gaussAvg L (H * s) f₃ (shiftL L (ZH * uVec φ + (dx + ZH * dt)) x) - gaussAvg L (H * r) f₃ (shiftL L (ZH * uVec φ) x)) ^ 2 := by
      ext x; dsimp only [triVal, motionStep]; rw [← shiftL_add, uVec_add_rotOff]
      congr 4; dsimp only [dx, dt, ZH]; ring
    rw [heq]; exact h
  linarith

/-- Pointwise algebraic Taylor-remainder comparison between two points `A, B ∈ [0, 1]³` relative
to base point `a ∈ [0, 1]³`, with AM-GM parameter `η > 0`. -/
lemma smoothArcL_line_sub_mot_pt {ε η A₀ A₁ A₂ B₀ B₁ B₂ a₀ a₁ a₂ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hA₀ : A₀ ∈ Set.Icc 0 1) (hA₁ : A₁ ∈ Set.Icc 0 1) (hA₂ : A₂ ∈ Set.Icc 0 1)
    (hB₀ : B₀ ∈ Set.Icc 0 1) (hB₁ : B₁ ∈ Set.Icc 0 1) (hB₂ : B₂ ∈ Set.Icc 0 1)
    (ha₀ : a₀ ∈ Set.Icc 0 1) (ha₁ : a₁ ∈ Set.Icc 0 1) (ha₂ : a₂ ∈ Set.Icc 0 1) :
    |(smoothArcL ε A₀ A₁ A₂ - smoothArcL ε a₀ a₁ a₂ -
        d1SmoothArcL ε a₀ a₁ a₂ * (A₀ - a₀) - d2SmoothArcL ε a₀ a₁ a₂ * (A₁ - a₁) -
        d3SmoothArcL ε a₀ a₁ a₂ * (A₂ - a₂)) -
     (smoothArcL ε B₀ B₁ B₂ - smoothArcL ε a₀ a₁ a₂ -
        d1SmoothArcL ε a₀ a₁ a₂ * (B₀ - a₀) - d2SmoothArcL ε a₀ a₁ a₂ * (B₁ - a₁) -
        d3SmoothArcL ε a₀ a₁ a₂ * (B₂ - a₂))| ≤
      (3 * lipConst1 ε + (3 / 2 : ℝ) * lipConst1 ε * η⁻¹) *
        ((A₀ - B₀) ^ 2 + (A₁ - B₁) ^ 2 + (A₂ - B₂) ^ 2) +
      ((3 / 2 : ℝ) * lipConst1 ε * η) *
        ((B₀ - a₀) ^ 2 + (B₁ - a₁) ^ 2 + (B₂ - a₂) ^ 2) := by
  have hε_pos : 0 < ε := hε.1
  have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hL1_nn : 0 ≤ lipConst1 ε := by unfold lipConst1; positivity
  have halg : (smoothArcL ε A₀ A₁ A₂ - smoothArcL ε a₀ a₁ a₂ -
        d1SmoothArcL ε a₀ a₁ a₂ * (A₀ - a₀) - d2SmoothArcL ε a₀ a₁ a₂ * (A₁ - a₁) -
        d3SmoothArcL ε a₀ a₁ a₂ * (A₂ - a₂)) -
     (smoothArcL ε B₀ B₁ B₂ - smoothArcL ε a₀ a₁ a₂ -
        d1SmoothArcL ε a₀ a₁ a₂ * (B₀ - a₀) - d2SmoothArcL ε a₀ a₁ a₂ * (B₁ - a₁) -
        d3SmoothArcL ε a₀ a₁ a₂ * (B₂ - a₂)) =
      (smoothArcL ε A₀ A₁ A₂ - smoothArcL ε B₀ B₁ B₂ -
        (d1SmoothArcL ε B₀ B₁ B₂ * (A₀ - B₀) + d2SmoothArcL ε B₀ B₁ B₂ * (A₁ - B₁) +
         d3SmoothArcL ε B₀ B₁ B₂ * (A₂ - B₂))) +
      ((d1SmoothArcL ε B₀ B₁ B₂ - d1SmoothArcL ε a₀ a₁ a₂) * (A₀ - B₀) +
       (d2SmoothArcL ε B₀ B₁ B₂ - d2SmoothArcL ε a₀ a₁ a₂) * (A₁ - B₁) +
       (d3SmoothArcL ε B₀ B₁ B₂ - d3SmoothArcL ε a₀ a₁ a₂) * (A₂ - B₂)) := by ring
  have htay := smoothArcL_second_order_taylor hε hB₀ hB₁ hB₂ hA₀ hA₁ hA₂
  have hl1 := d1SmoothArcL_lipschitz hε ha₀ ha₁ ha₂ hB₀ hB₁ hB₂
  have hl2 := d2SmoothArcL_lipschitz hε ha₀ ha₁ ha₂ hB₀ hB₁ hB₂
  have hl3 := d3SmoothArcL_lipschitz hε ha₀ ha₁ ha₂ hB₀ hB₁ hB₂
  set X := |B₀ - a₀| + |B₁ - a₁| + |B₂ - a₂|
  set Y := |A₀ - B₀| + |A₁ - B₁| + |A₂ - B₂|
  have hcross : |(d1SmoothArcL ε B₀ B₁ B₂ - d1SmoothArcL ε a₀ a₁ a₂) * (A₀ - B₀) +
      (d2SmoothArcL ε B₀ B₁ B₂ - d2SmoothArcL ε a₀ a₁ a₂) * (A₁ - B₁) +
      (d3SmoothArcL ε B₀ B₁ B₂ - d3SmoothArcL ε a₀ a₁ a₂) * (A₂ - B₂)| ≤
      lipConst1 ε * (X * Y) := by
    have ha1 := abs_add_le
      ((d1SmoothArcL ε B₀ B₁ B₂ - d1SmoothArcL ε a₀ a₁ a₂) * (A₀ - B₀) +
       (d2SmoothArcL ε B₀ B₁ B₂ - d2SmoothArcL ε a₀ a₁ a₂) * (A₁ - B₁))
      ((d3SmoothArcL ε B₀ B₁ B₂ - d3SmoothArcL ε a₀ a₁ a₂) * (A₂ - B₂))
    have ha2 := abs_add_le
      ((d1SmoothArcL ε B₀ B₁ B₂ - d1SmoothArcL ε a₀ a₁ a₂) * (A₀ - B₀))
      ((d2SmoothArcL ε B₀ B₁ B₂ - d2SmoothArcL ε a₀ a₁ a₂) * (A₁ - B₁))
    rw [abs_mul] at ha1
    rw [abs_mul, abs_mul] at ha2
    have hm1 := mul_le_mul_of_nonneg_right hl1 (abs_nonneg (A₀ - B₀))
    have hm2 := mul_le_mul_of_nonneg_right hl2 (abs_nonneg (A₁ - B₁))
    have hm3 := mul_le_mul_of_nonneg_right hl3 (abs_nonneg (A₂ - B₂))
    dsimp only [X, Y]; linarith
  have hamgm : X * Y ≤ (1 / 2 : ℝ) * (η * X ^ 2 + η⁻¹ * Y ^ 2) := by
    have hsq : 0 ≤ (η * X - Y) ^ 2 := sq_nonneg _
    have h1 : 2 * η * (X * Y) ≤ η ^ 2 * X ^ 2 + Y ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
    have hcancel : η⁻¹ * (2 * η * (X * Y)) = 2 * (X * Y) := by field_simp [hη.ne']
    have hcancel2 : η⁻¹ * (η ^ 2 * X ^ 2 + Y ^ 2) = η * X ^ 2 + η⁻¹ * Y ^ 2 := by field_simp [hη.ne']
    linarith
  have hsum3_sq : ∀ x y z : ℝ, (|x| + |y| + |z|) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|y| - |z|), sq_nonneg (|z| - |x|),
      sq_abs x, sq_abs y, sq_abs z]
  have hX2 : X ^ 2 ≤ 3 * ((B₀ - a₀) ^ 2 + (B₁ - a₁) ^ 2 + (B₂ - a₂) ^ 2) :=
    hsum3_sq (B₀ - a₀) (B₁ - a₁) (B₂ - a₂)
  have hY2 : Y ^ 2 ≤ 3 * ((A₀ - B₀) ^ 2 + (A₁ - B₁) ^ 2 + (A₂ - B₂) ^ 2) :=
    hsum3_sq (A₀ - B₀) (A₁ - B₁) (A₂ - B₂)
  have hcomb : X * Y ≤ (3 / 2 : ℝ) * η * ((B₀ - a₀) ^ 2 + (B₁ - a₁) ^ 2 + (B₂ - a₂) ^ 2) +
      (3 / 2 : ℝ) * η⁻¹ * ((A₀ - B₀) ^ 2 + (A₁ - B₁) ^ 2 + (A₂ - B₂) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hX2 hη.le
    have h2 := mul_le_mul_of_nonneg_left hY2 (inv_nonneg.mpr hη.le)
    linarith
  have hcross2 := hcross.trans (mul_le_mul_of_nonneg_left hcomb hL1_nn)
  rw [halg]
  have htri := (abs_add_le _ _).trans (add_le_add htay hcross2)
  linarith

/-- Generic continuity composition helpers (prevent higher-order unfolding in `isDefEq`). -/
lemma continuous_comp1 {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : β → γ} (hF : Continuous F) {g : α → β} (hg : Continuous g) :
    Continuous (fun a => F (g a)) :=
  hF.comp hg

lemma continuous_comp2 {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {F : β → γ → δ}
    (hF : Continuous (fun p : β × γ => F p.1 p.2)) {g : α → β} {h : α → γ}
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun a => F (g a) (h a)) :=
  hF.comp (hg.prodMk hh)

lemma continuous_comp3 {α : Type*} [TopologicalSpace α] {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun t : ℝ × ℝ × ℝ => F t.1 t.2.1 t.2.2))
    {a b c : α → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => F (a x) (b x) (c x)) :=
  hF.comp (ha.prodMk (hb.prodMk hc))

/-- Composition helper for `lineVal_continuous` (avoids `Function.comp` unfolding). -/
lemma lineVal_continuous_apply {L H : ℝ} (r : ℝ) {s : ℝ} (hL : 0 < L) (hH : 0 < H) (hs : 0 < s)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    (i : Fin 3) {α : Type*} [TopologicalSpace α]
    {gq : α → T2 × UnitAddCircle} {gu : α → ℝ} (hgq : Continuous gq) (hgu : Continuous gu) :
    Continuous (fun a : α => lineVal L H r s f₁ f₂ f₃ i (gq a) (gu a)) :=
  continuous_comp2 (lineVal_continuous r hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i) hgq hgu

/-- Smoothed `arcL` triangle average at scale `σ` (`Ψ_ε(σ)`). -/
def psiSmooth (L H σ ε : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    smoothArcL ε (triVal L H σ f₁ f₂ f₃ 0 (x, φ))
      (triVal L H σ f₁ f₂ f₃ 1 (x, φ)) (triVal L H σ f₁ f₂ f₃ 2 (x, φ))

/-- Linearized Taylor remainder of `smoothArcL ε` at `(q, p)`. -/
def remLine (L H r s ε : ℝ) (f₁ f₂ f₃ : T2 → ℝ) (q : T2 × UnitAddCircle) (p : ℝ × ℝ) : ℝ :=
  smoothArcL ε (lineVal L H r s f₁ f₂ f₃ 0 q p.1)
               (lineVal L H r s f₁ f₂ f₃ 1 q p.2)
               (lineVal L H r s f₁ f₂ f₃ 2 q (p.2 - p.1)) -
  smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) -
  d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (lineVal L H r s f₁ f₂ f₃ 0 q p.1 - triVal L H r f₁ f₂ f₃ 0 q) -
  d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (lineVal L H r s f₁ f₂ f₃ 1 q p.2 - triVal L H r f₁ f₂ f₃ 1 q) -
  d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (lineVal L H r s f₁ f₂ f₃ 2 q (p.2 - p.1) - triVal L H r f₁ f₂ f₃ 2 q)

/-- Genuine triangle-motion Taylor remainder of `smoothArcL ε` at `(q, p)`. -/
def remMot (L H r s ε : ℝ) (f₁ f₂ f₃ : T2 → ℝ) (q : T2 × UnitAddCircle) (p : ℝ × ℝ) : ℝ :=
  smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p q))
               (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p q))
               (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p q)) -
  smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) -
  d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 0 q) -
  d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 1 q) -
  d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
    (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 2 q)

lemma remLine_continuous {L H r s ε : ℝ} (hL : 0 < L) (hH : 0 < H) (hs : 0 < s) (hr : 0 < r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => remLine L H r s ε f₁ f₂ f₃ w.1 w.2) := by
  have hA0 : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => lineVal L H r s f₁ f₂ f₃ 0 w.1 w.2.1) :=
    lineVal_continuous_apply r hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 continuous_fst (continuous_fst.comp continuous_snd)
  have hA1 : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => lineVal L H r s f₁ f₂ f₃ 1 w.1 w.2.2) :=
    lineVal_continuous_apply r hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 continuous_fst (continuous_snd.comp continuous_snd)
  have hA2 : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => lineVal L H r s f₁ f₂ f₃ 2 w.1 (w.2.2 - w.2.1)) :=
    lineVal_continuous_apply r hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 continuous_fst
      ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd))
  have htv (i : Fin 3) : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => triVal L H r f₁ f₂ f₃ i w.1) :=
    (triVal_continuous hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst
  have ha3 : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
      (triVal L H r f₁ f₂ f₃ 0 w.1, (triVal L H r f₁ f₂ f₃ 1 w.1, triVal L H r f₁ f₂ f₃ 2 w.1))) :=
    (htv 0).prodMk ((htv 1).prodMk (htv 2))
  unfold remLine
  exact (((((smoothArcL_continuous ε).comp (hA0.prodMk (hA1.prodMk hA2))).sub
    ((smoothArcL_continuous ε).comp ha3)).sub
    (((d1SmoothArcL_continuous ε).comp ha3).mul (hA0.sub (htv 0)))).sub
    (((d2SmoothArcL_continuous ε).comp ha3).mul (hA1.sub (htv 1)))).sub
    (((d3SmoothArcL_continuous ε).comp ha3).mul (hA2.sub (htv 2)))

lemma remMot_continuous {L H r s ε : ℝ} (hL : 0 < L) (hH : 0 < H) (hs : 0 < s) (hr : 0 < r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => remMot L H r s ε f₁ f₂ f₃ w.1 w.2) := by
  have hS : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => motionStep L r w.2 w.1) :=
    continuous_motionStep_uncurry L r
  have hB (i : Fin 3) : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => triVal L H s f₁ f₂ f₃ i (motionStep L r w.2 w.1)) :=
    (triVal_continuous hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp hS
  have htv (i : Fin 3) : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => triVal L H r f₁ f₂ f₃ i w.1) :=
    (triVal_continuous hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst
  have ha3 : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) =>
      (triVal L H r f₁ f₂ f₃ 0 w.1, (triVal L H r f₁ f₂ f₃ 1 w.1, triVal L H r f₁ f₂ f₃ 2 w.1))) :=
    (htv 0).prodMk ((htv 1).prodMk (htv 2))
  unfold remMot
  exact (((((smoothArcL_continuous ε).comp ((hB 0).prodMk ((hB 1).prodMk (hB 2)))).sub
    ((smoothArcL_continuous ε).comp ha3)).sub
    (((d1SmoothArcL_continuous ε).comp ha3).mul ((hB 0).sub (htv 0)))).sub
    (((d2SmoothArcL_continuous ε).comp ha3).mul ((hB 1).sub (htv 1)))).sub
    (((d3SmoothArcL_continuous ε).comp ha3).mul ((hB 2).sub (htv 2)))

/-- Pointwise-in-`(p, φ)` cost of replacing linearized line samples by genuine triangle-motion
samples inside the Taylor remainder of `smoothArcL ε`. -/
lemma line_to_motion_remainder_diff {L H r s ε : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    (hrH : r ≤ H ^ (-(1 : ℝ) / 5)) (hrsH : r / s ≤ H ^ ((1 : ℝ) / 10))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1)
    {p : ℝ × ℝ} (hp : p ∈ domainD) (φ : UnitAddCircle) :
    |∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)| ≤
      99 * lipConst1 ε * H ^ (-(1 : ℝ) / 10) *
        (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  set E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
  set η : ℝ := H ^ (-(1 : ℝ) / 10)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hHpos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hε_pos : 0 < ε := hε.1
  have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hL1_nn : 0 ≤ lipConst1 ε := by unfold lipConst1; positivity
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  let u0 : ℝ := p.1
  let u1 : ℝ := p.2
  let u2 : ℝ := p.2 - p.1
  have hpt : ∀ x : T2, |remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p| ≤
      (3 * lipConst1 ε + (3 / 2 : ℝ) * lipConst1 ε * η⁻¹) *
        ((lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 +
         (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2 +
         (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2 - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) +
      ((3 / 2 : ℝ) * lipConst1 ε * η) *
        ((triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
         (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
         (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) := fun x =>
    smoothArcL_line_sub_mot_pt hε hη_pos
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 (x, φ) u0)
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 (x, φ) u1)
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 (x, φ) u2)
      (triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
      (triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
      (triVal_mem_Icc (L := L) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 _)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 _)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 _)
  have hmap0 : Continuous (fun x : T2 => (x, φ)) := continuous_id.prodMk continuous_const
  have hR_c : Continuous (fun x : T2 => remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p) :=
    (continuous_comp2 (remLine_continuous hL hHpos hs hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01) hmap0 continuous_const).sub
      (continuous_comp2 (remMot_continuous hL hHpos hs hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01) hmap0 continuous_const)
  have hA0_c : Continuous (fun x : T2 => lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0) :=
    lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 hmap0 continuous_const
  have hA1_c : Continuous (fun x : T2 => lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1) :=
    lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 hmap0 continuous_const
  have hA2_c : Continuous (fun x : T2 => lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2) :=
    lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 hmap0 continuous_const
  have hB_c (i : Fin 3) : Continuous (fun x : T2 => triVal L H s f₁ f₂ f₃ i (motionStep L r p (x, φ))) :=
    continuous_comp1 (triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i)
      (continuous_comp1 (continuous_motionStep L r p) hmap0)
  have ha_c (i : Fin 3) : Continuous (fun x : T2 => triVal L H r f₁ f₂ f₃ i (x, φ)) :=
    continuous_comp1 (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i) hmap0
  have hiAB0 : Integrable (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2) MeasureTheory.volume :=
    ((hA0_c.sub (hB_c 0)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiAB1 : Integrable (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2) MeasureTheory.volume :=
    ((hA1_c.sub (hB_c 1)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiAB2 : Integrable (fun x : T2 => (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2 - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) MeasureTheory.volume :=
    ((hA2_c.sub (hB_c 2)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiBa (i : Fin 3) : Integrable (fun x : T2 => (triVal L H s f₁ f₂ f₃ i (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ i (x, φ)) ^ 2) MeasureTheory.volume :=
    (((hB_c i).sub (ha_c i)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAB01 : Integrable (fun x : T2 =>
      (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 +
      (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2) MeasureTheory.volume :=
    hiAB0.add hiAB1
  have hAB_sum : Integrable (fun x : T2 =>
      (lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 +
      (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2 +
      (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2 - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) MeasureTheory.volume :=
    hAB01.add hiAB2
  have hBa01 : Integrable (fun x : T2 =>
      (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
      (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2) MeasureTheory.volume :=
    (hiBa 0).add (hiBa 1)
  have hBa_sum : Integrable (fun x : T2 =>
      (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
      (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
      (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) MeasureTheory.volume :=
    hBa01.add (hiBa 2)
  have hL2_AB : ∫ x : T2,
      ((lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 +
       (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2 +
       (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2 - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) ≤
      4 * η ^ 2 * E := by
    rw [integral_add hAB01 hiAB2, integral_add hiAB0 hiAB1]
    exact lineVal_sub_motion_L2_le hH hs hsr hrH hrsH hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ
  have hL2_Ba : ∫ x : T2,
      ((triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
       (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
       (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2) ≤
      54 * E := by
    rw [integral_add hBa01 (hiBa 2), integral_add (hiBa 0) (hiBa 1)]
    exact triVal_s_motion_sub_r_L2_le hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ
  have hRHS_int : Integrable (fun x : T2 =>
      (3 * lipConst1 ε + (3 / 2 : ℝ) * lipConst1 ε * η⁻¹) *
        ((lineVal L H r s f₁ f₂ f₃ 0 (x, φ) u0 - triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ))) ^ 2 +
         (lineVal L H r s f₁ f₂ f₃ 1 (x, φ) u1 - triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ))) ^ 2 +
         (lineVal L H r s f₁ f₂ f₃ 2 (x, φ) u2 - triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ))) ^ 2) +
      ((3 / 2 : ℝ) * lipConst1 ε * η) *
        ((triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ)) ^ 2 +
         (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ)) ^ 2 +
         (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ)) ^ 2)) MeasureTheory.volume :=
    (hAB_sum.const_mul _).add (hBa_sum.const_mul _)
  have hmono := integral_mono
    (hR_c.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hRHS_int hpt
  rw [integral_add (hAB_sum.const_mul _) (hBa_sum.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hnorm_le : |∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)| ≤
      ∫ x : T2, |remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x : T2 => remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)
  have hc1_nn : 0 ≤ 3 * lipConst1 ε + (3 / 2 : ℝ) * lipConst1 ε * η⁻¹ := by positivity
  have hc2_nn : 0 ≤ (3 / 2 : ℝ) * lipConst1 ε * η := by positivity
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hη_inv : η⁻¹ * η ^ 2 = η := by field_simp [hη_pos.ne']
  calc |∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)|
      ≤ (3 * lipConst1 ε + (3 / 2 : ℝ) * lipConst1 ε * η⁻¹) * (4 * η ^ 2 * E) +
        ((3 / 2 : ℝ) * lipConst1 ε * η) * (54 * E) :=
        (hnorm_le.trans hmono).trans
          (add_le_add (mul_le_mul_of_nonneg_left hL2_AB hc1_nn)
            (mul_le_mul_of_nonneg_left hL2_Ba hc2_nn))
    _ = 12 * lipConst1 ε * η ^ 2 * E + 6 * lipConst1 ε * (η⁻¹ * η ^ 2) * E +
        81 * lipConst1 ε * η * E := by ring
    _ = 12 * lipConst1 ε * η ^ 2 * E + 87 * lipConst1 ε * η * E := by rw [hη_inv]; ring
    _ ≤ 12 * lipConst1 ε * η * E + 87 * lipConst1 ε * η * E := by
        have : 0 ≤ 12 * lipConst1 ε * E := by positivity
        nlinarith
    _ = 99 * lipConst1 ε * η * E := by ring

/-- Any continuous function on `(ℝ × ℝ) × (T2 × UnitAddCircle)` integrates over `T2 × UnitAddCircle`
to a function `IntegrableOn domainD`. -/
lemma integrableOn_domainD_of_continuous {G : (ℝ × ℝ) × (T2 × UnitAddCircle) → ℝ}
    (hG : Continuous G) :
    IntegrableOn (fun p : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2, G (p, (x, φ)))
      domainD MeasureTheory.volume := by
  have hcomp_D : IsCompact (Set.Icc (-(1 : ℝ) / 10) (1 / 10) ×ˢ Set.Icc (-(1 : ℝ) / 10) (1 / 10)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : domainD ⊆ Set.Icc (-(1 : ℝ) / 10) (1 / 10) ×ˢ Set.Icc (-(1 : ℝ) / 10) (1 / 10) :=
    fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩⟩
  obtain ⟨M, hM⟩ := (hcomp_D.prod (isCompact_univ (X := T2 × UnitAddCircle))).exists_bound_of_continuousOn hG.continuousOn
  have hfinD : IsFiniteMeasure (MeasureTheory.volume.restrict domainD) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt hcomp_D.measure_lt_top⟩
  have hm1 : Measurable (fun q : (ℝ × ℝ) × UnitAddCircle => ∫ x : T2, G (q.1, (x, q.2))) := by
    have hG' : Measurable (fun w : ((ℝ × ℝ) × UnitAddCircle) × T2 => G (w.1.1, (w.2, w.1.2))) :=
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).measurable
    exact (hG'.stronglyMeasurable.integral_prod_right').measurable
  have hm2 : Measurable (fun p : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2, G (p, (x, φ))) :=
    (hm1.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨hm2.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max M 0) ?_⟩
  filter_upwards [ae_restrict_mem (by
    unfold domainD intervalI
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst))))] with p hp
  have hbd_q : ∀ φ : UnitAddCircle, ∀ x : T2, ‖G (p, (x, φ))‖ ≤ max M 0 := fun φ x =>
    (hM (p, (x, φ)) ⟨hsub hp, trivial⟩).trans (le_max_left M 0)
  calc ‖∫ φ : UnitAddCircle, ∫ x : T2, G (p, (x, φ))‖
      ≤ ∫ φ : UnitAddCircle, ‖∫ x : T2, G (p, (x, φ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddCircle, max M 0 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
          (Eventually.of_forall fun φ => ?_)
        calc ‖∫ x : T2, G (p, (x, φ))‖
            ≤ ∫ x : T2, ‖G (p, (x, φ))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : T2, max M 0 :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
                (Eventually.of_forall fun x => hbd_q φ x)
          _ = max M 0 := by simp
    _ = max M 0 := by simp

/-- Generic 5-term linearity of `∫` for subtractions (avoids `Pi.sub` unfolding in `whnf`). -/
lemma integral_sub5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₀ g₁ g₂ g₃ g₄ : α → ℝ}
    (h₀ : Integrable g₀ μ) (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ)
    (h₃ : Integrable g₃ μ) (h₄ : Integrable g₄ μ) :
    ∫ x, (g₀ x - g₁ x - g₂ x - g₃ x - g₄ x) ∂μ =
      (∫ x, g₀ x ∂μ) - (∫ x, g₁ x ∂μ) - (∫ x, g₂ x ∂μ) - (∫ x, g₃ x ∂μ) - (∫ x, g₄ x ∂μ) := by
  have h01 : Integrable (fun x => g₀ x - g₁ x) μ := h₀.sub h₁
  have h012 : Integrable (fun x => g₀ x - g₁ x - g₂ x) μ := h01.sub h₂
  have h0123 : Integrable (fun x => g₀ x - g₁ x - g₂ x - g₃ x) μ := h012.sub h₃
  rw [integral_sub h0123 h₄, integral_sub h012 h₃, integral_sub h01 h₂, integral_sub h₀ h₁]

/-- Invariance of `∫ φ, ∫ x, H (x, φ)` under the measure-preserving map `motionStep L r p`. -/
lemma integral_motionStep_eq {L r : ℝ} (p : ℝ × ℝ) {H : T2 × UnitAddCircle → ℝ}
    (hH : Continuous H) :
    ∫ φ : UnitAddCircle, ∫ x : T2, H (motionStep L r p (x, φ)) =
      ∫ φ : UnitAddCircle, ∫ x : T2, H (x, φ) := by
  have hi1 : Integrable (Function.uncurry fun (φ : UnitAddCircle) (x : T2) => H (motionStep L r p (x, φ)))
      ((MeasureTheory.volume : Measure UnitAddCircle).prod MeasureTheory.volume) :=
    (hH.comp ((continuous_motionStep L r p).comp continuous_swap)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun q : T2 × UnitAddCircle => H (motionStep L r p q))
      ((MeasureTheory.volume : Measure T2).prod MeasureTheory.volume) :=
    (hH.comp (continuous_motionStep L r p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (Function.uncurry fun (φ : UnitAddCircle) (x : T2) => H (x, φ))
      ((MeasureTheory.volume : Measure UnitAddCircle).prod MeasureTheory.volume) :=
    (hH.comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable H ((MeasureTheory.volume : Measure T2).prod MeasureTheory.volume) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ φ : UnitAddCircle, ∫ x : T2, H (motionStep L r p (x, φ)) =
      ∫ q : T2 × UnitAddCircle, H (motionStep L r p q) := by
    rw [MeasureTheory.integral_integral_swap hi1]
    exact (MeasureTheory.integral_prod (fun q : T2 × UnitAddCircle => H (motionStep L r p q)) hi2).symm
  have h2 : ∫ φ : UnitAddCircle, ∫ x : T2, H (x, φ) = ∫ q : T2 × UnitAddCircle, H q := by
    rw [MeasureTheory.integral_integral_swap hi3]
    exact (MeasureTheory.integral_prod H hi4).symm
  let hS_inv_map : MeasurableEquiv (T2 × UnitAddCircle) (T2 × UnitAddCircle) :=
    { toFun := motionStep L r p
      invFun := motionStep L r (-p.1, -p.2)
      left_inv := fun q => congrArg Prod.fst (involutive_motionMap L r (q, p))
      right_inv := fun q => by
        have h := congrArg Prod.fst (involutive_motionMap L r (q, (-p.1, -p.2)))
        simpa [motionMap] using h
      measurable_toFun := (continuous_motionStep L r p).measurable
      measurable_invFun := (continuous_motionStep L r (-p.1, -p.2)).measurable }
  have hemb : MeasurableEmbedding (motionStep L r p) := hS_inv_map.measurableEmbedding
  have hmp : ∫ q : T2 × UnitAddCircle, H (motionStep L r p q) = ∫ q : T2 × UnitAddCircle, H q :=
    (measurePreserving_motionStep L r p).integral_comp hemb H
  rw [h1, hmp, ← h2]

/-- 5-term linearity of `nuAvg (fun p => ∫ φ, ∫ x, ...)` for curried continuous functions on
`(ℝ × ℝ) × (T2 × UnitAddCircle)`. -/
lemma nuAvg_sub5_of_continuous {g₀ g₁ g₂ g₃ g₄ : (ℝ × ℝ) → (T2 × UnitAddCircle) → ℝ}
    (h₀ : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => g₀ z.1 z.2))
    (h₁ : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => g₁ z.1 z.2))
    (h₂ : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => g₂ z.1 z.2))
    (h₃ : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => g₃ z.1 z.2))
    (h₄ : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => g₄ z.1 z.2)) :
    nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        (g₀ p (x, φ) - g₁ p (x, φ) - g₂ p (x, φ) - g₃ p (x, φ) - g₄ p (x, φ))) =
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, g₀ p (x, φ)) -
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, g₁ p (x, φ)) -
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, g₂ p (x, φ)) -
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, g₃ p (x, φ)) -
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, g₄ p (x, φ)) := by
  have hsplit_p : ∀ p : ℝ × ℝ,
      ∫ φ : UnitAddCircle, ∫ x : T2,
        (g₀ p (x, φ) - g₁ p (x, φ) - g₂ p (x, φ) - g₃ p (x, φ) - g₄ p (x, φ)) =
      (∫ φ : UnitAddCircle, ∫ x : T2, g₀ p (x, φ)) -
      (∫ φ : UnitAddCircle, ∫ x : T2, g₁ p (x, φ)) -
      (∫ φ : UnitAddCircle, ∫ x : T2, g₂ p (x, φ)) -
      (∫ φ : UnitAddCircle, ∫ x : T2, g₃ p (x, φ)) -
      (∫ φ : UnitAddCircle, ∫ x : T2, g₄ p (x, φ)) := fun p => by
    have hix : ∀ {G : (ℝ × ℝ) → (T2 × UnitAddCircle) → ℝ},
        Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => G z.1 z.2) → ∀ φ : UnitAddCircle,
        Integrable (fun x : T2 => G p (x, φ)) MeasureTheory.volume := fun hG φ =>
      (continuous_comp2 hG continuous_const (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hip : ∀ {G : (ℝ × ℝ) → (T2 × UnitAddCircle) → ℝ},
        Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => G z.1 z.2) →
        Integrable (fun φ : UnitAddCircle => ∫ x : T2, G p (x, φ)) MeasureTheory.volume := fun hG =>
      ((continuous_comp2 hG continuous_const continuous_swap).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hinner : ∀ φ : UnitAddCircle,
        ∫ x : T2, (g₀ p (x, φ) - g₁ p (x, φ) - g₂ p (x, φ) - g₃ p (x, φ) - g₄ p (x, φ)) =
        (∫ x : T2, g₀ p (x, φ)) - (∫ x : T2, g₁ p (x, φ)) - (∫ x : T2, g₂ p (x, φ)) -
          (∫ x : T2, g₃ p (x, φ)) - (∫ x : T2, g₄ p (x, φ)) := fun φ =>
      integral_sub5 (hix h₀ φ) (hix h₁ φ) (hix h₂ φ) (hix h₃ φ) (hix h₄ φ)
    simp_rw [hinner]
    exact integral_sub5 (hip h₀) (hip h₁) (hip h₂) (hip h₃) (hip h₄)
  simp_rw [hsplit_p]
  unfold nuAvg
  rw [integral_sub5 (integrableOn_domainD_of_continuous h₀) (integrableOn_domainD_of_continuous h₁)
    (integrableOn_domainD_of_continuous h₂) (integrableOn_domainD_of_continuous h₃)
    (integrableOn_domainD_of_continuous h₄)]
  ring

/-- Continuity of a linear-term integrand `Hfun(triVal r) * (triVal s ∘ motionStep - triVal r)`. -/
lemma remMot_lin_continuous {L H r s : ℝ} (hL : 0 < L) (hH : 0 < H) (hs : 0 < s) (hr : 0 < r)
    {Hfun : ℝ → ℝ → ℝ → ℝ} (hHc : Continuous (fun t : ℝ × ℝ × ℝ => Hfun t.1 t.2.1 t.2.2))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) (i : Fin 3) :
    Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) =>
      Hfun (triVal L H r f₁ f₂ f₃ 0 z.2) (triVal L H r f₁ f₂ f₃ 1 z.2) (triVal L H r f₁ f₂ f₃ 2 z.2) *
        (triVal L H s f₁ f₂ f₃ i (motionStep L r z.1 z.2) - triVal L H r f₁ f₂ f₃ i z.2)) := by
  have hts : Continuous (triVal L H s f₁ f₂ f₃ i) :=
    triVal_continuous hL hH hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i
  have htr (j : Fin 3) : Continuous (triVal L H r f₁ f₂ f₃ j) :=
    triVal_continuous hL hH hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 j
  have hS_c : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => motionStep L r z.1 z.2) :=
    continuous_comp2 (F := fun q p => motionStep L r p q)
      (continuous_motionStep_uncurry L r) continuous_snd continuous_fst
  have hH_z : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) =>
      Hfun (triVal L H r f₁ f₂ f₃ 0 z.2) (triVal L H r f₁ f₂ f₃ 1 z.2) (triVal L H r f₁ f₂ f₃ 2 z.2)) :=
    continuous_comp3 hHc (continuous_comp1 (htr 0) continuous_snd)
      (continuous_comp1 (htr 1) continuous_snd) (continuous_comp1 (htr 2) continuous_snd)
  exact hH_z.mul ((continuous_comp1 hts hS_c).sub (continuous_comp1 (htr i) continuous_snd))

/-- Splitting `nuAvg (fun p => ∫ φ, ∫ x, remMot (x, φ) p)` into `psiSmooth s - psiSmooth r` minus
the three linear terms. -/
lemma nuAvg_remMot_eq {L H r s ε : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) =
      (psiSmooth L H s ε f₁ f₂ f₃ - psiSmooth L H r ε f₁ f₂ f₃) -
        nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ))) -
        nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ))) -
        nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ))) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  have hS_c : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => motionStep L r z.1 z.2) :=
    continuous_comp2 (F := fun q p => motionStep L r p q)
      (continuous_motionStep_uncurry L r) continuous_snd continuous_fst
  have hHs_c : Continuous (fun q : T2 × UnitAddCircle =>
      smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 q) (triVal L H s f₁ f₂ f₃ 1 q) (triVal L H s f₁ f₂ f₃ 2 q)) :=
    continuous_comp3 (smoothArcL_continuous ε)
      (triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0)
      (triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1)
      (triVal_continuous hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)
  have hHr_c : Continuous (fun q : T2 × UnitAddCircle =>
      smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)) :=
    continuous_comp3 (smoothArcL_continuous ε)
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0)
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1)
      (triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2)
  have hg0 : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) =>
      smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 (motionStep L r z.1 z.2))
                   (triVal L H s f₁ f₂ f₃ 1 (motionStep L r z.1 z.2))
                   (triVal L H s f₁ f₂ f₃ 2 (motionStep L r z.1 z.2))) :=
    continuous_comp1 hHs_c hS_c
  have hg1 : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) =>
      smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 z.2) (triVal L H r f₁ f₂ f₃ 1 z.2) (triVal L H r f₁ f₂ f₃ 2 z.2)) :=
    continuous_comp1 hHr_c continuous_snd
  have hg2 := remMot_lin_continuous hL hHpos hs hr (d1SmoothArcL_continuous ε) hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0
  have hg3 := remMot_lin_continuous hL hHpos hs hr (d2SmoothArcL_continuous ε) hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1
  have hg4 := remMot_lin_continuous hL hHpos hs hr (d3SmoothArcL_continuous ε) hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2
  have hsub := nuAvg_sub5_of_continuous (g₀ := fun p q =>
      smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p q))
                   (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p q))
                   (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p q)))
    (g₁ := fun _ q =>
      smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q))
    (g₂ := fun p q =>
      d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
        (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 0 q))
    (g₃ := fun p q =>
      d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
        (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 1 q))
    (g₄ := fun p q =>
      d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q) *
        (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p q) - triVal L H r f₁ f₂ f₃ 2 q))
    hg0 hg1 hg2 hg3 hg4
  have h0 : nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
      smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)))
                   (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)))
                   (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)))) =
      psiSmooth L H s ε f₁ f₂ f₃ := by
    have heq : (fun p : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
        smoothArcL ε (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)))
                     (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)))
                     (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)))) =
        fun _ => psiSmooth L H s ε f₁ f₂ f₃ :=
      funext fun p => integral_motionStep_eq p hHs_c
    rw [heq, nuAvg_const]
  have h1 : nuAvg (fun _ : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2,
      smoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ))
                   (triVal L H r f₁ f₂ f₃ 1 (x, φ))
                   (triVal L H r f₁ f₂ f₃ 2 (x, φ))) =
      psiSmooth L H r ε f₁ f₂ f₃ := nuAvg_const _
  unfold remMot
  rw [hsub, h0, h1]

/-- Integrated comparison between `nuAvg (remLine)` and `nuAvg (remMot)`. -/
lemma nuAvg_remLine_le_remMot {L H r s ε : ℝ} (hL : 0 < L) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    (hrH : r ≤ H ^ (-(1 : ℝ) / 5)) (hrsH : r / s ≤ H ^ ((1 : ℝ) / 10))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) ≤
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) +
        99 * lipConst1 ε * H ^ (-(1 : ℝ) / 10) *
          (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  set B := 99 * lipConst1 ε * H ^ (-(1 : ℝ) / 10) *
    (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃)
  have hRL_c : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => remLine L H r s ε f₁ f₂ f₃ z.2 z.1) :=
    continuous_comp2 (remLine_continuous hL hHpos hs hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01) continuous_snd continuous_fst
  have hRM_c : Continuous (fun z : (ℝ × ℝ) × (T2 × UnitAddCircle) => remMot L H r s ε f₁ f₂ f₃ z.2 z.1) :=
    continuous_comp2 (remMot_continuous hL hHpos hs hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01) continuous_snd continuous_fst
  have hiL_D : IntegrableOn (fun p : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) domainD MeasureTheory.volume :=
    integrableOn_domainD_of_continuous hRL_c
  have hiM_D : IntegrableOn (fun p : ℝ × ℝ => ∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) domainD MeasureTheory.volume :=
    integrableOn_domainD_of_continuous hRM_c
  have hiB_D : IntegrableOn (fun _ : ℝ × ℝ => B) domainD MeasureTheory.volume :=
    integrableOn_const (hs := by
      have hsub : domainD ⊆ Set.Icc (-(1 : ℝ) / 10) (1 / 10) ×ˢ Set.Icc (-(1 : ℝ) / 10) (1 / 10) :=
        fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩⟩
      exact ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)
  have hdiff_p : ∀ p ∈ domainD,
      (∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) ≤
      (∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) + B := by
    intro p hp
    have hmapP : Continuous (fun q : UnitAddCircle × T2 => (p, (q.2, q.1))) :=
      continuous_const.prodMk continuous_swap
    have hiL_p : Integrable (fun φ : UnitAddCircle => ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) MeasureTheory.volume :=
      ((hRL_c.comp hmapP).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hiM_p : Integrable (fun φ : UnitAddCircle => ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) MeasureTheory.volume :=
      ((hRM_c.comp hmapP).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hsub_phi : (∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) -
        (∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) ≤ B := by
      rw [← integral_sub hiL_p hiM_p]
      have hsub_x (φ : UnitAddCircle) :
          (∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) - (∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) =
          ∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p) := by
        have hmx : Continuous (fun x : T2 => (p, (x, φ))) :=
          continuous_const.prodMk (continuous_id.prodMk continuous_const)
        exact (integral_sub
          ((hRL_c.comp hmx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hRM_c.comp hmx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
      simp_rw [hsub_x]
      have hint_diff : Integrable (fun φ : UnitAddCircle =>
          ∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)) MeasureTheory.volume :=
        (((hRL_c.sub hRM_c).comp hmapP).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
      calc ∫ φ : UnitAddCircle, ∫ x : T2, (remLine L H r s ε f₁ f₂ f₃ (x, φ) p - remMot L H r s ε f₁ f₂ f₃ (x, φ) p)
          ≤ ∫ _ : UnitAddCircle, B :=
            integral_mono hint_diff (integrable_const B) fun φ =>
              (le_abs_self _).trans (line_to_motion_remainder_diff hL hH hs hsr hrH hrsH hε
                hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hp φ)
        _ = B := by simp
    linarith
  have hmeasD : MeasurableSet domainD := by
    unfold domainD intervalI
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst)))
  have hsum_D : IntegrableOn (fun p : ℝ × ℝ =>
      (∫ φ : UnitAddCircle, ∫ x : T2, remMot L H r s ε f₁ f₂ f₃ (x, φ) p) + B) domainD MeasureTheory.volume :=
    hiM_D.add hiB_D
  have hmono := setIntegral_mono_on hiL_D hsum_D hmeasD hdiff_p
  rw [integral_add hiM_D hiB_D] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 100 / 3)
  rw [mul_add] at hmul
  have hconst : (100 / 3 : ℝ) * ∫ _ in domainD, B = B := nuAvg_const B
  unfold nuAvg
  linarith

/-- Lower bound on `nuAvg (remLine)` from integrating Eq. (3) over `T2 × UnitAddCircle`. -/
lemma eq3_integrated_remLine_lb {L H r s ε lam C : ℝ} {N : ℕ}
    (hL : 0 < L) (hH : 2 ≤ H) (hs : 0 < s) (hsr : s ≤ r)
    (hN : 0 < N) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hEq3 : ∀ (A₁ A₂ A₃ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ),
        Measurable A₁ → Measurable A₂ → Measurable A₃ →
        (∀ u, A₁ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₂ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₃ u ∈ Set.Icc (0 : ℝ) 1) →
        a₁ ∈ Set.Icc (0 : ℝ) 1 → a₂ ∈ Set.Icc (0 : ℝ) 1 → a₃ ∈ Set.Icc (0 : ℝ) 1 →
        -lam * ((∫ u in intervalI, (A₁ u - a₁) ^ 2) +
                (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
                (∫ u in intervalI, (A₃ u - a₃) ^ 2))
        - C * ∑ k : Fin N, ((∫ u in subInterval N k, (A₁ u - a₁)) ^ 2 +
                            (∫ u in subInterval N k, (A₂ u - a₂)) ^ 2 +
                            (∫ u in subInterval N k, (A₃ u - a₃)) ^ 2)
        ≤ nuAvg (fun p =>
            smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
            - smoothArcL ε a₁ a₂ a₃
            - d1SmoothArcL ε a₁ a₂ a₃ * (A₁ p.1 - a₁)
            - d2SmoothArcL ε a₁ a₂ a₃ * (A₂ p.2 - a₂)
            - d3SmoothArcL ε a₁ a₂ a₃ * (A₃ (p.2 - p.1) - a₃)))
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    -11 * lam * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) -
      (162 * (N : ℝ) * C) * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) ≤
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hHpos : 0 < H := by linarith
  let Vfun : T2 × UnitAddCircle → ℝ := fun q =>
    (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 0 q u - triVal L H r f₁ f₂ f₃ 0 q) ^ 2) +
    (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 1 q u - triVal L H r f₁ f₂ f₃ 1 q) ^ 2) +
    (∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ 2 q u - triVal L H r f₁ f₂ f₃ 2 q) ^ 2)
  let Tfun : Fin N → T2 × UnitAddCircle → ℝ := fun k q =>
    (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 0 q u - triVal L H r f₁ f₂ f₃ 0 q)) ^ 2 +
    (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 1 q u - triVal L H r f₁ f₂ f₃ 1 q)) ^ 2 +
    (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ 2 q u - triVal L H r f₁ f₂ f₃ 2 q)) ^ 2
  have hpt_eq3 : ∀ q : T2 × UnitAddCircle,
      -lam * Vfun q - C * ∑ k : Fin N, Tfun k q ≤ nuAvg (remLine L H r s ε f₁ f₂ f₃ q) := fun q =>
    hEq3 (lineVal L H r s f₁ f₂ f₃ 0 q) (lineVal L H r s f₁ f₂ f₃ 1 q) (lineVal L H r s f₁ f₂ f₃ 2 q)
      (triVal L H r f₁ f₂ f₃ 0 q) (triVal L H r f₁ f₂ f₃ 1 q) (triVal L H r f₁ f₂ f₃ 2 q)
      (lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 continuous_const continuous_id).measurable
      (lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 continuous_const continuous_id).measurable
      (lineVal_continuous_apply r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 continuous_const continuous_id).measurable
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 q)
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 q)
      (lineVal_mem_Icc (L := L) (r := r) hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 q)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 0 q)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 1 q)
      (triVal_mem_Icc (L := L) hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 2 q)
  have hV_c : Continuous Vfun := by
    have hc_i (i : Fin 3) : Continuous (fun q : T2 × UnitAddCircle =>
        ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2) := by
      have heq : ∀ q : T2 × UnitAddCircle,
          ∫ u in intervalI, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2 =
          ∫ u in (-(1 : ℝ) / 10)..(1 / 10),
            (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) ^ 2 := fun q => by
        unfold intervalI
        rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc]
      simp_rw [heq]
      have hjoint : Continuous (fun w : (T2 × UnitAddCircle) × ℝ =>
          (lineVal L H r s f₁ f₂ f₃ i w.1 w.2 - triVal L H r f₁ f₂ f₃ i w.1) ^ 2) :=
        ((lineVal_continuous r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).sub
          ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst)).pow 2
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
    exact ((hc_i 0).add (hc_i 1)).add (hc_i 2)
  have hT_c (k : Fin N) : Continuous (Tfun k) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set a := -(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))
    set b := -(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))
    have hab : a ≤ b := by
      dsimp only [a, b]
      linarith [div_le_div_of_nonneg_right (by linarith : (k.1 : ℝ) ≤ (k.1 : ℝ) + 1) (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))]
    have hc_i (i : Fin 3) : Continuous (fun q : T2 × UnitAddCircle =>
        (∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q)) ^ 2) := by
      have heq : ∀ q : T2 × UnitAddCircle,
          ∫ u in subInterval N k, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) =
          ∫ u in a..b, (lineVal L H r s f₁ f₂ f₃ i q u - triVal L H r f₁ f₂ f₃ i q) := fun q => by
        change ∫ u in Set.Icc a b, _ = _
        rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      simp_rw [heq]
      have hjoint : Continuous (fun w : (T2 × UnitAddCircle) × ℝ =>
          lineVal L H r s f₁ f₂ f₃ i w.1 w.2 - triVal L H r f₁ f₂ f₃ i w.1) :=
        (lineVal_continuous r hL hHpos hs hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).sub
          ((triVal_continuous hL hHpos hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 i).comp continuous_fst)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a b).pow 2
    exact ((hc_i 0).add (hc_i 1)).add (hc_i 2)
  have hRL_c : Continuous (fun w : (T2 × UnitAddCircle) × (ℝ × ℝ) => remLine L H r s ε f₁ f₂ f₃ w.1 w.2) :=
    remLine_continuous hL hHpos hs hr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  have hRL_int : Integrable (fun ω : (T2 × UnitAddCircle) × (ℝ × ℝ) => remLine L H r s ε f₁ f₂ f₃ ω.1 ω.2) muOmega := by
    have hsub : domainD ⊆ Set.Icc (-(1 : ℝ) / 10) (1 / 10) ×ˢ Set.Icc (-(1 : ℝ) / 10) (1 / 10) :=
      fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩⟩
    obtain ⟨M, hM⟩ := ((isCompact_univ (X := T2 × UnitAddCircle)).prod
      (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hRL_c.continuousOn
    refine ⟨hRL_c.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max M 0) ?_⟩
    have hmeasD : MeasurableSet domainD := by
      unfold domainD intervalI
      exact (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter
          (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst)))
    have hae_D : ∀ᵐ ω ∂muOmega, ω.2 ∈ domainD := by
      rw [ae_iff]
      have hset : {ω : (T2 × UnitAddCircle) × (ℝ × ℝ) | ¬ω.2 ∈ domainD} = Set.univ ×ˢ domainDᶜ := by
        ext ω; simp
      rw [hset]; unfold muOmega
      rw [Measure.prod_prod, Measure.restrict_apply hmeasD.compl, Set.compl_inter_self,
        measure_empty, mul_zero]
    filter_upwards [hae_D] with ω hω
    exact (hM ω ⟨trivial, hsub hω⟩).trans (le_max_left M 0)
  have hVi : Integrable Vfun MeasureTheory.volume := hV_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTi (k : Fin N) : Integrable (Tfun k) MeasureTheory.volume := (hT_c k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS_int : Integrable (fun q : T2 × UnitAddCircle => -lam * Vfun q - C * ∑ k : Fin N, Tfun k q) MeasureTheory.volume :=
    (hVi.const_mul (-lam)).sub ((integrable_finsetSum _ fun k _ => hTi k).const_mul C)
  have hRHS_int : Integrable (fun q : T2 × UnitAddCircle => nuAvg (remLine L H r s ε f₁ f₂ f₃ q)) MeasureTheory.volume := by
    unfold nuAvg; exact (hRL_int.integral_prod_left).const_mul (100 / 3 : ℝ)
  have hint_eq3 := integral_mono hLHS_int hRHS_int hpt_eq3
  have hswap_q : ∀ (G : T2 × UnitAddCircle → ℝ), Continuous G →
      ∫ q : T2 × UnitAddCircle, G q = ∫ φ : UnitAddCircle, ∫ x : T2, G (x, φ) := fun G hG => by
    have hi : Integrable (Function.uncurry fun (x : T2) (φ : UnitAddCircle) => G (x, φ))
        ((MeasureTheory.volume : Measure T2).prod MeasureTheory.volume) :=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ q : T2 × UnitAddCircle, G q ∂((MeasureTheory.volume : Measure T2).prod MeasureTheory.volume) = _
    rw [MeasureTheory.integral_prod G hi, MeasureTheory.integral_integral_swap hi]
  have hLHS_lb :
      -11 * lam * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) -
      (162 * (N : ℝ) * C) * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) ≤
      ∫ q : T2 × UnitAddCircle, (-lam * Vfun q - C * ∑ k : Fin N, Tfun k q) := by
    rw [integral_sub (hVi.const_mul (-lam)) ((integrable_finsetSum _ fun k _ => hTi k).const_mul C),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => hTi k, hswap_q Vfun hV_c]
    have hV_bd : ∫ φ : UnitAddCircle, ∫ x : T2, Vfun (x, φ) ≤
        11 * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) :=
      lineVal_V_integral_le_E hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
    have hT_bd : ∑ k : Fin N, ∫ q : T2 × UnitAddCircle, Tfun k q ≤
        (N : ℝ) * (162 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃)) := by
      calc ∑ k : Fin N, ∫ q : T2 × UnitAddCircle, Tfun k q
          = ∑ k : Fin N, ∫ φ : UnitAddCircle, ∫ x : T2, Tfun k (x, φ) :=
            Finset.sum_congr rfl fun k _ => hswap_q (Tfun k) (hT_c k)
        _ ≤ ∑ _k : Fin N, (162 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃)) :=
            Finset.sum_le_sum fun k _ =>
              lineVal_interval_test_L2_le_U hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hN k
        _ = (N : ℝ) * (162 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃)) := by simp
    have h1 : -11 * lam * (specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃) ≤
        -lam * (∫ φ : UnitAddCircle, ∫ x : T2, Vfun (x, φ)) := by nlinarith
    have h2 : C * ∑ k : Fin N, ∫ q : T2 × UnitAddCircle, Tfun k q ≤
        (162 * (N : ℝ) * C) * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) := by
      calc C * ∑ k : Fin N, ∫ q : T2 × UnitAddCircle, Tfun k q
          ≤ C * ((N : ℝ) * (162 * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃))) :=
            mul_le_mul_of_nonneg_left hT_bd hC
        _ = (162 * (N : ℝ) * C) * (specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃) := by ring
    linarith
  have hRHS_swap : ∫ q : T2 × UnitAddCircle, nuAvg (remLine L H r s ε f₁ f₂ f₃ q) =
      nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2, remLine L H r s ε f₁ f₂ f₃ (x, φ) p) := by
    unfold nuAvg
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hRL_int]
    congr 1; refine setIntegral_congr_fun (by
      unfold domainD intervalI
      exact (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter
          (measurableSet_Ioo.preimage (measurable_snd.sub measurable_fst)))) fun p _ => ?_
    exact hswap_q (fun q => remLine L H r s ε f₁ f₂ f₃ q p)
      (continuous_comp2 hRL_c continuous_id continuous_const)
  exact (hLHS_lb.trans hint_eq3).trans_eq hRHS_swap

/-- Single-step `smoothArcL ε` lower bound:
combining Eq. (3), the variance bound `E[V] ≤ 11 E`, the interval test bound `≤ 162 N U`,
the line-to-motion replacement (`≤ 99 L₁ H^(-1/10) E`), and the linear-term bound Eq. (5). -/
theorem single_step_smoothArcL_lower_bound (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {ε lam : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hlam : 0 < lam) :
    ∃ C_lam : ℝ, 0 ≤ C_lam ∧
      ∀ {L H r s : ℝ}, 0 < L → 2 ≤ H → 0 < s → s ≤ r →
        r ≤ H ^ (-(1 : ℝ) / 5) → r / s ≤ H ^ ((1 : ℝ) / 10) →
        ∀ {f₁ f₂ f₃ : T2 → ℝ},
          Measurable f₁ → (∀ x, f₁ x ∈ Set.Icc 0 1) →
          Measurable f₂ → (∀ x, f₂ x ∈ Set.Icc 0 1) →
          Measurable f₃ → (∀ x, f₃ x ∈ Set.Icc 0 1) →
          let U := specU L 1 r f₁ + specU L 1 r f₂ + specU L H r f₃
          let E := specE L 1 H r s f₁ + specE L 1 H r s f₂ + specE L H H r s f₃
          let K_ε := 99 * lipConst1 ε + 27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε);
          -(11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * E - C_lam * (U + Real.sqrt (U * E)) ≤
            psiSmooth L H s ε f₁ f₂ f₃ - psiSmooth L H r ε f₁ f₂ f₃ := by
  obtain ⟨N, C, hN, hC, hEq3⟩ := eq3_from_CI hCI hε hlam
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hε_pos : 0 < ε := hε.1
  have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hL1_nn : 0 ≤ lipConst1 ε := by unfold lipConst1; positivity
  refine ⟨162 * (N : ℝ) * C + 525 * lipConst1 ε, by positivity, ?_⟩
  intro L H r s hL hH hs hsr hrH hrsH f₁ f₂ f₃ hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 U E K_ε
  have hr1 : r ≤ 1 := hrH.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hU_nn : 0 ≤ U := add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : 0 ≤ E := add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hstep1 := eq3_integrated_remLine_lb hL hH hs hsr hN hC hlam hEq3 hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  have hstep2 := nuAvg_remLine_le_remMot hL hH hs hsr hrH hrsH hε01 hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  have hstep3 := nuAvg_remMot_eq (ε := ε) hL hH hs hsr hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  have hlin := linear_term_bound_smoothArcL hL hH hs hsr hr1 hε01 hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  dsimp only at hlin
  have h1H_le : 1 / H ≤ H ^ (-(1 : ℝ) / 10) := by
    rw [one_div, ← Real.rpow_neg_one H]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hEH : E / H ≤ H ^ (-(1 : ℝ) / 10) * E := by
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h1H_le hE_nn
  have hM2_nn : 0 ≤ 108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε := by positivity
  have hlin_ub :
      -nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ))) -
       nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ))) -
       nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
          d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
            (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ))) ≤
      360 * lipConst1 ε * U + 525 * lipConst1 ε * Real.sqrt (U * E) +
        27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε) * (H ^ (-(1 : ℝ) / 10) * E) := by
    have h1 := neg_le_abs (nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d1SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 0 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 0 (x, φ))))
    have h2 := neg_le_abs (nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d2SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 1 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 1 (x, φ))))
    have h3 := neg_le_abs (nuAvg (fun p => ∫ φ : UnitAddCircle, ∫ x : T2,
        d3SmoothArcL ε (triVal L H r f₁ f₂ f₃ 0 (x, φ)) (triVal L H r f₁ f₂ f₃ 1 (x, φ)) (triVal L H r f₁ f₂ f₃ 2 (x, φ)) *
          (triVal L H s f₁ f₂ f₃ 2 (motionStep L r p (x, φ)) - triVal L H r f₁ f₂ f₃ 2 (x, φ))))
    have h4 : 27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε) * (E / H) ≤
        27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε) * (H ^ (-(1 : ℝ) / 10) * E) :=
      mul_le_mul_of_nonneg_left hEH (by positivity)
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (U * E) := Real.sqrt_nonneg _
  have hNC_nn : 0 ≤ 162 * (N : ℝ) * C := by positivity
  dsimp only [K_ε]
  rw [hstep3] at hstep2
  nlinarith

/-! ### 7. Telescoping, `eq1_torus_smoothing`, and `local_smoothing_seq` -/

/-- Unsmoothed `smoothArcL ε` triangle average on `T2`. -/
def psiRaw (L H ε : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    smoothArcL ε (f₁ x) (f₂ (shiftL L (uVec φ) x)) (f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))

/-- Unsmoothed `arcL` triangle average on `T2`. -/
def arcLRaw (L H : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    arcL (f₁ x) (f₂ (shiftL L (uVec φ) x)) (f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))

/-- Gaussian-smoothed `arcL` triangle average at scale `r` on `T2`. -/
def arcLGauss (L H r : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    arcL (triVal L H r f₁ f₂ f₃ 0 (x, φ))
         (triVal L H r f₁ f₂ f₃ 1 (x, φ))
         (triVal L H r f₁ f₂ f₃ 2 (x, φ))

lemma psiSmooth_eq_triple (L H σ ε : ℝ) (f₁ f₂ f₃ : T2 → ℝ) :
    psiSmooth L H σ ε f₁ f₂ f₃ =
      ∫ φ : UnitAddCircle, ∫ x : T2,
        smoothArcL ε (gaussAvg L σ f₁ x)
          (gaussAvg L σ f₂ (shiftL L (uVec φ) x))
          (gaussAvg L (H * σ) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) := rfl

lemma arcLGauss_eq_triple (L H r : ℝ) (f₁ f₂ f₃ : T2 → ℝ) :
    arcLGauss L H r f₁ f₂ f₃ =
      ∫ φ : UnitAddCircle, ∫ x : T2,
        arcL (gaussAvg L r f₁ x)
          (gaussAvg L r f₂ (shiftL L (uVec φ) x))
          (gaussAvg L (H * r) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) := rfl

/-- Disk-smoothed `arcL` triangle average at scale `(r, r, H r)` on `T2`. -/
def arcLDisk (L H r : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    arcL (torusDiskAvg L r f₁ x)
         (torusDiskAvg L r f₂ (shiftL L (uVec φ) x))
         (torusDiskAvg L (H * r) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))

/-- Unsmoothed `Phi` triangle average on `T2`. -/
def phiRaw (L H : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    Phi (f₁ x) (f₂ (shiftL L (uVec φ) x)) (f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))

/-- Disk-smoothed `Phi` triangle average at scale `(r, r, H r)` on `T2`. -/
def phiDisk (L H r : ℝ) (f₁ f₂ f₃ : T2 → ℝ) : ℝ :=
  ∫ φ : UnitAddCircle, ∫ x : T2,
    Phi (torusDiskAvg L r f₁ x)
        (torusDiskAvg L r f₂ (shiftL L (uVec φ) x))
        (torusDiskAvg L (H * r) f₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))

/-- Measurability and integrability of a bounded continuous triple integrand on `T2` and `UnitAddCircle`. -/
lemma integrable_triple_of_cont_bd {L H M : ℝ}
    {G : ℝ → ℝ → ℝ → ℝ} (hG_cont : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2))
    (hG_bd : ∀ a b c, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |G a b c| ≤ M)
    {g₁ g₂ g₃ : T2 → ℝ}
    (hg₁ : Measurable g₁) (hg₁01 : ∀ x, g₁ x ∈ Set.Icc 0 1)
    (hg₂ : Measurable g₂) (hg₂01 : ∀ x, g₂ x ∈ Set.Icc 0 1)
    (hg₃ : Measurable g₃) (hg₃01 : ∀ x, g₃ x ∈ Set.Icc 0 1) :
    (∀ φ : UnitAddCircle, Integrable (fun x : T2 =>
        G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))
        MeasureTheory.volume) ∧
    Integrable (fun φ : UnitAddCircle => ∫ x : T2,
        G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))
        MeasureTheory.volume := by
  have hm_prod : Measurable (fun q : UnitAddCircle × T2 =>
      G (g₁ q.2) (g₂ (shiftL L (uVec q.1) q.2)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec q.1) q.2))) := by
    have h1 : Measurable (fun q : UnitAddCircle × T2 => g₁ q.2) := hg₁.comp measurable_snd
    have h2 : Measurable (fun q : UnitAddCircle × T2 => g₂ (shiftL L (uVec q.1) q.2)) :=
      hg₂.comp ((measurable_shiftL_uncurry L).comp ((uVec_measurable.comp measurable_fst).prodMk measurable_snd))
    have h3 : Measurable (fun q : UnitAddCircle × T2 => g₃ (shiftL L (Complex.I * (H : ℂ) * uVec q.1) q.2)) :=
      hg₃.comp ((measurable_shiftL_uncurry L).comp
        ((measurable_const.mul (uVec_measurable.comp measurable_fst)).prodMk measurable_snd))
    exact hG_cont.measurable.comp (h1.prodMk (h2.prodMk h3))
  have hint_prod : Integrable (fun q : UnitAddCircle × T2 =>
      G (g₁ q.2) (g₂ (shiftL L (uVec q.1) q.2)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec q.1) q.2)))
      ((MeasureTheory.volume : Measure UnitAddCircle).prod MeasureTheory.volume) :=
    ⟨hm_prod.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max M 0)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact (hG_bd _ _ _ (hg₁01 _) (hg₂01 _) (hg₃01 _)).trans (le_max_left M 0))⟩
  refine ⟨fun φ => ?_, hint_prod.integral_prod_left⟩
  have hm_x : Measurable (fun x : T2 =>
      G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) :=
    hm_prod.comp (measurable_const.prodMk measurable_id)
  exact ⟨hm_x.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max M 0)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (hG_bd _ _ _ (hg₁01 _) (hg₂01 _) (hg₃01 _)).trans (le_max_left M 0))⟩

/-- Global Lipschitz bound for `smoothArcL ε` on `[0, 1]³` (via `RelativeError.weightedArcL_lipschitz`). -/
lemma smoothArcL_lipschitz_cube {ε a b c a' b' c' : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (ha' : a' ∈ Set.Icc 0 1) (hb' : b' ∈ Set.Icc 0 1) (hc' : c' ∈ Set.Icc 0 1) :
    |smoothArcL ε a' b' c' - smoothArcL ε a b c| ≤ 162000 * (|a' - a| + |b' - b| + |c' - c|) := by
  have h := Graham.RelativeError.weightedArcL_lipschitz
    betaDensity_continuous betaDensity_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity_le abs_betaDensity_le abs_betaDensity_le
    hε ha hb hc ha' hb' hc'
  have h1mε : 1 - ε ≤ 1 := by linarith [hε.1]
  have hd_nn : 0 ≤ |a' - a| + |b' - b| + |c' - c| := by positivity
  exact h.trans (by nlinarith)

/-- `L²` stability of triple triangle averages for any Lipschitz continuous `G` on `[0, 1]³`. -/
lemma abs_triple_integral_sub_le_L2 {L H M C : ℝ} (hC : 0 ≤ C)
    {G : ℝ → ℝ → ℝ → ℝ} (hG_cont : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2))
    (hG_bd : ∀ a b c, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |G a b c| ≤ M)
    (hG_lip : ∀ a b c a' b' c',
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      a' ∈ Set.Icc (0 : ℝ) 1 → b' ∈ Set.Icc 0 1 → c' ∈ Set.Icc 0 1 →
      |G a' b' c' - G a b c| ≤ C * (|a' - a| + |b' - b| + |c' - c|))
    {g₁ g₂ g₃ h₁ h₂ h₃ : T2 → ℝ}
    (hg₁ : Measurable g₁) (hg₁01 : ∀ x, g₁ x ∈ Set.Icc 0 1)
    (hg₂ : Measurable g₂) (hg₂01 : ∀ x, g₂ x ∈ Set.Icc 0 1)
    (hg₃ : Measurable g₃) (hg₃01 : ∀ x, g₃ x ∈ Set.Icc 0 1)
    (hh₁ : Measurable h₁) (hh₁01 : ∀ x, h₁ x ∈ Set.Icc 0 1)
    (hh₂ : Measurable h₂) (hh₂01 : ∀ x, h₂ x ∈ Set.Icc 0 1)
    (hh₃ : Measurable h₃) (hh₃01 : ∀ x, h₃ x ∈ Set.Icc 0 1) :
    |(∫ φ : UnitAddCircle, ∫ x : T2,
        G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) -
     (∫ φ : UnitAddCircle, ∫ x : T2,
        G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))| ≤
      C * (Real.sqrt (∫ x : T2, (g₁ x - h₁ x) ^ 2) +
           Real.sqrt (∫ x : T2, (g₂ x - h₂ x) ^ 2) +
           Real.sqrt (∫ x : T2, (g₃ x - h₃ x) ^ 2)) := by
  obtain ⟨hg_x, hg_p⟩ := integrable_triple_of_cont_bd (L := L) (H := H) hG_cont hG_bd
    hg₁ hg₁01 hg₂ hg₂01 hg₃ hg₃01
  obtain ⟨hh_x, hh_p⟩ := integrable_triple_of_cont_bd (L := L) (H := H) hG_cont hG_bd
    hh₁ hh₁01 hh₂ hh₂01 hh₃ hh₃01
  have hL1_le_L2 : ∀ {u v : T2 → ℝ}, Measurable u → (∀ x, u x ∈ Set.Icc 0 1) →
      Measurable v → (∀ x, v x ∈ Set.Icc 0 1) →
      ∫ x : T2, |u x - v x| ≤ Real.sqrt (∫ x : T2, (u x - v x) ^ 2) := by
    intro u v hu hu01 hv hv01
    have hbd : ∀ x : T2, |u x - v x| ≤ 1 := fun x =>
      abs_le.mpr ⟨by linarith [(hu01 x).1, (hv01 x).2], by linarith [(hu01 x).2, (hv01 x).1]⟩
    have hm_abs : Measurable (fun x : T2 => |u x - v x|) :=
      continuous_abs.measurable.comp (hu.sub hv)
    have hi_abs : Integrable (fun x : T2 => |u x - v x|) MeasureTheory.volume :=
      (memLp_of_measurable_bounded hm_abs (M := 1) fun x => by rw [abs_abs]; exact hbd x).integrable one_le_two
    have hi_sq : Integrable (fun x : T2 => |u x - v x| ^ 2) MeasureTheory.volume :=
      (memLp_of_measurable_bounded hm_abs (M := 1) fun x => by rw [abs_abs]; exact hbd x).integrable_sq
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := MeasureTheory.volume)
      hi_sq (integrable_const ((1 : ℝ) ^ 2)) (by simpa using hi_abs)
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one,
      sq_abs] at hcs
    exact (le_abs_self _).trans hcs
  have hphi_bd : ∀ φ : UnitAddCircle,
      |(∫ x : T2, G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) -
       (∫ x : T2, G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))| ≤
      C * (Real.sqrt (∫ x : T2, (g₁ x - h₁ x) ^ 2) +
           Real.sqrt (∫ x : T2, (g₂ x - h₂ x) ^ 2) +
           Real.sqrt (∫ x : T2, (g₃ x - h₃ x) ^ 2)) := by
    intro φ
    rw [← integral_sub (hg_x φ) (hh_x φ)]
    have hd1 : Integrable (fun x : T2 => |g₁ x - h₁ x|) MeasureTheory.volume :=
      (memLp_of_measurable_bounded (continuous_abs.measurable.comp (hg₁.sub hh₁)) (M := 1) fun x => by
        dsimp only [Function.comp_apply, Pi.sub_apply]
        rw [abs_abs]
        exact abs_le.mpr ⟨by linarith [(hg₁01 x).1, (hh₁01 x).2], by linarith [(hg₁01 x).2, (hh₁01 x).1]⟩).integrable one_le_two
    have hd2 : Integrable (fun x : T2 => |g₂ (shiftL L (uVec φ) x) - h₂ (shiftL L (uVec φ) x)|) MeasureTheory.volume :=
      (memLp_of_measurable_bounded
        (continuous_abs.measurable.comp ((hg₂.sub hh₂).comp (continuous_shiftL_right L (uVec φ)).measurable))
        (M := 1) fun x => by
          dsimp only [Function.comp_apply, Pi.sub_apply]
          rw [abs_abs]
          have hg2x := hg₂01 (shiftL L (uVec φ) x)
          have hh2x := hh₂01 (shiftL L (uVec φ) x)
          exact abs_le.mpr ⟨by linarith [hg2x.1, hh2x.2], by linarith [hg2x.2, hh2x.1]⟩).integrable one_le_two
    have hd3 : Integrable (fun x : T2 => |g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x) - h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)|) MeasureTheory.volume :=
      (memLp_of_measurable_bounded
        (continuous_abs.measurable.comp ((hg₃.sub hh₃).comp (continuous_shiftL_right L (Complex.I * (H : ℂ) * uVec φ)).measurable))
        (M := 1) fun x => by
          dsimp only [Function.comp_apply, Pi.sub_apply]
          rw [abs_abs]
          have hg3x := hg₃01 (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)
          have hh3x := hh₃01 (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)
          exact abs_le.mpr ⟨by linarith [hg3x.1, hh3x.2], by linarith [hg3x.2, hh3x.1]⟩).integrable one_le_two
    have hd12 : Integrable (fun x : T2 => |g₁ x - h₁ x| + |g₂ (shiftL L (uVec φ) x) - h₂ (shiftL L (uVec φ) x)|) MeasureTheory.volume :=
      hd1.add hd2
    have hd123 : Integrable (fun x : T2 => |g₁ x - h₁ x| + |g₂ (shiftL L (uVec φ) x) - h₂ (shiftL L (uVec φ) x)| +
        |g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x) - h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)|) MeasureTheory.volume :=
      hd12.add hd3
    have hnorm : |∫ x : T2, (G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) -
        G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))| ≤
        ∫ x : T2, |G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) -
          G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x : T2 => G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) -
          G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))
    have hmono := integral_mono ((hg_x φ).sub (hh_x φ)).abs (hd123.const_mul C) fun x =>
      hG_lip _ _ _ _ _ _ (hh₁01 _) (hh₂01 _) (hh₃01 _) (hg₁01 _) (hg₂01 _) (hg₃01 _)
    rw [integral_const_mul, integral_add hd12 hd3, integral_add hd1 hd2,
      integral_shiftL L (uVec φ) (fun y => |g₂ y - h₂ y|),
      integral_shiftL L (Complex.I * (H : ℂ) * uVec φ) (fun y => |g₃ y - h₃ y|)] at hmono
    have h1 := hL1_le_L2 hg₁ hg₁01 hh₁ hh₁01
    have h2 := hL1_le_L2 hg₂ hg₂01 hh₂ hh₂01
    have h3 := hL1_le_L2 hg₃ hg₃01 hh₃ hh₃01
    exact (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  rw [← integral_sub hg_p hh_p]
  have hnorm_p := norm_integral_le_integral_norm (μ := (MeasureTheory.volume : Measure UnitAddCircle))
    (fun φ : UnitAddCircle =>
      (∫ x : T2, G (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) -
      (∫ x : T2, G (h₁ x) (h₂ (shiftL L (uVec φ) x)) (h₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))))
  simp only [Real.norm_eq_abs] at hnorm_p
  have hmono_p := integral_mono (hg_p.sub hh_p).abs
    (integrable_const (C * (Real.sqrt (∫ x : T2, (g₁ x - h₁ x) ^ 2) +
      Real.sqrt (∫ x : T2, (g₂ x - h₂ x) ^ 2) +
      Real.sqrt (∫ x : T2, (g₃ x - h₃ x) ^ 2)))) hphi_bd
  simp only [integral_const, probReal_univ, one_smul] at hmono_p
  exact hnorm_p.trans hmono_p

/-- Convergence `psiSmooth L H σ ε → psiRaw L H ε` as `σ → 0⁺` via `TorusFourier.gaussAvg_L2_tendsto`. -/
lemma psiSmooth_tendsto_psiRaw {L H ε : ℝ} (hH : 0 < H) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    Tendsto (fun σ : ℝ => psiSmooth L H σ ε f₁ f₂ f₃) (𝓝[>] 0) (𝓝 (psiRaw L H ε f₁ f₂ f₃)) := by
  have h1 : Tendsto (fun σ : ℝ => Real.sqrt (∫ x : T2, (gaussAvg L σ f₁ x - f₁ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (gaussAvg_L2_tendsto (L := L) hf₁ hf₁01)
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have h2 : Tendsto (fun σ : ℝ => Real.sqrt (∫ x : T2, (gaussAvg L σ f₂ x - f₂ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (gaussAvg_L2_tendsto (L := L) hf₂ hf₂01)
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hH_mul : Tendsto (fun σ : ℝ => H * σ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun σ : ℝ => H * σ) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact mul_pos hH hσ
  have h3 : Tendsto (fun σ : ℝ => Real.sqrt (∫ x : T2, (gaussAvg L (H * σ) f₃ x - f₃ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp ((gaussAvg_L2_tendsto (L := L) hf₃ hf₃01).comp hH_mul)
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hsum : Tendsto (fun σ : ℝ => 162000 * (
      Real.sqrt (∫ x : T2, (gaussAvg L σ f₁ x - f₁ x) ^ 2) +
      Real.sqrt (∫ x : T2, (gaussAvg L σ f₂ x - f₂ x) ^ 2) +
      Real.sqrt (∫ x : T2, (gaussAvg L (H * σ) f₃ x - f₃ x) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((h1.add h2).add h3).const_mul (162000 : ℝ)
    simpa only [add_zero, mul_zero] using h
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hsum) δ hδ] with σ hσ hlt
  rw [Real.dist_eq] at hlt ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hbd : |psiSmooth L H σ ε f₁ f₂ f₃ - psiRaw L H ε f₁ f₂ f₃| ≤
      162000 * (Real.sqrt (∫ x : T2, (gaussAvg L σ f₁ x - f₁ x) ^ 2) +
                Real.sqrt (∫ x : T2, (gaussAvg L σ f₂ x - f₂ x) ^ 2) +
                Real.sqrt (∫ x : T2, (gaussAvg L (H * σ) f₃ x - f₃ x) ^ 2)) := by
    rw [psiSmooth_eq_triple, psiRaw]
    exact abs_triple_integral_sub_le_L2 (L := L) (H := H) (M := 1) (C := 162000) (by norm_num)
      (smoothArcL_continuous ε)
      (fun a b c ha hb hc => by
        rw [abs_of_nonneg (smoothArcL_nonneg hε ha hb hc)]
        exact smoothArcL_le_one hε ha hb hc)
      (fun a b c a' b' c' ha hb hc ha' hb' hc' => smoothArcL_lipschitz_cube hε ha hb hc ha' hb' hc')
      (gaussAvg_measurable hf₁) (gaussAvg_mem_Icc hσ hf₁ hf₁01)
      (gaussAvg_measurable hf₂) (gaussAvg_mem_Icc hσ hf₂ hf₂01)
      (gaussAvg_measurable hf₃) (gaussAvg_mem_Icc (mul_pos hH hσ) hf₃ hf₃01)
      hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  exact hbd.trans_lt hlt

/-- Properties of the geometric scale ladder `rScale R (H^(1/20)) θ₀`. -/
lemma rScale_ladder_props {H R θ₀ : ℝ} (hH : 2 ≤ H) (hR : 0 < R) (hRH : R ≤ H ^ (-(1 : ℝ) / 5))
    (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) :
    let Q := H ^ ((1 : ℝ) / 20)
    (∀ j : ℕ, 0 < rScale R Q θ₀ j) ∧
    (∀ j : ℕ, rScale R Q θ₀ (j + 1) ≤ rScale R Q θ₀ j) ∧
    (∀ j : ℕ, rScale R Q θ₀ j ≤ H ^ (-(1 : ℝ) / 5)) ∧
    (∀ j : ℕ, rScale R Q θ₀ j / rScale R Q θ₀ (j + 1) ≤ H ^ ((1 : ℝ) / 10)) ∧
    Tendsto (fun M : ℕ => rScale R Q θ₀ M) atTop (𝓝[>] 0) := by
  intro Q
  have hHpos : 0 < H := by linarith
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hHpos _
  have hQ1 : 1 < Q := Real.one_lt_rpow (by linarith) (by norm_num)
  have hQ2 : Q ^ (2 : ℝ) = H ^ ((1 : ℝ) / 10) := by
    dsimp only [Q]; rw [← Real.rpow_mul hHpos.le]; congr 1; norm_num
  have hpos : ∀ j, 0 < rScale R Q θ₀ j := fun j => rScale_pos hR hQpos j
  have hmono : ∀ j, rScale R Q θ₀ (j + 1) ≤ rScale R Q θ₀ j := by
    intro j; cases j with
    | zero =>
      dsimp only [rScale]
      have h1 : Q ^ (-((0 + 1 : ℕ) : ℝ) - θ₀) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hQ1.le (by push_cast; linarith [hθ₀.1])
      nlinarith
    | succ k =>
      dsimp only [rScale]
      have h1 : Q ^ (-((k + 1 + 1 : ℕ) : ℝ) - θ₀) ≤ Q ^ (-((k + 1 : ℕ) : ℝ) - θ₀) :=
        Real.rpow_le_rpow_of_exponent_le hQ1.le (by push_cast; linarith)
      exact mul_le_mul_of_nonneg_left h1 hR.le
  have hle : ∀ j, rScale R Q θ₀ j ≤ H ^ (-(1 : ℝ) / 5) := by
    intro j; induction j with
    | zero => exact hRH
    | succ k ih => exact (hmono k).trans ih
  have hrat : ∀ j, rScale R Q θ₀ j / rScale R Q θ₀ (j + 1) ≤ H ^ ((1 : ℝ) / 10) := by
    intro j; cases j with
    | zero =>
      dsimp only [rScale]
      have heq : R / (R * Q ^ (-((0 + 1 : ℕ) : ℝ) - θ₀)) = Q ^ (1 + θ₀) := by
        rw [div_mul_eq_div_div, div_self hR.ne', one_div, ← Real.rpow_neg hQpos.le]
        congr 1; push_cast; ring
      rw [heq, ← hQ2]
      exact Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith [hθ₀.2])
    | succ k =>
      dsimp only [rScale]
      have heq : (R * Q ^ (-((k + 1 : ℕ) : ℝ) - θ₀)) / (R * Q ^ (-((k + 1 + 1 : ℕ) : ℝ) - θ₀)) = Q ^ (1 : ℝ) := by
        rw [mul_div_mul_left _ _ hR.ne', ← Real.rpow_sub hQpos]
        congr 1; push_cast; ring
      rw [heq, ← hQ2]
      exact Real.rpow_le_rpow_of_exponent_le hQ1.le (by norm_num)
  have htend : Tendsto (fun M : ℕ => rScale R Q θ₀ M) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun M => hpos M)
    have hgeom : Tendsto (fun M : ℕ => R * (Q⁻¹) ^ M) atTop (𝓝 0) := by
      have hinv1 : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ1
      have h0 : Tendsto (fun M : ℕ => (Q⁻¹) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQpos.le) hinv1
      simpa using h0.const_mul R
    refine squeeze_zero' (Eventually.of_forall fun M => (hpos M).le) ?_ hgeom
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    cases M with
    | zero => omega
    | succ k =>
      dsimp only [rScale]
      have hexp : Q ^ (-((k + 1 : ℕ) : ℝ) - θ₀) ≤ (Q⁻¹) ^ (k + 1) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hQpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith [hθ₀.1])
      exact mul_le_mul_of_nonneg_left hexp hR.le
  exact ⟨hpos, hmono, hle, hrat, htend⟩

/-- Telescoped Part I inequality: for fixed `ε ∈ (0, 1/2)` and
`lam > 0`, `psiSmooth L H R ε` is bounded above by `psiRaw L H ε` plus explicit `lam`, `H^(-1/10)`,
and `U_tot` errors. -/
theorem telescoped_smoothArcL_bound (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {ε lam : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hlam : 0 < lam) :
    ∃ C_lam : ℝ, 0 ≤ C_lam ∧
      ∀ {L H R : ℝ}, 0 < L → 2 ≤ H → 0 < R → R ≤ H ^ (-(1 : ℝ) / 5) →
        ∀ {f₁ f₂ f₃ : T2 → ℝ},
          Measurable f₁ → (∀ x, f₁ x ∈ Set.Icc 0 1) →
          Measurable f₂ → (∀ x, f₂ x ∈ Set.Icc 0 1) →
          Measurable f₃ → (∀ x, f₃ x ∈ Set.Icc 0 1) →
          let U₀ := specU L 1 R f₁ + specU L 1 R f₂ + specU L H R f₃
          let U_tot := U₀ + 180 / Real.log H
          let K_ε := 99 * lipConst1 ε + 27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε)
          psiSmooth L H R ε f₁ f₂ f₃ ≤
            psiRaw L H ε f₁ f₂ f₃ +
            (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * 249 +
            C_lam * (U_tot + Real.sqrt U_tot * Real.sqrt 249) := by
  obtain ⟨C_lam, hClam, hStep⟩ := single_step_smoothArcL_lower_bound hCI hε hlam
  refine ⟨C_lam, hClam, ?_⟩
  intro L H R hL hH hR hRH f₁ f₂ f₃ hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 U₀ U_tot K_ε
  have hHpos : 0 < H := by linarith
  have hε01 : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, by linarith [hε.2]⟩
  set Q : ℝ := H ^ ((1 : ℝ) / 20)
  have hlogQ : Real.log Q = (1 / 20 : ℝ) * Real.log H := by
    dsimp only [Q]; rw [Real.log_rpow hHpos]
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have h9logQ : 9 / Real.log Q = 180 / Real.log H := by
    rw [hlogQ]; field_simp [hlogH_pos.ne']; ring
  obtain ⟨θ₀, hθ₀, hsumU, hsumE, htsumU, htsumE⟩ :=
    exists_torus_shift_U_E (L := L) hH hR hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
  obtain ⟨hr_pos, hr_mono, hr_le, hr_rat, hr_tend⟩ := rScale_ladder_props hH hR hRH hθ₀
  let rseq : ℕ → ℝ := rScale R Q θ₀
  let Ψ : ℕ → ℝ := fun j => psiSmooth L H (rseq j) ε f₁ f₂ f₃
  let U : ℕ → ℝ := fun j => specU L 1 (rseq j) f₁ + specU L 1 (rseq j) f₂ + specU L H (rseq j) f₃
  let E : ℕ → ℝ := fun j =>
    specE L 1 H (rseq j) (rseq (j + 1)) f₁ +
    specE L 1 H (rseq j) (rseq (j + 1)) f₂ +
    specE L H H (rseq j) (rseq (j + 1)) f₃
  have hU_nn : ∀ j, 0 ≤ U j := fun _ =>
    add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hE_nn : ∀ j, 0 ≤ E j := fun _ =>
    add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hUtot_nn : 0 ≤ U_tot := add_nonneg (hU_nn 0) (by positivity)
  have hK_nn : 0 ≤ K_ε := by
    have hε_pos : 0 < ε := hε.1; have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
    dsimp only [K_ε]; unfold lipConst1; positivity
  -- Partial sum bound for every `M : ℕ`.
  have hM_bound : ∀ M : ℕ,
      psiSmooth L H R ε f₁ f₂ f₃ ≤
        Ψ M + (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * 249 +
        C_lam * (U_tot + Real.sqrt U_tot * Real.sqrt 249) := by
    intro M
    have htel := partI_telescope_lower_bound (C := 11) (C_lam := C_lam) (lam := lam)
      (δ := K_ε * H ^ (-(1 : ℝ) / 10)) hClam Ψ U E hU_nn hE_nn M fun j _ =>
      hStep hL hH (hr_pos (j + 1)) (hr_mono j) (hr_le j) (hr_rat j)
        hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
    have hsumE_le : ∑ j ∈ Finset.range M, E j ≤ 249 :=
      (hsumE.sum_le_tsum (Finset.range M) fun j _ => hE_nn j).trans htsumE
    have hsumU_le : ∑ j ∈ Finset.range M, U j ≤ U_tot := by
      cases M with
      | zero => simp [hUtot_nn]
      | succ M' =>
        rw [Finset.sum_range_succ']
        have htail : ∑ k ∈ Finset.range M', U (k + 1) ≤ 9 / Real.log Q :=
          (hsumU.sum_le_tsum (Finset.range M') fun k _ => hU_nn (k + 1)).trans htsumU
        have hU0_eq : U 0 = U₀ := rfl
        dsimp only [U_tot]; linarith
    have hE_part : (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * (∑ j ∈ Finset.range M, E j) ≤
        (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * 249 :=
      mul_le_mul_of_nonneg_left hsumE_le (by positivity)
    have hU_part : C_lam * ((∑ j ∈ Finset.range M, U j) +
          Real.sqrt (∑ j ∈ Finset.range M, U j) * Real.sqrt (∑ j ∈ Finset.range M, E j)) ≤
        C_lam * (U_tot + Real.sqrt U_tot * Real.sqrt 249) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hsumU_le ?_) hClam
      exact mul_le_mul (Real.sqrt_le_sqrt hsumU_le) (Real.sqrt_le_sqrt hsumE_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hΨ0 : Ψ 0 = psiSmooth L H R ε f₁ f₂ f₃ := rfl
    linarith
  -- Pass `M → ∞` using `psiSmooth_tendsto_psiRaw`.
  have hΨ_lim : Tendsto Ψ atTop (𝓝 (psiRaw L H ε f₁ f₂ f₃)) :=
    (psiSmooth_tendsto_psiRaw hHpos hε01 hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01).comp hr_tend
  have hrhs_lim : Tendsto (fun M : ℕ =>
      Ψ M + (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * 249 +
      C_lam * (U_tot + Real.sqrt U_tot * Real.sqrt 249)) atTop
      (𝓝 (psiRaw L H ε f₁ f₂ f₃ + (11 * lam + K_ε * H ^ (-(1 : ℝ) / 10)) * 249 +
        C_lam * (U_tot + Real.sqrt U_tot * Real.sqrt 249))) :=
    (hΨ_lim.add_const _).add_const _
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hM_bound)

/-- Uniform `18 ε` comparison between `psiSmooth`/`arcLGauss` and `psiRaw`/`arcLRaw`. -/
lemma abs_psi_sub_arcL_le {L H ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {g₁ g₂ g₃ : T2 → ℝ}
    (hg₁ : Measurable g₁) (hg₁01 : ∀ x, g₁ x ∈ Set.Icc 0 1)
    (hg₂ : Measurable g₂) (hg₂01 : ∀ x, g₂ x ∈ Set.Icc 0 1)
    (hg₃ : Measurable g₃) (hg₃01 : ∀ x, g₃ x ∈ Set.Icc 0 1) :
    |(∫ φ : UnitAddCircle, ∫ x : T2,
        smoothArcL ε (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) -
     (∫ φ : UnitAddCircle, ∫ x : T2,
        arcL (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))| ≤
      18 * ε := by
  obtain ⟨hs_x, hs_p⟩ := integrable_triple_of_cont_bd (L := L) (H := H) (M := 1)
    (smoothArcL_continuous ε)
    (fun a b c ha hb hc => by rw [abs_of_nonneg (smoothArcL_nonneg hε ha hb hc)]; exact smoothArcL_le_one hε ha hb hc)
    hg₁ hg₁01 hg₂ hg₂01 hg₃ hg₃01
  obtain ⟨ha_x, ha_p⟩ := integrable_triple_of_cont_bd (L := L) (H := H) (M := 1)
    arcL_continuous
    (fun a b c ha hb hc => by
      rw [abs_of_nonneg (arcL_nonneg ha hb hc)]
      have hlip := arcL_lipschitz ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ha hb hc
      have h0 : arcL 0 0 0 = 0 := (Graham.ArcOverlap.arcL_eq_zero_iff_Phi_eq_zero
        ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩).mpr (by simp [Phi])
      rw [h0, sub_zero, abs_of_nonneg (arcL_nonneg ha hb hc)] at hlip
      have : arcL a b c ≤ 1 := by
        have h1 := Graham.TriangleMotion.smoothArcL_approx_arcL (ε := 0) ⟨le_rfl, zero_le_one⟩ ha hb hc
        have h2 := smoothArcL_le_one (ε := 0) ⟨le_rfl, zero_le_one⟩ ha hb hc
        have h3 := (abs_le.mp h1).1
        linarith
      exact this)
    hg₁ hg₁01 hg₂ hg₂01 hg₃ hg₃01
  rw [← integral_sub hs_p ha_p]
  have hnorm_p := norm_integral_le_integral_norm (μ := (MeasureTheory.volume : Measure UnitAddCircle))
    (fun φ : UnitAddCircle =>
      (∫ x : T2, smoothArcL ε (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))) -
      (∫ x : T2, arcL (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x))))
  simp only [Real.norm_eq_abs] at hnorm_p
  have hmono_p := integral_mono (hs_p.sub ha_p).abs (integrable_const (18 * ε)) fun φ => by
    dsimp only [Pi.sub_apply]
    rw [← integral_sub (hs_x φ) (ha_x φ)]
    have hnorm_x := norm_integral_le_integral_norm (μ := (MeasureTheory.volume : Measure T2))
      (fun x : T2 => smoothArcL ε (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)) -
        arcL (g₁ x) (g₂ (shiftL L (uVec φ) x)) (g₃ (shiftL L (Complex.I * (H : ℂ) * uVec φ) x)))
    simp only [Real.norm_eq_abs] at hnorm_x
    have hmono_x := integral_mono ((hs_x φ).sub (ha_x φ)).abs (integrable_const (18 * ε)) fun x => by
      dsimp only [Pi.sub_apply]
      exact smoothArcL_approx_arcL hε (hg₁01 _) (hg₂01 _) (hg₃01 _)
    simp only [integral_const, probReal_univ, one_smul] at hmono_x
    exact hnorm_x.trans hmono_x
  simp only [integral_const, probReal_univ, one_smul] at hmono_p
  exact hnorm_p.trans hmono_p

/-- Transfer of vanishing in mean on `T2 × UnitAddCircle` between `Phi` and `arcL`. -/
lemma tendsto_zero_of_pointwise_transfer {L H : ℕ → ℝ}
    {g₁ g₂ g₃ : ℕ → T2 → ℝ}
    (hg₁ : ∀ n, Measurable (g₁ n)) (hg₁01 : ∀ n x, g₁ n x ∈ Set.Icc (0 : ℝ) 1)
    (hg₂ : ∀ n, Measurable (g₂ n)) (hg₂01 : ∀ n x, g₂ n x ∈ Set.Icc (0 : ℝ) 1)
    (hg₃ : ∀ n, Measurable (g₃ n)) (hg₃01 : ∀ n x, g₃ n x ∈ Set.Icc (0 : ℝ) 1)
    {F G : ℝ → ℝ → ℝ → ℝ}
    (hF_cont : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hG_cont : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2))
    (hF_nn : ∀ a b c, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → 0 ≤ F a b c)
    (hF_bd : ∀ a b c, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |F a b c| ≤ 2)
    (hG_bd : ∀ a b c, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |G a b c| ≤ 2)
    (htransfer : ∀ η > 0, ∃ C ≥ 0, ∀ a b c : ℝ,
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → F a b c ≤ η + C * G a b c)
    (hG_lim : Tendsto (fun n => ∫ φ : UnitAddCircle, ∫ x : T2,
      G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ φ : UnitAddCircle, ∫ x : T2,
      F (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨C, hC0, hC⟩ := htransfer (η / 2) (by linarith)
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [(Metric.tendsto_nhds.mp hG_lim) (η / (2 * (C + 1))) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  obtain ⟨hFx, hFp⟩ := integrable_triple_of_cont_bd (L := L n) (H := H n) hF_cont hF_bd
    (hg₁ n) (hg₁01 n) (hg₂ n) (hg₂01 n) (hg₃ n) (hg₃01 n)
  obtain ⟨hGx, hGp⟩ := integrable_triple_of_cont_bd (L := L n) (H := H n) hG_cont hG_bd
    (hg₁ n) (hg₁01 n) (hg₂ n) (hg₂01 n) (hg₃ n) (hg₃01 n)
  have hnn : 0 ≤ ∫ φ : UnitAddCircle, ∫ x : T2,
      F (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)) :=
    integral_nonneg fun φ => integral_nonneg fun x => hF_nn _ _ _ (hg₁01 n _) (hg₂01 n _) (hg₃01 n _)
  rw [abs_of_nonneg hnn]
  have hle_phi : ∀ φ : UnitAddCircle,
      ∫ x : T2, F (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)) ≤
      η / 2 + C * ∫ x : T2, G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)) := fun φ => by
    have hrhs : Integrable (fun x : T2 => η / 2 +
        C * G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x))) MeasureTheory.volume :=
      (integrable_const _).add ((hGx φ).const_mul C)
    have hm := integral_mono (hFx φ) hrhs fun x => hC _ _ _ (hg₁01 n _) (hg₂01 n _) (hg₃01 n _)
    rw [integral_add (integrable_const _) ((hGx φ).const_mul C), integral_const, integral_const_mul] at hm
    simpa using hm
  have hrhs_p : Integrable (fun φ : UnitAddCircle => η / 2 +
      C * ∫ x : T2, G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x))) MeasureTheory.volume :=
    (integrable_const _).add (hGp.const_mul C)
  have hm := integral_mono hFp hrhs_p hle_phi
  rw [integral_add (integrable_const _) (hGp.const_mul C), integral_const, integral_const_mul] at hm
  simp only [probReal_univ, one_smul] at hm
  have hG_ub : ∫ φ : UnitAddCircle, ∫ x : T2,
      G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x)) <
      η / (2 * (C + 1)) := lt_of_le_of_lt (le_abs_self _) hn
  have hmul : C * (∫ φ : UnitAddCircle, ∫ x : T2,
      G (g₁ n x) (g₂ n (shiftL (L n) (uVec φ) x)) (g₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * uVec φ) x))) ≤
      C * (η / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hG_ub.le hC0
  have hCfrac : C * (η / (2 * (C + 1))) < η / 2 := by
    have h1 : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
    calc C * (η / (2 * (C + 1))) = (C / (C + 1)) * (η / 2) := by field_simp [hC1.ne']
      _ < 1 * (η / 2) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ = η / 2 := one_mul _
  linarith

/-- Annulus-vanishing implies `specU → 0` and `∫ (torusDiskAvg - gaussAvg)² → 0`. -/
lemma annulus_vanishing_to_U_and_disk {L D r : ℕ → ℝ}
    (hD : ∀ n, 0 < D n) (hr : ∀ n, 0 < r n)
    {f : ℕ → T2 → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf01 : ∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1)
    (hgap : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k ≤ K
        then energy (f n) k else 0) atTop (𝓝 0)) :
    Tendsto (fun n => specU (L n) (D n) (r n) (f n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x : T2, (torusDiskAvg (L n) (D n * r n) (f n) x - gaussAvg (L n) (D n * r n) (f n) x) ^ 2)
      atTop (𝓝 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro η hη
    set K : ℝ := max 2 ((2 / η) ^ 2 + 1)
    have hK1 : 1 < K := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    have hK_gt : (2 / η) ^ 2 < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hinv_sqrt : 1 / Real.sqrt K < η / 2 := by
      have hsq : 2 / η < Real.sqrt K := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / η)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hK_gt
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) zero_lt_two]
      have hmul := mul_lt_mul_of_pos_right hsq hη
      have : (2 / η) * η = 2 := by field_simp [hη.ne']
      linarith
    filter_upwards [(Metric.tendsto_nhds.mp (hgap K hK1)) (η / 2) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    rw [abs_of_nonneg (specU_nonneg _ _ _ _)]
    have hbd := specU_le_annulus (L := L n) (D := D n) (r := r n) hK1 (hf n) (hf01 n)
    have hle : (∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k ≤ K
        then energy (f n) k else 0) < η / 2 := lt_of_le_of_lt (le_abs_self _) hn
    linarith
  · rw [Metric.tendsto_nhds]
    intro η hη
    set K : ℝ := max 2 (882 / η + 1)
    have hK1 : 1 < K := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    have hK_gt : 882 / η < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h441 : 441 / K < η / 2 := by
      rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
      have hmul := mul_lt_mul_of_pos_right hK_gt hη
      have : (882 / η) * η = 882 := by field_simp [hη.ne']
      linarith
    filter_upwards [(Metric.tendsto_nhds.mp (hgap K hK1)) (η / 8) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hbd := torusDiskAvg_sub_gaussAvg_L2_le (L := L n) (r := D n * r n) (K := K)
      (mul_pos (hD n) (hr n)) hK1 (hf n) (hf01 n)
    have hopen_le_closed :
        (∑' k : Fin 2 → ℤ, if 1 / K < (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k < K
          then energy (f n) k else 0) ≤
        ∑' k : Fin 2 → ℤ, if 1 / K ≤ (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k ≤ K
          then energy (f n) k else 0 := by
      have hsum_c : Summable (fun k : Fin 2 → ℤ =>
          if 1 / K ≤ (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k ≤ K
          then energy (f n) k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact energy_nonneg _ _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact energy_nonneg _ _])
          (summable_energy (memLp_of_Icc (hf n) (hf01 n)))
      have hsum_o : Summable (fun k : Fin 2 → ℤ =>
          if 1 / K < (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k < K
          then energy (f n) k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact energy_nonneg _ _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact energy_nonneg _ _])
          (summable_energy (memLp_of_Icc (hf n) (hf01 n)))
      refine hsum_o.tsum_le_tsum (fun k => ?_) hsum_c
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨h1.1.le, h1.2.le⟩
      · exact energy_nonneg _ _
      · exact le_rfl
    have hle : (∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (D n * r n) * freqNorm (L n) k ∧ (D n * r n) * freqNorm (L n) k ≤ K
        then energy (f n) k else 0) < η / 8 := lt_of_le_of_lt (le_abs_self _) hn
    linarith

/-- Part I, Eq. (1):
sequential torus smoothing at unequal scales `(r_n, r_n, H_n r_n)` under vanishing
outer-annulus spectral energy. -/
theorem eq1_torus_smoothing (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {L H r : ℕ → ℝ}
    (hL : ∀ n, 0 < L n)
    (hH2 : ∀ n, 2 ≤ H n)
    (hH_top : Tendsto H atTop atTop)
    (hr_pos : ∀ n, 0 < r n)
    (hr_le : ∀ n, r n ≤ (H n) ^ (-(1 : ℝ) / 5))
    {f₁ f₂ f₃ : ℕ → T2 → ℝ}
    (hf₁ : ∀ n, Measurable (f₁ n)) (hf₁01 : ∀ n x, f₁ n x ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ n, Measurable (f₂ n)) (hf₂01 : ∀ n x, f₂ n x ∈ Set.Icc (0 : ℝ) 1)
    (hf₃ : ∀ n, Measurable (f₃ n)) (hf₃01 : ∀ n x, f₃ n x ∈ Set.Icc (0 : ℝ) 1)
    (hgap₁ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k ≤ K
        then energy (f₁ n) k else 0) atTop (𝓝 0))
    (hgap₂ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k ≤ K
        then energy (f₂ n) k else 0) atTop (𝓝 0))
    (hgap₃ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (H n * r n) * freqNorm (L n) k ∧ (H n * r n) * freqNorm (L n) k ≤ K
        then energy (f₃ n) k else 0) atTop (𝓝 0))
    (hPhi_in : Tendsto (fun n =>
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (f₁ n x)
              (f₂ n (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (f₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (torusDiskAvg (L n) (r n) (f₁ n) x)
              (torusDiskAvg (L n) (r n) (f₂ n) (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg (L n) (H n * r n) (f₃ n)
                (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      atTop (𝓝 0) := by
  have hHpos : ∀ n, 0 < H n := fun n => by linarith [hH2 n]
  -- Rewrite input and output integrals via `UnitAddCircle`.
  have hphiRaw_lim : Tendsto (fun n => phiRaw (L n) (H n) (f₁ n) (f₂ n) (f₃ n)) atTop (𝓝 0) := by
    have heq : ∀ n, phiRaw (L n) (H n) (f₁ n) (f₂ n) (f₃ n) =
        (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x : T2, Phi (f₁ n x) (f₂ n (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
            (f₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) := fun n =>
      integral_uVec_eq_Ioo (fun z : ℂ => ∫ x : T2,
        Phi (f₁ n x) (f₂ n (shiftL (L n) z x)) (f₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * z) x)))
    simp_rw [heq]; exact hPhi_in
  have harcL_bd : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |arcL a b c| ≤ 2 :=
    fun a b c ha hb hc => by
      rw [abs_of_nonneg (arcL_nonneg ha hb hc)]
      have h1 := smoothArcL_approx_arcL (ε := 0) ⟨le_rfl, zero_le_one⟩ ha hb hc
      have h2 := smoothArcL_le_one (ε := 0) ⟨le_rfl, zero_le_one⟩ ha hb hc
      linarith [(abs_le.mp h1).1]
  have hPhi_bd : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → |Phi a b c| ≤ 2 :=
    fun a b c ha hb hc => by
      rw [abs_of_nonneg (Phi_nonneg ha.1 hb.1 hc.1)]
      exact Graham.Periodization.Phi_le_two ha hb hc
  -- Step 1: `phiRaw → 0` implies `arcLRaw → 0`.
  have harcLRaw_lim : Tendsto (fun n => arcLRaw (L n) (H n) (f₁ n) (f₂ n) (f₃ n)) atTop (𝓝 0) :=
    tendsto_zero_of_pointwise_transfer hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
      arcL_continuous Phi_continuous (fun _ _ _ ha hb hc => arcL_nonneg ha hb hc)
      harcL_bd hPhi_bd arcL_zero_iff_Phi_zero_transfer.1 hphiRaw_lim
  -- Step 2: Annulus vanishing yields `U₀ → 0` and `L²(torusDiskAvg - gaussAvg) → 0`.
  obtain ⟨hU1, hD1⟩ := annulus_vanishing_to_U_and_disk (L := L) (D := fun _ => 1) (r := r)
    (fun _ => zero_lt_one) hr_pos hf₁ hf₁01 (fun K hK => by simpa [one_mul] using hgap₁ K hK)
  obtain ⟨hU2, hD2⟩ := annulus_vanishing_to_U_and_disk (L := L) (D := fun _ => 1) (r := r)
    (fun _ => zero_lt_one) hr_pos hf₂ hf₂01 (fun K hK => by simpa [one_mul] using hgap₂ K hK)
  obtain ⟨hU3, hD3⟩ := annulus_vanishing_to_U_and_disk (L := L) (D := H) (r := r)
    hHpos hr_pos hf₃ hf₃01 hgap₃
  have hU0_lim : Tendsto (fun n =>
      specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) + specU (L n) (H n) (r n) (f₃ n))
      atTop (𝓝 0) := by
    simpa using (hU1.add hU2).add hU3
  -- Step 3: `H n → ∞` implies `(H n)^(-1/10) → 0` and `180 / log (H n) → 0`.
  have hH_rpow : Tendsto (fun n => (H n) ^ (-(1 : ℝ) / 10)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hH_top
    simpa only [Function.comp_def, show -((1 : ℝ) / 10) = -(1 : ℝ) / 10 by ring] using h
  have hlog_inv : Tendsto (fun n => 180 / Real.log (H n)) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n => Real.log (H n)) atTop atTop := Real.tendsto_log_atTop.comp hH_top
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog_top).const_mul (180 : ℝ)
  have hUtot_lim : Tendsto (fun n =>
      (specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) + specU (L n) (H n) (r n) (f₃ n)) +
      180 / Real.log (H n)) atTop (𝓝 0) := by
    simpa using hU0_lim.add hlog_inv
  -- Step 4: `arcLGauss n → 0` via `telescoped_smoothArcL_bound` + `abs_psi_sub_arcL_le`.
  have harcLGauss_lim : Tendsto (fun n => arcLGauss (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := min (1 / 4 : ℝ) (η / 150)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε_pos, hε_lt⟩
    have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε_pos.le, by linarith⟩
    have h36ε : 36 * ε < η / 3 := by
      have : ε ≤ η / 150 := min_le_right _ _
      linarith
    set lam : ℝ := η / 10000
    have hlam_pos : 0 < lam := by positivity
    have hlam_bd : 11 * lam * 249 < η / 3 := by dsimp only [lam]; linarith
    obtain ⟨C_lam, hClam, hTel⟩ := telescoped_smoothArcL_bound hCI hε_Ioo hlam_pos
    set K_ε : ℝ := 99 * lipConst1 ε + 27 * (108000 * ((1 - ε) / ε) ^ 2 + lipConst1 ε)
    let err : ℕ → ℝ := fun n =>
      arcLRaw (L n) (H n) (f₁ n) (f₂ n) (f₃ n) +
      K_ε * (H n) ^ (-(1 : ℝ) / 10) * 249 +
      C_lam * (((specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) + specU (L n) (H n) (r n) (f₃ n)) +
          180 / Real.log (H n)) +
        Real.sqrt ((specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) + specU (L n) (H n) (r n) (f₃ n)) +
          180 / Real.log (H n)) * Real.sqrt 249)
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => K_ε * (H n) ^ (-(1 : ℝ) / 10) * 249) atTop (𝓝 0) := by
        simpa using (hH_rpow.const_mul K_ε).mul_const (249 : ℝ)
      have h2 : Tendsto (fun n => C_lam * (((specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) +
            specU (L n) (H n) (r n) (f₃ n)) + 180 / Real.log (H n)) +
          Real.sqrt ((specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) +
            specU (L n) (H n) (r n) (f₃ n)) + 180 / Real.log (H n)) * Real.sqrt 249)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n => Real.sqrt ((specU (L n) 1 (r n) (f₁ n) + specU (L n) 1 (r n) (f₂ n) +
            specU (L n) (H n) (r n) (f₃ n)) + 180 / Real.log (H n)) * Real.sqrt 249) atTop (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).comp hUtot_lim).mul_const (Real.sqrt 249)
        simpa using (hUtot_lim.add hsq).const_mul C_lam
      simpa [err] using (harcLRaw_lim.add h1).add h2
    filter_upwards [(Metric.tendsto_nhds.mp herr_lim) (η / 3) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hnn : 0 ≤ arcLGauss (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n) :=
      integral_nonneg fun φ => integral_nonneg fun x =>
        arcL_nonneg (triVal_mem_Icc (L := L n) (hHpos n) (hr_pos n) (hf₁ n) (hf₁01 n) (hf₂ n) (hf₂01 n) (hf₃ n) (hf₃01 n) 0 _)
          (triVal_mem_Icc (L := L n) (hHpos n) (hr_pos n) (hf₁ n) (hf₁01 n) (hf₂ n) (hf₂01 n) (hf₃ n) (hf₃01 n) 1 _)
          (triVal_mem_Icc (L := L n) (hHpos n) (hr_pos n) (hf₁ n) (hf₁01 n) (hf₂ n) (hf₂01 n) (hf₃ n) (hf₃01 n) 2 _)
    rw [abs_of_nonneg hnn]
    have htel_n := hTel (hL n) (hH2 n) (hr_pos n) (hr_le n) (hf₁ n) (hf₁01 n) (hf₂ n) (hf₂01 n) (hf₃ n) (hf₃01 n)
    have hcmp_g : |psiSmooth (L n) (H n) (r n) ε (f₁ n) (f₂ n) (f₃ n) -
        arcLGauss (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n)| ≤ 18 * ε := by
      rw [psiSmooth_eq_triple, arcLGauss_eq_triple]
      exact abs_psi_sub_arcL_le hε_Icc
        (gaussAvg_measurable (hf₁ n)) (gaussAvg_mem_Icc (hr_pos n) (hf₁ n) (hf₁01 n))
        (gaussAvg_measurable (hf₂ n)) (gaussAvg_mem_Icc (hr_pos n) (hf₂ n) (hf₂01 n))
        (gaussAvg_measurable (hf₃ n)) (gaussAvg_mem_Icc (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n))
    have hcmp_r : |psiRaw (L n) (H n) ε (f₁ n) (f₂ n) (f₃ n) -
        arcLRaw (L n) (H n) (f₁ n) (f₂ n) (f₃ n)| ≤ 18 * ε := by
      rw [psiRaw, arcLRaw]
      exact abs_psi_sub_arcL_le hε_Icc (hf₁ n) (hf₁01 n) (hf₂ n) (hf₂01 n) (hf₃ n) (hf₃01 n)
    have herr_lt : err n < η / 3 := lt_of_le_of_lt (le_abs_self _) hn
    dsimp only [err] at herr_lt
    dsimp only at htel_n
    linarith [(abs_le.mp hcmp_g).1, (abs_le.mp hcmp_r).2]
  -- Step 5: Replace `gaussAvg` by `torusDiskAvg` inside `arcL`.
  have harcLDisk_lim : Tendsto (fun n => arcLDisk (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n)) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun n => 6 * (
        Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₁ n) x - gaussAvg (L n) (r n) (f₁ n) x) ^ 2) +
        Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₂ n) x - gaussAvg (L n) (r n) (f₂ n) x) ^ 2) +
        Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (H n * r n) (f₃ n) x - gaussAvg (L n) (H n * r n) (f₃ n) x) ^ 2)))
        atTop (𝓝 0) := by
      have s1 : Tendsto (fun n => Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₁ n) x - gaussAvg (L n) (r n) (f₁ n) x) ^ 2)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hD1
        simpa only [Function.comp_def, Real.sqrt_zero, one_mul] using h
      have s2 : Tendsto (fun n => Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₂ n) x - gaussAvg (L n) (r n) (f₂ n) x) ^ 2)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hD2
        simpa only [Function.comp_def, Real.sqrt_zero, one_mul] using h
      have s3 : Tendsto (fun n => Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (H n * r n) (f₃ n) x - gaussAvg (L n) (H n * r n) (f₃ n) x) ^ 2)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hD3
        simpa only [Function.comp_def, Real.sqrt_zero] using h
      have h := ((s1.add s2).add s3).const_mul (6 : ℝ)
      simpa only [add_zero, mul_zero] using h
    have hsum_lim : Tendsto (fun n => arcLGauss (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n) +
        6 * (Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₁ n) x - gaussAvg (L n) (r n) (f₁ n) x) ^ 2) +
             Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (r n) (f₂ n) x - gaussAvg (L n) (r n) (f₂ n) x) ^ 2) +
             Real.sqrt (∫ x : T2, (torusDiskAvg (L n) (H n * r n) (f₃ n) x - gaussAvg (L n) (H n * r n) (f₃ n) x) ^ 2)))
        atTop (𝓝 0) := by
      simpa only [add_zero] using harcLGauss_lim.add hdiff_lim
    refine squeeze_zero (fun n => integral_nonneg fun φ => integral_nonneg fun x =>
        arcL_nonneg (torusDiskAvg_mem_Icc (hr_pos n) (hf₁ n) (hf₁01 n) _)
          (torusDiskAvg_mem_Icc (hr_pos n) (hf₂ n) (hf₂01 n) _)
          (torusDiskAvg_mem_Icc (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n) _))
      (fun n => ?_) hsum_lim
    have hcmp := abs_triple_integral_sub_le_L2 (L := L n) (H := H n) (M := 2) (C := 6) (by norm_num)
      arcL_continuous harcL_bd
      (fun a b c a' b' c' ha hb hc ha' hb' hc' => arcL_lipschitz ha hb hc ha' hb' hc')
      (torusDiskAvg_measurable (L := L n) (hf₁ n)) (torusDiskAvg_mem_Icc (L := L n) (hr_pos n) (hf₁ n) (hf₁01 n))
      (torusDiskAvg_measurable (L := L n) (hf₂ n)) (torusDiskAvg_mem_Icc (L := L n) (hr_pos n) (hf₂ n) (hf₂01 n))
      (torusDiskAvg_measurable (L := L n) (hf₃ n)) (torusDiskAvg_mem_Icc (L := L n) (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n))
      (gaussAvg_measurable (L := L n) (hf₁ n)) (gaussAvg_mem_Icc (L := L n) (hr_pos n) (hf₁ n) (hf₁01 n))
      (gaussAvg_measurable (L := L n) (hf₂ n)) (gaussAvg_mem_Icc (L := L n) (hr_pos n) (hf₂ n) (hf₂01 n))
      (gaussAvg_measurable (L := L n) (hf₃ n)) (gaussAvg_mem_Icc (L := L n) (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n))
    rw [← arcLDisk, ← arcLGauss_eq_triple] at hcmp
    have hle := (le_abs_self _).trans hcmp
    linarith
  -- Step 6: Transfer `arcLDisk → 0` back to `phiDisk → 0` and rewrite to `Ioo 0 (2π)`.
  have hphiDisk_lim : Tendsto (fun n => phiDisk (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n)) atTop (𝓝 0) :=
    tendsto_zero_of_pointwise_transfer
      (fun n => torusDiskAvg_measurable (hf₁ n)) (fun n => torusDiskAvg_mem_Icc (hr_pos n) (hf₁ n) (hf₁01 n))
      (fun n => torusDiskAvg_measurable (hf₂ n)) (fun n => torusDiskAvg_mem_Icc (hr_pos n) (hf₂ n) (hf₂01 n))
      (fun n => torusDiskAvg_measurable (hf₃ n)) (fun n => torusDiskAvg_mem_Icc (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n))
      Phi_continuous arcL_continuous (fun _ _ _ ha hb hc => Phi_nonneg ha.1 hb.1 hc.1)
      hPhi_bd harcL_bd arcL_zero_iff_Phi_zero_transfer.2 harcLDisk_lim
  have heq_out : ∀ n, phiDisk (L n) (H n) (r n) (f₁ n) (f₂ n) (f₃ n) =
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (torusDiskAvg (L n) (r n) (f₁ n) x)
              (torusDiskAvg (L n) (r n) (f₂ n) (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg (L n) (H n * r n) (f₃ n)
                (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) := fun n =>
    integral_uVec_eq_Ioo (fun z : ℂ => ∫ x : T2,
      Phi (torusDiskAvg (L n) (r n) (f₁ n) x)
          (torusDiskAvg (L n) (r n) (f₂ n) (shiftL (L n) z x))
          (torusDiskAvg (L n) (H n * r n) (f₃ n) (shiftL (L n) (Complex.I * (H n : ℂ) * z) x)))
  simpa [heq_out] using hphiDisk_lim

/-- Sequential local planar smoothing corollary of Eq. (1) via `Periodization`. -/
theorem local_smoothing_seq (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    {R_in R_trunc : ℝ} (hRin : 0 < R_in) (hgap : R_in + 4 ≤ R_trunc) (hRtrunc : R_trunc ≤ 400)
    {H r : ℕ → ℝ}
    (hH2 : ∀ n, 2 ≤ H n)
    (hH_top : Tendsto H atTop atTop)
    (hr_pos : ∀ n, 0 < r n)
    (hr_le : ∀ n, r n ≤ (H n) ^ (-(1 : ℝ) / 5))
    {f₁ f₂ f₃ : ℕ → ℂ → ℝ}
    (hf₁ : ∀ n, Measurable (f₁ n)) (hf₁01 : ∀ n z, f₁ n z ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ n, Measurable (f₂ n)) (hf₂01 : ∀ n z, f₂ n z ∈ Set.Icc (0 : ℝ) 1)
    (hf₃ : ∀ n, Measurable (f₃ n)) (hf₃01 : ∀ n z, f₃ n z ∈ Set.Icc (0 : ℝ) 1)
    (hgap₁ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (1000 * H n) k ∧ r n * freqNorm (1000 * H n) k ≤ K
        then energy (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₁ n)) k else 0)
        atTop (𝓝 0))
    (hgap₂ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (1000 * H n) k ∧ r n * freqNorm (1000 * H n) k ≤ K
        then energy (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₂ n)) k else 0)
        atTop (𝓝 0))
    (hgap₃ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (H n * r n) * freqNorm (1000 * H n) k ∧ (H n * r n) * freqNorm (1000 * H n) k ≤ K
        then energy (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₃ n)) k else 0)
        atTop (𝓝 0))
    (hPhi_in : Tendsto (fun n =>
      (1 / (Real.pi * (R_trunc * H n) ^ 2)) *
        ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R_trunc * H n),
            Phi (f₁ n z)
                (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (Real.pi * (R_in * H n) ^ 2)) *
        ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R_in * H n),
            Phi (Graham.DiskAvg.diskAvg (r n) (f₁ n) z)
                (Graham.DiskAvg.diskAvg (r n) (f₂ n) (z + Complex.exp (Complex.I * (θ : ℂ))))
                (Graham.DiskAvg.diskAvg (H n * r n) (f₃ n)
                  (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n => 1000 * H n
  let R : ℕ → ℝ := fun n => R_trunc * H n
  let p₁ : ℕ → T2 → ℝ := fun n => Graham.Periodization.periodize (L n) (R n) (f₁ n)
  let p₂ : ℕ → T2 → ℝ := fun n => Graham.Periodization.periodize (L n) (R n) (f₂ n)
  let p₃ : ℕ → T2 → ℝ := fun n => Graham.Periodization.periodize (L n) (R n) (f₃ n)
  have hHpos : ∀ n, 0 < H n := fun n => by linarith [hH2 n]
  have hRtrunc_pos : 0 < R_trunc := by linarith
  have hL_pos : ∀ n, 0 < L n := fun n => by dsimp only [L]; linarith [hH2 n]
  have hR_pos : ∀ n, 0 < R n := fun n => mul_pos hRtrunc_pos (hHpos n)
  have hr1 : ∀ n, r n ≤ 1 := fun n =>
    (hr_le n).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hH2 n]) (by norm_num))
  -- Step 1: Torus `Phi` input for `p₁, p₂, p₃` tends to `0` by `Periodization.phi_periodize_integral_eq`.
  have htor_in : Tendsto (fun n =>
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (p₁ n x)
              (p₂ n (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (p₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n => (Real.pi * R_trunc ^ 2 / 1000 ^ 2) *
        ((1 / (Real.pi * (R_trunc * H n) ^ 2)) *
          ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (R_trunc * H n),
              Phi (f₁ n z)
                  (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))))
        atTop (𝓝 0) := by
      simpa using hPhi_in.const_mul (Real.pi * R_trunc ^ 2 / 1000 ^ 2)
    refine squeeze_zero (fun n => mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun θ _ => integral_nonneg fun x =>
          Phi_nonneg (Graham.Periodization.periodize_mem_Icc (hf₁01 n) _).1
            (Graham.Periodization.periodize_mem_Icc (hf₂01 n) _).1
            (Graham.Periodization.periodize_mem_Icc (hf₃01 n) _).1))
      (fun n => ?_) hscaled
    rw [integral_Ioo_two_pi_eq_intervalIntegral, integral_Ioo_two_pi_eq_intervalIntegral]
    have hRL : R n + 2 * H n + 2 < L n / 2 := by
      dsimp only [R, L]; nlinarith [hH2 n]
    have hper := Graham.Periodization.phi_periodize_integral_eq
      (hL_pos n) (hHpos n) (hR_pos n) hRL (hf₁ n) (hf₂ n) (hf₃ n) (hf₁01 n) (hf₂01 n) (hf₃01 n)
    have hfac : (1 / (L n) ^ 2) = (Real.pi * R_trunc ^ 2 / 1000 ^ 2) * (1 / (Real.pi * (R_trunc * H n) ^ 2)) := by
      dsimp only [L]; field_simp [Real.pi_ne_zero, hRtrunc_pos.ne', (hHpos n).ne']
    calc _ ≤ (1 / (L n) ^ 2) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (R n),
              Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := hper
      _ = _ := by rw [hfac, mul_assoc]
  -- Step 2: Apply `eq1_torus_smoothing` to `p₁, p₂, p₃`.
  have htor_out := eq1_torus_smoothing hCI hL_pos hH2 hH_top hr_pos hr_le
    (fun n => Graham.Periodization.periodize_measurable (hf₁ n))
    (fun n => Graham.Periodization.periodize_mem_Icc (hf₁01 n))
    (fun n => Graham.Periodization.periodize_measurable (hf₂ n))
    (fun n => Graham.Periodization.periodize_mem_Icc (hf₂01 n))
    (fun n => Graham.Periodization.periodize_measurable (hf₃ n))
    (fun n => Graham.Periodization.periodize_mem_Icc (hf₃01 n))
    hgap₁ hgap₂ hgap₃ htor_in
  -- Step 3: Conclude local planar smoothing via `Periodization.local_phi_le_torus_phi`.
  have hscaled_out : Tendsto (fun n => (1000 ^ 2 / (Real.pi * R_in ^ 2)) *
      ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (torusDiskAvg (L n) (r n) (p₁ n) x)
              (torusDiskAvg (L n) (r n) (p₂ n) (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg (L n) (H n * r n) (p₃ n)
                (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))))
      atTop (𝓝 0) := by
    simpa using htor_out.const_mul (1000 ^ 2 / (Real.pi * R_in ^ 2))
  refine squeeze_zero (fun n => mul_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
          setIntegral_nonneg measurableSet_ball fun z _ =>
            Phi_nonneg (Graham.DiskAvg.diskAvg_mem_Icc (hr_pos n) (hf₁ n) (hf₁01 n) _).1
              (Graham.DiskAvg.diskAvg_mem_Icc (hr_pos n) (hf₂ n) (hf₂01 n) _).1
              (Graham.DiskAvg.diskAvg_mem_Icc (mul_pos (hHpos n) (hr_pos n)) (hf₃ n) (hf₃01 n) _).1)))
    (fun n => ?_) hscaled_out
  rw [integral_Ioo_two_pi_eq_intervalIntegral, integral_Ioo_two_pi_eq_intervalIntegral]
  have hmargin : R_in * H n + H n + 1 + r n + H n * r n < R n := by
    have hHr : H n * r n ≤ H n := mul_le_of_le_one_right (hHpos n).le (hr1 n)
    have h1r : 1 + r n ≤ H n := by linarith [hH2 n, hr1 n]
    dsimp only [R]; nlinarith [hH2 n]
  have hRL : R n < L n / 2 := by dsimp only [R, L]; nlinarith [hH2 n]
  have hloc := Graham.Periodization.local_phi_le_torus_phi
    (hL_pos n) (hHpos n) (hr_pos n) (mul_pos hRin (hHpos n)) hmargin hRL
    (hf₁ n) (hf₂ n) (hf₃ n) (hf₁01 n) (hf₂01 n) (hf₃01 n)
  have hfac : (L n) ^ 2 / (Real.pi * (R_in * H n) ^ 2) = 1000 ^ 2 / (Real.pi * R_in ^ 2) := by
    dsimp only [L]; field_simp [Real.pi_ne_zero, hRin.ne', (hHpos n).ne']
  rw [hfac] at hloc
  exact hloc

#print axioms eq1_torus_smoothing
#print axioms local_smoothing_seq

end Graham.TorusSmoothing
