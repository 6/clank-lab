import FourierDecay
import GapSelection
import TriangleMotion
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 2D Torus Fourier–Plancherel Engine for Part I

This module formalizes the 2D flat-torus Fourier analysis and Plancherel bounds used in Part I:

1. Planar Gaussian averages `gaussAvg` wrapped on the flat square 2-torus `T2 := UnitAddTorus (Fin 2)`
   of period `L > 0`: normalization, `[0, 1]`-preservation, continuity, directional derivatives,
   exact Fourier multiplier `exp(-(s * freqNorm L k)^2)`, and `L²` convergence as `s → 0⁺`.
2. Planar disk averages `torusDiskAvg` wrapped on `T2`: exact radial Fourier multiplier
   `diskMultiplier (r * freqNorm L k)`, low/high frequency bounds `|m(ρ) - 1| ≤ ρ` and
   `|m(ρ)| ≤ 20 / √(1 + ρ)`, and the three-region `L²` comparison to `gaussAvg`.
3. Parseval `L²` shift, difference, directional-derivative, and coarse inverse-gradient pairing
   bounds controlled by the discrete spectral energies `specU` and `specE`.
4. Interval-test, rotation-arc, and disk-average `L²` bounds controlled by `specU`.
5. Simultaneous shift selection on `T2` via `TriangleMotion.exists_shift_U_and_E_bounds`.
-/

noncomputable section

namespace Graham.TorusFourier

open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped ComplexConjugate ENNReal Interval

/-! ### 0. Torus `T2`, translations, frequencies, Fourier coefficients, and Parseval -/

/-- Haar probability measure on `UnitAddCircle = AddCircle (1 : ℝ)`, matching `AddCircleMulti`. -/
scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The flat 2-torus `(ℝ / ℤ)²` with Haar probability measure. -/
abbrev T2 : Type := UnitAddTorus (Fin 2)

/-- Physical planar translation by `v : ℂ` on the period-`L` square torus `T2`. -/
def shiftL (L : ℝ) (v : ℂ) (x : T2) : T2 :=
  fun i => x i + (if i = 0 then (v.re / L : ℝ) else (v.im / L : ℝ) : AddCircle (1 : ℝ))

/-- Physical angular frequency vector `2π k / L ∈ ℂ` corresponding to lattice mode `k : Fin 2 → ℤ`. -/
def freqVec (L : ℝ) (k : Fin 2 → ℤ) : ℂ :=
  ⟨(2 * Real.pi / L) * (k 0 : ℝ), (2 * Real.pi / L) * (k 1 : ℝ)⟩

/-- Euclidean norm of the physical angular frequency `freqVec L k`. -/
noncomputable def freqNorm (L : ℝ) (k : Fin 2 → ℤ) : ℝ := ‖freqVec L k‖

/-- The `k`-th complex Fourier coefficient of a real-valued function on `T2`. -/
noncomputable def fCoeff (f : T2 → ℝ) (k : Fin 2 → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k

/-- Spectral energy `‖f̂(k)‖²` of `f : T2 → ℝ` at mode `k`. -/
noncomputable def energy (f : T2 → ℝ) (k : Fin 2 → ℤ) : ℝ := ‖fCoeff f k‖ ^ 2

/-- Real Euclidean inner product on `ℂ`. -/
def innerR (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma innerR_comm (z w : ℂ) : innerR z w = innerR w z := by
  unfold innerR; ring

lemma innerR_zero_left (w : ℂ) : innerR 0 w = 0 := by
  simp [innerR]

lemma innerR_zero_right (z : ℂ) : innerR z 0 = 0 := by
  simp [innerR]

lemma abs_innerR_le (z w : ℂ) : |innerR z w| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (innerR z w) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold innerR
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg z) (norm_nonneg w))

lemma freqNorm_nonneg (L : ℝ) (k : Fin 2 → ℤ) : 0 ≤ freqNorm L k := norm_nonneg _

lemma energy_nonneg (f : T2 → ℝ) (k : Fin 2 → ℤ) : 0 ≤ energy f k := sq_nonneg _

lemma gaussM_pos (u : ℝ) : 0 < Graham.FourierDecay.gaussM u := Real.exp_pos _

lemma gaussM_le_one (u : ℝ) : Graham.FourierDecay.gaussM u ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

lemma freqVec_zero (L : ℝ) : freqVec L 0 = 0 := by
  apply Complex.ext <;> simp [freqVec]

lemma freqNorm_zero (L : ℝ) : freqNorm L 0 = 0 := by
  simp [freqNorm, freqVec_zero]

lemma freqNorm_pos_of_ne_zero {L : ℝ} (hL : 0 < L) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < freqNorm L k := by
  unfold freqNorm
  rw [norm_pos_iff]
  intro h0
  apply hk
  ext i
  have h2pi : (2 * Real.pi / L) ≠ 0 := by positivity
  fin_cases i
  · have hre := congr_arg Complex.re h0
    simp only [freqVec, Complex.zero_re, mul_eq_zero, h2pi, false_or, Int.cast_eq_zero] at hre
    exact hre
  · have him := congr_arg Complex.im h0
    simp only [freqVec, Complex.zero_im, mul_eq_zero, h2pi, false_or, Int.cast_eq_zero] at him
    exact him

/-- Additive torus offset corresponding to `v : ℂ` at period `L`. -/
def torusOffset (L : ℝ) (v : ℂ) : T2 :=
  fun i => (if i = 0 then (v.re / L : ℝ) else (v.im / L : ℝ) : AddCircle (1 : ℝ))

lemma shiftL_eq_add (L : ℝ) (v : ℂ) (x : T2) : shiftL L v x = x + torusOffset L v := rfl

lemma shiftL_zero (L : ℝ) (x : T2) : shiftL L 0 x = x := by
  ext i
  simp [shiftL]

lemma torusOffset_add (L : ℝ) (v w : ℂ) :
    torusOffset L (v + w) = torusOffset L v + torusOffset L w := by
  ext i
  fin_cases i <;> simp [torusOffset, add_div, QuotientAddGroup.mk_add]

lemma shiftL_add (L : ℝ) (v w : ℂ) (x : T2) :
    shiftL L (v + w) x = shiftL L v (shiftL L w x) := by
  rw [shiftL_eq_add, shiftL_eq_add, shiftL_eq_add, torusOffset_add]
  abel

lemma continuous_torusOffset (L : ℝ) : Continuous (torusOffset L) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (QuotientAddGroup.continuous_mk).comp (Complex.continuous_re.div_const L)
  · exact (QuotientAddGroup.continuous_mk).comp (Complex.continuous_im.div_const L)

lemma continuous_shiftL_uncurry (L : ℝ) : Continuous (fun p : ℂ × T2 => shiftL L p.1 p.2) := by
  have : (fun p : ℂ × T2 => shiftL L p.1 p.2) = fun p => p.2 + torusOffset L p.1 := rfl
  rw [this]
  exact continuous_snd.add ((continuous_torusOffset L).comp continuous_fst)

lemma measurable_shiftL_uncurry (L : ℝ) : Measurable (fun p : ℂ × T2 => shiftL L p.1 p.2) :=
  (continuous_shiftL_uncurry L).measurable

lemma measurePreserving_shiftL (L : ℝ) (v : ℂ) :
    MeasurePreserving (shiftL L v) (volume : Measure T2) volume := by
  change MeasurePreserving (fun x : T2 => x + torusOffset L v) volume volume
  exact measurePreserving_add_right volume (torusOffset L v)

lemma integral_shiftL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (v : ℂ) (g : T2 → E) :
    ∫ x : T2, g (shiftL L v x) = ∫ x : T2, g x :=
  MeasureTheory.integral_add_right_eq_self g (torusOffset L v)

lemma mFourier_torusOffset (L : ℝ) (k : Fin 2 → ℤ) (v : ℂ) :
    mFourier k (torusOffset L v) = Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, torusOffset, ↓reduceIte, h10,
    fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [innerR, freqVec]
  push_cast
  ring

lemma mFourier_add_arg (k : Fin 2 → ℤ) (x y : T2) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma mFourier_neg_arg (k : Fin 2 → ℤ) (x : T2) :
    mFourier (-k) (-x) = mFourier k x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg,
    neg_neg]

lemma fCoeff_shiftL (L : ℝ) (v : ℂ) (f : T2 → ℝ) (k : Fin 2 → ℤ) :
    fCoeff (fun x => f (shiftL L v x)) k =
      Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) * fCoeff f k := by
  unfold fCoeff mFourierCoeff
  simp only [smul_eq_mul]
  have h1 : (∫ x : T2, mFourier (-k) x * (f (shiftL L v x) : ℂ)) =
      ∫ y : T2, mFourier (-k) (y + -torusOffset L v) * (f y : ℂ) := by
    have heq := integral_shiftL L v (fun y : T2 => mFourier (-k) (y + -torusOffset L v) * (f y : ℂ))
    rw [← heq]
    congr 1; ext x
    simp [shiftL_eq_add]
  rw [h1]
  simp_rw [mFourier_add_arg, mFourier_neg_arg, mul_assoc]
  rw [mFourier_torusOffset]
  have hcomm : (fun y : T2 => mFourier (-k) y * (Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) * (f y : ℂ))) =
      fun y : T2 => Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) * (mFourier (-k) y * (f y : ℂ)) := by
    ext y; ring
  rw [hcomm, integral_const_mul]

lemma memLp_ofReal_of_memLp {f : T2 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : T2 => (f x : ℂ)) 2 volume :=
  hf.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

lemma memLp_of_measurable_bounded {f : T2 → ℝ} {M : ℝ} (hf : Measurable f)
    (hbd : ∀ x, |f x| ≤ M) : MemLp f 2 volume :=
  MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hbd x)

lemma memLp_of_Icc {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    MemLp f 2 volume :=
  memLp_of_measurable_bounded hf (M := 1) fun x => by
    rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2

lemma hasSum_energy {f : T2 → ℝ} (hf : MemLp f 2 volume) :
    HasSum (energy f) (∫ x : T2, f x ^ 2) := by
  have hfc := memLp_ofReal_of_memLp hf
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (hfc.toLp (fun x : T2 => (f x : ℂ)))
  have hcoeff : ∀ k, mFourierCoeff (hfc.toLp (fun x : T2 => (f x : ℂ))) k = fCoeff f k := fun k => by
    unfold fCoeff mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hfc.coeFn_toLp] with x hx
    rw [hx]
  have hint : ∫ x : T2, ‖hfc.toLp (fun x : T2 => (f x : ℂ)) x‖ ^ 2 = ∫ x : T2, f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hfc.coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun k => by unfold energy; rw [hcoeff k]

lemma summable_energy {f : T2 → ℝ} (hf : MemLp f 2 volume) : Summable (energy f) :=
  (hasSum_energy hf).summable

lemma tsum_energy_eq {f : T2 → ℝ} (hf : MemLp f 2 volume) :
    ∑' k : Fin 2 → ℤ, energy f k = ∫ x : T2, f x ^ 2 :=
  (hasSum_energy hf).tsum_eq

lemma tsum_energy_le_one {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∑' k : Fin 2 → ℤ, energy f k ≤ 1 := by
  rw [tsum_energy_eq (memLp_of_Icc hf hf01)]
  calc ∫ x : T2, f x ^ 2 ≤ ∫ _ : T2, (1 : ℝ) := by
        refine integral_mono ((memLp_of_Icc hf hf01).integrable_sq) (integrable_const 1) fun x => ?_
        have h := hf01 x
        nlinarith [h.1, h.2]
    _ = 1 := by simp

lemma hasSum_fCoeff_inner {f g : T2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    HasSum (fun k : Fin 2 → ℤ => conj (fCoeff f k) * fCoeff g k)
      (∫ x : T2, (f x : ℂ) * (g x : ℂ)) := by
  have hfc := memLp_ofReal_of_memLp hf
  have hgc := memLp_ofReal_of_memLp hg
  have hp := UnitAddTorus.hasSum_prod_mFourierCoeff
    (hfc.toLp (fun x : T2 => (f x : ℂ))) (hgc.toLp (fun x : T2 => (g x : ℂ)))
  have hcf : ∀ k, mFourierCoeff (hfc.toLp (fun x : T2 => (f x : ℂ))) k = fCoeff f k := fun k => by
    unfold fCoeff mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hfc.coeFn_toLp] with x hx; rw [hx]
  have hcg : ∀ k, mFourierCoeff (hgc.toLp (fun x : T2 => (g x : ℂ))) k = fCoeff g k := fun k => by
    unfold fCoeff mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hgc.coeFn_toLp] with x hx; rw [hx]
  have hint : ∫ x : T2, conj (hfc.toLp (fun x : T2 => (f x : ℂ)) x) *
      hgc.toLp (fun x : T2 => (g x : ℂ)) x = ∫ x : T2, (f x : ℂ) * (g x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hfc.coeFn_toLp, hgc.coeFn_toLp] with x hxf hxg
    rw [hxf, hxg, Complex.conj_ofReal]
  rw [hint] at hp
  exact hp.congr_fun fun k => by rw [hcf k, hcg k]

lemma integral_mul_eq_re_tsum_fCoeff {f g : T2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : T2, f x * g x = (∑' k : Fin 2 → ℤ, conj (fCoeff f k) * fCoeff g k).re := by
  have h1 := (hasSum_fCoeff_inner hf hg).tsum_eq
  rw [h1]
  have h2 : (∫ x : T2, (f x : ℂ) * (g x : ℂ)) = ((∫ x : T2, f x * g x : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hf.integrable_mul hg)
    simpa [Pi.mul_apply] using hcomm
  rw [h2, Complex.ofReal_re]

lemma fCoeff_sub {f g : T2 → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (k : Fin 2 → ℤ) :
    fCoeff (fun x => f x - g x) k = fCoeff f k - fCoeff g k := by
  unfold fCoeff mFourierCoeff
  simp only [smul_eq_mul, Complex.ofReal_sub, mul_sub]
  have hfi : Integrable (fun x : T2 => mFourier (-k) x * (f x : ℂ)) volume := by
    refine Integrable.mono' (hf.norm) ?_ (Eventually.of_forall fun x => ?_)
    · exact ((mFourier (-k)).continuous.aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by
          simp [mFourier, fourier_apply], one_mul, Complex.norm_real]
  have hgi : Integrable (fun x : T2 => mFourier (-k) x * (g x : ℂ)) volume := by
    refine Integrable.mono' (hg.norm) ?_ (Eventually.of_forall fun x => ?_)
    · exact ((mFourier (-k)).continuous.aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    · rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by
          simp [mFourier, fourier_apply], one_mul, Complex.norm_real]
  exact integral_sub hfi hgi

/-! ### 1. Planar Gaussian average wrapped on `T2` (`gaussAvg`) -/

/-- Normalized 2D planar Gaussian kernel `(4π s²)⁻¹ exp(-‖w‖² / (4 s²))`. -/
noncomputable def gaussKernel (s : ℝ) (w : ℂ) : ℝ :=
  (1 / (4 * Real.pi * s ^ 2)) * Real.exp (-(‖w‖ ^ 2) / (4 * s ^ 2))

/-- Planar Gaussian average wrapped onto the period-`L` torus `T2`. -/
noncomputable def gaussAvg (L s : ℝ) (f : T2 → ℝ) (x : T2) : ℝ :=
  ∫ w : ℂ, f (shiftL L w x) * gaussKernel s w

lemma gaussKernel_nonneg (s : ℝ) (w : ℂ) : 0 ≤ gaussKernel s w := by
  unfold gaussKernel; positivity

private lemma gaussKernel_factor (s : ℝ) (w : ℂ) :
    gaussKernel s w =
      ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(w.re ^ 2) / (4 * s ^ 2))) *
      ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(w.im ^ 2) / (4 * s ^ 2))) := by
  unfold gaussKernel
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm, show -(w.re ^ 2 + w.im ^ 2) / (4 * s ^ 2) =
      -(w.re ^ 2) / (4 * s ^ 2) + -(w.im ^ 2) / (4 * s ^ 2) by ring, Real.exp_add]
  have hpi : (Real.sqrt Real.pi)⁻¹ ^ 2 = Real.pi⁻¹ := by
    rw [inv_pow, Real.sq_sqrt Real.pi_pos.le]
  ring_nf
  rw [hpi]
  ring

private lemma integral_gauss1D {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2)) = 1 := by
  rw [integral_const_mul]
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * s ^ 2))) =
      fun x : ℝ => Real.exp (-(1 / (4 * s ^ 2)) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq, integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / (1 / (4 * s ^ 2))) = 2 * s * Real.sqrt Real.pi := by
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
      show 4 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [hsqrt]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma integrable_gauss1D {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2))) := by
  have heq : (fun x : ℝ => (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2))) =
      fun x : ℝ => (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(1 / (4 * s ^ 2)) * x ^ 2) := by
    ext x; congr 2; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma gaussKernel_integrable {s : ℝ} (hs : 0 < s) : Integrable (gaussKernel s) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hcomp : (gaussKernel s ∘ ⇑Complex.measurableEquivRealProd.symm) =
      fun p : ℝ × ℝ =>
        ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.1 ^ 2) / (4 * s ^ 2))) *
        ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.2 ^ 2) / (4 * s ^ 2))) := by
    ext ⟨a, b⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
    convert gaussKernel_factor s ⟨a, b⟩ using 2
  rw [hcomp]
  exact (integrable_gauss1D hs).mul_prod (integrable_gauss1D hs)

theorem integral_gaussKernel {s : ℝ} (hs : 0 < s) : ∫ w : ℂ, gaussKernel s w = 1 := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hcomp : (fun p : ℝ × ℝ => gaussKernel s (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ =>
        ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.1 ^ 2) / (4 * s ^ 2))) *
        ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.2 ^ 2) / (4 * s ^ 2))) := by
    ext ⟨a, b⟩
    simp only [Complex.measurableEquivRealProd_symm_apply]
    convert gaussKernel_factor s ⟨a, b⟩ using 2
  rw [hcomp]
  have hpm := MeasureTheory.integral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun x : ℝ => (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2)))
    (g := fun y : ℝ => (1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(y ^ 2) / (4 * s ^ 2)))
  change ∫ p : ℝ × ℝ,
      ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.1 ^ 2) / (4 * s ^ 2))) *
      ((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.2 ^ 2) / (4 * s ^ 2)))
      ∂(volume.prod volume) = 1
  rw [hpm, integral_gauss1D hs, mul_one]

lemma integrable_shiftL_mul_gaussKernel {L s : ℝ} (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    Integrable (fun w : ℂ => f (shiftL L w x) * gaussKernel s w) := by
  refine Integrable.mono' (gaussKernel_integrable hs) ?_ (Eventually.of_forall fun w => ?_)
  · exact ((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
      (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 _).1, abs_of_nonneg (gaussKernel_nonneg s w)]
    exact mul_le_of_le_one_left (gaussKernel_nonneg s w) (hf01 _).2

theorem gaussAvg_mem_Icc {L s : ℝ} (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    gaussAvg L s f x ∈ Set.Icc 0 1 := by
  constructor
  · exact integral_nonneg fun w => mul_nonneg (hf01 _).1 (gaussKernel_nonneg s w)
  · calc gaussAvg L s f x ≤ ∫ w : ℂ, gaussKernel s w :=
          integral_mono (integrable_shiftL_mul_gaussKernel hs hf hf01 x)
            (gaussKernel_integrable hs) fun w =>
              mul_le_of_le_one_left (gaussKernel_nonneg s w) (hf01 _).2
      _ = 1 := integral_gaussKernel hs

theorem gaussAvg_measurable {L s : ℝ} {f : T2 → ℝ} (hf : Measurable f) :
    Measurable (gaussAvg L s f) := by
  unfold gaussAvg
  have hjoint : Measurable (fun p : T2 × ℂ => f (shiftL L p.2 p.1) * gaussKernel s p.2) :=
    (hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)).mul
      ((by unfold gaussKernel; fun_prop : Continuous (gaussKernel s)).measurable.comp measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

lemma gaussAvg_shiftL_eq (L s : ℝ) (f : T2 → ℝ) (v : ℂ) (x : T2) :
    gaussAvg L s f (shiftL L v x) =
      ∫ z : ℂ, f (shiftL L z x) * gaussKernel s (z - v) := by
  unfold gaussAvg
  have h1 : (fun w : ℂ => f (shiftL L w (shiftL L v x)) * gaussKernel s w) =
      fun w : ℂ => f (shiftL L (w + v) x) * gaussKernel s ((w + v) - v) := by
    ext w
    rw [shiftL_add, add_sub_cancel_right]
  rw [h1]
  exact MeasureTheory.integral_add_right_eq_self
    (fun z : ℂ => f (shiftL L z x) * gaussKernel s (z - v)) v

private lemma gaussKernel_sub_le_of_norm_le {s R : ℝ} (hs : 0 < s) (_hR : 0 ≤ R)
    {z v : ℂ} (hv : ‖v‖ ≤ R) :
    gaussKernel s (z - v) ≤
      (1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
        Real.exp (-(‖z‖ ^ 2) / (8 * s ^ 2)) := by
  unfold gaussKernel
  have hsq : ‖z‖ ^ 2 / 2 - R ^ 2 ≤ ‖z - v‖ ^ 2 := by
    have htri : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - v) v
    have h2 : ‖z‖ ^ 2 ≤ (‖z - v‖ + R) ^ 2 := by
      have h1 : ‖z‖ ≤ ‖z - v‖ + R := htri.trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg z) h1 2
    nlinarith [sq_nonneg (‖z - v‖ - R)]
  have hexp : -(‖z - v‖ ^ 2) / (4 * s ^ 2) ≤ R ^ 2 / (4 * s ^ 2) + -(‖z‖ ^ 2) / (8 * s ^ 2) := by
    have hs2 : 0 < 4 * s ^ 2 := by positivity
    rw [show R ^ 2 / (4 * s ^ 2) + -(‖z‖ ^ 2) / (8 * s ^ 2) =
      (R ^ 2 - ‖z‖ ^ 2 / 2) / (4 * s ^ 2) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hs2.le
  rw [mul_assoc (1 / (4 * Real.pi * s ^ 2)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

private lemma integrable_exp_neg_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hcomp : ((fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) ∘ ⇑Complex.measurableEquivRealProd.symm) =
      fun p : ℝ × ℝ => Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2) := by
    ext ⟨a, b⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply, ← Real.exp_add]
    congr 1
    have hnorm : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm]; ring
  rw [hcomp]
  exact (integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)

private lemma continuous_gaussAvg_shiftL {L s : ℝ} (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    Continuous (fun v : ℂ => gaussAvg L s f (shiftL L v x)) := by
  simp_rw [gaussAvg_shiftL_eq]
  rw [continuous_iff_continuousAt]
  intro v₀
  set R : ℝ := ‖v₀‖ + 1
  have hR : 0 ≤ R := by positivity
  refine continuousAt_of_dominated
    (bound := fun z : ℂ => (1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
      Real.exp (-(1 / (8 * s ^ 2)) * ‖z‖ ^ 2)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun v => ?_
    exact ((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
      (by unfold gaussKernel; fun_prop)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v hv
    refine Eventually.of_forall fun z => ?_
    have hvR : ‖v‖ ≤ R := by
      have h1 : ‖v - v₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa [sub_add_cancel] using norm_add_le (v - v₀) v₀
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 _).1,
      abs_of_nonneg (gaussKernel_nonneg s (z - v))]
    calc f (shiftL L z x) * gaussKernel s (z - v)
        ≤ gaussKernel s (z - v) := mul_le_of_le_one_left (gaussKernel_nonneg s _) (hf01 _).2
      _ ≤ (1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
            Real.exp (-(1 / (8 * s ^ 2)) * ‖z‖ ^ 2) := by
          have h := gaussKernel_sub_le_of_norm_le hs hR (z := z) hvR
          rwa [show -(‖z‖ ^ 2) / (8 * s ^ 2) = -(1 / (8 * s ^ 2)) * ‖z‖ ^ 2 by ring] at h
  · exact (integrable_exp_neg_norm_sq (by positivity)).const_mul _
  · refine Eventually.of_forall fun z => ?_
    have hc : Continuous (fun v : ℂ => f (shiftL L z x) * gaussKernel s (z - v)) := by
      unfold gaussKernel; fun_prop
    exact hc.continuousAt

private lemma isOpenMap_torusOffset {L : ℝ} (hL : 0 < L) : IsOpenMap (torusOffset L) := by
  -- Factor `torusOffset L` as `(Fin 2 → ℝ → UnitAddCircle) ∘ (ℂ ≃ₜ (Fin 2 → ℝ))`.
  let e : ℂ ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun v i => if i = 0 then v.re / L else v.im / L
      invFun := fun y => ⟨L * y 0, L * y 1⟩
      left_inv := fun v => by
        apply Complex.ext <;> simp [mul_div_cancel₀ _ hL.ne']
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hL.ne']
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact Complex.continuous_re.div_const L
        · exact Complex.continuous_im.div_const L
      continuous_invFun := by
        have h : Continuous (fun y : Fin 2 → ℝ =>
            ((L * y 0 : ℝ) : ℂ) + ((L * y 1 : ℝ) : ℂ) * Complex.I) := by fun_prop
        have heq : (fun y : Fin 2 → ℝ => (⟨L * y 0, L * y 1⟩ : ℂ)) =
            fun y => ((L * y 0 : ℝ) : ℂ) + ((L * y 1 : ℝ) : ℂ) * Complex.I := by
          ext y; apply Complex.ext <;> simp
        rw [heq]; exact h }
  let q : (Fin 2 → ℝ) → T2 := fun y i => (y i : AddCircle (1 : ℝ))
  have hfact : torusOffset L = q ∘ e := by
    ext v i; fin_cases i <;> rfl
  rw [hfact]
  have hq_open : IsOpenMap q := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨y, hyU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu_open, hsub⟩ := hU y hyU
    let V : Set T2 := Set.univ.pi fun i => if i ∈ I then QuotientAddGroup.mk '' u i else Set.univ
    refine ⟨V, ?_, ?_, ?_⟩
    · rintro z hz
      have hchoose : ∀ i : Fin 2, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z i ∧ (i ∈ I → r ∈ u i) := by
        intro i
        have hzi := hz i (Set.mem_univ i)
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceIte] at hzi
          rcases hzi with ⟨r, hr, hrz⟩
          exact ⟨r, hrz, fun _ => hr⟩
        · obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z i)
          exact ⟨r, hr, fun h => (hi h).elim⟩
      choose r hr_eq hr_mem using hchoose
      refine ⟨r, hsub fun i hi => hr_mem i hi, ?_⟩
      ext i; exact hr_eq i
    · refine isOpen_set_pi Set.finite_univ fun i _ => ?_
      split_ifs with hi
      · exact QuotientAddGroup.isOpenMap_coe _ (hu_open i hi).1
      · exact isOpen_univ
    · intro i _
      dsimp only
      split_ifs with hi
      · exact ⟨y i, (hu_open i hi).2, rfl⟩
      · exact Set.mem_univ _
  exact hq_open.comp e.isOpenMap

private lemma surjective_torusOffset {L : ℝ} (hL : 0 < L) : Function.Surjective (torusOffset L) := by
  intro x
  obtain ⟨r0, hr0⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨r1, hr1⟩ := QuotientAddGroup.mk_surjective (x 1)
  refine ⟨⟨L * r0, L * r1⟩, ?_⟩
  ext i
  fin_cases i
  · simp [torusOffset, mul_div_cancel_left₀ _ hL.ne', hr0]
  · simp [torusOffset, mul_div_cancel_left₀ _ hL.ne', hr1]

theorem gaussAvg_continuous {L s : ℝ} (hL : 0 < L) (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    Continuous (gaussAvg L s f) := by
  have hquot : Topology.IsQuotientMap (torusOffset L) :=
    (isOpenMap_torusOffset hL).isQuotientMap (continuous_torusOffset L) (surjective_torusOffset hL)
  rw [hquot.continuous_iff]
  have hcomp : (gaussAvg L s f ∘ torusOffset L) = fun v : ℂ => gaussAvg L s f (shiftL L v 0) := by
    ext v; simp [shiftL_eq_add]
  rw [hcomp]
  exact continuous_gaussAvg_shiftL hs hf hf01 0

/-- Derivative of `gaussAvg L s f (shiftL L (t • u) x)` with respect to `t : ℝ`. -/
theorem hasDerivAt_gaussAvg_shiftL {L s : ℝ} (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (u : ℂ) (x : T2) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => gaussAvg L s f (shiftL L (t • u) x))
      (∫ w : ℂ, f (shiftL L (w + t₀ • u) x) * (innerR w u / (2 * s ^ 2)) * gaussKernel s w) t₀ := by
  have hrew : (fun t : ℝ => gaussAvg L s f (shiftL L (t • u) x)) =
      fun t : ℝ => ∫ z : ℂ, f (shiftL L z x) * gaussKernel s (z - t • u) := by
    ext t; exact gaussAvg_shiftL_eq L s f (t • u) x
  rw [hrew]
  -- Change variables back at the end to simplify the derivative expression.
  have hderiv_z : ∫ z : ℂ, f (shiftL L z x) * ((innerR (z - t₀ • u) u / (2 * s ^ 2)) *
      gaussKernel s (z - t₀ • u)) =
      ∫ w : ℂ, f (shiftL L (w + t₀ • u) x) * (innerR w u / (2 * s ^ 2)) * gaussKernel s w := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun z : ℂ => f (shiftL L z x) * (innerR (z - t₀ • u) u / (2 * s ^ 2)) *
        gaussKernel s (z - t₀ • u)) (t₀ • u)
    simpa [mul_assoc, add_sub_cancel_right] using h.symm
  rw [← hderiv_z]
  -- Bound for `t ∈ Metric.ball t₀ 1`.
  set R : ℝ := (|t₀| + 1) * ‖u‖
  have hR : 0 ≤ R := by positivity
  let bound : ℂ → ℝ := fun z =>
    ((‖z‖ + R) * ‖u‖ / (2 * s ^ 2)) *
      ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
        Real.exp (-(1 / (8 * s ^ 2)) * ‖z‖ ^ 2))
  have hbound_int : Integrable bound := by
    -- `‖z‖ * exp(-c ‖z‖^2) ≤ C' * exp(-(c/2) ‖z‖^2)` since `r ≤ 1 + r^2` and `x exp(-x) ≤ 1`.
    set c : ℝ := 1 / (8 * s ^ 2)
    have hc : 0 < c := by positivity
    have hdom : ∀ z : ℂ, ‖bound z‖ ≤
        (((1 + 2 / c + R) * ‖u‖ / (2 * s ^ 2)) *
          ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)))) *
          Real.exp (-(c / 2) * ‖z‖ ^ 2) := fun z => by
      have hnn : 0 ≤ bound z := by dsimp only [bound]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hsplit : Real.exp (-c * ‖z‖ ^ 2) =
          Real.exp (-(c / 2) * ‖z‖ ^ 2) * Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlin : ‖z‖ * Real.exp (-(c / 2) * ‖z‖ ^ 2) ≤ 1 + 2 / c := by
        have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
        have h2 : (c / 2) * ‖z‖ ^ 2 + 1 ≤ Real.exp ((c / 2) * ‖z‖ ^ 2) := by
          linarith [Real.add_one_le_exp ((c / 2) * ‖z‖ ^ 2)]
        have h3 : 1 + ‖z‖ ^ 2 ≤ (1 + 2 / c) * ((c / 2) * ‖z‖ ^ 2 + 1) := by
          have hc2 : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
          have hexp : (1 + 2 / c) * ((c / 2) * ‖z‖ ^ 2 + 1) =
              (c / 2) * ‖z‖ ^ 2 + 1 + ((2 / c) * (c / 2)) * ‖z‖ ^ 2 + 2 / c := by ring
          rw [hexp, hc2, one_mul]
          have hnn1 : 0 ≤ (c / 2) * ‖z‖ ^ 2 := by positivity
          have hnn2 : 0 ≤ 2 / c := by positivity
          linarith
        have h4 : ‖z‖ ≤ (1 + 2 / c) * Real.exp ((c / 2) * ‖z‖ ^ 2) :=
          h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
        rw [show -(c / 2) * ‖z‖ ^ 2 = -((c / 2) * ‖z‖ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr h4
      have hexp1 : Real.exp (-(c / 2) * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
      have hcomb : (‖z‖ + R) * Real.exp (-c * ‖z‖ ^ 2) ≤
          (1 + 2 / c + R) * Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
        rw [hsplit, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [add_mul]
        have hRmul : R * Real.exp (-(c / 2) * ‖z‖ ^ 2) ≤ R := by nlinarith
        linarith
      dsimp only [bound]
      have hrew1 : ((‖z‖ + R) * ‖u‖ / (2 * s ^ 2)) *
          ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
            Real.exp (-c * ‖z‖ ^ 2)) =
          ((‖u‖ / (2 * s ^ 2)) * ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)))) *
            ((‖z‖ + R) * Real.exp (-c * ‖z‖ ^ 2)) := by ring
      have hrew2 : (((1 + 2 / c + R) * ‖u‖ / (2 * s ^ 2)) *
          ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)))) *
          Real.exp (-(c / 2) * ‖z‖ ^ 2) =
          ((‖u‖ / (2 * s ^ 2)) * ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)))) *
            ((1 + 2 / c + R) * Real.exp (-(c / 2) * ‖z‖ ^ 2)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hcomb (by positivity)
    refine Integrable.mono' ((integrable_exp_neg_norm_sq (by positivity)).const_mul _) ?_
      (Eventually.of_forall hdom)
    dsimp only [bound]; exact (by fun_prop : Continuous bound).aestronglyMeasurable
  have hhasDeriv : ∀ z : ℂ, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => f (shiftL L z x) * gaussKernel s (z - τ • u))
        (f (shiftL L z x) * ((innerR (z - t • u) u / (2 * s ^ 2)) * gaussKernel s (z - t • u))) t := by
    intro z t
    have hnormSq : HasDerivAt (fun τ : ℝ => ‖z - τ • u‖ ^ 2) (-2 * innerR (z - t • u) u) t := by
      have heq : (fun τ : ℝ => ‖z - τ • u‖ ^ 2) =
          fun τ : ℝ => (z.re - τ * u.re) ^ 2 + (z.im - τ * u.im) ^ 2 := by
        ext τ
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [Complex.real_smul]; ring
      rw [heq]
      have h1 : HasDerivAt (fun τ : ℝ => z.re - τ * u.re) (-u.re) t := by
        simpa using ((hasDerivAt_id t).mul_const u.re).const_sub z.re
      have h2 : HasDerivAt (fun τ : ℝ => z.im - τ * u.im) (-u.im) t := by
        simpa using ((hasDerivAt_id t).mul_const u.im).const_sub z.im
      have h1sq := h1.pow 2
      have h2sq := h2.pow 2
      convert h1sq.add h2sq using 1
      simp only [innerR, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hexp_arg : HasDerivAt (fun τ : ℝ => -(‖z - τ • u‖ ^ 2) / (4 * s ^ 2))
        (innerR (z - t • u) u / (2 * s ^ 2)) t := by
      have h1 := (hnormSq.neg).div_const (4 * s ^ 2)
      convert h1 using 1
      field_simp [hs.ne']
      ring
    have hK : HasDerivAt (fun τ : ℝ => gaussKernel s (z - τ • u))
        ((innerR (z - t • u) u / (2 * s ^ 2)) * gaussKernel s (z - t • u)) t := by
      unfold gaussKernel
      have h1 := (hexp_arg.exp).const_mul (1 / (4 * Real.pi * s ^ 2))
      convert h1 using 1
      ring
    exact hK.const_mul (f (shiftL L z x))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (F := fun t z => f (shiftL L z x) * gaussKernel s (z - t • u))
    (F' := fun t z => f (shiftL L z x) * ((innerR (z - t • u) u / (2 * s ^ 2)) *
      gaussKernel s (z - t • u)))
    (bound := bound)
    (Eventually.of_forall fun t =>
      ((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
        (by unfold gaussKernel; fun_prop)).aestronglyMeasurable)
    (by
      have h := integrable_shiftL_mul_gaussKernel (L := L) hs hf hf01 (shiftL L (t₀ • u) x)
      have heq := (measurePreserving_add_right (volume : Measure ℂ) (t₀ • u)).integrable_comp_emb
        (MeasurableEquiv.addRight (t₀ • u)).measurableEmbedding
        (g := fun z : ℂ => f (shiftL L z x) * gaussKernel s (z - t₀ • u))
      rw [← heq]
      convert h using 1; ext w
      simp [shiftL_add])
    (((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
      (by unfold gaussKernel innerR; fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => by
      have htR : ‖t • u‖ ≤ R := by
        have h1 : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have h2 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_nonneg (hf01 _).1, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2),
        abs_of_nonneg (gaussKernel_nonneg s (z - t • u))]
      have hinner : |innerR (z - t • u) u| ≤ (‖z‖ + R) * ‖u‖ := by
        calc |innerR (z - t • u) u| ≤ ‖z - t • u‖ * ‖u‖ := abs_innerR_le _ _
          _ ≤ (‖z‖ + ‖t • u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ (‖z‖ + R) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hK := gaussKernel_sub_le_of_norm_le hs hR (z := z) htR
      have h1 : f (shiftL L z x) ≤ 1 := (hf01 _).2
      have h2 : |innerR (z - t • u) u| / (2 * s ^ 2) ≤ (‖z‖ + R) * ‖u‖ / (2 * s ^ 2) :=
        div_le_div_of_nonneg_right hinner (by positivity)
      have hK' : gaussKernel s (z - t • u) ≤
          (1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
            Real.exp (-(1 / (8 * s ^ 2)) * ‖z‖ ^ 2) := by
        rwa [show -(‖z‖ ^ 2) / (8 * s ^ 2) = -(1 / (8 * s ^ 2)) * ‖z‖ ^ 2 by ring] at hK
      have h3 : f (shiftL L z x) * (|innerR (z - t • u) u| / (2 * s ^ 2) *
          gaussKernel s (z - t • u)) ≤
          1 * (((‖z‖ + R) * ‖u‖ / (2 * s ^ 2)) *
            ((1 / (4 * Real.pi * s ^ 2)) * Real.exp (R ^ 2 / (4 * s ^ 2)) *
              Real.exp (-(1 / (8 * s ^ 2)) * ‖z‖ ^ 2))) := by
        refine mul_le_mul h1 ?_
          (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (gaussKernel_nonneg s _)) zero_le_one
        exact mul_le_mul h2 hK' (gaussKernel_nonneg s _) (by positivity)
      dsimp only [bound]
      linarith)
    hbound_int
    (Eventually.of_forall fun z t _ => hhasDeriv z t)
  exact hres.2

/-- 1D Fourier transform of the normalized Gaussian density. -/
private lemma integral_gauss1D_mul_cexp {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    ∫ x : ℝ, (((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
      (Real.exp (-(s * ξ) ^ 2) : ℂ) := by
  have heq : (fun x : ℝ => (((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) =
      fun x : ℝ => ((1 / (2 * s * Real.sqrt Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Complex.exp (-((1 / (4 * s ^ 2) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    ext x
    push_cast
    rw [mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    congr 1
    ring
  rw [heq, integral_const_mul, fourierIntegral_gaussian (by simp only [Complex.ofReal_re]; positivity)]
  have hb : (0 : ℝ) < 1 / (4 * s ^ 2) := by positivity
  have hcpow : ((Real.pi : ℂ) / ((1 / (4 * s ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * s * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le), ← Real.sqrt_eq_rpow]
    congr 1
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
      show 4 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [hcpow]
  have hcancel : ((1 / (2 * s * Real.sqrt Real.pi) : ℝ) : ℂ) *
      ((2 * s * Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have h1 : (1 / (2 * s * Real.sqrt Real.pi)) * (2 * s * Real.sqrt Real.pi) = 1 := by
      have hne : 2 * s * Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hne]
    rw [h1, Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, Complex.ofReal_exp]
  congr 1
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp [hsne]

private lemma integral_gaussKernel_mul_cexp {s : ℝ} (hs : 0 < s) (ξ : ℂ) :
    ∫ w : ℂ, (gaussKernel s w : ℂ) * Complex.exp (Complex.I * (innerR ξ w : ℂ)) =
      (Real.exp (-(s * ‖ξ‖) ^ 2) : ℂ) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hcomp : (fun p : ℝ × ℝ =>
      (gaussKernel s (Complex.measurableEquivRealProd.symm p) : ℂ) *
        Complex.exp (Complex.I * (innerR ξ (Complex.measurableEquivRealProd.symm p) : ℂ))) =
      fun p : ℝ × ℝ =>
        ((((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.1 ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ.re : ℂ) * (p.1 : ℂ))) *
        ((((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.2 ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ.im : ℂ) * (p.2 : ℂ))) := by
    ext ⟨a, b⟩
    simp only [Complex.measurableEquivRealProd_symm_apply]
    have hK := gaussKernel_factor s ⟨a, b⟩
    have hI : innerR ξ ⟨a, b⟩ = ξ.re * a + ξ.im * b := rfl
    rw [hK, hI]
    push_cast
    rw [show Complex.I * (↑ξ.re * ↑a + ↑ξ.im * ↑b) =
        Complex.I * ↑ξ.re * ↑a + Complex.I * ↑ξ.im * ↑b by ring, Complex.exp_add]
    ring
  rw [hcomp]
  have hpm := MeasureTheory.integral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun x : ℝ => (((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ.re : ℂ) * (x : ℂ)))
    (g := fun y : ℝ => (((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(y ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ.im : ℂ) * (y : ℂ)))
  change ∫ p : ℝ × ℝ,
      ((((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.1 ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ.re : ℂ) * (p.1 : ℂ))) *
      ((((1 / (2 * s * Real.sqrt Real.pi)) * Real.exp (-(p.2 ^ 2) / (4 * s ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ.im : ℂ) * (p.2 : ℂ)))
      ∂(volume.prod volume) = (Real.exp (-(s * ‖ξ‖) ^ 2) : ℂ)
  rw [hpm, integral_gauss1D_mul_cexp hs ξ.re, integral_gauss1D_mul_cexp hs ξ.im]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  have hnorm : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [mul_pow, mul_pow, mul_pow, hnorm]; ring

theorem mFourierCoeff_gaussAvg {L s : ℝ} (hs : 0 < s) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (k : Fin 2 → ℤ) :
    fCoeff (gaussAvg L s f) k =
      (Real.exp (-(s * freqNorm L k) ^ 2) : ℂ) * fCoeff f k := by
  unfold fCoeff mFourierCoeff
  simp only [smul_eq_mul]
  have hrew : (fun x : T2 => mFourier (-k) x * (gaussAvg L s f x : ℂ)) =
      fun x : T2 => ∫ w : ℂ, mFourier (-k) x * ((f (shiftL L w x) : ℂ) * (gaussKernel s w : ℂ)) := by
    ext x
    unfold gaussAvg
    have hofReal : ((∫ w : ℂ, f (shiftL L w x) * gaussKernel s w : ℝ) : ℂ) =
        ∫ w : ℂ, ((f (shiftL L w x) * gaussKernel s w : ℝ) : ℂ) := by
      exact (Complex.ofRealCLM.integral_comp_comm
        (integrable_shiftL_mul_gaussKernel hs hf hf01 x)).symm
    rw [hofReal, ← integral_const_mul]
    congr 1; ext w; push_cast; rfl
  rw [hrew]
  have hjoint : Integrable (fun p : T2 × ℂ =>
      mFourier (-k) p.1 * ((f (shiftL L p.2 p.1) : ℂ) * (gaussKernel s p.2 : ℂ)))
      ((volume : Measure T2).prod volume) := by
    have hmeas : Measurable (fun p : T2 × ℂ =>
        mFourier (-k) p.1 * ((f (shiftL L p.2 p.1) : ℂ) * (gaussKernel s p.2 : ℂ))) :=
      ((mFourier (-k)).continuous.measurable.comp measurable_fst).mul
        ((Complex.continuous_ofReal.measurable.comp
          (hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap))).mul
          (Complex.continuous_ofReal.measurable.comp
            ((by unfold gaussKernel; fun_prop : Continuous (gaussKernel s)).measurable.comp
              measurable_snd)))
    have hdom : Integrable (fun p : T2 × ℂ => (1 : ℝ) * gaussKernel s p.2)
        ((volume : Measure T2).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (gaussKernel_integrable hs)
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun ⟨x, w⟩ => ?_)
    rw [norm_mul, norm_mul, show ‖mFourier (-k) x‖ = 1 by simp [mFourier, fourier_apply],
      one_mul, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hf01 _).1, abs_of_nonneg (gaussKernel_nonneg s w)]
    exact mul_le_of_le_one_left (gaussKernel_nonneg s w) (hf01 _).2
  rw [MeasureTheory.integral_integral_swap hjoint]
  have hinner : ∀ w : ℂ,
      (∫ x : T2, mFourier (-k) x * ((f (shiftL L w x) : ℂ) * (gaussKernel s w : ℂ))) =
        ((gaussKernel s w : ℂ) * Complex.exp (Complex.I * (innerR (freqVec L k) w : ℂ))) *
          fCoeff f k := fun w => by
    have h1 : (fun x : T2 => mFourier (-k) x * ((f (shiftL L w x) : ℂ) * (gaussKernel s w : ℂ))) =
        fun x : T2 => (gaussKernel s w : ℂ) * (mFourier (-k) x * (f (shiftL L w x) : ℂ)) := by
      ext x; ring
    rw [h1, integral_const_mul]
    have hshift := fCoeff_shiftL L w f k
    unfold fCoeff mFourierCoeff at hshift
    simp only [smul_eq_mul] at hshift
    rw [hshift]
    unfold fCoeff mFourierCoeff
    simp only [smul_eq_mul]
    ring
  simp_rw [hinner, integral_mul_const]
  rw [integral_gaussKernel_mul_cexp hs (freqVec L k)]
  rfl

theorem gaussAvg_L2_tendsto {L : ℝ} {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    Tendsto (fun s : ℝ => ∫ x : T2, (gaussAvg L s f x - f x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun s : ℝ => ∫ x : T2, (gaussAvg L s f x - f x) ^ 2) =ᶠ[𝓝[>] 0]
      fun s : ℝ => ∑' k : Fin 2 → ℤ, (Real.exp (-(s * freqNorm L k) ^ 2) - 1) ^ 2 * energy f k := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hgs_mem : MemLp (gaussAvg L s f) 2 volume :=
      memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hs hf hf01)
    have hf_mem : MemLp f 2 volume := memLp_of_Icc hf hf01
    have hsub_mem : MemLp (fun x : T2 => gaussAvg L s f x - f x) 2 volume := hgs_mem.sub hf_mem
    rw [← tsum_energy_eq hsub_mem]
    congr 1; ext k
    unfold energy
    rw [fCoeff_sub (hgs_mem.integrable one_le_two) (hf_mem.integrable one_le_two),
      mFourierCoeff_gaussAvg hs hf hf01 k, ← sub_one_mul, norm_mul, mul_pow,
      show ((Real.exp (-(s * freqNorm L k) ^ 2) : ℂ) - 1) =
        ((Real.exp (-(s * freqNorm L k) ^ 2) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [tendsto_congr' heq]
  have h0 : (0 : ℝ) = ∑' _k : Fin 2 → ℤ, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence (summable_energy (memLp_of_Icc hf hf01)) ?_ ?_
  · intro k
    have hc : Continuous (fun s : ℝ => (Real.exp (-(s * freqNorm L k) ^ 2) - 1) ^ 2 * energy f k) := by
      fun_prop
    have hlim := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim
  · filter_upwards [self_mem_nhdsWithin] with s _ k
    have hexp_pos : 0 < Real.exp (-(s * freqNorm L k) ^ 2) := Real.exp_pos _
    have hexp_le : Real.exp (-(s * freqNorm L k) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hsq_le : (Real.exp (-(s * freqNorm L k) ^ 2) - 1) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq_le

/-! ### 2. Planar disk average wrapped on `T2` (`torusDiskAvg`) and `diskMultiplier` -/

/-- Planar disk average of radius `r` wrapped onto the period-`L` torus `T2`. -/
noncomputable def torusDiskAvg (L r : ℝ) (f : T2 → ℝ) (x : T2) : ℝ :=
  (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x)

/-- Radial Fourier multiplier of the unit disk at frequency magnitude `ρ`. -/
noncomputable def diskMultiplier (ρ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ w in Metric.ball (0 : ℂ) 1, Real.cos (ρ * w.re)

private lemma volume_ball_complex_toReal {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : ℂ) r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

private lemma integrableOn_ball_shiftL {L r : ℝ} {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    IntegrableOn (fun w : ℂ => f (shiftL L w x)) (Metric.ball (0 : ℂ) r) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ⟨(hf.comp ((measurable_shiftL_uncurry L).comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]
  exact (hf01 _).2

theorem torusDiskAvg_mem_Icc {L r : ℝ} (hr : 0 < r) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : T2) :
    torusDiskAvg L r f x ∈ Set.Icc 0 1 := by
  unfold torusDiskAvg
  constructor
  · exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_ball fun w _ => (hf01 _).1)
  · have hle : ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x) ≤
        ∫ _ in Metric.ball (0 : ℂ) r, (1 : ℝ) :=
      setIntegral_mono (integrableOn_ball_shiftL hf hf01 x)
        (integrableOn_const (hs := measure_ball_lt_top.ne)) fun w => (hf01 _).2
    have hconst : ∫ _ in Metric.ball (0 : ℂ) r, (1 : ℝ) = Real.pi * r ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_ball_complex_toReal hr]
    rw [hconst] at hle
    calc (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x)
        ≤ (1 / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero, hr.ne']

theorem torusDiskAvg_measurable {L r : ℝ} {f : T2 → ℝ} (hf : Measurable f) :
    Measurable (torusDiskAvg L r f) := by
  unfold torusDiskAvg
  have hjoint : Measurable (fun p : T2 × ℂ => f (shiftL L p.2 p.1)) :=
    hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)
  exact measurable_const.mul hjoint.stronglyMeasurable.integral_prod_right.measurable

/-- Angular average of `exp (I * innerR ξ (exp (I * θ) * ζ))` over `[0, 2π]` equals
`circleMultiplier (‖ξ‖ * ‖ζ‖)`. -/
lemma avg_exp_inner_rot (ξ ζ : ℂ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (innerR ξ (Complex.exp (Complex.I * (θ : ℂ)) * ζ) : ℂ)) =
      Graham.FourierDecay.circleMultiplier (‖ξ‖ * ‖ζ‖) := by
  let a : ℝ := innerR ξ ζ
  let b : ℝ := innerR ξ (Complex.I * ζ)
  let c : ℂ := ⟨a, b⟩
  have hc_norm : ‖c‖ = ‖ξ‖ * ‖ζ‖ := by
    have hsq : ‖c‖ ^ 2 = (‖ξ‖ * ‖ζ‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      dsimp only [c, a, b, innerR]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    exact (sq_eq_sq₀ (norm_nonneg c) (mul_nonneg (norm_nonneg ξ) (norm_nonneg ζ))).mp hsq
  have hinner : ∀ θ : ℝ,
      innerR ξ (Complex.exp (Complex.I * (θ : ℂ)) * ζ) =
        (‖ξ‖ * ‖ζ‖) * Real.cos (θ - c.arg) := fun θ => by
    have h1 : innerR ξ (Complex.exp (Complex.I * (θ : ℂ)) * ζ) =
        a * Real.cos θ + b * Real.sin θ := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      dsimp only [a, b, innerR]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      ring
    rw [h1, ← hc_norm, Real.cos_sub]
    have hca : ‖c‖ * Real.cos c.arg = a := Complex.norm_mul_cos_arg c
    have hsa : ‖c‖ * Real.sin c.arg = b := Complex.norm_mul_sin_arg c
    rw [← hca, ← hsa]; ring
  have hrew : (fun θ : ℝ =>
      Complex.exp (Complex.I * (innerR ξ (Complex.exp (Complex.I * (θ : ℂ)) * ζ) : ℂ))) =
      fun θ : ℝ => Complex.exp (Complex.I * ((‖ξ‖ * ‖ζ‖ : ℝ) : ℂ) * (Real.cos (θ - c.arg) : ℂ)) := by
    ext θ; rw [hinner θ]; congr 1; push_cast; ring
  rw [hrew]
  unfold Graham.FourierDecay.circleMultiplier
  congr 1
  let g : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((‖ξ‖ * ‖ζ‖ : ℝ) : ℂ) * (Real.cos θ : ℂ))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
    dsimp only [g]; rw [Real.cos_add_two_pi]
  have hshift := intervalIntegral.integral_comp_sub_right (f := g) (a := 0) (b := 2 * Real.pi) c.arg
  have hper_eq := hg_per.intervalIntegral_add_eq (-c.arg) 0
  simp only [zero_add] at hper_eq
  rw [zero_sub, show 2 * Real.pi - c.arg = -c.arg + 2 * Real.pi by ring] at hshift
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((‖ξ‖ * ‖ζ‖ : ℝ) : ℂ) * (Real.cos (θ - c.arg) : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ - c.arg) from rfl, hshift, hper_eq]

/-- `circleMultiplier ρ` is purely real. -/
lemma circleMultiplier_im_eq_zero (ρ : ℝ) :
    (Graham.FourierDecay.circleMultiplier ρ).im = 0 := by
  unfold Graham.FourierDecay.circleMultiplier
  have hinv : (((2 * Real.pi : ℝ) : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))).im =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (ρ * Real.cos θ) := by
    have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))) := by
      fun_prop
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [← Complex.imCLM_apply, ← hcomm]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change (Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))).im = Real.sin (ρ * Real.cos θ)
    rw [show Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ) = ((ρ * Real.cos θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rw [him]
  have hcont_sin : Continuous (fun θ : ℝ => Real.sin (ρ * Real.cos θ)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_sin.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont_sin.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), Real.sin (ρ * Real.cos θ) =
      -∫ θ in (0 : ℝ)..Real.pi, Real.sin (ρ * Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun θ => Real.sin (ρ * Real.cos θ)) (a := 0) (b := Real.pi) Real.pi
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [← hcomp]
    have hneg : (fun θ : ℝ => Real.sin (ρ * Real.cos (θ + Real.pi))) =
        fun θ => -(Real.sin (ρ * Real.cos θ)) := by
      ext θ; rw [Real.cos_add_pi, mul_neg, Real.sin_neg]
    rw [hneg, intervalIntegral.integral_neg]
  rw [hsplit, h2, add_neg_cancel, mul_zero]

lemma circleMultiplier_eq_ofReal_re (ρ : ℝ) :
    Graham.FourierDecay.circleMultiplier ρ = ((Graham.FourierDecay.circleMultiplier ρ).re : ℂ) :=
  Complex.ext rfl (circleMultiplier_im_eq_zero ρ)

lemma circleMultiplier_re_eq (ρ : ℝ) :
    (Graham.FourierDecay.circleMultiplier ρ).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (ρ * Real.cos θ) := by
  unfold Graham.FourierDecay.circleMultiplier
  have hinv : (((2 * Real.pi : ℝ) : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))) := by
    fun_prop
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [← Complex.reCLM_apply, ← hcomm]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change (Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))).re = Real.cos (ρ * Real.cos θ)
  rw [show Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ) = ((ρ * Real.cos θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Polar-coordinate identity for the exponential integral over the disk `Metric.ball 0 r`. -/
private lemma integral_ball_exp_inner_radial {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    ((1 / (Real.pi * r ^ 2) : ℝ) : ℂ) *
      ∫ w in Metric.ball (0 : ℂ) r, Complex.exp (Complex.I * (innerR ξ w : ℂ)) =
      2 * ∫ u in (0 : ℝ)..1, (u : ℂ) * Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have hind : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) r).indicator
        (fun w => Complex.exp (Complex.I * (innerR ξ w : ℂ))) (Complex.polarCoord.symm p) =
      (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ => p.1 • Complex.exp (Complex.I * (innerR ξ (Complex.polarCoord.symm p) : ℂ))) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r ↔ p.1 < r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases hpr : p.1 < r
    · have h1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := hmem.mpr hpr
      have h2 : p ∈ Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hpr⟩, hp2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r := fun h => hpr (hmem.mp h)
      have h2 : p ∉ Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hpr h.1.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi =
      Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    rw [inter_eq_right]
    intro p hp; exact ⟨hp.1.1, hp.2⟩
  rw [hinter]
  have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Set.Ioo 0 r)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    (Measure.prod_restrict (Set.Ioo 0 r) (Set.Ioo (-Real.pi) Real.pi)).symm
  have hjoint_int : Integrable (fun p : ℝ × ℝ =>
      p.1 • Complex.exp (Complex.I * (innerR ξ (Complex.polarCoord.symm p) : ℂ)))
      ((volume.restrict (Set.Ioo 0 r)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [← hprod_meas]
    have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hcont : Continuous (fun p : ℝ × ℝ =>
        p.1 • Complex.exp (Complex.I * (innerR ξ (Complex.polarCoord.symm p) : ℂ))) := by
      have hpc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
        simp only [Complex.polarCoord_symm_apply]; fun_prop
      unfold innerR; fun_prop
    refine ⟨hcont.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := r) ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1,
      show Complex.I * (innerR ξ (Complex.polarCoord.symm p) : ℂ) =
        (innerR ξ (Complex.polarCoord.symm p) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hp.1.2.le
  rw [hprod_meas, MeasureTheory.integral_prod _ hjoint_int]
  have hinner_eq : ∀ t : ℝ, 0 < t →
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        t • Complex.exp (Complex.I * (innerR ξ (Complex.polarCoord.symm (t, θ)) : ℂ))) =
        (t : ℂ) * ((2 * Real.pi : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t)) := by
    intro t ht
    simp_rw [Complex.real_smul, integral_const_mul]
    congr 1
    have hpc : ∀ θ : ℝ, Complex.polarCoord.symm (t, θ) =
        Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ) := fun θ => by
      rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    simp_rw [hpc]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    let g : ℝ → ℂ := fun θ =>
      Complex.exp (Complex.I * (innerR ξ (Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)) : ℂ))
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
      dsimp only [g]
      have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
    have hper_eq : ∫ θ in (-Real.pi)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      have h := hg_per.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
    change ∫ θ in (-Real.pi)..Real.pi, g θ =
      (2 * Real.pi : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t)
    rw [hper_eq]
    have havg := avg_exp_inner_rot ξ (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at havg
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul := congr_arg (((2 * Real.pi : ℝ) : ℂ) * ·) havg
    simp only [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
    simpa [g] using hmul
  rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => hinner_eq t ht.1]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le]
  have hpull : (fun t : ℝ => (t : ℂ) * ((2 * Real.pi : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t))) =
      fun t : ℝ => (2 * Real.pi : ℂ) * ((t : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t)) := by
    ext t; ring
  rw [hpull, intervalIntegral.integral_const_mul]
  have hsub : ∫ t in (0 : ℝ)..r, (t : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t) =
      (r ^ 2 : ℂ) * ∫ u in (0 : ℝ)..1, (u : ℂ) * Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ => (t : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * t))
      (a := 0) (b := 1) hr.ne'
    simp only [mul_zero, mul_one, Complex.real_smul] at hcomp
    have hmul_r := congr_arg ((r : ℂ) * ·) hcomp
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hrne, one_mul] at hmul_r
    rw [← hmul_r]
    have hpull2 : (fun u : ℝ => ((r * u : ℝ) : ℂ) * Graham.FourierDecay.circleMultiplier (‖ξ‖ * r * u)) =
        fun u : ℝ => (r : ℂ) * ((u : ℂ) * Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u)) := by
      ext u
      rw [Complex.ofReal_mul, show ‖ξ‖ * r * u = r * ‖ξ‖ * u by ring]
      ring
    rw [hpull2, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1; ring
  rw [hsub]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hpi, hrne]

lemma diskMultiplier_eq_radial {ρ : ℝ} (hρ : 0 ≤ ρ) :
    diskMultiplier ρ =
      2 * ∫ u in (0 : ℝ)..1, u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re := by
  have hrad := integral_ball_exp_inner_radial (r := 1) zero_lt_one (ρ : ℂ)
  have hre := congr_arg Complex.re hrad
  simp only [one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ,
    one_mul] at hre
  have hlhs : (((1 / Real.pi : ℝ) : ℂ) *
      ∫ w in Metric.ball (0 : ℂ) 1, Complex.exp (Complex.I * (innerR (ρ : ℂ) w : ℂ))).re =
      diskMultiplier ρ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold diskMultiplier
    congr 1
    have hint : IntegrableOn (fun w : ℂ => Complex.exp (Complex.I * (innerR (ρ : ℂ) w : ℂ)))
        (Metric.ball (0 : ℂ) 1) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine ⟨(by unfold innerR; fun_prop : Continuous _).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun w => ?_)⟩
      rw [show Complex.I * (innerR (ρ : ℂ) w : ℂ) = (innerR (ρ : ℂ) w : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    change Complex.reCLM _ = _
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
    change (Complex.exp (Complex.I * (innerR (ρ : ℂ) w : ℂ))).re = Real.cos (ρ * w.re)
    have hinner : innerR (ρ : ℂ) w = ρ * w.re := by simp [innerR]
    rw [hinner, show Complex.I * ((ρ * w.re : ℝ) : ℂ) = ((ρ * w.re : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  have hrhs : (2 * ∫ u in (0 : ℝ)..1,
      (u : ℂ) * Graham.FourierDecay.circleMultiplier (ρ * u)).re =
      2 * ∫ u in (0 : ℝ)..1, u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hcont_cm : Continuous (fun u : ℝ => (u : ℂ) * Graham.FourierDecay.circleMultiplier (ρ * u)) := by
      refine Complex.continuous_ofReal.mul ?_
      unfold Graham.FourierDecay.circleMultiplier
      refine continuous_const.mul ?_
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((ρ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ))) := by fun_prop
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hcont_cm.intervalIntegrable (μ := volume) 0 1)
    rw [← Complex.reCLM_apply, ← hcomm]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change ((u : ℂ) * Graham.FourierDecay.circleMultiplier (ρ * u)).re =
      u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlhs, hrhs] at hre
  exact hre

lemma integral_ball_exp_inner {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    ((1 / (Real.pi * r ^ 2) : ℝ) : ℂ) *
      ∫ w in Metric.ball (0 : ℂ) r, Complex.exp (Complex.I * (innerR ξ w : ℂ)) =
      (diskMultiplier (r * ‖ξ‖) : ℂ) := by
  rw [integral_ball_exp_inner_radial hr ξ, diskMultiplier_eq_radial (by positivity)]
  have hcont_re : Continuous (fun u : ℝ => u * (Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u)).re) := by
    refine continuous_id.mul (Complex.continuous_re.comp ?_)
    unfold Graham.FourierDecay.circleMultiplier
    refine continuous_const.mul ?_
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((r * ‖ξ‖ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ))) := by fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
  have hofReal := Complex.ofRealCLM.intervalIntegral_comp_comm
    (hcont_re.intervalIntegrable (μ := volume) 0 1)
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [← Complex.ofRealCLM_apply, ← hofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  change (u : ℂ) * Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u) =
    ((u * (Graham.FourierDecay.circleMultiplier (r * ‖ξ‖ * u)).re : ℝ) : ℂ)
  rw [Complex.ofReal_mul, ← circleMultiplier_eq_ofReal_re]

theorem mFourierCoeff_torusDiskAvg {L r : ℝ} (hr : 0 < r) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (k : Fin 2 → ℤ) :
    fCoeff (torusDiskAvg L r f) k =
      (diskMultiplier (r * freqNorm L k) : ℂ) * fCoeff f k := by
  unfold fCoeff mFourierCoeff
  simp only [smul_eq_mul]
  have hrew : (fun x : T2 => mFourier (-k) x * (torusDiskAvg L r f x : ℂ)) =
      fun x : T2 => ((1 / (Real.pi * r ^ 2) : ℝ) : ℂ) *
        ∫ w in Metric.ball (0 : ℂ) r, mFourier (-k) x * (f (shiftL L w x) : ℂ) := by
    ext x
    unfold torusDiskAvg
    push_cast
    have hofReal := (Complex.ofRealCLM.integral_comp_comm
      (integrableOn_ball_shiftL (L := L) (r := r) hf hf01 x)).symm
    have h1 : ((∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x) : ℝ) : ℂ) =
        ∫ w in Metric.ball (0 : ℂ) r, (f (shiftL L w x) : ℂ) := hofReal
    rw [h1, ← mul_assoc, mul_comm (mFourier (-k) x), mul_assoc, ← integral_const_mul]
  rw [hrew, integral_const_mul]
  have hjoint : Integrable (fun p : T2 × ℂ => mFourier (-k) p.1 * (f (shiftL L p.2 p.1) : ℂ))
      ((volume : Measure T2).prod (volume.restrict (Metric.ball (0 : ℂ) r))) := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hmeas : Measurable (fun p : T2 × ℂ => mFourier (-k) p.1 * (f (shiftL L p.2 p.1) : ℂ)) :=
      ((mFourier (-k)).continuous.measurable.comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp
          (hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)))
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ⟨x, w⟩ => ?_)⟩
    rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by simp [mFourier, fourier_apply], one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]
    exact (hf01 _).2
  rw [MeasureTheory.integral_integral_swap hjoint]
  have hinner : ∀ w : ℂ,
      (∫ x : T2, mFourier (-k) x * (f (shiftL L w x) : ℂ)) =
        Complex.exp (Complex.I * (innerR (freqVec L k) w : ℂ)) * fCoeff f k := fun w => by
    have hshift := fCoeff_shiftL L w f k
    unfold fCoeff mFourierCoeff at hshift
    simp only [smul_eq_mul] at hshift
    exact hshift
  simp_rw [hinner, integral_mul_const, ← mul_assoc]
  rw [integral_ball_exp_inner hr (freqVec L k)]
  rfl

lemma abs_diskMultiplier_le_one (ρ : ℝ) : |diskMultiplier ρ| ≤ 1 := by
  unfold diskMultiplier
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  have hle : |∫ w in Metric.ball (0 : ℂ) 1, Real.cos (ρ * w.re)| ≤
      ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by
    calc |∫ w in Metric.ball (0 : ℂ) 1, Real.cos (ρ * w.re)|
        ≤ ∫ w in Metric.ball (0 : ℂ) 1, |Real.cos (ρ * w.re)| := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := fun w : ℂ => Real.cos (ρ * w.re)) (μ := volume.restrict (Metric.ball 0 1))
      _ ≤ ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by
          have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          refine setIntegral_mono ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
            fun w => Real.abs_cos_le_one _
          exact ⟨(by fun_prop : Continuous fun w : ℂ => |Real.cos (ρ * w.re)|).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun w => by
              rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_cos_le_one _)⟩
  have hconst : ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) = Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      volume_ball_complex_toReal zero_lt_one, one_pow, mul_one]
  rw [hconst] at hle
  calc (1 / Real.pi) * |∫ w in Metric.ball (0 : ℂ) 1, Real.cos (ρ * w.re)|
      ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

theorem abs_diskMultiplier_sub_one_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |diskMultiplier ρ - 1| ≤ ρ := by
  have hone : (1 : ℝ) = (1 / Real.pi) * ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      volume_ball_complex_toReal zero_lt_one, one_pow, mul_one]
    field_simp [Real.pi_ne_zero]
  have hsub : diskMultiplier ρ - 1 =
      (1 / Real.pi) * ∫ w in Metric.ball (0 : ℂ) 1, (Real.cos (ρ * w.re) - 1) := by
    unfold diskMultiplier
    conv_lhs => rhs; rw [hone]
    rw [← mul_sub]
    congr 1
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hcos_int : IntegrableOn (fun w : ℂ => Real.cos (ρ * w.re)) (Metric.ball (0 : ℂ) 1) volume :=
      ⟨(by fun_prop : Continuous fun w : ℂ => Real.cos (ρ * w.re)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)⟩
    exact (integral_sub hcos_int (integrableOn_const (hs := measure_ball_lt_top.ne))).symm
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  have hle : |∫ w in Metric.ball (0 : ℂ) 1, (Real.cos (ρ * w.re) - 1)| ≤
      ∫ _ in Metric.ball (0 : ℂ) 1, ρ := by
    calc |∫ w in Metric.ball (0 : ℂ) 1, (Real.cos (ρ * w.re) - 1)|
        ≤ ∫ w in Metric.ball (0 : ℂ) 1, |Real.cos (ρ * w.re) - 1| := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := fun w : ℂ => Real.cos (ρ * w.re) - 1) (μ := volume.restrict (Metric.ball 0 1))
      _ ≤ ∫ _ in Metric.ball (0 : ℂ) 1, ρ := by
          have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun w hw => ?_
          · exact ⟨(by fun_prop : Continuous fun w : ℂ => |Real.cos (ρ * w.re) - 1|).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_abs]
                have := Real.abs_cos_le_one (ρ * w.re)
                rw [abs_le] at this ⊢; constructor <;> linarith)⟩
          · have hlip := Real.abs_cos_sub_cos_le (ρ * w.re) 0
            rw [Real.cos_zero, sub_zero, abs_mul, abs_of_nonneg hρ] at hlip
            have hw1 : |w.re| ≤ 1 := by
              have hball : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
              exact (Complex.abs_re_le_norm w).trans hball.le
            exact hlip.trans (mul_le_of_le_one_right hρ hw1)
  have hconst : ∫ _ in Metric.ball (0 : ℂ) 1, ρ = Real.pi * ρ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      volume_ball_complex_toReal zero_lt_one, one_pow, mul_one]
  rw [hconst] at hle
  calc (1 / Real.pi) * |∫ w in Metric.ball (0 : ℂ) 1, (Real.cos (ρ * w.re) - 1)|
      ≤ (1 / Real.pi) * (Real.pi * ρ) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ρ := by field_simp [Real.pi_ne_zero]

theorem abs_diskMultiplier_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |diskMultiplier ρ| ≤ 20 / Real.sqrt (1 + ρ) := by
  rw [diskMultiplier_eq_radial hρ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : |∫ u in (0 : ℝ)..1, u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re| ≤
      ∫ u in (0 : ℝ)..1, 10 / Real.sqrt (1 + ρ) := by
    calc |∫ u in (0 : ℝ)..1, u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re|
        ≤ ∫ u in (0 : ℝ)..1, |u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun u : ℝ => u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re) zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (10 / Real.sqrt (1 + ρ)) := by
          have hcont_cm : Continuous (fun u : ℝ => |u * (Graham.FourierDecay.circleMultiplier (ρ * u)).re|) := by
            refine (continuous_id.mul (Complex.continuous_re.comp ?_)).abs
            unfold Graham.FourierDecay.circleMultiplier
            refine continuous_const.mul ?_
            have hjoint : Continuous (fun p : ℝ × ℝ =>
                Complex.exp (Complex.I * ((ρ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ))) := by fun_prop
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_cm.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) fun u hu => ?_
          rw [abs_mul, abs_of_nonneg hu.1]
          have hcm : |(Graham.FourierDecay.circleMultiplier (ρ * u)).re| ≤ 10 / Real.sqrt (1 + ρ * u) :=
            (Complex.abs_re_le_norm _).trans (Graham.FourierDecay.circleMultiplier_norm_le (mul_nonneg hρ hu.1))
          have hden : u * Real.sqrt (1 + ρ) ≤ Real.sqrt (1 + ρ * u) := by
            have h1 : u ^ 2 * (1 + ρ) ≤ 1 + ρ * u := by
              have hu2 : u ^ 2 ≤ u := by nlinarith [hu.1, hu.2]
              have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
              nlinarith
            have h2 : (u * Real.sqrt (1 + ρ)) ^ 2 ≤ 1 + ρ * u := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
              exact h1
            exact Real.le_sqrt_of_sq_le h2
          calc u * |(Graham.FourierDecay.circleMultiplier (ρ * u)).re|
              ≤ u * (10 / Real.sqrt (1 + ρ * u)) := mul_le_mul_of_nonneg_left hcm hu.1
            _ = 10 * (u / Real.sqrt (1 + ρ * u)) := by ring
            _ ≤ 10 * (1 / Real.sqrt (1 + ρ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith [hu.1])) (Real.sqrt_pos.mpr (by linarith))]
                linarith
            _ = 10 / Real.sqrt (1 + ρ) := by ring
  have hconst : ∫ _ in (0 : ℝ)..1, (10 / Real.sqrt (1 + ρ)) = 10 / Real.sqrt (1 + ρ) := by simp
  rw [hconst] at hnorm
  have h20 : 2 * (10 / Real.sqrt (1 + ρ)) = 20 / Real.sqrt (1 + ρ) := by ring
  linarith

/-- Explicit three-region `L²` comparison between `torusDiskAvg L r f` and `gaussAvg L r f`. -/
theorem torusDiskAvg_sub_gaussAvg_L2_le {L r K : ℝ} (hr : 0 < r) (hK : 1 < K)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (torusDiskAvg L r f x - gaussAvg L r f x) ^ 2 ≤
      441 / K +
        4 * ∑' k : Fin 2 → ℤ,
          if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0 := by
  have hd_mem : MemLp (torusDiskAvg L r f) 2 volume :=
    memLp_of_Icc (torusDiskAvg_measurable hf) (torusDiskAvg_mem_Icc hr hf hf01)
  have hg_mem : MemLp (gaussAvg L r f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hr hf hf01)
  have hsub_mem : MemLp (fun x : T2 => torusDiskAvg L r f x - gaussAvg L r f x) 2 volume :=
    hd_mem.sub hg_mem
  rw [← tsum_energy_eq hsub_mem]
  have heq_k : ∀ k : Fin 2 → ℤ,
      energy (fun x => torusDiskAvg L r f x - gaussAvg L r f x) k =
        (diskMultiplier (r * freqNorm L k) - Real.exp (-(r * freqNorm L k) ^ 2)) ^ 2 * energy f k := fun k => by
    unfold energy
    rw [fCoeff_sub (hd_mem.integrable one_le_two) (hg_mem.integrable one_le_two),
      mFourierCoeff_torusDiskAvg hr hf hf01 k, mFourierCoeff_gaussAvg hr hf hf01 k,
      ← sub_mul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [heq_k]
  have hKpos : 0 < K := by linarith
  have hpt : ∀ k : Fin 2 → ℤ,
      (diskMultiplier (r * freqNorm L k) - Real.exp (-(r * freqNorm L k) ^ 2)) ^ 2 * energy f k ≤
        (441 / K) * energy f k +
          4 * (if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0) := by
    intro k
    set z : ℝ := r * freqNorm L k
    have hz : 0 ≤ z := mul_nonneg hr.le (freqNorm_nonneg L k)
    have he_nn : 0 ≤ energy f k := sq_nonneg _
    have hdiff_le2 : |diskMultiplier z - Real.exp (-(z ^ 2))| ≤ 2 := by
      have h1 := abs_diskMultiplier_le_one z
      have h2 : |Real.exp (-(z ^ 2))| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      calc |diskMultiplier z - Real.exp (-(z ^ 2))|
          ≤ |diskMultiplier z| + |Real.exp (-(z ^ 2))| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    by_cases hlo : z ≤ 1 / K
    · have hnot : ¬(1 / K < z ∧ z < K) := fun h => not_lt_of_ge hlo h.1
      rw [ite_eq_right hnot, mul_zero, add_zero]
      have h1 : |diskMultiplier z - 1| ≤ 1 / K := (abs_diskMultiplier_sub_one_le hz).trans hlo
      have h2 : |1 - Real.exp (-(z ^ 2))| ≤ 1 / K := by
        have hexp_le : Real.exp (-(z ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have hexp_ge : 1 - z ^ 2 ≤ Real.exp (-(z ^ 2)) := by
          have := Real.add_one_le_exp (-(z ^ 2)); linarith
        rw [abs_of_nonneg (by linarith)]
        have hz1 : z ≤ 1 := hlo.trans (by rw [div_le_one hKpos]; linarith)
        have hzsq : z ^ 2 ≤ z := by nlinarith
        linarith
      have htot : |diskMultiplier z - Real.exp (-(z ^ 2))| ≤ 2 / K := by
        have htri := abs_add_le (diskMultiplier z - 1) (1 - Real.exp (-(z ^ 2)))
        have hrew : (diskMultiplier z - 1) + (1 - Real.exp (-(z ^ 2))) =
            diskMultiplier z - Real.exp (-(z ^ 2)) := by ring
        rw [hrew] at htri
        linarith [show 1 / K + 1 / K = 2 / K by ring]
      have hsq : (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2 ≤ 441 / K := by
        calc (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2
            = |diskMultiplier z - Real.exp (-(z ^ 2))| ^ 2 := (sq_abs _).symm
          _ ≤ (2 / K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htot 2
          _ = 4 / K ^ 2 := by ring
          _ ≤ 4 / K := by
              refine div_le_div_of_nonneg_left (by norm_num) hKpos ?_
              nlinarith
          _ ≤ 441 / K := div_le_div_of_nonneg_right (by norm_num) hKpos.le
      exact mul_le_mul_of_nonneg_right hsq he_nn
    · push Not at hlo
      by_cases hhi : z < K
      · rw [ite_eq_left ⟨hlo, hhi⟩]
        have hsq : (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2 ≤ 4 := by
          calc (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2
              = |diskMultiplier z - Real.exp (-(z ^ 2))| ^ 2 := (sq_abs _).symm
            _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le2 2
            _ = 4 := by norm_num
        have h1 : 0 ≤ (441 / K) * energy f k := by positivity
        nlinarith
      · push Not at hhi
        have hnot : ¬(1 / K < z ∧ z < K) := fun h => not_lt_of_ge hhi h.2
        rw [ite_eq_right hnot, mul_zero, add_zero]
        have h1 : |diskMultiplier z| ≤ 20 / Real.sqrt K := by
          calc |diskMultiplier z| ≤ 20 / Real.sqrt (1 + z) := abs_diskMultiplier_le hz
            _ ≤ 20 / Real.sqrt K :=
                div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hKpos)
                  (Real.sqrt_le_sqrt (by linarith))
        have h2 : |Real.exp (-(z ^ 2))| ≤ 1 / Real.sqrt K := by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, ← one_div]
          have hsqK : Real.sqrt K ≤ Real.exp (z ^ 2) := by
            have h1' : Real.sqrt K ≤ K := by
              rw [Real.sqrt_le_left hKpos.le]; nlinarith
            have h2' : K ≤ z ^ 2 := by nlinarith
            have h3' : z ^ 2 + 1 ≤ Real.exp (z ^ 2) := by linarith [Real.add_one_le_exp (z ^ 2)]
            linarith
          exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hKpos) hsqK
        have htot : |diskMultiplier z - Real.exp (-(z ^ 2))| ≤ 21 / Real.sqrt K := by
          calc |diskMultiplier z - Real.exp (-(z ^ 2))|
              ≤ |diskMultiplier z| + |Real.exp (-(z ^ 2))| := abs_sub _ _
            _ ≤ 20 / Real.sqrt K + 1 / Real.sqrt K := add_le_add h1 h2
            _ = 21 / Real.sqrt K := by ring
        have hsq : (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2 ≤ 441 / K := by
          calc (diskMultiplier z - Real.exp (-(z ^ 2))) ^ 2
              = |diskMultiplier z - Real.exp (-(z ^ 2))| ^ 2 := (sq_abs _).symm
            _ ≤ (21 / Real.sqrt K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htot 2
            _ = 441 / K := by rw [div_pow, Real.sq_sqrt hKpos.le]; norm_num
        exact mul_le_mul_of_nonneg_right hsq he_nn
  have hsum_e : Summable (energy f) := summable_energy (memLp_of_Icc hf hf01)
  have hsum_lhs : Summable (fun k => (diskMultiplier (r * freqNorm L k) -
      Real.exp (-(r * freqNorm L k) ^ 2)) ^ 2 * energy f k) := by
    have hfn : (fun k => (diskMultiplier (r * freqNorm L k) -
        Real.exp (-(r * freqNorm L k) ^ 2)) ^ 2 * energy f k) =
        energy (fun x => torusDiskAvg L r f x - gaussAvg L r f x) := funext fun k => (heq_k k).symm
    rw [hfn]
    exact summable_energy hsub_mem
  have hsum_mid : Summable (fun k : Fin 2 → ℤ =>
      if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hsum_e
  have hsum_rhs : Summable (fun k : Fin 2 → ℤ =>
      (441 / K) * energy f k +
        4 * (if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0)) :=
    (hsum_e.mul_left _).add (hsum_mid.mul_left _)
  calc ∑' k : Fin 2 → ℤ, (diskMultiplier (r * freqNorm L k) - Real.exp (-(r * freqNorm L k) ^ 2)) ^ 2 *
          energy f k
      ≤ ∑' k : Fin 2 → ℤ, ((441 / K) * energy f k +
          4 * (if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0)) :=
        hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = (441 / K) * (∑' k : Fin 2 → ℤ, energy f k) +
          4 * ∑' k : Fin 2 → ℤ,
            if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0 := by
        rw [Summable.tsum_add (hsum_e.mul_left _) (hsum_mid.mul_left _),
          tsum_mul_left, tsum_mul_left]
    _ ≤ 441 / K + 4 * ∑' k : Fin 2 → ℤ,
          if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0 := by
        have hle1 : ∑' k : Fin 2 → ℤ, energy f k ≤ 1 := tsum_energy_le_one hf hf01
        have hmul : (441 / K) * (∑' k : Fin 2 → ℤ, energy f k) ≤ 441 / K :=
          mul_le_of_le_one_right (by positivity) hle1
        linarith

/-! ### 3. Parseval `L²` shift, difference, directional derivative, and inverse-gradient bounds -/

/-- Discrete spectral `U`-energy on `T2`. -/
noncomputable def specU (L D r : ℝ) (f : T2 → ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k

/-- Discrete spectral `E`-energy on `T2`. -/
noncomputable def specE (L D H r s : ℝ) (f : T2 → ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
    Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k

lemma weightW_nonneg (z : ℝ) : 0 ≤ Graham.FourierDecay.weightW z := by
  unfold Graham.FourierDecay.weightW
  split_ifs with h
  · exact le_rfl
  · push Not at h; exact le_min h.le (Real.rpow_pos_of_pos h _).le

lemma weightW_le_one (z : ℝ) : Graham.FourierDecay.weightW z ≤ 1 := by
  unfold Graham.FourierDecay.weightW
  split_ifs with h
  · exact zero_le_one
  · push Not at h
    rcases le_total z 1 with h1 | h1
    · exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))

lemma summable_specU (L D r : ℝ) {f : T2 → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun k : Fin 2 → ℤ => Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (weightW_nonneg _) (sq_nonneg _))
    (fun _ => mul_le_of_le_one_left (sq_nonneg _) (weightW_le_one _))
    (summable_energy hf)

lemma summable_specE (L D H r s : ℝ) {f : T2 → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun k : Fin 2 → ℤ =>
      min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
        Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_energy hf)
  · exact mul_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le) (sq_nonneg _)
  · have hle1 : min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
        Graham.FourierDecay.gaussM (s * D * freqNorm L k) ≤ 1 := by
      have hm1 : Graham.FourierDecay.gaussM (s * D * freqNorm L k) ≤ 1 := by
        unfold Graham.FourierDecay.gaussM
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      calc _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hm1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left (sq_nonneg _) hle1

lemma specU_nonneg (L D r : ℝ) (f : T2 → ℝ) : 0 ≤ specU L D r f :=
  tsum_nonneg fun _ => mul_nonneg (weightW_nonneg _) (sq_nonneg _)

lemma specE_nonneg (L D H r s : ℝ) (f : T2 → ℝ) : 0 ≤ specE L D H r s f :=
  tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le) (sq_nonneg _)

/-- Elementary bound `‖exp (I * θ) - 1‖² ≤ min 4 (θ²)` for all `θ : ℝ`. -/
private lemma norm_cexp_I_sub_one_sq_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ min 4 (θ ^ 2) := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have h2 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
    have hftc : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
        ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
          HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp
      have hcont : Continuous (fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) := by
        fun_prop
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable (μ := volume) 0 θ)
      simpa using heq.symm
    rw [hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (0 : ℝ)) (b := θ) (f := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ)))
      fun t _ => by
        rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
    simpa using hbd
  refine le_min ?_ ?_
  · calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 := by norm_num
  · calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = θ ^ 2 := sq_abs θ

private lemma min_four_mul_sq_le {C₀ z : ℝ} :
    min 4 (C₀ ^ 2 * z ^ 2) ≤ 4 * (1 + C₀ ^ 2) * min 1 (z ^ 2) := by
  rcases le_total (z ^ 2) 1 with hz | hz
  · rw [min_eq_right hz]
    calc min 4 (C₀ ^ 2 * z ^ 2) ≤ C₀ ^ 2 * z ^ 2 := min_le_right _ _
      _ ≤ 4 * (1 + C₀ ^ 2) * z ^ 2 := by nlinarith [sq_nonneg C₀, sq_nonneg z]
  · rw [min_eq_left hz, mul_one]
    calc min 4 (C₀ ^ 2 * z ^ 2) ≤ 4 := min_le_left _ _
      _ ≤ 4 * (1 + C₀ ^ 2) := by nlinarith [sq_nonneg C₀]

theorem gaussAvg_shift_L2_le_U {L D r C₀ : ℝ} (hL : 0 < L) (hD : 0 < D) (hr : 0 < r)
    (_hC₀ : 0 ≤ C₀) {v : ℂ} (hv : ‖v‖ ≤ C₀ * D * r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * r) f (shiftL L v x) - gaussAvg L (D * r) f x) ^ 2 ≤
      16 * (1 + C₀ ^ 2) * specU L D r f := by
  have hDr : 0 < D * r := mul_pos hD hr
  have hg_mem : MemLp (gaussAvg L (D * r) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)
  have hgs_mem : MemLp (fun x => gaussAvg L (D * r) f (shiftL L v x)) 2 volume :=
    memLp_of_Icc
      ((gaussAvg_measurable hf).comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
      fun x => gaussAvg_mem_Icc hDr hf hf01 (shiftL L v x)
  have hsub_mem : MemLp (fun x => gaussAvg L (D * r) f (shiftL L v x) - gaussAvg L (D * r) f x) 2 volume :=
    hgs_mem.sub hg_mem
  rw [← tsum_energy_eq hsub_mem]
  have heq_k : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * r) f (shiftL L v x) - gaussAvg L (D * r) f x) k =
        ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 *
          Graham.FourierDecay.gaussM (r * D * freqNorm L k) ^ 2 * energy f k := fun k => by
    unfold energy
    rw [fCoeff_sub (hgs_mem.integrable one_le_two) (hg_mem.integrable one_le_two),
      fCoeff_shiftL, ← sub_one_mul, mFourierCoeff_gaussAvg hDr hf hf01 k,
      ← mul_assoc, norm_mul, norm_mul, mul_pow, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    unfold Graham.FourierDecay.gaussM
    rw [show D * r * freqNorm L k = r * D * freqNorm L k by ring]
  have hpt : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * r) f (shiftL L v x) - gaussAvg L (D * r) f x) k ≤
        16 * (1 + C₀ ^ 2) * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) := by
    intro k
    rw [heq_k k]
    by_cases hk : k = 0
    · subst hk
      simp [freqVec_zero, innerR_zero_left, freqNorm_zero, Graham.FourierDecay.weightW]
    · set z : ℝ := r * D * freqNorm L k
      have hz : 0 < z := mul_pos (mul_pos hr hD) (freqNorm_pos_of_ne_zero hL hk)
      have hθ : (innerR (freqVec L k) v) ^ 2 ≤ C₀ ^ 2 * z ^ 2 := by
        have h1 : |innerR (freqVec L k) v| ≤ C₀ * z := by
          calc |innerR (freqVec L k) v| ≤ ‖freqVec L k‖ * ‖v‖ := abs_innerR_le _ _
            _ ≤ freqNorm L k * (C₀ * D * r) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
            _ = C₀ * z := by dsimp only [z, freqNorm]; ring
        calc (innerR (freqVec L k) v) ^ 2 = |innerR (freqVec L k) v| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = C₀ ^ 2 * z ^ 2 := mul_pow C₀ z 2
      have hmin : ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 ≤
          4 * (1 + C₀ ^ 2) * min 1 (z ^ 2) :=
        (norm_cexp_I_sub_one_sq_le _).trans ((min_le_min_left 4 hθ).trans min_four_mul_sq_le)
      have hU := Graham.FourierDecay.single_freq_U hz
      have hU1 : min 1 (z ^ 2) * Graham.FourierDecay.gaussM z ^ 2 ≤
          4 * Graham.FourierDecay.weightW z := by
        linarith [show 0 ≤ z ^ 2 * Graham.FourierDecay.gaussM z ^ 2 by positivity]
      have hfac : ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 *
          Graham.FourierDecay.gaussM z ^ 2 ≤
          16 * (1 + C₀ ^ 2) * Graham.FourierDecay.weightW z := by
        calc _ ≤ (4 * (1 + C₀ ^ 2) * min 1 (z ^ 2)) * Graham.FourierDecay.gaussM z ^ 2 :=
              mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
          _ = 4 * (1 + C₀ ^ 2) * (min 1 (z ^ 2) * Graham.FourierDecay.gaussM z ^ 2) := by ring
          _ ≤ 4 * (1 + C₀ ^ 2) * (4 * Graham.FourierDecay.weightW z) :=
              mul_le_mul_of_nonneg_left hU1 (by positivity)
          _ = 16 * (1 + C₀ ^ 2) * Graham.FourierDecay.weightW z := by ring
      have := mul_le_mul_of_nonneg_right hfac (sq_nonneg (‖fCoeff f k‖))
      simpa [energy, mul_assoc] using this
  have hsumU := (summable_specU L D r (memLp_of_Icc hf hf01)).mul_left (16 * (1 + C₀ ^ 2))
  calc ∑' k, energy (fun x => gaussAvg L (D * r) f (shiftL L v x) - gaussAvg L (D * r) f x) k
      ≤ ∑' k, 16 * (1 + C₀ ^ 2) * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) :=
        (summable_energy hsub_mem).tsum_le_tsum hpt hsumU
    _ = 16 * (1 + C₀ ^ 2) * specU L D r f := tsum_mul_left

theorem gaussAvg_shift_L2_le_E {L D H r s C₀ : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) (_hC₀ : 0 ≤ C₀) {v : ℂ} (hv : ‖v‖ ≤ C₀ * D * r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * s) f (shiftL L v x) - gaussAvg L (D * s) f x) ^ 2 ≤
      12 * (1 + C₀ ^ 2) * specE L D H r s f := by
  have hDs : 0 < D * s := mul_pos hD hs
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hg_mem : MemLp (gaussAvg L (D * s) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDs hf hf01)
  have hgs_mem : MemLp (fun x => gaussAvg L (D * s) f (shiftL L v x)) 2 volume :=
    memLp_of_Icc
      ((gaussAvg_measurable hf).comp ((measurable_shiftL_uncurry L).comp (measurable_const.prodMk measurable_id)))
      fun x => gaussAvg_mem_Icc hDs hf hf01 (shiftL L v x)
  have hsub_mem : MemLp (fun x => gaussAvg L (D * s) f (shiftL L v x) - gaussAvg L (D * s) f x) 2 volume :=
    hgs_mem.sub hg_mem
  rw [← tsum_energy_eq hsub_mem]
  have heq_k : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * s) f (shiftL L v x) - gaussAvg L (D * s) f x) k =
        ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) ^ 2 * energy f k := fun k => by
    unfold energy
    rw [fCoeff_sub (hgs_mem.integrable one_le_two) (hg_mem.integrable one_le_two),
      fCoeff_shiftL, ← sub_one_mul, mFourierCoeff_gaussAvg hDs hf hf01 k,
      ← mul_assoc, norm_mul, norm_mul, mul_pow, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    unfold Graham.FourierDecay.gaussM
    rw [show D * s * freqNorm L k = s * D * freqNorm L k by ring]
  have hpt : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * s) f (shiftL L v x) - gaussAvg L (D * s) f x) k ≤
        12 * (1 + C₀ ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
    intro k
    rw [heq_k k]
    by_cases hk : k = 0
    · subst hk
      simp [freqVec_zero, innerR_zero_left, freqNorm_zero]
    · set w : ℝ := s * D * freqNorm L k
      set z : ℝ := r * D * freqNorm L k
      set v' : ℝ := H ^ 2 * r * D * freqNorm L k
      have hw : 0 < w := mul_pos (mul_pos hs hD) (freqNorm_pos_of_ne_zero hL hk)
      have hwz : w ≤ z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
      have hzv : z ≤ v' := by
        have hH2 : 1 ≤ H ^ 2 := by nlinarith
        have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
        dsimp only [z, v']
        nlinarith
      have hθ : (innerR (freqVec L k) v) ^ 2 ≤ C₀ ^ 2 * z ^ 2 := by
        have h1 : |innerR (freqVec L k) v| ≤ C₀ * z := by
          calc |innerR (freqVec L k) v| ≤ ‖freqVec L k‖ * ‖v‖ := abs_innerR_le _ _
            _ ≤ freqNorm L k * (C₀ * D * r) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
            _ = C₀ * z := by dsimp only [z, freqNorm]; ring
        calc (innerR (freqVec L k) v) ^ 2 = |innerR (freqVec L k) v| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = C₀ ^ 2 * z ^ 2 := mul_pow C₀ z 2
      have hmin : ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 ≤
          4 * (1 + C₀ ^ 2) * min 1 (z ^ 2) :=
        (norm_cexp_I_sub_one_sq_le _).trans ((min_le_min_left 4 hθ).trans min_four_mul_sq_le)
      have hE := Graham.FourierDecay.single_freq_E hw hwz hzv
      have hE1 : min 1 (z ^ 2) * Graham.FourierDecay.gaussM w ^ 2 ≤
          3 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
        linarith [show 0 ≤ w ^ 2 * Graham.FourierDecay.gaussM w ^ 2 by positivity,
                  show 0 ≤ v' ^ 2 * Graham.FourierDecay.gaussM v' ^ 2 by positivity]
      have hfac : ‖Complex.exp (Complex.I * (innerR (freqVec L k) v : ℂ)) - 1‖ ^ 2 *
          Graham.FourierDecay.gaussM w ^ 2 ≤
          12 * (1 + C₀ ^ 2) * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
        calc _ ≤ (4 * (1 + C₀ ^ 2) * min 1 (z ^ 2)) * Graham.FourierDecay.gaussM w ^ 2 :=
              mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
          _ = 4 * (1 + C₀ ^ 2) * (min 1 (z ^ 2) * Graham.FourierDecay.gaussM w ^ 2) := by ring
          _ ≤ 4 * (1 + C₀ ^ 2) * (3 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w)) :=
              mul_le_mul_of_nonneg_left hE1 (by positivity)
          _ = 12 * (1 + C₀ ^ 2) * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by ring
      have := mul_le_mul_of_nonneg_right hfac (sq_nonneg (‖fCoeff f k‖))
      simpa [energy, mul_assoc] using this
  have hsumE := (summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left (12 * (1 + C₀ ^ 2))
  calc ∑' k, energy (fun x => gaussAvg L (D * s) f (shiftL L v x) - gaussAvg L (D * s) f x) k
      ≤ ∑' k, 12 * (1 + C₀ ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
        (summable_energy hsub_mem).tsum_le_tsum hpt hsumE
    _ = 12 * (1 + C₀ ^ 2) * specE L D H r s f := tsum_mul_left

theorem gaussAvg_diff_sr_L2_le_E {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) ^ 2 ≤
      3 * specE L D H r s f := by
  have hDs : 0 < D * s := mul_pos hD hs
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDr : 0 < D * r := mul_pos hD hr
  have hgs : MemLp (gaussAvg L (D * s) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDs hf hf01)
  have hgr : MemLp (gaussAvg L (D * r) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)
  have hsub_mem : MemLp (fun x => gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) 2 volume :=
    hgs.sub hgr
  rw [← tsum_energy_eq hsub_mem]
  have hpt : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) k ≤
        3 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
    intro k
    have heq : energy (fun x => gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) k =
        (Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * energy f k := by
      unfold energy
      rw [fCoeff_sub (hgs.integrable one_le_two) (hgr.integrable one_le_two),
        mFourierCoeff_gaussAvg hDs hf hf01 k, mFourierCoeff_gaussAvg hDr hf hf01 k,
        ← sub_mul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      unfold Graham.FourierDecay.gaussM
      rw [show D * s * freqNorm L k = s * D * freqNorm L k by ring,
          show D * r * freqNorm L k = r * D * freqNorm L k by ring]
    rw [heq]
    by_cases hk : k = 0
    · subst hk; simp [freqNorm_zero]
    · set w : ℝ := s * D * freqNorm L k
      set z : ℝ := r * D * freqNorm L k
      set v' : ℝ := H ^ 2 * r * D * freqNorm L k
      have hw : 0 < w := mul_pos (mul_pos hs hD) (freqNorm_pos_of_ne_zero hL hk)
      have hwz : w ≤ z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
      have hzv : z ≤ v' := by
        have hH2 : 1 ≤ H ^ 2 := by nlinarith
        have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
        dsimp only [z, v']; nlinarith
      have hd := Graham.FourierDecay.single_freq_diff hw hwz hzv
      have hz_nn : 0 ≤ z ^ (-2 : ℤ) := by positivity
      have h1 : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤
          3 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
        have h2 : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤
            (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 * (1 + z ^ (-2 : ℤ)) := by
          nlinarith [sq_nonneg (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z)]
        linarith [sq_nonneg (Graham.FourierDecay.gaussM z - Graham.FourierDecay.gaussM v')]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖fCoeff f k‖))
      simpa [energy, mul_assoc] using this
  calc ∑' k, energy (fun x => gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) k
      ≤ ∑' k, 3 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
        (summable_energy hsub_mem).tsum_le_tsum hpt
          ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left 3)
    _ = 3 * specE L D H r s f := tsum_mul_left

theorem gaussAvg_diff_rH_L2_le_E {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) ^ 2 ≤
      3 * specE L D H r s f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDr : 0 < D * r := mul_pos hD hr
  have hDHr : 0 < D * H ^ 2 * r := by positivity
  have hgr : MemLp (gaussAvg L (D * r) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)
  have hgH : MemLp (gaussAvg L (D * H ^ 2 * r) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDHr hf hf01)
  have hsub_mem : MemLp (fun x => gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) 2 volume :=
    hgr.sub hgH
  rw [← tsum_energy_eq hsub_mem]
  have hpt : ∀ k : Fin 2 → ℤ,
      energy (fun x => gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) k ≤
        3 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
    intro k
    have heq : energy (fun x => gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) k =
        (Graham.FourierDecay.gaussM (r * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (H ^ 2 * r * D * freqNorm L k)) ^ 2 * energy f k := by
      unfold energy
      rw [fCoeff_sub (hgr.integrable one_le_two) (hgH.integrable one_le_two),
        mFourierCoeff_gaussAvg hDr hf hf01 k, mFourierCoeff_gaussAvg hDHr hf hf01 k,
        ← sub_mul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      unfold Graham.FourierDecay.gaussM
      rw [show D * r * freqNorm L k = r * D * freqNorm L k by ring,
          show D * H ^ 2 * r * freqNorm L k = H ^ 2 * r * D * freqNorm L k by ring]
    rw [heq]
    by_cases hk : k = 0
    · subst hk; simp [freqNorm_zero]
    · set w : ℝ := s * D * freqNorm L k
      set z : ℝ := r * D * freqNorm L k
      set v' : ℝ := H ^ 2 * r * D * freqNorm L k
      have hw : 0 < w := mul_pos (mul_pos hs hD) (freqNorm_pos_of_ne_zero hL hk)
      have hwz : w ≤ z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
      have hzv : z ≤ v' := by
        have hH2 : 1 ≤ H ^ 2 := by nlinarith
        have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
        dsimp only [z, v']; nlinarith
      have hd := Graham.FourierDecay.single_freq_diff hw hwz hzv
      have h1 : (Graham.FourierDecay.gaussM z - Graham.FourierDecay.gaussM v') ^ 2 ≤
          3 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
        have hnn : 0 ≤ (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 *
            (1 + z ^ (-2 : ℤ)) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖fCoeff f k‖))
      simpa [energy, mul_assoc] using this
  calc ∑' k, energy (fun x => gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) k
      ≤ ∑' k, 3 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
          Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
        (summable_energy hsub_mem).tsum_le_tsum hpt
          ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left 3)
    _ = 3 * specE L D H r s f := tsum_mul_left

theorem gaussAvg_diff_L2_le_E {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    (∫ x : T2, (gaussAvg L (D * s) f x - gaussAvg L (D * r) f x) ^ 2 ≤
      3 * specE L D H r s f) ∧
    (∫ x : T2, (gaussAvg L (D * r) f x - gaussAvg L (D * H ^ 2 * r) f x) ^ 2 ≤
      3 * specE L D H r s f) :=
  ⟨gaussAvg_diff_sr_L2_le_E hL hD hH hs hsr hf hf01,
   gaussAvg_diff_rH_L2_le_E hL hD hH hs hsr hf hf01⟩

/-- Shear measurable equivalence `(τ, x) ↦ (τ, shiftL L (τ • u) x)` on `ℝ × T2`. -/
private def shearEquiv (L : ℝ) (u : ℂ) : (ℝ × T2) ≃ᵐ (ℝ × T2) where
  toFun p := (p.1, shiftL L (p.1 • u) p.2)
  invFun p := (p.1, shiftL L ((-p.1) • u) p.2)
  left_inv p := by
    ext
    · rfl
    · dsimp only
      rw [← shiftL_add, neg_smul, neg_add_cancel, shiftL_zero]
  right_inv p := by
    ext
    · rfl
    · dsimp only
      rw [← shiftL_add, neg_smul, add_neg_cancel, shiftL_zero]
  measurable_toFun :=
    measurable_fst.prodMk ((measurable_shiftL_uncurry L).comp
      ((measurable_fst.smul measurable_const).prodMk measurable_snd))
  measurable_invFun :=
    measurable_fst.prodMk ((measurable_shiftL_uncurry L).comp
      (((measurable_fst.neg).smul measurable_const).prodMk measurable_snd))

private lemma measurePreserving_shearEquiv (L : ℝ) (u : ℂ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (shearEquiv L u) (μ.prod (volume : Measure T2)) (μ.prod volume) := by
  refine ⟨(shearEquiv L u).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv L u).measurable hs,
    Measure.prod_apply ((shearEquiv L u).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun τ => ?_
  have hpre : Prod.mk τ ⁻¹' (shearEquiv L u ⁻¹' s) = (shiftL L (τ • u)) ⁻¹' (Prod.mk τ ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_shiftL L (τ • u)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- Integration by parts on `T2` along any direction `u : ℂ`: if `F` has directional derivative `g`
along `u` everywhere and both `F, g ∈ L²(T2)`, then `fCoeff g k = i * ⟪freqVec L k, u⟫ * fCoeff F k`. -/
theorem fCoeff_dirDeriv_of_hasDerivAt {L : ℝ} {u : ℂ} {F g : T2 → ℝ}
    (hF : MemLp F 2 volume) (hg : MemLp g 2 volume)
    (hderiv : ∀ x : T2, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => F (shiftL L (τ • u) x)) (g (shiftL L (t • u) x)) t)
    (k : Fin 2 → ℤ) :
    fCoeff g k = Complex.I * (innerR (freqVec L k) u : ℂ) * fCoeff F k := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : Integrable g (volume : Measure T2) := hg.integrable one_le_two
  have hF_int : Integrable F (volume : Measure T2) := hF.integrable one_le_two
  -- Pull back integrability of `p ↦ g p.2` along `shearEquiv L u`.
  have hprod_g : Integrable (fun p : ℝ × T2 => g (shiftL L (p.1 • u) p.2)) (μ.prod volume) := by
    have hbase : Integrable (fun p : ℝ × T2 => g p.2) (μ.prod volume) := by
      simpa using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hg_int
    exact (measurePreserving_shearEquiv L u μ).integrable_comp_of_integrable hbase
  -- For a.e. `x : T2`, `τ ↦ g (shiftL L (τ • u) x)` is integrable on `Ioc 0 1`.
  have hae_int : ∀ᵐ x : T2 ∂volume, Integrable (fun τ : ℝ => g (shiftL L (τ • u) x)) μ :=
    hprod_g.swap.prod_right_ae
  -- For every `t ∈ Ioc 0 1`, FTC + Fubini gives the integrated identity.
  have hint_id : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (Complex.exp (Complex.I * (innerR (freqVec L k) (t • u) : ℂ)) - 1) * fCoeff F k =
        (∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (innerR (freqVec L k) (τ • u) : ℂ))) *
          fCoeff g k := by
    intro t ht
    have hsub_ae : (fun x : T2 => F (shiftL L (t • u) x) - F x) =ᵐ[volume]
        fun x : T2 => ∫ τ in (0 : ℝ)..t, g (shiftL L (τ • u) x) := by
      filter_upwards [hae_int] with x hx
      have hII : IntervalIntegrable (fun τ : ℝ => g (shiftL L (τ • u) x)) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
        exact IntegrableOn.mono_set hx (Set.Ioc_subset_Ioc_right ht.2)
      simpa [zero_smul, shiftL_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv x τ) hII).symm
    have hF_shift_int : Integrable (fun x : T2 => F (shiftL L (t • u) x)) volume :=
      (measurePreserving_shiftL L (t • u)).integrable_comp_of_integrable hF_int
    have hlhs : fCoeff (fun x : T2 => F (shiftL L (t • u) x) - F x) k =
        (Complex.exp (Complex.I * (innerR (freqVec L k) (t • u) : ℂ)) - 1) * fCoeff F k := by
      rw [fCoeff_sub hF_shift_int hF_int, fCoeff_shiftL, sub_one_mul]
    rw [← hlhs]
    -- Replace `F(x+tu) - F(x)` by `∫_0^t g(x+τu)` inside `fCoeff` and swap integrals.
    have hcoeff_eq : fCoeff (fun x : T2 => F (shiftL L (t • u) x) - F x) k =
        ∫ x : T2, mFourier (-k) x * ((∫ τ in (0 : ℝ)..t, g (shiftL L (τ • u) x) : ℝ) : ℂ) := by
      unfold fCoeff mFourierCoeff
      simp only [smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with x hx
      rw [hx]
    rw [hcoeff_eq]
    let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
    have hμt_le : μt ≤ μ := Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
    have hprod_gt : Integrable (fun p : T2 × ℝ => mFourier (-k) p.1 * (g (shiftL L (p.2 • u) p.1) : ℂ))
        ((volume : Measure T2).prod μt) := by
      have hgt : Integrable (fun p : ℝ × T2 => g (shiftL L (p.1 • u) p.2)) (μt.prod volume) :=
        hprod_g.mono_measure (Measure.prod_mono hμt_le le_rfl)
      have hgt_swap : Integrable (fun p : T2 × ℝ => g (shiftL L (p.2 • u) p.1)) (volume.prod μt) :=
        hgt.swap
      refine Integrable.mono' hgt_swap.norm ?_ (Eventually.of_forall fun ⟨x, τ⟩ => ?_)
      · exact (((mFourier (-k)).continuous.aestronglyMeasurable).comp_fst).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hgt_swap.aestronglyMeasurable)
      · rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by simp [mFourier, fourier_apply], one_mul,
          Complex.norm_real]
    have hrew_ae : (fun x : T2 => mFourier (-k) x * ((∫ τ in (0 : ℝ)..t, g (shiftL L (τ • u) x) : ℝ) : ℂ)) =ᵐ[volume]
        fun x : T2 => ∫ τ in Set.Ioc (0 : ℝ) t, mFourier (-k) x * (g (shiftL L (τ • u) x) : ℂ) := by
      filter_upwards [hae_int] with x hx
      have hxt : IntegrableOn (fun τ : ℝ => g (shiftL L (τ • u) x)) (Set.Ioc 0 t) volume :=
        IntegrableOn.mono_set hx (Set.Ioc_subset_Ioc_right ht.2)
      rw [intervalIntegral.integral_of_le ht.1.le]
      have hof := (Complex.ofRealCLM.integral_comp_comm hxt).symm
      change mFourier (-k) x * Complex.ofRealCLM _ = _
      rw [hof, ← integral_const_mul]
      rfl
    rw [integral_congr_ae hrew_ae, MeasureTheory.integral_integral_swap hprod_gt]
    have hinner : ∀ τ : ℝ,
        (∫ x : T2, mFourier (-k) x * (g (shiftL L (τ • u) x) : ℂ)) =
          Complex.exp (Complex.I * (innerR (freqVec L k) (τ • u) : ℂ)) * fCoeff g k := fun τ => by
      have h := fCoeff_shiftL L (τ • u) g k
      exact h
    simp_rw [hinner, integral_mul_const]
    rw [← intervalIntegral.integral_of_le ht.1.le]
  -- Divide by `t > 0` (via real scalar `t⁻¹ • ·`) and let `t → 0⁺`.
  set α : ℝ := innerR (freqVec L k) u
  have hinner_smul : ∀ τ : ℝ, innerR (freqVec L k) (τ • u) = τ * α := fun τ => by
    dsimp only [α, innerR]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hlim_lhs : Tendsto (fun t : ℝ =>
      t⁻¹ • ((Complex.exp (Complex.I * (innerR (freqVec L k) (t • u) : ℂ)) - 1) * fCoeff F k))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (α : ℂ) * fCoeff F k)) := by
    have hrew : (fun t : ℝ =>
        t⁻¹ • ((Complex.exp (Complex.I * (innerR (freqVec L k) (t • u) : ℂ)) - 1) * fCoeff F k)) =
        fun t : ℝ => (t⁻¹ • (Complex.exp (Complex.I * ((t * α : ℝ) : ℂ)) - 1)) * fCoeff F k := by
      ext t; rw [hinner_smul t, smul_mul_assoc]
    rw [hrew]
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * α : ℝ) : ℂ)))
        (Complex.I * (α : ℂ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((t * α : ℝ) : ℂ)) (Complex.I * (α : ℂ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t * α) α 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const α
        exact hlin.ofReal_comp.const_mul Complex.I
      simpa using h1.cexp
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hslope
    exact hslope.mul_const (fCoeff F k)
  have hlim_rhs : Tendsto (fun t : ℝ =>
      t⁻¹ • ((∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (innerR (freqVec L k) (τ • u) : ℂ))) *
        fCoeff g k))
      (𝓝[>] (0 : ℝ)) (𝓝 (fCoeff g k)) := by
    have hrew : (fun t : ℝ =>
        t⁻¹ • ((∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (innerR (freqVec L k) (τ • u) : ℂ))) *
          fCoeff g k)) =
        fun t : ℝ => (t⁻¹ • (∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ)))) *
          fCoeff g k := by
      ext t; simp_rw [hinner_smul]; rw [smul_mul_assoc]
    rw [hrew]
    have hcont : Continuous (fun τ : ℝ => Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ))) := by fun_prop
    have hd : HasDerivAt (fun t : ℝ => ∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * ((τ * α : ℝ) : ℂ)))
        1 0 := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable (μ := volume) 0 0)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 0))
        hcont.continuousAt
      simpa using h
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, intervalIntegral.integral_same, sub_zero] at hslope
    simpa [one_mul] using hslope.mul_const (fCoeff g k)
  have hev_eq : (fun t : ℝ =>
      t⁻¹ • ((Complex.exp (Complex.I * (innerR (freqVec L k) (t • u) : ℂ)) - 1) * fCoeff F k)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ =>
      t⁻¹ • ((∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (innerR (freqVec L k) (τ • u) : ℂ))) *
        fCoeff g k) := by
    have hIoc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [hIoc] with t ht
    rw [hint_id t ht]
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev_eq)

/-- Explicit `L²` formula for the directional derivative of `gaussAvg`. -/
lemma fCoeff_dirDeriv_gaussAvg {L σ : ℝ} (hσ : 0 < σ) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (u : ℂ) (k : Fin 2 → ℤ) :
    fCoeff (fun x : T2 => deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0) k =
      Complex.I * (innerR (freqVec L k) u : ℂ) *
        (Real.exp (-(σ * freqNorm L k) ^ 2) : ℂ) * fCoeff f k := by
  let g : T2 → ℝ := fun x =>
    ∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w
  have hg_eq : ∀ x : T2, deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0 = g x := fun x => by
    have hd := hasDerivAt_gaussAvg_shiftL (L := L) hσ hf hf01 u x 0
    simpa [g] using hd.deriv
  have hderiv_all : ∀ x : T2, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) (g (shiftL L (t • u) x)) t := by
    intro x t
    have hd := hasDerivAt_gaussAvg_shiftL (L := L) hσ hf hf01 u x t
    convert hd using 1
    dsimp only [g]
    congr 1; ext w
    rw [shiftL_add]
  have hker_int : Integrable (fun w : ℂ => (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w) := by
    set c : ℝ := 1 / (4 * σ ^ 2)
    have hc : 0 < c := by positivity
    refine Integrable.mono' ((integrable_exp_neg_norm_sq (c := c / 2) (by positivity)).const_mul
      ((1 + 2 / c) * ‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)))) ?_
      (Eventually.of_forall fun w => ?_)
    · exact (by unfold gaussKernel; fun_prop : Continuous _).aestronglyMeasurable
    · have hnn : 0 ≤ (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w := by
        unfold gaussKernel; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold gaussKernel
      have hsplit : Real.exp (-(‖w‖ ^ 2) / (4 * σ ^ 2)) =
          Real.exp (-(c / 2) * ‖w‖ ^ 2) * Real.exp (-(c / 2) * ‖w‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
      have hlin : ‖w‖ * Real.exp (-(c / 2) * ‖w‖ ^ 2) ≤ 1 + 2 / c := by
        have h1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
        have h2 : (c / 2) * ‖w‖ ^ 2 + 1 ≤ Real.exp ((c / 2) * ‖w‖ ^ 2) := by
          linarith [Real.add_one_le_exp ((c / 2) * ‖w‖ ^ 2)]
        have h3 : 1 + ‖w‖ ^ 2 ≤ (1 + 2 / c) * ((c / 2) * ‖w‖ ^ 2 + 1) := by
          have hc2 : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
          have hexp : (1 + 2 / c) * ((c / 2) * ‖w‖ ^ 2 + 1) =
              (c / 2) * ‖w‖ ^ 2 + 1 + ((2 / c) * (c / 2)) * ‖w‖ ^ 2 + 2 / c := by ring
          rw [hexp, hc2, one_mul]
          linarith [show 0 ≤ (c / 2) * ‖w‖ ^ 2 by positivity, show 0 ≤ 2 / c by positivity]
        have h4 := h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
        rw [show -(c / 2) * ‖w‖ ^ 2 = -((c / 2) * ‖w‖ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr h4
      rw [hsplit]
      have hrew1 : ‖w‖ * ‖u‖ / (2 * σ ^ 2) *
          (1 / (4 * Real.pi * σ ^ 2) * (Real.exp (-(c / 2) * ‖w‖ ^ 2) * Real.exp (-(c / 2) * ‖w‖ ^ 2))) =
          (‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) * Real.exp (-(c / 2) * ‖w‖ ^ 2)) *
            (‖w‖ * Real.exp (-(c / 2) * ‖w‖ ^ 2)) := by ring
      have hrew2 : (1 + 2 / c) * ‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) *
          Real.exp (-(c / 2) * ‖w‖ ^ 2) =
          (‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) * Real.exp (-(c / 2) * ‖w‖ ^ 2)) *
            (1 + 2 / c) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hlin (by positivity)
  have hg_meas : Measurable g := by
    dsimp only [g]
    have hjoint : Measurable (fun p : T2 × ℂ =>
        f (shiftL L p.2 p.1) * (innerR p.2 u / (2 * σ ^ 2)) * gaussKernel σ p.2) :=
      ((hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)).mul
        ((by unfold innerR; fun_prop : Continuous fun w : ℂ => innerR w u / (2 * σ ^ 2)).measurable.comp
          measurable_snd)).mul
        ((by unfold gaussKernel; fun_prop : Continuous (gaussKernel σ)).measurable.comp measurable_snd)
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hg_bd : ∀ x : T2, |g x| ≤ ∫ w : ℂ, (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w := fun x => by
    dsimp only [g]
    calc |∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w|
        ≤ ∫ w : ℂ, |f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w : ℂ, (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w := by
          refine integral_mono ?_ hker_int fun w => ?_
          · refine Integrable.mono' hker_int ?_ (Eventually.of_forall fun w => ?_)
            · have hm : Measurable (fun w : ℂ =>
                  |f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w|) :=
                continuous_abs.measurable.comp
                  (((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
                    (by unfold innerR; fun_prop : Continuous fun w : ℂ => innerR w u / (2 * σ ^ 2)).measurable).mul
                    (by unfold gaussKernel; fun_prop : Continuous (gaussKernel σ)).measurable)
              exact hm.aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, abs_div,
                abs_of_nonneg (hf01 _).1, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2),
                abs_of_nonneg (gaussKernel_nonneg σ w)]
              refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg σ w)
              calc f (shiftL L w x) * (|innerR w u| / (2 * σ ^ 2))
                  ≤ 1 * (‖w‖ * ‖u‖ / (2 * σ ^ 2)) :=
                    mul_le_mul (hf01 _).2 (div_le_div_of_nonneg_right (abs_innerR_le w u) (by positivity))
                      (by positivity) zero_le_one
                _ = ‖w‖ * ‖u‖ / (2 * σ ^ 2) := one_mul _
          · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (hf01 _).1,
              abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2),
              abs_of_nonneg (gaussKernel_nonneg σ w)]
            refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg σ w)
            calc f (shiftL L w x) * (|innerR w u| / (2 * σ ^ 2))
                ≤ 1 * (‖w‖ * ‖u‖ / (2 * σ ^ 2)) :=
                  mul_le_mul (hf01 _).2 (div_le_div_of_nonneg_right (abs_innerR_le w u) (by positivity))
                    (by positivity) zero_le_one
              _ = ‖w‖ * ‖u‖ / (2 * σ ^ 2) := one_mul _
  have hg_mem : MemLp g 2 volume := memLp_of_measurable_bounded hg_meas hg_bd
  have hF_mem : MemLp (gaussAvg L σ f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hσ hf hf01)
  have hfc := fCoeff_dirDeriv_of_hasDerivAt hF_mem hg_mem hderiv_all k
  rw [mFourierCoeff_gaussAvg hσ hf hf01 k] at hfc
  have hfn : (fun x : T2 => deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0) = g :=
    funext hg_eq
  rw [hfn, hfc]; ring

private lemma memLp_dirDeriv_gaussAvg {L σ : ℝ} (hσ : 0 < σ) {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (u : ℂ) :
    MemLp (fun x : T2 => deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0) 2 volume := by
  let g : T2 → ℝ := fun x =>
    ∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w
  have hg_eq : (fun x : T2 => deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0) = g :=
    funext fun x => by simpa [g] using (hasDerivAt_gaussAvg_shiftL (L := L) hσ hf hf01 u x 0).deriv
  rw [hg_eq]
  have hker_int : Integrable (fun w : ℂ => (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w) := by
    set c : ℝ := 1 / (4 * σ ^ 2)
    have hc : 0 < c := by positivity
    refine Integrable.mono' ((integrable_exp_neg_norm_sq (c := c / 2) (by positivity)).const_mul
      ((1 + 2 / c) * ‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)))) ?_
      (Eventually.of_forall fun w => ?_)
    · exact (by unfold gaussKernel; fun_prop : Continuous _).aestronglyMeasurable
    · have hnn : 0 ≤ (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w := by unfold gaussKernel; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold gaussKernel
      have hsplit : Real.exp (-(‖w‖ ^ 2) / (4 * σ ^ 2)) =
          Real.exp (-(c / 2) * ‖w‖ ^ 2) * Real.exp (-(c / 2) * ‖w‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
      have hlin : ‖w‖ * Real.exp (-(c / 2) * ‖w‖ ^ 2) ≤ 1 + 2 / c := by
        have h1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
        have h2 : (c / 2) * ‖w‖ ^ 2 + 1 ≤ Real.exp ((c / 2) * ‖w‖ ^ 2) := by
          linarith [Real.add_one_le_exp ((c / 2) * ‖w‖ ^ 2)]
        have h3 : 1 + ‖w‖ ^ 2 ≤ (1 + 2 / c) * ((c / 2) * ‖w‖ ^ 2 + 1) := by
          have hc2 : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
          have hexp : (1 + 2 / c) * ((c / 2) * ‖w‖ ^ 2 + 1) =
              (c / 2) * ‖w‖ ^ 2 + 1 + ((2 / c) * (c / 2)) * ‖w‖ ^ 2 + 2 / c := by ring
          rw [hexp, hc2, one_mul]
          linarith [show 0 ≤ (c / 2) * ‖w‖ ^ 2 by positivity, show 0 ≤ 2 / c by positivity]
        have h4 := h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
        rw [show -(c / 2) * ‖w‖ ^ 2 = -((c / 2) * ‖w‖ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr h4
      rw [hsplit]
      have hrew1 : ‖w‖ * ‖u‖ / (2 * σ ^ 2) *
          (1 / (4 * Real.pi * σ ^ 2) * (Real.exp (-(c / 2) * ‖w‖ ^ 2) * Real.exp (-(c / 2) * ‖w‖ ^ 2))) =
          (‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) * Real.exp (-(c / 2) * ‖w‖ ^ 2)) *
            (‖w‖ * Real.exp (-(c / 2) * ‖w‖ ^ 2)) := by ring
      have hrew2 : (1 + 2 / c) * ‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) *
          Real.exp (-(c / 2) * ‖w‖ ^ 2) =
          (‖u‖ / (2 * σ ^ 2) * (1 / (4 * Real.pi * σ ^ 2)) * Real.exp (-(c / 2) * ‖w‖ ^ 2)) *
            (1 + 2 / c) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hlin (by positivity)
  have hg_meas : Measurable g := by
    dsimp only [g]
    have hjoint : Measurable (fun p : T2 × ℂ =>
        f (shiftL L p.2 p.1) * (innerR p.2 u / (2 * σ ^ 2)) * gaussKernel σ p.2) :=
      ((hf.comp ((measurable_shiftL_uncurry L).comp measurable_swap)).mul
        ((by unfold innerR; fun_prop : Continuous fun w : ℂ => innerR w u / (2 * σ ^ 2)).measurable.comp
          measurable_snd)).mul
        ((by unfold gaussKernel; fun_prop : Continuous (gaussKernel σ)).measurable.comp measurable_snd)
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  refine memLp_of_measurable_bounded hg_meas (M := ∫ w : ℂ, (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w) fun x => ?_
  dsimp only [g]
  calc |∫ w : ℂ, f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w|
      ≤ ∫ w : ℂ, |f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ w : ℂ, (‖w‖ * ‖u‖ / (2 * σ ^ 2)) * gaussKernel σ w := by
        refine integral_mono ?_ hker_int fun w => ?_
        · refine Integrable.mono' hker_int ?_ (Eventually.of_forall fun w => ?_)
          · have hm : Measurable (fun w : ℂ =>
                |f (shiftL L w x) * (innerR w u / (2 * σ ^ 2)) * gaussKernel σ w|) :=
              continuous_abs.measurable.comp
                (((hf.comp ((measurable_shiftL_uncurry L).comp (measurable_id.prodMk measurable_const))).mul
                  (by unfold innerR; fun_prop : Continuous fun w : ℂ => innerR w u / (2 * σ ^ 2)).measurable).mul
                  (by unfold gaussKernel; fun_prop : Continuous (gaussKernel σ)).measurable)
            exact hm.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, abs_div,
              abs_of_nonneg (hf01 _).1, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2),
              abs_of_nonneg (gaussKernel_nonneg σ w)]
            refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg σ w)
            calc f (shiftL L w x) * (|innerR w u| / (2 * σ ^ 2))
                ≤ 1 * (‖w‖ * ‖u‖ / (2 * σ ^ 2)) :=
                  mul_le_mul (hf01 _).2 (div_le_div_of_nonneg_right (abs_innerR_le w u) (by positivity))
                    (by positivity) zero_le_one
              _ = ‖w‖ * ‖u‖ / (2 * σ ^ 2) := one_mul _
        · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (hf01 _).1,
            abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2),
            abs_of_nonneg (gaussKernel_nonneg σ w)]
          refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg σ w)
          calc f (shiftL L w x) * (|innerR w u| / (2 * σ ^ 2))
              ≤ 1 * (‖w‖ * ‖u‖ / (2 * σ ^ 2)) :=
                mul_le_mul (hf01 _).2 (div_le_div_of_nonneg_right (abs_innerR_le w u) (by positivity))
                  (by positivity) zero_le_one
            _ = ‖w‖ * ‖u‖ / (2 * σ ^ 2) := one_mul _

theorem gaussAvg_dirDeriv_L2_le {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r) {u : ℂ} (hu : ‖u‖ = 1)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    (∫ x : T2, (deriv (fun τ : ℝ => gaussAvg L (D * r) f (shiftL L (τ • u) x)) 0) ^ 2 ≤
      (4 / (D * r) ^ 2) * specU L D r f) ∧
    (∫ x : T2, (deriv (fun τ : ℝ => gaussAvg L (D * s) f (shiftL L (τ • u) x)) 0) ^ 2 ≤
      (4 / (D * s) ^ 2) * specE L D H r s f) ∧
    (∫ x : T2, (deriv (fun τ : ℝ => gaussAvg L (D * H ^ 2 * r) f (shiftL L (τ • u) x)) 0) ^ 2 ≤
      (4 / (D * H ^ 2 * r) ^ 2) * specE L D H r s f) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDr : 0 < D * r := mul_pos hD hr
  have hDs : 0 < D * s := mul_pos hD hs
  have hDHr : 0 < D * H ^ 2 * r := by positivity
  have henergy_le : ∀ {σ : ℝ} (hσ : 0 < σ) (k : Fin 2 → ℤ),
      energy (fun x => deriv (fun τ : ℝ => gaussAvg L σ f (shiftL L (τ • u) x)) 0) k ≤
        (1 / σ ^ 2) * ((σ * freqNorm L k) ^ 2 * Graham.FourierDecay.gaussM (σ * freqNorm L k) ^ 2) *
          energy f k := fun {σ} hσ k => by
    unfold energy
    rw [fCoeff_dirDeriv_gaussAvg hσ hf hf01 u k, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, mul_pow]
    have hinner : |innerR (freqVec L k) u| ^ 2 ≤ freqNorm L k ^ 2 := by
      have h1 : |innerR (freqVec L k) u| ≤ freqNorm L k := by
        simpa [freqNorm, hu] using abs_innerR_le (freqVec L k) u
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hrew : (1 / σ ^ 2) * ((σ * freqNorm L k) ^ 2 *
        Graham.FourierDecay.gaussM (σ * freqNorm L k) ^ 2) =
        freqNorm L k ^ 2 * Real.exp (-(σ * freqNorm L k) ^ 2) ^ 2 := by
      unfold Graham.FourierDecay.gaussM
      field_simp [hσ.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinner (sq_nonneg _)) (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · -- Scale `D * r` bounded by `specU`.
    have hmem := memLp_dirDeriv_gaussAvg (L := L) hDr hf hf01 u
    rw [← tsum_energy_eq hmem]
    have hpt : ∀ k : Fin 2 → ℤ,
        energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * r) f (shiftL L (τ • u) x)) 0) k ≤
          (4 / (D * r) ^ 2) * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) := by
      intro k
      refine (henergy_le hDr k).trans ?_
      by_cases hk : k = 0
      · subst hk; simp [freqNorm_zero, Graham.FourierDecay.weightW]
      · set z : ℝ := r * D * freqNorm L k
        have hz : 0 < z := mul_pos (mul_pos hr hD) (freqNorm_pos_of_ne_zero hL hk)
        have hU := Graham.FourierDecay.single_freq_U hz
        have hU2 : z ^ 2 * Graham.FourierDecay.gaussM z ^ 2 ≤ 4 * Graham.FourierDecay.weightW z := by
          linarith [show 0 ≤ min 1 (z ^ 2) * Graham.FourierDecay.gaussM z ^ 2 from
            mul_nonneg (le_min zero_le_one (sq_nonneg _)) (sq_nonneg _)]
        rw [show D * r * freqNorm L k = z by dsimp only [z]; ring]
        calc (1 / (D * r) ^ 2) * (z ^ 2 * Graham.FourierDecay.gaussM z ^ 2) * energy f k
            ≤ (1 / (D * r) ^ 2) * (4 * Graham.FourierDecay.weightW z) * energy f k := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hU2 (by positivity)) (sq_nonneg _)
          _ = (4 / (D * r) ^ 2) * (Graham.FourierDecay.weightW z * energy f k) := by ring
    calc ∑' k, energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * r) f (shiftL L (τ • u) x)) 0) k
        ≤ ∑' k, (4 / (D * r) ^ 2) * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) :=
          (summable_energy hmem).tsum_le_tsum hpt
            ((summable_specU L D r (memLp_of_Icc hf hf01)).mul_left _)
      _ = (4 / (D * r) ^ 2) * specU L D r f := tsum_mul_left
  · -- Scale `D * s` bounded by `specE`.
    have hmem := memLp_dirDeriv_gaussAvg (L := L) hDs hf hf01 u
    rw [← tsum_energy_eq hmem]
    have hpt : ∀ k : Fin 2 → ℤ,
        energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * s) f (shiftL L (τ • u) x)) 0) k ≤
          (4 / (D * s) ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
            Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
      intro k
      refine (henergy_le hDs k).trans ?_
      by_cases hk : k = 0
      · subst hk; simp [freqNorm_zero]
      · set w : ℝ := s * D * freqNorm L k
        set z : ℝ := r * D * freqNorm L k
        set v' : ℝ := H ^ 2 * r * D * freqNorm L k
        have hw : 0 < w := mul_pos (mul_pos hs hD) (freqNorm_pos_of_ne_zero hL hk)
        have hwz : w ≤ z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
        have hzv : z ≤ v' := by
          have hH2 : 1 ≤ H ^ 2 := by nlinarith
          have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
          dsimp only [z, v']; nlinarith
        have hE := Graham.FourierDecay.single_freq_E hw hwz hzv
        have hE2 : w ^ 2 * Graham.FourierDecay.gaussM w ^ 2 ≤
            4 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
          have hnn1 : 0 ≤ min 1 (z ^ 2) * Graham.FourierDecay.gaussM w ^ 2 :=
            mul_nonneg (le_min zero_le_one (sq_nonneg _)) (sq_nonneg _)
          have hnn2 : 0 ≤ v' ^ 2 * Graham.FourierDecay.gaussM v' ^ 2 := by positivity
          have hnn3 : 0 ≤ min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w :=
            mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
          linarith
        rw [show D * s * freqNorm L k = w by dsimp only [w]; ring]
        calc (1 / (D * s) ^ 2) * (w ^ 2 * Graham.FourierDecay.gaussM w ^ 2) * energy f k
            ≤ (1 / (D * s) ^ 2) * (4 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w)) * energy f k := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hE2 (by positivity)) (sq_nonneg _)
          _ = (4 / (D * s) ^ 2) * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w * energy f k) := by ring
    calc ∑' k, energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * s) f (shiftL L (τ • u) x)) 0) k
        ≤ ∑' k, (4 / (D * s) ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
            Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
          (summable_energy hmem).tsum_le_tsum hpt
            ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left _)
      _ = (4 / (D * s) ^ 2) * specE L D H r s f := tsum_mul_left
  · -- Scale `D * H ^ 2 * r` bounded by `specE`.
    have hmem := memLp_dirDeriv_gaussAvg (L := L) hDHr hf hf01 u
    rw [← tsum_energy_eq hmem]
    have hpt : ∀ k : Fin 2 → ℤ,
        energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * H ^ 2 * r) f (shiftL L (τ • u) x)) 0) k ≤
          (4 / (D * H ^ 2 * r) ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
            Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
      intro k
      refine (henergy_le hDHr k).trans ?_
      by_cases hk : k = 0
      · subst hk; simp [freqNorm_zero]
      · set w : ℝ := s * D * freqNorm L k
        set z : ℝ := r * D * freqNorm L k
        set v' : ℝ := H ^ 2 * r * D * freqNorm L k
        have hw : 0 < w := mul_pos (mul_pos hs hD) (freqNorm_pos_of_ne_zero hL hk)
        have hwz : w ≤ z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
        have hzv : z ≤ v' := by
          have hH2 : 1 ≤ H ^ 2 := by nlinarith
          have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
          dsimp only [z, v']; nlinarith
        have hE := Graham.FourierDecay.single_freq_E hw hwz hzv
        have hE3 : v' ^ 2 * Graham.FourierDecay.gaussM v' ^ 2 ≤
            4 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) := by
          have hnn1 : 0 ≤ min 1 (z ^ 2) * Graham.FourierDecay.gaussM w ^ 2 :=
            mul_nonneg (le_min zero_le_one (sq_nonneg _)) (sq_nonneg _)
          have hnn2 : 0 ≤ w ^ 2 * Graham.FourierDecay.gaussM w ^ 2 := by positivity
          have hnn3 : 0 ≤ min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w :=
            mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
          linarith
        rw [show D * H ^ 2 * r * freqNorm L k = v' by dsimp only [v']; ring]
        calc (1 / (D * H ^ 2 * r) ^ 2) * (v' ^ 2 * Graham.FourierDecay.gaussM v' ^ 2) * energy f k
            ≤ (1 / (D * H ^ 2 * r) ^ 2) * (4 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w)) *
                energy f k := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hE3 (by positivity)) (sq_nonneg _)
          _ = (4 / (D * H ^ 2 * r) ^ 2) * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w * energy f k) := by
              ring
    calc ∑' k, energy (fun x => deriv (fun τ : ℝ => gaussAvg L (D * H ^ 2 * r) f (shiftL L (τ • u) x)) 0) k
        ≤ ∑' k, (4 / (D * H ^ 2 * r) ^ 2) * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
            Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
          (summable_energy hmem).tsum_le_tsum hpt
            ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left _)
      _ = (4 / (D * H ^ 2 * r) ^ 2) * specE L D H r s f := tsum_mul_left

/-- Cauchy–Schwarz for nonnegative `tsum` over any index type. -/
private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i => a i ^ 2)) (hb2 : Summable (fun i => b i ^ 2)) :
    ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab : Summable (fun i => a i * b i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i))
      (fun i => by nlinarith [sq_nonneg (a i - b i)])
      ((ha2.add hb2).div_const 2)
  refine hab.tsum_le_of_sum_le fun S => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hA : ∑ i ∈ S, a i ^ 2 ≤ ∑' i, a i ^ 2 :=
    ha2.sum_le_tsum S (fun i _ => sq_nonneg (a i))
  have hB : ∑ i ∈ S, b i ^ 2 ≤ ∑' i, b i ^ 2 :=
    hb2.sum_le_tsum S (fun i _ => sq_nonneg (b i))
  have hsq : (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
    hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (tsum_nonneg fun i => sq_nonneg _))
  rw [← Real.sqrt_mul (tsum_nonneg fun i => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hsq

/-- Coarse-gradient / inverse-gradient pairing bound. -/
theorem coarse_inv_grad_pairing {L D H r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 2 ≤ H)
    (hs : 0 < s) (hsr : s ≤ r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    {F₀ d₁ d₂ : T2 → ℝ} (hF₀ : MemLp F₀ 2 volume) (hd₁ : MemLp d₁ 2 volume) (hd₂ : MemLp d₂ 2 volume)
    (hderiv₁ : ∀ x : T2, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => F₀ (shiftL L (τ • (1 : ℂ)) x)) (d₁ (shiftL L (t • (1 : ℂ)) x)) t)
    (hderiv₂ : ∀ x : T2, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => F₀ (shiftL L (τ • Complex.I) x)) (d₂ (shiftL L (t • Complex.I) x)) t) :
    |∫ x : T2, F₀ x * (gaussAvg L (D * s) f x - gaussAvg L (D * r) f x)| ≤
      Real.sqrt (∫ x : T2, d₁ x ^ 2 + d₂ x ^ 2) * (D * r * Real.sqrt (specE L D H r s f)) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  let Δ : T2 → ℝ := fun x => gaussAvg L (D * s) f x - gaussAvg L (D * r) f x
  have hgs : MemLp (gaussAvg L (D * s) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDs hf hf01)
  have hgr : MemLp (gaussAvg L (D * r) f) 2 volume :=
    memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)
  have hΔ : MemLp Δ 2 volume := hgs.sub hgr
  -- Express `∑ (freqNorm L k)^2 * ‖fCoeff F₀ k‖^2 = ∫ d₁^2 + d₂^2`.
  have hgrad_k : ∀ k : Fin 2 → ℤ,
      (freqNorm L k * ‖fCoeff F₀ k‖) ^ 2 = energy d₁ k + energy d₂ k := fun k => by
    have h1 := fCoeff_dirDeriv_of_hasDerivAt hF₀ hd₁ hderiv₁ k
    have h2 := fCoeff_dirDeriv_of_hasDerivAt hF₀ hd₂ hderiv₂ k
    have hi1 : innerR (freqVec L k) (1 : ℂ) = (freqVec L k).re := by simp [innerR]
    have hi2 : innerR (freqVec L k) Complex.I = (freqVec L k).im := by simp [innerR]
    rw [hi1] at h1; rw [hi2] at h2
    unfold energy
    rw [h1, h2, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul]
    congr 1
    unfold freqNorm
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum_a2 : Summable (fun k : Fin 2 → ℤ => (freqNorm L k * ‖fCoeff F₀ k‖) ^ 2) := by
    have hfn : (fun k => (freqNorm L k * ‖fCoeff F₀ k‖) ^ 2) = fun k => energy d₁ k + energy d₂ k :=
      funext hgrad_k
    rw [hfn]
    exact (summable_energy hd₁).add (summable_energy hd₂)
  have htsum_a2 : ∑' k : Fin 2 → ℤ, (freqNorm L k * ‖fCoeff F₀ k‖) ^ 2 =
      ∫ x : T2, d₁ x ^ 2 + d₂ x ^ 2 := by
    simp_rw [hgrad_k]
    rw [Summable.tsum_add (summable_energy hd₁) (summable_energy hd₂),
      tsum_energy_eq hd₁, tsum_energy_eq hd₂,
      integral_add hd₁.integrable_sq hd₂.integrable_sq]
  -- Define `b k = if k = 0 then 0 else ‖fCoeff Δ k‖ / freqNorm L k`.
  let a : (Fin 2 → ℤ) → ℝ := fun k => freqNorm L k * ‖fCoeff F₀ k‖
  let b : (Fin 2 → ℤ) → ℝ := fun k => if k = 0 then 0 else ‖fCoeff Δ k‖ / freqNorm L k
  have hb_sq : ∀ k : Fin 2 → ℤ,
      b k ^ 2 ≤ (D * r) ^ 2 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
        Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [b, freqNorm_zero]
    · dsimp only [b]; rw [ite_eq_right hk]
      have hfn_pos : 0 < freqNorm L k := freqNorm_pos_of_ne_zero hL hk
      have hΔk : ‖fCoeff Δ k‖ =
          (Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k)) * ‖fCoeff f k‖ := by
        dsimp only [Δ]
        rw [fCoeff_sub (hgs.integrable one_le_two) (hgr.integrable one_le_two),
          mFourierCoeff_gaussAvg hDs hf hf01 k, mFourierCoeff_gaussAvg hDr hf hf01 k,
          ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        unfold Graham.FourierDecay.gaussM
        rw [show D * s * freqNorm L k = s * D * freqNorm L k by ring,
            show D * r * freqNorm L k = r * D * freqNorm L k by ring]
        have hge : Real.exp (-(r * D * freqNorm L k) ^ 2) ≤ Real.exp (-(s * D * freqNorm L k) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : s * D * freqNorm L k ≤ r * D * freqNorm L k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsr hD.le) hfn_pos.le
          have h2 : 0 ≤ s * D * freqNorm L k := by positivity
          nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      set w : ℝ := s * D * freqNorm L k
      set z : ℝ := r * D * freqNorm L k
      set v' : ℝ := H ^ 2 * r * D * freqNorm L k
      have hw : 0 ≤ w := by positivity
      have hz : 0 < z := mul_pos (mul_pos hr hD) hfn_pos
      have hwz : w ≤ z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsr hD.le) hfn_pos.le
      have hzv : z ≤ v' := by
        have hH2 : 1 ≤ H ^ 2 := by nlinarith
        have hnn : 0 ≤ r * D * freqNorm L k := mul_nonneg (mul_nonneg hr.le hD.le) (freqNorm_nonneg L k)
        dsimp only [z, v']; nlinarith
      have hinv := Graham.FourierDecay.single_freq_inv_grad hw hz hwz
      have hdiv_eq : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / freqNorm L k =
          (D * r) * ((Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / z) := by
        dsimp only [z]; field_simp [hDr.ne', hfn_pos.ne']
      have hratio_nn : 0 ≤ (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / z := by
        refine div_nonneg (sub_nonneg.mpr ?_) hz.le
        unfold Graham.FourierDecay.gaussM
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hratio_sq : ((Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / z) ^ 2 ≤
          min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w := by
        have h1 : ((Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / z) ^ 2 ≤
            (min 1 z * Graham.FourierDecay.gaussM w) ^ 2 :=
          pow_le_pow_left₀ hratio_nn hinv 2
        have hmin_sq : (min 1 z) ^ 2 ≤ min 1 (v' ^ 2) := by
          rcases le_total z 1 with hz1 | hz1
          · rw [min_eq_right hz1]
            exact le_min (by nlinarith) (by nlinarith)
          · rw [min_eq_left hz1, one_pow]
            exact le_min le_rfl (by nlinarith)
        have hm_sq : Graham.FourierDecay.gaussM w ^ 2 ≤ Graham.FourierDecay.gaussM w := by
          have hm1 : Graham.FourierDecay.gaussM w ≤ 1 := by
            unfold Graham.FourierDecay.gaussM
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          have hm0 : 0 ≤ Graham.FourierDecay.gaussM w := (Real.exp_pos _).le
          nlinarith
        calc _ ≤ (min 1 z) ^ 2 * Graham.FourierDecay.gaussM w ^ 2 := by rw [← mul_pow]; exact h1
          _ ≤ min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w :=
              mul_le_mul hmin_sq hm_sq (sq_nonneg _) (le_min zero_le_one (sq_nonneg _))
      rw [hΔk, mul_div_right_comm, hdiv_eq, mul_pow, mul_pow]
      calc (D * r) ^ 2 * ((Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) / z) ^ 2 *
              ‖fCoeff f k‖ ^ 2
          ≤ (D * r) ^ 2 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w) * ‖fCoeff f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio_sq (sq_nonneg _)) (sq_nonneg _)
        _ = (D * r) ^ 2 * (min 1 (v' ^ 2) * Graham.FourierDecay.gaussM w * energy f k) := by
            unfold energy; ring
  have hsum_b2 : Summable (fun k : Fin 2 → ℤ => b k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg (b k)) hb_sq
      ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left ((D * r) ^ 2))
  have htsum_b2 : ∑' k : Fin 2 → ℤ, b k ^ 2 ≤ (D * r) ^ 2 * specE L D H r s f := by
    calc ∑' k, b k ^ 2 ≤ ∑' k, (D * r) ^ 2 * (min 1 ((H ^ 2 * r * D * freqNorm L k) ^ 2) *
            Graham.FourierDecay.gaussM (s * D * freqNorm L k) * energy f k) :=
          hsum_b2.tsum_le_tsum hb_sq
            ((summable_specE L D H r s (memLp_of_Icc hf hf01)).mul_left ((D * r) ^ 2))
      _ = (D * r) ^ 2 * specE L D H r s f := tsum_mul_left
  -- Pair `F₀` and `Δ` via Parseval inner product!
  have hprod_eq : ∀ k : Fin 2 → ℤ, ‖conj (fCoeff F₀ k) * fCoeff Δ k‖ = a k * b k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hΔ0 : fCoeff Δ 0 = 0 := by
        dsimp only [Δ]
        rw [fCoeff_sub (hgs.integrable one_le_two) (hgr.integrable one_le_two),
          mFourierCoeff_gaussAvg hDs hf hf01 0, mFourierCoeff_gaussAvg hDr hf hf01 0]
        simp [freqNorm_zero]
      simp [a, b, hΔ0]
    · dsimp only [a, b]
      rw [ite_eq_right hk, norm_mul, Complex.norm_conj]
      have hne : freqNorm L k ≠ 0 := (freqNorm_pos_of_ne_zero hL hk).ne'
      field_simp [hne]
  have hsum_ab : Summable (fun k : Fin 2 → ℤ => a k * b k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (freqNorm_nonneg L k) (norm_nonneg _))
        (by dsimp only [b]; split_ifs <;> [exact le_rfl; exact div_nonneg (norm_nonneg _) (freqNorm_nonneg L k)]))
      (fun k => by nlinarith [sq_nonneg (a k - b k)])
      ((hsum_a2.add hsum_b2).div_const 2)
  have hsum_norm : Summable (fun k : Fin 2 → ℤ => ‖conj (fCoeff F₀ k) * fCoeff Δ k‖) := by
    have hfn : (fun k => ‖conj (fCoeff F₀ k) * fCoeff Δ k‖) = fun k => a k * b k := funext hprod_eq
    rw [hfn]; exact hsum_ab
  calc |∫ x : T2, F₀ x * Δ x|
      = |(∑' k : Fin 2 → ℤ, conj (fCoeff F₀ k) * fCoeff Δ k).re| := by
        rw [integral_mul_eq_re_tsum_fCoeff hF₀ hΔ]
    _ ≤ ‖∑' k : Fin 2 → ℤ, conj (fCoeff F₀ k) * fCoeff Δ k‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' k : Fin 2 → ℤ, ‖conj (fCoeff F₀ k) * fCoeff Δ k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' k : Fin 2 → ℤ, a k * b k := by simp_rw [hprod_eq]
    _ ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) :=
        tsum_mul_le_sqrt_mul_sqrt
          (fun k => mul_nonneg (freqNorm_nonneg L k) (norm_nonneg _))
          (fun k => by dsimp only [b]; split_ifs <;> [exact le_rfl; exact div_nonneg (norm_nonneg _) (freqNorm_nonneg L k)])
          hsum_a2 hsum_b2
    _ ≤ Real.sqrt (∫ x : T2, d₁ x ^ 2 + d₂ x ^ 2) *
          Real.sqrt ((D * r) ^ 2 * specE L D H r s f) := by
        rw [htsum_a2]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htsum_b2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∫ x : T2, d₁ x ^ 2 + d₂ x ^ 2) * (D * r * Real.sqrt (specE L D H r s f)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDr.le]

/-! ### 4. Interval-test, rotation-arc, and disk-average `L²` bounds -/

/-- Antiderivative bound `∫_0^c (1 + α t)^(-1/2) dt ≤ 2 √(1 + α c) / α` for `α > 0`, `c ≥ 0`. -/
private lemma integral_inv_sqrt_one_add_mul {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..c, 1 / Real.sqrt (1 + α * t) ≤ 2 * Real.sqrt (1 + α * c) / α := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt (fun x : ℝ => 2 * Real.sqrt (1 + α * x) / α)
        (1 / Real.sqrt (1 + α * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hc] at ht
    have hpos : 0 < 1 + α * t := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun x : ℝ => 1 + α * x) α t := by
      simpa using ((hasDerivAt_id t).const_mul α).const_add (1 : ℝ)
    have hsq := hlin.sqrt hpos.ne'
    have hmul := (hsq.const_mul (2 : ℝ)).div_const α
    convert hmul using 1
    field_simp [hα.ne', (Real.sqrt_pos.mpr hpos).ne']
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 + α * t)) (Set.uIcc (0 : ℝ) c) := by
    intro t ht
    rw [Set.uIcc_of_le hc] at ht
    have hpos : 0 < 1 + α * t := by nlinarith [ht.1]
    exact (continuousAt_const.div
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt)
      (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [mul_zero, add_zero, Real.sqrt_one, mul_one]
  have hpos : 0 ≤ 2 / α := by positivity
  linarith

/-- Double integral bound `∫_a^b ∫_a^b (1 + α |u - v|)^(-1/2) dv du ≤ (b - a) * (4 √(1 + α (b - a)) / α)`. -/
private lemma double_integral_inv_sqrt_abs_sub {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫ u in a..b, (∫ v in a..b, 1 / Real.sqrt (1 + α * |u - v|)) ≤
      (b - a) * (4 * Real.sqrt (1 + α * (b - a)) / α) := by
  have hinner : ∀ u ∈ Set.Icc a b,
      ∫ v in a..b, 1 / Real.sqrt (1 + α * |u - v|) ≤ 4 * Real.sqrt (1 + α * (b - a)) / α := by
    intro u hu
    have hcont : Continuous (fun v : ℝ => 1 / Real.sqrt (1 + α * |u - v|)) := by
      refine continuous_const.div ?_ fun v => (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id).abs)).sqrt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) a u)
      (hcont.intervalIntegrable (μ := volume) u b)]
    have hleft : ∫ v in a..u, 1 / Real.sqrt (1 + α * |u - v|) ≤
        2 * Real.sqrt (1 + α * (b - a)) / α := by
      have hcongr : Set.EqOn (fun v => 1 / Real.sqrt (1 + α * |u - v|))
          (fun v => 1 / Real.sqrt (1 + α * (u - v))) (Set.uIcc a u) := by
        intro v hv
        rw [Set.uIcc_of_le hu.1] at hv
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]
      rw [intervalIntegral.integral_congr hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun t => 1 / Real.sqrt (1 + α * t)) (a := a) (b := u) u
      rw [sub_self] at hcomp
      rw [hcomp]
      refine (integral_inv_sqrt_one_add_mul hα (sub_nonneg.mpr hu.1)).trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by nlinarith [hu.2])) zero_le_two) hα.le
    have hright : ∫ v in u..b, 1 / Real.sqrt (1 + α * |u - v|) ≤
        2 * Real.sqrt (1 + α * (b - a)) / α := by
      have hcongr : Set.EqOn (fun v => 1 / Real.sqrt (1 + α * |u - v|))
          (fun v => 1 / Real.sqrt (1 + α * (v - u))) (Set.uIcc u b) := by
        intro v hv
        rw [Set.uIcc_of_le hu.2] at hv
        dsimp only
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      rw [intervalIntegral.integral_congr hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun t => 1 / Real.sqrt (1 + α * t)) (a := u) (b := b) u
      rw [sub_self] at hcomp
      rw [hcomp]
      refine (integral_inv_sqrt_one_add_mul hα (sub_nonneg.mpr hu.2)).trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by nlinarith [hu.1])) zero_le_two) hα.le
    linarith [show 2 * Real.sqrt (1 + α * (b - a)) / α + 2 * Real.sqrt (1 + α * (b - a)) / α =
      4 * Real.sqrt (1 + α * (b - a)) / α by ring]
  have hjoint_cont : Continuous (fun p : ℝ × ℝ => 1 / Real.sqrt (1 + α * |p.1 - p.2|)) := by
    refine continuous_const.div ?_ fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs)).sqrt
  have hout_cont : Continuous (fun u : ℝ => ∫ v in a..b, 1 / Real.sqrt (1 + α * |u - v|)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint_cont a b
  calc ∫ u in a..b, (∫ v in a..b, 1 / Real.sqrt (1 + α * |u - v|))
      ≤ ∫ _ in a..b, (4 * Real.sqrt (1 + α * (b - a)) / α) :=
        intervalIntegral.integral_mono_on hab
          (hout_cont.intervalIntegrable (μ := volume) a b)
          (continuous_const.intervalIntegrable (μ := volume) a b) hinner
    _ = (b - a) * (4 * Real.sqrt (1 + α * (b - a)) / α) := by simp; ring

/-- Squared norm of a complex interval integral as a real double integral via `conj`. -/
private lemma norm_sq_intervalIntegral_eq {a b : ℝ} (h : ℝ → ℂ) (hh : Continuous h) :
    ((‖∫ u in a..b, h u‖ ^ 2 : ℝ) : ℂ) =
      ∫ u in a..b, ∫ v in a..b, h u * conj (h v) := by
  have h1 : ((‖∫ u in a..b, h u‖ ^ 2 : ℝ) : ℂ) =
      (∫ u in a..b, h u) * conj (∫ v in a..b, h v) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  have hconj : conj (∫ v in a..b, h v) = ∫ v in a..b, conj (h v) :=
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hh.intervalIntegrable (μ := volume) a b)).symm
  rw [hconj, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← intervalIntegral.integral_const_mul]

/-- Fubini swap of a continuous complex function on `(0..2π) × (a..b) × (a..b)`. -/
private lemma swap_triple_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → ℝ → ℝ → ℂ) (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ u in a..b, ∫ v in a..b, F θ u v) =
      ∫ u in a..b, ∫ v in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ u v := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le hab]
  let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let μu : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hfinθ : IsFiniteMeasure μθ :=
    ⟨by dsimp only [μθ]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hfinu : IsFiniteMeasure μu :=
    ⟨by dsimp only [μu]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  -- Boundedness on the compact box `[0, 2π] × [a, b] × [a, b]`.
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hint_joint : Integrable (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2.1 q.2.2) (μθ.prod (μu.prod μu)) := by
    refine ⟨hF.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max M 0) ?_⟩
    have hae : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(μθ.prod (μu.prod μu)), q ∈ K := by
      have hsub : (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (Set.Ioc a b ×ˢ Set.Ioc a b)) ⊆ K := fun q hq =>
        ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2.1, Set.Ioc_subset_Icc_self hq.2.2⟩
      have hprod3 : μθ.prod (μu.prod μu) =
          (volume.prod (volume.prod volume)).restrict
            (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (Set.Ioc a b ×ˢ Set.Ioc a b)) := by
        dsimp only [μθ, μu]
        rw [Measure.prod_restrict, Measure.prod_restrict]
      rw [hprod3]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))] with q hq
      exact hsub hq
    filter_upwards [hae] with q hq
    exact (hM q hq).trans (le_max_left _ _)
  -- Rewrite inner double integral as integral over `μu.prod μu`, swap with `μθ`, then expand back.
  have hL : ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      (∫ u in Set.Ioc a b, ∫ v in Set.Ioc a b, F θ u v) =
        ∫ p : ℝ × ℝ, F θ p.1 p.2 ∂(μu.prod μu) := by
    intro θ hθ
    have hint_p : Integrable (fun p : ℝ × ℝ => F θ p.1 p.2) (μu.prod μu) := by
      refine ⟨(hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := max M 0) ?_⟩
      dsimp only [μu]
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact (hM (θ, p) ⟨hθ, Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
    exact (MeasureTheory.integral_prod _ hint_p).symm
  have hL_ae : (fun θ => ∫ u in Set.Ioc a b, ∫ v in Set.Ioc a b, F θ u v) =ᵐ[μθ]
      fun θ => ∫ p : ℝ × ℝ, F θ p.1 p.2 ∂(μu.prod μu) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hL θ (Set.Ioc_subset_Icc_self hθ)
  change ∫ θ, (∫ u in Set.Ioc a b, ∫ v in Set.Ioc a b, F θ u v) ∂μθ =
      ∫ u, (∫ v, (∫ θ, F θ u v ∂μθ) ∂μu) ∂μu
  rw [integral_congr_ae hL_ae, MeasureTheory.integral_integral_swap hint_joint]
  have hint_outer : Integrable (fun p : ℝ × ℝ => ∫ θ, F θ p.1 p.2 ∂μθ) (μu.prod μu) :=
    hint_joint.integral_prod_right
  exact MeasureTheory.integral_prod _ hint_outer

/-- Helper for `exp(I * x) * conj(exp(I * y)) = exp(I * (x - y))`. -/
private lemma cexp_I_mul_conj (x y : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * conj (Complex.exp (Complex.I * (y : ℂ))) =
      Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- interval-test `L²` bound controlled by `specU`. -/
theorem interval_test_L2_le_U {L D r s a b : ℝ} (hL : 0 < L) (hD : 0 < D) (hs : 0 < s) (hsr : s ≤ r)
    (hab : a ≤ b) (ha : a ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10))
    (hb : b ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10))
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2, (∫ u in Set.Icc a b,
          (gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
           gaussAvg L (D * r) f x)) ^ 2 ≤
      162 * specU L D r f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  have hba_le : b - a ≤ 1 := by linarith [ha.1, hb.2]
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  -- For fixed `θ`, let `G θ x` be the interval test and compute its `k`-th Fourier coefficient.
  let G : ℝ → T2 → ℝ := fun θ x =>
    ∫ u in Set.Icc a b,
      (gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
       gaussAvg L (D * r) f x)
  let I_k : (Fin 2 → ℤ) → ℝ → ℂ := fun k θ =>
    ∫ u in a..b,
      ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ) *
        Complex.exp (Complex.I * (innerR (freqVec L k)
          ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) -
       (Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ))
  have hG_mem : ∀ θ : ℝ, MemLp (G θ) 2 volume := by
    intro θ
    have hcont_G : Continuous (G θ) := by
      -- Since `gaussAvg` is continuous on `T2`, `G θ` is continuous on `T2`.
      have hcont_gs := gaussAvg_continuous hL hDs hf hf01
      have hcont_gr := gaussAvg_continuous hL hDr hf hf01
      have hrew : G θ = fun x => ∫ u in a..b,
          (gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
           gaussAvg L (D * r) f x) := by
        ext x; dsimp only [G]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      rw [hrew]
      have hjoint : Continuous (fun p : T2 × ℝ =>
          gaussAvg L (D * s) f (shiftL L ((p.2 * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) p.1) -
          gaussAvg L (D * r) f p.1) := by
        refine (hcont_gs.comp ?_).sub (hcont_gr.comp continuous_fst)
        exact (continuous_shiftL_uncurry L).comp
          ((((continuous_snd.mul continuous_const).mul continuous_const).smul continuous_const).prodMk continuous_fst)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a b
    exact memLp_of_measurable_bounded hcont_G.measurable (M := 2 * (b - a)) fun x => by
      dsimp only [G]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) (a := a) (b := b)
        (f := fun u : ℝ => gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
          gaussAvg L (D * r) f x) fun u _ => by
        have h1 := gaussAvg_mem_Icc (L := L) hDs hf hf01
          (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x)
        have h2 := gaussAvg_mem_Icc (L := L) hDr hf hf01 x
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      simpa [Real.norm_eq_abs, abs_of_nonneg hba_nn, mul_comm] using hbd
  have hfCoeff_G : ∀ θ : ℝ, ∀ k : Fin 2 → ℤ,
      fCoeff (G θ) k = I_k k θ * fCoeff f k := by
    intro θ k
    change ∫ x : T2, mFourier (-k) x * (G θ x : ℂ) = I_k k θ * fCoeff f k
    have hcont_gs := gaussAvg_continuous hL hDs hf hf01
    have hcont_gr := gaussAvg_continuous hL hDr hf hf01
    have hrew : (fun x : T2 => mFourier (-k) x * (G θ x : ℂ)) =
        fun x : T2 => ∫ u in Set.Ioc a b,
          mFourier (-k) x * ((gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
            gaussAvg L (D * r) f x : ℝ) : ℂ) := by
      ext x; dsimp only [G]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hcont_u : Continuous (fun u : ℝ =>
          gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
          gaussAvg L (D * r) f x) :=
        (hcont_gs.comp ((continuous_shiftL_uncurry L).comp
          ((((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const).prodMk continuous_const))).sub
          continuous_const
      have hint_u : IntegrableOn (fun u : ℝ =>
          gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
          gaussAvg L (D * r) f x) (Set.Ioc a b) volume :=
        hcont_u.integrableOn_Ioc
      have hof := (Complex.ofRealCLM.integral_comp_comm hint_u).symm
      change mFourier (-k) x * Complex.ofRealCLM _ = _
      rw [hof, ← integral_const_mul]
      rfl
    rw [hrew]
    have hjoint : Integrable (fun p : T2 × ℝ =>
        mFourier (-k) p.1 * ((gaussAvg L (D * s) f (shiftL L ((p.2 * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) p.1) -
          gaussAvg L (D * r) f p.1 : ℝ) : ℂ))
        ((volume : Measure T2).prod (volume.restrict (Set.Ioc a b))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hcont_j : Continuous (fun p : T2 × ℝ =>
          mFourier (-k) p.1 * ((gaussAvg L (D * s) f (shiftL L ((p.2 * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) p.1) -
            gaussAvg L (D * r) f p.1 : ℝ) : ℂ)) := by
        refine ((mFourier (-k)).continuous.comp continuous_fst).mul (Complex.continuous_ofReal.comp ?_)
        exact (hcont_gs.comp ((continuous_shiftL_uncurry L).comp
          ((((continuous_snd.mul continuous_const).mul continuous_const).smul continuous_const).prodMk continuous_fst))).sub
          (hcont_gr.comp continuous_fst)
      refine ⟨hcont_j.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun ⟨x, u⟩ => ?_)⟩
      rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by simp [mFourier, fourier_apply], one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := gaussAvg_mem_Icc (L := L) hDs hf hf01
        (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x)
      have h2 := gaussAvg_mem_Icc (L := L) hDr hf hf01 x
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [MeasureTheory.integral_integral_swap hjoint]
    have hinner : ∀ u : ℝ,
        (∫ x : T2, mFourier (-k) x *
          ((gaussAvg L (D * s) f (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
            gaussAvg L (D * r) f x : ℝ) : ℂ)) =
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ) *
            Complex.exp (Complex.I * (innerR (freqVec L k)
              ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) -
           (Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ)) * fCoeff f k := by
      intro u
      have h1 : Integrable (fun x : T2 => gaussAvg L (D * s) f
          (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x)) volume :=
        (memLp_of_Icc ((gaussAvg_measurable hf).comp ((measurable_shiftL_uncurry L).comp
          (measurable_const.prodMk measurable_id)))
          (fun x => gaussAvg_mem_Icc hDs hf hf01 _)).integrable one_le_two
      have h2 : Integrable (gaussAvg L (D * r) f) volume :=
        (memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)).integrable one_le_two
      have hsub := fCoeff_sub h1 h2 k
      rw [fCoeff_shiftL, mFourierCoeff_gaussAvg hDs hf hf01 k,
        mFourierCoeff_gaussAvg hDr hf hf01 k] at hsub
      change fCoeff (fun x => gaussAvg L (D * s) f
          (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
          gaussAvg L (D * r) f x) k = _
      rw [hsub]
      unfold Graham.FourierDecay.gaussM
      rw [show D * s * freqNorm L k = s * D * freqNorm L k by ring,
          show D * r * freqNorm L k = r * D * freqNorm L k by ring]
      ring
    simp_rw [hinner, integral_mul_const]
    rw [← intervalIntegral.integral_of_le hab]
  -- Swap `∫ θ` and `∑' k` via `integral_tsum`.
  have hparseval : ∀ θ : ℝ,
      ∫ x : T2, G θ x ^ 2 = ∑' k : Fin 2 → ℤ, ‖I_k k θ‖ ^ 2 * energy f k := fun θ => by
    rw [← tsum_energy_eq (hG_mem θ)]
    congr 1; ext k
    unfold energy
    rw [hfCoeff_G θ k, norm_mul, mul_pow]
  have hI_bd : ∀ (k : Fin 2 → ℤ) (θ : ℝ), ‖I_k k θ‖ ^ 2 ≤ 4 := fun k θ => by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) (a := a) (b := b)
      (f := fun u : ℝ =>
        (Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ) *
          Complex.exp (Complex.I * (innerR (freqVec L k)
            ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) -
        (Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ)) fun u _ => by
      have hm1 : ‖(Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussM_pos _)]
        exact gaussM_le_one _
      have hm2 : ‖(Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussM_pos _)]
        exact gaussM_le_one _
      calc _ ≤ ‖(Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ) *
              Complex.exp (Complex.I * (innerR (freqVec L k)
                ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ))‖ +
            ‖(Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 * 1 + 1 := by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
            linarith
        _ = 2 := by norm_num
    have hnorm2 : ‖I_k k θ‖ ≤ 2 := by
      have h1 : 2 * |b - a| ≤ 2 := by rw [abs_of_nonneg hba_nn]; linarith
      exact hnorm.trans h1
    calc ‖I_k k θ‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
      _ = 4 := by norm_num
  have hI_cont : ∀ k : Fin 2 → ℤ, Continuous (I_k k) := fun k => by
    dsimp only [I_k]
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        (Graham.FourierDecay.gaussM (s * D * freqNorm L k) : ℂ) *
          Complex.exp (Complex.I * (innerR (freqVec L k)
            ((p.2 * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (p.1 : ℂ)))) : ℂ)) -
        (Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℂ)) := by
      unfold innerR; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a b
  have hswap_tsum :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ x : T2, G θ x ^ 2) =
        ∑' k : Fin 2 → ℤ,
          ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2) * energy f k := by
    simp_rw [hparseval]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have htsum_eq : ∫ θ, (∑' k : Fin 2 → ℤ, ‖I_k k θ‖ ^ 2 * energy f k) ∂μθ =
        ∑' k : Fin 2 → ℤ, ∫ θ, ‖I_k k θ‖ ^ 2 * energy f k ∂μθ := by
      refine MeasureTheory.integral_tsum
        (fun k => ((hI_cont k).norm.pow 2 |>.mul continuous_const).aestronglyMeasurable) ?_
      have hle_lint : ∀ k : Fin 2 → ℤ,
          ∫⁻ θ, ‖‖I_k k θ‖ ^ 2 * energy f k‖ₑ ∂μθ ≤
            ENNReal.ofReal (8 * Real.pi * energy f k) := fun k => by
        calc ∫⁻ θ, ‖‖I_k k θ‖ ^ 2 * energy f k‖ₑ ∂μθ
            ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (4 * energy f k) ∂μθ := by
              refine lintegral_mono fun θ => ?_
              rw [Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (energy_nonneg f k))]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hI_bd k θ) (energy_nonneg f k))
          _ = ENNReal.ofReal (4 * energy f k) * μθ Set.univ := by simp
          _ = ENNReal.ofReal (8 * Real.pi * energy f k) := by
              dsimp only [μθ]
              rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (energy_nonneg f k))]
              congr 1; ring
      have hlt_top : (∑' k : Fin 2 → ℤ, ENNReal.ofReal (8 * Real.pi * energy f k)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (energy_nonneg f k))
          ((summable_energy (memLp_of_Icc hf hf01)).mul_left (8 * Real.pi))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hlt_top (ENNReal.tsum_le_tsum hle_lint)
    change (1 / (2 * Real.pi)) * ∫ θ, (∑' k : Fin 2 → ℤ, ‖I_k k θ‖ ^ 2 * energy f k) ∂μθ = _
    rw [htsum_eq, ← tsum_mul_left]
    congr 1; ext k
    rw [integral_mul_const, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      mul_assoc]
  -- Bound each frequency's angular average by `162 * weightW (r * D * freqNorm L k)`.
  have hfreq_bd : ∀ k : Fin 2 → ℤ,
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2) ≤
        162 * Graham.FourierDecay.weightW (r * D * freqNorm L k) := by
    intro k
    set z : ℝ := r * D * freqNorm L k
    set w : ℝ := s * D * freqNorm L k
    by_cases hk : k = 0
    · subst hk
      have hI0 : ∀ θ : ℝ, I_k 0 θ = 0 := fun θ => by
        dsimp only [I_k]
        simp [freqVec_zero, innerR_zero_left, freqNorm_zero, Graham.FourierDecay.gaussM]
      dsimp only [z]
      simp [hI0, freqNorm_zero, Graham.FourierDecay.weightW]
    have hz_pos : 0 < z := mul_pos (mul_pos hr hD) (freqNorm_pos_of_ne_zero hL hk)
    have hw_nn : 0 ≤ w := mul_nonneg (mul_nonneg hs.le hD.le) (freqNorm_nonneg L k)
    have hwz : w ≤ z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
    rcases le_total z 1 with hz1 | hz1
    · -- Low frequencies `0 < z ≤ 1`: `weightW z = z`.
      have hW_eq : Graham.FourierDecay.weightW z = z := by
        unfold Graham.FourierDecay.weightW
        rw [ite_eq_right (not_le.mpr hz_pos), min_eq_left]
        have h1 : (1 : ℝ) ≤ z ^ (-(1 : ℝ) / 2) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hz_pos _)).mpr
            (Real.rpow_le_one hz_pos.le hz1 (by norm_num))
        linarith
      rw [hW_eq]
      have hI_le : ∀ θ : ℝ, ‖I_k k θ‖ ^ 2 ≤ 4 * z := fun θ => by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * z) (a := a) (b := b)
          (f := fun u : ℝ =>
            (Graham.FourierDecay.gaussM w : ℂ) *
              Complex.exp (Complex.I * (innerR (freqVec L k)
                ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) -
            (Graham.FourierDecay.gaussM z : ℂ)) fun u hu => by
          rw [Set.uIoc_of_le hab] at hu
          have hu_abs : |u| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hu.1, hu.2, ha.1, hb.2]
          have h1 : ‖(Graham.FourierDecay.gaussM w : ℂ) *
              (Complex.exp (Complex.I * (innerR (freqVec L k)
                ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) - 1)‖ ≤ z := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussM_pos w)]
            have hmw1 : Graham.FourierDecay.gaussM w ≤ 1 := gaussM_le_one w
            have hexp_le : ‖Complex.exp (Complex.I * (innerR (freqVec L k)
                ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) - 1‖ ≤ z := by
              have hsq := (norm_cexp_I_sub_one_sq_le
                (innerR (freqVec L k) ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))))).trans
                (min_le_right _ _)
              have harg : |innerR (freqVec L k)
                  ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ))))| ≤ z := by
                calc _ ≤ ‖freqVec L k‖ * ‖(u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))‖ :=
                      abs_innerR_le _ _
                  _ = freqNorm L k * (|u| * D * r) := by
                      rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
                        abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hr]; rfl
                  _ ≤ freqNorm L k * (1 * D * r) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu_abs hD.le) hr.le)
                        (freqNorm_nonneg L k)
                  _ = z := by dsimp only [z]; ring
              have hsq2 : ‖Complex.exp (Complex.I * (innerR (freqVec L k)
                  ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) - 1‖ ^ 2 ≤ z ^ 2 :=
                hsq.trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) harg 2)
              exact le_of_sq_le_sq hsq2 hz_pos.le
            exact (mul_le_mul_of_nonneg_right hmw1 (norm_nonneg _)).trans (by linarith)
          have h2 : ‖(Graham.FourierDecay.gaussM w : ℂ) - (Graham.FourierDecay.gaussM z : ℂ)‖ ≤ z := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            unfold Graham.FourierDecay.gaussM
            have hge : Real.exp (-(z ^ 2)) ≤ Real.exp (-(w ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            rw [abs_of_nonneg (sub_nonneg.mpr hge)]
            have hle1 : Real.exp (-(w ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
            have hge1 : 1 - z ^ 2 ≤ Real.exp (-(z ^ 2)) := by
              have := Real.add_one_le_exp (-(z ^ 2)); linarith
            nlinarith
          have hsplit : (Graham.FourierDecay.gaussM w : ℂ) *
              Complex.exp (Complex.I * (innerR (freqVec L k)
                ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) -
              (Graham.FourierDecay.gaussM z : ℂ) =
              (Graham.FourierDecay.gaussM w : ℂ) *
                (Complex.exp (Complex.I * (innerR (freqVec L k)
                  ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) - 1) +
              ((Graham.FourierDecay.gaussM w : ℂ) - (Graham.FourierDecay.gaussM z : ℂ)) := by ring
          rw [hsplit]
          exact (norm_add_le _ _).trans (by linarith)
        have hnorm2 : ‖I_k k θ‖ ≤ 2 * z := by
          have h1 : 2 * z * |b - a| ≤ 2 * z := by
            rw [abs_of_nonneg hba_nn]; nlinarith
          exact hnorm.trans h1
        calc ‖I_k k θ‖ ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
          _ = 4 * z ^ 2 := by ring
          _ ≤ 4 * z := by nlinarith
      have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2 ≤ (2 * Real.pi) * (4 * z) := by
        calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2
            ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (4 * z) :=
              intervalIntegral.integral_mono_on (by positivity)
                (((hI_cont k).norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
                (continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) fun θ _ => hI_le θ
          _ = (2 * Real.pi) * (4 * z) := by simp; ring
      calc (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2
          ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (4 * z)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 4 * z := by field_simp [Real.pi_ne_zero]
        _ ≤ 162 * z := by linarith
    · -- High frequencies `z ≥ 1`: `weightW z = z^(-1/2) = 1 / √z`.
      have hW_eq : Graham.FourierDecay.weightW z = 1 / Real.sqrt z := by
        unfold Graham.FourierDecay.weightW
        rw [ite_eq_right (not_le.mpr hz_pos), min_eq_right]
        · rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le,
            ← Real.sqrt_eq_rpow, one_div]
        · have hle1 : z ^ (-(1 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
          linarith
      rw [hW_eq]
      -- Split `I_k k θ = gaussM w * J θ - (b - a) * gaussM z`.
      let J : ℝ → ℂ := fun θ => ∫ u in a..b,
        Complex.exp (Complex.I * (innerR (freqVec L k)
          ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ))
      have hJ_cont : Continuous J := by
        dsimp only [J]
        have hjoint : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (Complex.I * (innerR (freqVec L k)
              ((p.2 * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (p.1 : ℂ)))) : ℂ))) := by
          unfold innerR; fun_prop
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a b
      have hI_split : ∀ θ : ℝ, ‖I_k k θ‖ ^ 2 ≤ 2 * ‖J θ‖ ^ 2 + 2 * (Graham.FourierDecay.gaussM z) ^ 2 := by
        intro θ
        have heq : I_k k θ = (Graham.FourierDecay.gaussM w : ℂ) * J θ -
            ((b - a : ℝ) : ℂ) * (Graham.FourierDecay.gaussM z : ℂ) := by
          dsimp only [I_k, J]
          have hc1 : Continuous (fun u : ℝ =>
              (Graham.FourierDecay.gaussM w : ℂ) *
                Complex.exp (Complex.I * (innerR (freqVec L k)
                  ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ))) := by
            unfold innerR; fun_prop
          rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) a b)
            (continuous_const.intervalIntegrable (μ := volume) a b),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, Complex.real_smul]
        rw [heq]
        have h1 : ‖(Graham.FourierDecay.gaussM w : ℂ) * J θ‖ ≤ ‖J θ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussM_pos w)]
          exact mul_le_of_le_one_left (norm_nonneg _) (gaussM_le_one w)
        have h2 : ‖((b - a : ℝ) : ℂ) * (Graham.FourierDecay.gaussM z : ℂ)‖ ≤ Graham.FourierDecay.gaussM z := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hba_nn, abs_of_pos (gaussM_pos z)]
          exact mul_le_of_le_one_left (gaussM_pos z).le hba_le
        have htri : ‖(Graham.FourierDecay.gaussM w : ℂ) * J θ -
            ((b - a : ℝ) : ℂ) * (Graham.FourierDecay.gaussM z : ℂ)‖ ≤
            ‖J θ‖ + Graham.FourierDecay.gaussM z :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
        have hsq : (‖J θ‖ + Graham.FourierDecay.gaussM z) ^ 2 ≤
            2 * ‖J θ‖ ^ 2 + 2 * Graham.FourierDecay.gaussM z ^ 2 := by
          nlinarith [sq_nonneg (‖J θ‖ - Graham.FourierDecay.gaussM z)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      -- Bound `(1 / (2π)) * ∫_0^{2π} ‖J θ‖^2 dθ ≤ 80 / √z`.
      have hJ_avg : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2 ≤
          80 * (1 / Real.sqrt z) := by
        let F : ℝ → ℝ → ℝ → ℂ := fun θ u v =>
          Complex.exp (Complex.I * (innerR (freqVec L k)
            (Complex.exp (Complex.I * (θ : ℂ)) * (((u - v) * D * r : ℝ) • Complex.I)) : ℂ))
        have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) := by
          dsimp only [F]; unfold innerR; fun_prop
        have hJ_sq : ∀ θ : ℝ, ((‖J θ‖ ^ 2 : ℝ) : ℂ) = ∫ u in a..b, ∫ v in a..b, F θ u v := by
          intro θ
          have hh : Continuous (fun u : ℝ => Complex.exp (Complex.I * (innerR (freqVec L k)
              ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) : ℂ))) := by
            unfold innerR; fun_prop
          rw [norm_sq_intervalIntegral_eq _ hh]
          refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
          rw [cexp_I_mul_conj]
          dsimp only [F]
          congr 2; congr 1
          unfold innerR
          simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, one_mul,
            zero_add, mul_zero]
          ring
        have hcast_eq : (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2 : ℝ) : ℂ) =
            ∫ u in a..b, ∫ v in a..b, Graham.FourierDecay.circleMultiplier (z * |u - v|) := by
          have hJsq_cont : Continuous (fun θ : ℝ => ‖J θ‖ ^ 2) := hJ_cont.norm.pow 2
          rw [Complex.ofReal_mul]
          change ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.ofRealCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2) = _
          rw [← Complex.ofRealCLM.intervalIntegral_comp_comm
              (hJsq_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
          have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (‖J θ‖ ^ 2) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ u in a..b, ∫ v in a..b, F θ u v :=
            intervalIntegral.integral_congr fun θ _ => hJ_sq θ
          rw [hcongr, swap_triple_intervalIntegral hab F hF_cont,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v _ => ?_
          have hinv : ((1 / (2 * Real.pi) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
            push_cast; exact one_div _
          rw [hinv]
          have havg := avg_exp_inner_rot (freqVec L k) (((u - v) * D * r : ℝ) • Complex.I)
          rw [havg]
          congr 1
          rw [norm_smul, Real.norm_eq_abs, Complex.norm_I, mul_one,
            abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hr]
          dsimp only [z, freqNorm]; ring
        have hnorm_eq : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2 =
            ‖∫ u in a..b, ∫ v in a..b, Graham.FourierDecay.circleMultiplier (z * |u - v|)‖ := by
          have hnn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2 :=
            mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
          rw [← hcast_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        rw [hnorm_eq]
        have hcm_cont : Continuous (fun p : ℝ × ℝ => Graham.FourierDecay.circleMultiplier (z * |p.1 - p.2|)) := by
          unfold Graham.FourierDecay.circleMultiplier
          refine continuous_const.mul ?_
          have hjoint : Continuous (fun q : (ℝ × ℝ) × ℝ =>
              Complex.exp (Complex.I * ((z * |q.1.1 - q.1.2| : ℝ) : ℂ) * (Real.cos q.2 : ℂ))) := by fun_prop
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
        have hsqrt_cont : Continuous (fun p : ℝ × ℝ => 10 / Real.sqrt (1 + z * |p.1 - p.2|)) := by
          refine continuous_const.div ?_ fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
          exact (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs)).sqrt
        calc ‖∫ u in a..b, ∫ v in a..b, Graham.FourierDecay.circleMultiplier (z * |u - v|)‖
            ≤ ∫ u in a..b, ‖∫ v in a..b, Graham.FourierDecay.circleMultiplier (z * |u - v|)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ u in a..b, ∫ v in a..b, ‖Graham.FourierDecay.circleMultiplier (z * |u - v|)‖ :=
              intervalIntegral.integral_mono_on hab
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont a b).norm.intervalIntegrable (μ := volume) a b)
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont.norm a b).intervalIntegrable (μ := volume) a b)
                fun u _ => intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ u in a..b, ∫ v in a..b, 10 / Real.sqrt (1 + z * |u - v|) :=
              intervalIntegral.integral_mono_on hab
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont.norm a b).intervalIntegrable (μ := volume) a b)
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsqrt_cont a b).intervalIntegrable (μ := volume) a b)
                fun u _ => intervalIntegral.integral_mono_on hab
                  ((hcm_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) a b)
                  ((hsqrt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) a b)
                  fun v _ => Graham.FourierDecay.circleMultiplier_norm_le (by positivity)
          _ = 10 * ∫ u in a..b, ∫ v in a..b, 1 / Real.sqrt (1 + z * |u - v|) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u _ => ?_
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun v _ => by ring
          _ ≤ 10 * ((b - a) * (4 * Real.sqrt (1 + z * (b - a)) / z)) :=
              mul_le_mul_of_nonneg_left (double_integral_inv_sqrt_abs_sub hz_pos hab) (by norm_num)
          _ ≤ 80 * (1 / Real.sqrt z) := by
              have hsq : Real.sqrt (1 + z * (b - a)) ≤ 2 * Real.sqrt z := by
                have h1 : 1 + z * (b - a) ≤ 4 * z := by nlinarith
                calc Real.sqrt (1 + z * (b - a)) ≤ Real.sqrt (4 * z) := Real.sqrt_le_sqrt h1
                  _ = Real.sqrt (2 ^ 2) * Real.sqrt z := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
                  _ = 2 * Real.sqrt z := by rw [Real.sqrt_sq (by norm_num)]
              have h1 : (b - a) * (4 * Real.sqrt (1 + z * (b - a)) / z) ≤
                  1 * (4 * (2 * Real.sqrt z) / z) := by
                refine mul_le_mul hba_le ?_ (by positivity) zero_le_one
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hz_pos.le
              have h2 : 10 * (1 * (4 * (2 * Real.sqrt z) / z)) = 80 * (1 / Real.sqrt z) := by
                have hsz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz_pos.le
                field_simp [(Real.sqrt_pos.mpr hz_pos).ne', hz_pos.ne']
                nlinarith [hsz]
              linarith
      -- Bound `(gaussM z)^2 ≤ 1 / √z` for `z ≥ 1`.
      have hgm_le : Graham.FourierDecay.gaussM z ^ 2 ≤ 1 / Real.sqrt z := by
        unfold Graham.FourierDecay.gaussM
        rw [← Real.exp_nat_mul, show (2 : ℕ) * -(z ^ 2) = -(2 * z ^ 2) by push_cast; ring,
          Real.exp_neg, ← one_div]
        refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hz_pos) ?_
        have h1 : Real.sqrt z ≤ z := by rw [Real.sqrt_le_left hz_pos.le]; nlinarith
        have h2 : 2 * z ^ 2 + 1 ≤ Real.exp (2 * z ^ 2) := by linarith [Real.add_one_le_exp (2 * z ^ 2)]
        nlinarith
      have hint_split : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2 ≤
          2 * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2) +
            2 * Graham.FourierDecay.gaussM z ^ 2 := by
        have h2J_cont : Continuous (fun θ : ℝ => 2 * ‖J θ‖ ^ 2) := (hJ_cont.norm.pow 2).const_mul 2
        have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2 ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * ‖J θ‖ ^ 2 + 2 * Graham.FourierDecay.gaussM z ^ 2) :=
          intervalIntegral.integral_mono_on (by positivity)
            (((hI_cont k).norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            ((h2J_cont.add continuous_const).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            fun θ _ => hI_split θ
        rw [intervalIntegral.integral_add
          (h2J_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          (continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
        have h3 : (1 / (2 * Real.pi)) * ((2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2) +
            2 * Real.pi * (2 * Graham.FourierDecay.gaussM z ^ 2)) =
            2 * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J θ‖ ^ 2) +
              2 * Graham.FourierDecay.gaussM z ^ 2 := by
          field_simp [Real.pi_ne_zero]
        linarith
      linarith
  -- Combine `hswap_tsum` and `hfreq_bd`.
  change (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ x : T2, G θ x ^ 2) ≤
    162 * specU L D r f
  rw [hswap_tsum]
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2) * energy f k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)) (sq_nonneg _))
      (fun k => ?_) ((summable_specU L D r (memLp_of_Icc hf hf01)).mul_left 162)
    have := mul_le_mul_of_nonneg_right (hfreq_bd k) (sq_nonneg (‖fCoeff f k‖))
    simpa [energy, mul_assoc] using this
  calc ∑' k : Fin 2 → ℤ, ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖I_k k θ‖ ^ 2) * energy f k
      ≤ ∑' k : Fin 2 → ℤ, 162 * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) :=
        hsum_lhs.tsum_le_tsum (fun k => by
          have := mul_le_mul_of_nonneg_right (hfreq_bd k) (sq_nonneg (‖fCoeff f k‖))
          simpa [energy, mul_assoc] using this)
          ((summable_specU L D r (memLp_of_Icc hf hf01)).mul_left 162)
    _ = 162 * specU L D r f := tsum_mul_left

/-- Shifted version of `interval_test_L2_le_U` with an arbitrary `θ`-dependent base shift `offset θ`. -/
theorem interval_test_L2_le_U_shifted {L D r s a b : ℝ} (hL : 0 < L) (hD : 0 < D) (hs : 0 < s) (hsr : s ≤ r)
    (hab : a ≤ b) (ha : a ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10))
    (hb : b ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10)) (offset : ℝ → ℂ)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2, (∫ u in Set.Icc a b,
          (gaussAvg L (D * s) f
            (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) + offset θ) x) -
           gaussAvg L (D * r) f (shiftL L (offset θ) x))) ^ 2 ≤
      162 * specU L D r f := by
  have heq : ∀ θ : ℝ,
      (∫ x : T2, (∫ u in Set.Icc a b,
          (gaussAvg L (D * s) f
            (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) + offset θ) x) -
           gaussAvg L (D * r) f (shiftL L (offset θ) x))) ^ 2) =
      ∫ x : T2, (∫ u in Set.Icc a b,
          (gaussAvg L (D * s) f
            (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) x) -
           gaussAvg L (D * r) f x)) ^ 2 := fun θ => by
    simp_rw [shiftL_add]
    exact integral_shiftL L (offset θ) fun y : T2 => (∫ u in Set.Icc a b,
      (gaussAvg L (D * s) f
        (shiftL L ((u * D * r : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) y) -
       gaussAvg L (D * r) f y)) ^ 2
  simp_rw [heq]
  exact interval_test_L2_le_U hL hD hs hsr hab ha hb hf hf01

/-- Elementary chord-length identity `‖exp (I * x) - 1‖ = 2 * |sin (x / 2)|`. -/
private lemma norm_cexp_I_sub_one_eq (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_one, add_zero]
    rw [mul_pow, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq x
    have h2 := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    have h3 := Real.cos_sq_add_sin_sq (x / 2)
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- rotation-arc `L²` bound controlled by `specU`. -/
theorem arc_avg_diff_L2_le_U {L D r s : ℝ} (hL : 0 < L) (hD : 0 < D) (hs : 0 < s) (hsr : s ≤ r)
    (hr1 : r ≤ 1) {Z : ℂ} (hZ : ‖Z‖ = D)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2, ((1 / 2) * ∫ τ in (-1 : ℝ)..1,
          (gaussAvg L (D * s) f (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x) -
           gaussAvg L (D * r) f (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x))) ^ 2 ≤
      80 * specU L D r f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hDs : 0 < D * s := mul_pos hD hs
  have hDr : 0 < D * r := mul_pos hD hr
  let Δ : T2 → ℝ := fun y => gaussAvg L (D * s) f y - gaussAvg L (D * r) f y
  let A : ℝ → T2 → ℝ := fun θ x =>
    (1 / 2) * ∫ τ in (-1 : ℝ)..1,
      Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x)
  let J : (Fin 2 → ℤ) → ℝ → ℂ := fun k θ =>
    (1 / 2 : ℂ) * ∫ τ in (-1 : ℝ)..1,
      Complex.exp (Complex.I * (innerR (freqVec L k)
        (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) : ℂ))
  have hΔ_cont : Continuous Δ :=
    (gaussAvg_continuous hL hDs hf hf01).sub (gaussAvg_continuous hL hDr hf hf01)
  have hΔ_bd : ∀ y : T2, |Δ y| ≤ 2 := fun y => by
    have h1 := gaussAvg_mem_Icc (L := L) hDs hf hf01 y
    have h2 := gaussAvg_mem_Icc (L := L) hDr hf hf01 y
    dsimp only [Δ]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hA_mem : ∀ θ : ℝ, MemLp (A θ) 2 volume := by
    intro θ
    have hcont_A : Continuous (A θ) := by
      dsimp only [A]
      refine continuous_const.mul ?_
      have hjoint : Continuous (fun p : T2 × ℝ =>
          Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * p.2 : ℝ) : ℂ))) p.1)) :=
        hΔ_cont.comp ((continuous_shiftL_uncurry L).comp
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.add (continuous_const.mul continuous_snd)))))).prodMk continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
    exact memLp_of_measurable_bounded hcont_A.measurable (M := 2) fun x => by
      dsimp only [A]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) (a := (-1 : ℝ)) (b := 1)
        (f := fun τ : ℝ => Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x))
        fun τ _ => by simpa [Real.norm_eq_abs] using hΔ_bd _
      rw [Real.norm_eq_abs] at hbd
      have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [hlen] at hbd
      linarith
  have hfCoeff_A : ∀ θ : ℝ, ∀ k : Fin 2 → ℤ,
      fCoeff (A θ) k =
        ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℝ) : ℂ) * J k θ * fCoeff f k := by
    intro θ k
    change ∫ x : T2, mFourier (-k) x * (A θ x : ℂ) = _
    have hrew : (fun x : T2 => mFourier (-k) x * (A θ x : ℂ)) =
        fun x : T2 => (1 / 2 : ℂ) * ∫ τ in Set.Ioc (-1 : ℝ) 1,
          mFourier (-k) x * (Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x) : ℂ) := by
      ext x; dsimp only [A]
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hcont_τ : Continuous (fun τ : ℝ =>
          Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x)) :=
        hΔ_cont.comp ((continuous_shiftL_uncurry L).comp
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.add (continuous_const.mul continuous_id)))))).prodMk continuous_const))
      have hof := (Complex.ofRealCLM.integral_comp_comm
        (hcont_τ.integrableOn_Ioc (μ := volume) (a := -1) (b := 1))).symm
      rw [Complex.ofReal_mul]
      change mFourier (-k) x * (((1 / 2 : ℝ) : ℂ) * Complex.ofRealCLM _) = _
      rw [hof, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
        ← mul_assoc, mul_comm (mFourier (-k) x), mul_assoc, ← integral_const_mul]
      rfl
    rw [hrew, integral_const_mul]
    have hjoint : Integrable (fun p : T2 × ℝ =>
        mFourier (-k) p.1 * (Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * p.2 : ℝ) : ℂ))) p.1) : ℂ))
        ((volume : Measure T2).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hcont_j : Continuous (fun p : T2 × ℝ =>
          mFourier (-k) p.1 * (Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * p.2 : ℝ) : ℂ))) p.1) : ℂ)) :=
        ((mFourier (-k)).continuous.comp continuous_fst).mul
          (Complex.continuous_ofReal.comp (hΔ_cont.comp ((continuous_shiftL_uncurry L).comp
            ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.add (continuous_const.mul continuous_snd)))))).prodMk continuous_fst))))
      refine ⟨hcont_j.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun ⟨x, τ⟩ => ?_)⟩
      rw [norm_mul, show ‖mFourier (-k) x‖ = 1 by simp [mFourier, fourier_apply], one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact hΔ_bd _
    rw [MeasureTheory.integral_integral_swap hjoint]
    have hinner : ∀ τ : ℝ,
        (∫ x : T2, mFourier (-k) x * (Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x) : ℂ)) =
          Complex.exp (Complex.I * (innerR (freqVec L k)
            (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) : ℂ)) *
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℝ) : ℂ) * fCoeff f k := by
      intro τ
      have hshift := fCoeff_shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) Δ k
      have hgs_int : Integrable (gaussAvg L (D * s) f) volume :=
        (memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDs hf hf01)).integrable one_le_two
      have hgr_int : Integrable (gaussAvg L (D * r) f) volume :=
        (memLp_of_Icc (gaussAvg_measurable hf) (gaussAvg_mem_Icc hDr hf hf01)).integrable one_le_two
      have hΔk : fCoeff Δ k = ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (r * D * freqNorm L k) : ℝ) : ℂ) * fCoeff f k := by
        dsimp only [Δ]
        rw [fCoeff_sub hgs_int hgr_int, mFourierCoeff_gaussAvg hDs hf hf01 k,
          mFourierCoeff_gaussAvg hDr hf hf01 k, ← sub_mul, Complex.ofReal_sub]
        unfold Graham.FourierDecay.gaussM
        rw [show D * s * freqNorm L k = s * D * freqNorm L k by ring,
            show D * r * freqNorm L k = r * D * freqNorm L k by ring]
      change fCoeff (fun x => Δ (shiftL L (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) x)) k = _
      rw [hshift, hΔk, ← mul_assoc]
    simp_rw [hinner, integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    dsimp only [J]
    ring
  have hJ_cont : ∀ k : Fin 2 → ℤ, Continuous (J k) := fun k => by
    dsimp only [J]
    refine continuous_const.mul ?_
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (innerR (freqVec L k)
          (Z * Complex.exp (Complex.I * ((p.1 + r * p.2 : ℝ) : ℂ))) : ℂ))) := by
      unfold innerR; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
  have hJ_le1 : ∀ (k : Fin 2 → ℤ) (θ : ℝ), ‖J k θ‖ ≤ 1 := fun k θ => by
    dsimp only [J]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (-1 : ℝ)) (b := 1)
      (f := fun τ : ℝ => Complex.exp (Complex.I * (innerR (freqVec L k)
        (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) : ℂ))) fun τ _ => by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [hlen] at hbd
    linarith
  have hparseval : ∀ θ : ℝ,
      ∫ x : T2, A θ x ^ 2 =
        ∑' k : Fin 2 → ℤ,
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2) * energy f k := fun θ => by
    rw [← tsum_energy_eq (hA_mem θ)]
    congr 1; ext k
    unfold energy
    rw [hfCoeff_A θ k, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  -- Swap `∫ θ` and `∑' k`.
  have hswap_tsum :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ x : T2, A θ x ^ 2) =
        ∑' k : Fin 2 → ℤ,
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 *
            ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2)) * energy f k := by
    simp_rw [hparseval]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have htsum_eq : ∫ θ, (∑' k : Fin 2 → ℤ,
        ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2) * energy f k) ∂μθ =
        ∑' k : Fin 2 → ℤ, ∫ θ,
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2) * energy f k ∂μθ := by
      refine MeasureTheory.integral_tsum
        (fun k => ((continuous_const.mul ((hJ_cont k).norm.pow 2)).mul continuous_const).aestronglyMeasurable) ?_
      have hle_lint : ∀ k : Fin 2 → ℤ,
          ∫⁻ θ, ‖((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
              Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2) * energy f k‖ₑ ∂μθ ≤
            ENNReal.ofReal (2 * Real.pi * energy f k) := fun k => by
        calc _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (energy f k) ∂μθ := by
              refine lintegral_mono fun θ => ?_
              rw [Real.enorm_eq_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (energy_nonneg f k))]
              refine ENNReal.ofReal_le_ofReal ?_
              have hm_diff : (Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
                  Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 ≤ 1 := by
                have h1 : 0 < Graham.FourierDecay.gaussM (s * D * freqNorm L k) := gaussM_pos _
                have h2 : Graham.FourierDecay.gaussM (s * D * freqNorm L k) ≤ 1 := gaussM_le_one _
                have h3 : 0 < Graham.FourierDecay.gaussM (r * D * freqNorm L k) := gaussM_pos _
                have h4 : Graham.FourierDecay.gaussM (r * D * freqNorm L k) ≤ 1 := gaussM_le_one _
                nlinarith
              have hj2 : ‖J k θ‖ ^ 2 ≤ 1 := by
                calc ‖J k θ‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hJ_le1 k θ) 2
                  _ = 1 := one_pow 2
              have hprod1 : (Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
                  Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2 ≤ 1 := by
                nlinarith [sq_nonneg ‖J k θ‖]
              exact mul_le_of_le_one_left (energy_nonneg f k) hprod1
          _ = ENNReal.ofReal (energy f k) * μθ Set.univ := by simp
          _ = ENNReal.ofReal (2 * Real.pi * energy f k) := by
              dsimp only [μθ]
              rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (energy_nonneg f k)]
              congr 1; ring
      have hlt_top : (∑' k : Fin 2 → ℤ, ENNReal.ofReal (2 * Real.pi * energy f k)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (energy_nonneg f k))
          ((summable_energy (memLp_of_Icc hf hf01)).mul_left (2 * Real.pi))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hlt_top (ENNReal.tsum_le_tsum hle_lint)
    change (1 / (2 * Real.pi)) * ∫ θ, (∑' k : Fin 2 → ℤ,
        ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
          Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 * ‖J k θ‖ ^ 2) * energy f k) ∂μθ = _
    rw [htsum_eq, ← tsum_mul_left]
    congr 1; ext k
    rw [integral_mul_const, integral_const_mul,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  -- Bound each frequency by `80 * weightW (r * D * freqNorm L k)`.
  have hfreq_bd : ∀ k : Fin 2 → ℤ,
      (Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
        Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 *
        ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2) ≤
        80 * Graham.FourierDecay.weightW (r * D * freqNorm L k) := by
    intro k
    set z : ℝ := r * D * freqNorm L k
    set w : ℝ := s * D * freqNorm L k
    by_cases hk : k = 0
    · subst hk
      dsimp only [z, w]
      simp [freqNorm_zero, Graham.FourierDecay.weightW]
    have hz_pos : 0 < z := mul_pos (mul_pos hr hD) (freqNorm_pos_of_ne_zero hL hk)
    have hw_nn : 0 ≤ w := mul_nonneg (mul_nonneg hs.le hD.le) (freqNorm_nonneg L k)
    have hwz : w ≤ z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsr hD.le) (freqNorm_nonneg L k)
    rcases le_total z 1 with hz1 | hz1
    · -- Low frequencies `0 < z ≤ 1`.
      have hW_eq : Graham.FourierDecay.weightW z = z := by
        unfold Graham.FourierDecay.weightW
        rw [ite_eq_right (not_le.mpr hz_pos), min_eq_left]
        have h1 : (1 : ℝ) ≤ z ^ (-(1 : ℝ) / 2) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hz_pos _)).mpr
            (Real.rpow_le_one hz_pos.le hz1 (by norm_num))
        linarith
      rw [hW_eq]
      have hJavg1 : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 ≤ 1 := by
        have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 ≤ 2 * Real.pi := by
          calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2
              ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by positivity)
                  (((hJ_cont k).norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
                  (continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) fun θ _ => by
                    calc ‖J k θ‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hJ_le1 k θ) 2
                      _ = 1 := one_pow 2
            _ = 2 * Real.pi := by simp
        calc (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2
            ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := by field_simp [Real.pi_ne_zero]
      have hdiff : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤ z := by
        unfold Graham.FourierDecay.gaussM
        have h1 : Real.exp (-(z ^ 2)) ≤ Real.exp (-(w ^ 2)) := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp (-(w ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have h3 : 1 - z ^ 2 ≤ Real.exp (-(z ^ 2)) := by
          have := Real.add_one_le_exp (-(z ^ 2)); linarith
        have h4 : 0 ≤ Real.exp (-(w ^ 2)) - Real.exp (-(z ^ 2)) := sub_nonneg.mpr h1
        have h5 : Real.exp (-(w ^ 2)) - Real.exp (-(z ^ 2)) ≤ z ^ 2 := by linarith
        have h6 : z ^ 2 ≤ z := by nlinarith
        nlinarith
      calc _ ≤ (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hJavg1 (sq_nonneg _)
        _ ≤ z := by linarith
        _ ≤ 80 * z := by linarith
    · -- High frequencies `z ≥ 1`.
      have hW_eq : Graham.FourierDecay.weightW z = 1 / Real.sqrt z := by
        unfold Graham.FourierDecay.weightW
        rw [ite_eq_right (not_le.mpr hz_pos), min_eq_right]
        · rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le,
            ← Real.sqrt_eq_rpow, one_div]
        · have hle1 : z ^ (-(1 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
          linarith
      rw [hW_eq]
      have hdiff1 : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤ 1 := by
        have h1 : 0 < Graham.FourierDecay.gaussM w := Real.exp_pos _
        have h2 : Graham.FourierDecay.gaussM w ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have h3 : 0 < Graham.FourierDecay.gaussM z := Real.exp_pos _
        have h4 : Graham.FourierDecay.gaussM z ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        nlinarith
      -- Evaluate `(1 / (2π)) * ∫_0^{2π} ‖J k θ‖^2 dθ` by Fubini + `avg_exp_inner_rot`.
      let F : ℝ → ℝ → ℝ → ℂ := fun θ τ τ' =>
        Complex.exp (Complex.I * (innerR (freqVec L k)
          (Complex.exp (Complex.I * (θ : ℂ)) *
            (Z * (Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) -
                  Complex.exp (Complex.I * ((r * τ' : ℝ) : ℂ))))) : ℂ))
      have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) := by
        dsimp only [F]; unfold innerR; fun_prop
      have hJ_sq : ∀ θ : ℝ, ((‖J k θ‖ ^ 2 : ℝ) : ℂ) =
          (1 / 4 : ℂ) * ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, F θ τ τ' := by
        intro θ
        have hh : Continuous (fun τ : ℝ => Complex.exp (Complex.I * (innerR (freqVec L k)
            (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) : ℂ))) := by
          unfold innerR; fun_prop
        have hnorm_half : ((‖J k θ‖ ^ 2 : ℝ) : ℂ) =
            (1 / 4 : ℂ) * ((‖∫ τ in (-1 : ℝ)..1, Complex.exp (Complex.I * (innerR (freqVec L k)
              (Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ))) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [J]
          rw [norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num]
          push_cast; ring
        rw [hnorm_half, norm_sq_intervalIntegral_eq _ hh]
        congr 1
        refine intervalIntegral.integral_congr fun τ _ => intervalIntegral.integral_congr fun τ' _ => ?_
        rw [cexp_I_mul_conj]
        dsimp only [F]
        congr 2; congr 1
        have hexp1 : Z * Complex.exp (Complex.I * ((θ + r * τ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) * (Z * Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ))) := by
          rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
        have hexp2 : Z * Complex.exp (Complex.I * ((θ + r * τ' : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) * (Z * Complex.exp (Complex.I * ((r * τ' : ℝ) : ℂ))) := by
          rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
        rw [hexp1, hexp2]
        unfold innerR
        simp only [mul_sub, Complex.sub_re, Complex.sub_im]; ring
      have hchord : ∀ τ τ' : ℝ,
          ‖freqVec L k‖ * ‖Z * (Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((r * τ' : ℝ) : ℂ)))‖ =
            2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)| := fun τ τ' => by
        rw [norm_mul, hZ]
        have hfact : Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((r * τ' : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((r * τ' : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((r * (τ - τ') : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hfact, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_cexp_I_sub_one_eq]
        dsimp only [freqNorm]; ring
      have hcast_eq : (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 : ℝ) : ℂ) =
          (1 / 4 : ℂ) * ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
            Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|) := by
        have hJsq_cont : Continuous (fun θ : ℝ => ‖J k θ‖ ^ 2) := (hJ_cont k).norm.pow 2
        rw [Complex.ofReal_mul]
        change ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.ofRealCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2) = _
        rw [← Complex.ofRealCLM.intervalIntegral_comp_comm
            (hJsq_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
        have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (‖J k θ‖ ^ 2) =
            (1 / 4 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, F θ τ τ' := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun θ _ => hJ_sq θ
        rw [hcongr, swap_triple_intervalIntegral (by norm_num : (-1 : ℝ) ≤ 1) F hF_cont,
          ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ' _ => ?_
        have hinv : ((1 / (2 * Real.pi) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
          push_cast; exact one_div _
        rw [hinv, avg_exp_inner_rot, hchord]
      have hJ_avg : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 ≤
          80 * (1 / Real.sqrt z) := by
        have hnn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 :=
          mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
        have hnorm_eq : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2 =
            (1 / 4) * ‖∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
              Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖ := by
          have := congr_arg norm hcast_eq
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_mul,
            show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at this
          exact this
        rw [hnorm_eq]
        have hcm_cont : Continuous (fun p : ℝ × ℝ =>
            Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (p.1 - p.2) / 2)|)) := by
          unfold Graham.FourierDecay.circleMultiplier
          refine continuous_const.mul ?_
          have hjoint : Continuous (fun q : (ℝ × ℝ) × ℝ =>
              Complex.exp (Complex.I * ((2 * D * freqNorm L k * |Real.sin (r * (q.1.1 - q.1.2) / 2)| : ℝ) : ℂ) *
                (Real.cos q.2 : ℂ))) := by fun_prop
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
        have hsqrt_cont : Continuous (fun p : ℝ × ℝ => 10 / Real.sqrt (1 + (z / 2) * |p.1 - p.2|)) := by
          refine continuous_const.div ?_ fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
          exact (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs)).sqrt
        have hsin_lb : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ' ∈ Set.Icc (-1 : ℝ) 1,
            (z / 2) * |τ - τ'| ≤ 2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)| := by
          intro τ hτ τ' hτ'
          have harg_le : r * |τ - τ'| / 2 ≤ Real.pi / 2 := by
            have hdiff : |τ - τ'| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hτ'.1, hτ'.2]
            have h1 : r * |τ - τ'| / 2 ≤ 1 * 2 / 2 := by
              have := mul_le_mul hr1 hdiff (abs_nonneg _) zero_le_one
              linarith
            linarith [Real.pi_gt_three]
          have hsin_eq : |Real.sin (r * (τ - τ') / 2)| = Real.sin (r * |τ - τ'| / 2) := by
            rcases le_total 0 (τ - τ') with hd | hd
            · rw [abs_of_nonneg hd] at harg_le ⊢
              exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos]))
            · rw [abs_of_nonpos hd,
                show r * -(τ - τ') / 2 = -(r * (τ - τ') / 2) by ring, Real.sin_neg,
                abs_of_nonpos (by
                  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(r * (τ - τ') / 2))
                    (by nlinarith) (by
                      have hdiff : -(τ - τ') ≤ 2 := by linarith [hτ.1, hτ.2, hτ'.1, hτ'.2]
                      have h1 : r * -(τ - τ') / 2 ≤ 1 * 2 / 2 := by nlinarith
                      linarith [Real.pi_gt_three])
                  rw [Real.sin_neg] at hnn; linarith)]
          rw [hsin_eq]
          have hjordan : (2 / Real.pi) * (r * |τ - τ'| / 2) ≤ Real.sin (r * |τ - τ'| / 2) :=
            Real.mul_le_sin (by positivity) harg_le
          have hpi4 : (1 / 4 : ℝ) * (r * |τ - τ'|) ≤ (2 / Real.pi) * (r * |τ - τ'| / 2) := by
            have hpi : Real.pi < 4 := Real.pi_lt_four
            have hinv : 1 / 4 ≤ 1 / Real.pi :=
              div_le_div_of_nonneg_left zero_le_one Real.pi_pos hpi.le
            have hrew : (2 / Real.pi) * (r * |τ - τ'| / 2) = (1 / Real.pi) * (r * |τ - τ'|) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
          have hlb := hpi4.trans hjordan
          have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 2 * D * freqNorm L k by
            exact mul_nonneg (mul_nonneg zero_le_two hD.le) (freqNorm_nonneg L k))
          have hlhs : 2 * D * freqNorm L k * ((1 / 4) * (r * |τ - τ'|)) = (z / 2) * |τ - τ'| := by
            dsimp only [z]; ring
          linarith
        have hbd_int : ‖∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
            Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖ ≤
            10 * ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, 1 / Real.sqrt (1 + (z / 2) * |τ - τ'|) := by
          calc ‖∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
                  Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖
              ≤ ∫ τ in (-1 : ℝ)..1, ‖∫ τ' in (-1 : ℝ)..1,
                  Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by norm_num)
            _ ≤ ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
                  ‖Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖ :=
                intervalIntegral.integral_mono_on (by norm_num)
                  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont (-1) 1).norm.intervalIntegrable (μ := volume) (-1) 1)
                  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont.norm (-1) 1).intervalIntegrable (μ := volume) (-1) 1)
                  fun τ _ => intervalIntegral.norm_integral_le_integral_norm (by norm_num)
            _ ≤ ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, 10 / Real.sqrt (1 + (z / 2) * |τ - τ'|) :=
                intervalIntegral.integral_mono_on (by norm_num)
                  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcm_cont.norm (-1) 1).intervalIntegrable (μ := volume) (-1) 1)
                  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsqrt_cont (-1) 1).intervalIntegrable (μ := volume) (-1) 1)
                  fun τ hτ => intervalIntegral.integral_mono_on (by norm_num)
                    ((hcm_cont.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) (-1) 1)
                    ((hsqrt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) (-1) 1)
                    fun τ' hτ' =>
                      (Graham.FourierDecay.circleMultiplier_norm_le
                        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD.le) (freqNorm_nonneg L k)) (abs_nonneg _))).trans
                        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
                          (Real.sqrt_le_sqrt (by linarith [hsin_lb τ hτ τ' hτ'])))
            _ = 10 * ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, 1 / Real.sqrt (1 + (z / 2) * |τ - τ'|) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun τ _ => ?_
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun τ' _ => by ring
        have hdbl := double_integral_inv_sqrt_abs_sub (α := z / 2) (a := -1) (b := 1) (by positivity) (by norm_num)
        have hsq : Real.sqrt (1 + z / 2 * (1 - -1)) ≤ 2 * Real.sqrt z := by
          have h1 : 1 + z / 2 * (1 - -1) ≤ 4 * z := by linarith
          calc Real.sqrt (1 + z / 2 * (1 - -1)) ≤ Real.sqrt (4 * z) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (2 ^ 2) * Real.sqrt z := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
            _ = 2 * Real.sqrt z := by rw [Real.sqrt_sq (by norm_num)]
        have hfinal : (1 / 4) * (10 * ((1 - -1) * (4 * Real.sqrt (1 + z / 2 * (1 - -1)) / (z / 2)))) ≤
            80 * (1 / Real.sqrt z) := by
          have hrew : (1 / 4) * (10 * ((1 - -1) * (4 * Real.sqrt (1 + z / 2 * (1 - -1)) / (z / 2)))) =
              40 * Real.sqrt (1 + z / 2 * (1 - -1)) / z := by ring
          rw [hrew]
          calc 40 * Real.sqrt (1 + z / 2 * (1 - -1)) / z
              ≤ 40 * (2 * Real.sqrt z) / z :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hz_pos.le
            _ = 80 * (1 / Real.sqrt z) := by
                have hsz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz_pos.le
                field_simp [(Real.sqrt_pos.mpr hz_pos).ne', hz_pos.ne']
                nlinarith [hsz]
        calc (1 / 4) * ‖∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1,
                Graham.FourierDecay.circleMultiplier (2 * D * freqNorm L k * |Real.sin (r * (τ - τ') / 2)|)‖
            ≤ (1 / 4) * (10 * ∫ τ in (-1 : ℝ)..1, ∫ τ' in (-1 : ℝ)..1, 1 / Real.sqrt (1 + (z / 2) * |τ - τ'|)) :=
              mul_le_mul_of_nonneg_left hbd_int (by norm_num)
          _ ≤ (1 / 4) * (10 * ((1 - -1) * (4 * Real.sqrt (1 + z / 2 * (1 - -1)) / (z / 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdbl (by norm_num)) (by norm_num)
          _ ≤ 80 * (1 / Real.sqrt z) := hfinal
      calc (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 *
              ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2)
          ≤ 1 * (80 * (1 / Real.sqrt z)) :=
            mul_le_mul hdiff1 hJ_avg (mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)) zero_le_one
        _ = 80 * (1 / Real.sqrt z) := one_mul _
  -- Combine `hswap_tsum` and `hfreq_bd`.
  change (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ x : T2, A θ x ^ 2) ≤
    80 * specU L D r f
  rw [hswap_tsum]
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
        Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 *
        ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2)) * energy f k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _))) (sq_nonneg _))
      (fun k => by
        have := mul_le_mul_of_nonneg_right (hfreq_bd k) (sq_nonneg (‖fCoeff f k‖))
        simpa [energy, mul_assoc] using this)
      ((summable_specU L D r (memLp_of_Icc hf hf01)).mul_left 80)
  calc ∑' k : Fin 2 → ℤ,
          ((Graham.FourierDecay.gaussM (s * D * freqNorm L k) -
            Graham.FourierDecay.gaussM (r * D * freqNorm L k)) ^ 2 *
            ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J k θ‖ ^ 2)) * energy f k
      ≤ ∑' k : Fin 2 → ℤ, 80 * (Graham.FourierDecay.weightW (r * D * freqNorm L k) * energy f k) :=
        hsum_lhs.tsum_le_tsum (fun k => by
          have := mul_le_mul_of_nonneg_right (hfreq_bd k) (sq_nonneg (‖fCoeff f k‖))
          simpa [energy, mul_assoc] using this)
          ((summable_specU L D r (memLp_of_Icc hf hf01)).mul_left 80)
    _ = 80 * specU L D r f := tsum_mul_left

/-- disk-average difference `L²` bound controlled by `specU L 1 r f`. -/
theorem disk_avg_diff_L2_le_U {L r s : ℝ} (hL : 0 < L) (hs : 0 < s) (hsr : s ≤ r)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ x : T2, (torusDiskAvg L r (fun y => gaussAvg L s f y - gaussAvg L r f y) x) ^ 2 ≤
      400 * specU L 1 r f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hsplit : ∀ x : T2,
      torusDiskAvg L r (fun y => gaussAvg L s f y - gaussAvg L r f y) x =
        torusDiskAvg L r (gaussAvg L s f) x - torusDiskAvg L r (gaussAvg L r f) x := fun x => by
    unfold torusDiskAvg
    rw [← mul_sub]
    congr 1
    exact integral_sub
      (integrableOn_ball_shiftL (gaussAvg_measurable hf) (gaussAvg_mem_Icc hs hf hf01) x)
      (integrableOn_ball_shiftL (gaussAvg_measurable hf) (gaussAvg_mem_Icc hr hf hf01) x)
  simp_rw [hsplit]
  have hds : MemLp (torusDiskAvg L r (gaussAvg L s f)) 2 volume :=
    memLp_of_Icc (torusDiskAvg_measurable (gaussAvg_measurable hf))
      (torusDiskAvg_mem_Icc hr (gaussAvg_measurable hf) (gaussAvg_mem_Icc hs hf hf01))
  have hdr : MemLp (torusDiskAvg L r (gaussAvg L r f)) 2 volume :=
    memLp_of_Icc (torusDiskAvg_measurable (gaussAvg_measurable hf))
      (torusDiskAvg_mem_Icc hr (gaussAvg_measurable hf) (gaussAvg_mem_Icc hr hf hf01))
  have hsub_mem : MemLp (fun x => torusDiskAvg L r (gaussAvg L s f) x -
      torusDiskAvg L r (gaussAvg L r f) x) 2 volume := hds.sub hdr
  rw [← tsum_energy_eq hsub_mem]
  have hpt : ∀ k : Fin 2 → ℤ,
      energy (fun x => torusDiskAvg L r (gaussAvg L s f) x - torusDiskAvg L r (gaussAvg L r f) x) k ≤
        400 * (Graham.FourierDecay.weightW (r * 1 * freqNorm L k) * energy f k) := by
    intro k
    have heq : energy (fun x => torusDiskAvg L r (gaussAvg L s f) x - torusDiskAvg L r (gaussAvg L r f) x) k =
        (diskMultiplier (r * freqNorm L k) *
          (Graham.FourierDecay.gaussM (s * freqNorm L k) -
           Graham.FourierDecay.gaussM (r * freqNorm L k))) ^ 2 * energy f k := by
      unfold energy
      rw [fCoeff_sub (hds.integrable one_le_two) (hdr.integrable one_le_two),
        mFourierCoeff_torusDiskAvg hr (gaussAvg_measurable hf) (gaussAvg_mem_Icc hs hf hf01) k,
        mFourierCoeff_torusDiskAvg hr (gaussAvg_measurable hf) (gaussAvg_mem_Icc hr hf hf01) k,
        mFourierCoeff_gaussAvg hs hf hf01 k, mFourierCoeff_gaussAvg hr hf hf01 k,
        ← mul_assoc, ← mul_assoc, ← sub_mul, ← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    rw [heq, mul_one]
    by_cases hk : k = 0
    · subst hk; simp [freqNorm_zero, Graham.FourierDecay.weightW]
    set z : ℝ := r * freqNorm L k
    set w : ℝ := s * freqNorm L k
    have hz_pos : 0 < z := mul_pos hr (freqNorm_pos_of_ne_zero hL hk)
    have hw_nn : 0 ≤ w := mul_nonneg hs.le (freqNorm_nonneg L k)
    have hwz : w ≤ z := mul_le_mul_of_nonneg_right hsr (freqNorm_nonneg L k)
    have hfac : (diskMultiplier z * (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z)) ^ 2 ≤
        400 * Graham.FourierDecay.weightW z := by
      rcases le_total z 1 with hz1 | hz1
      · have hW_eq : Graham.FourierDecay.weightW z = z := by
          unfold Graham.FourierDecay.weightW
          rw [ite_eq_right (not_le.mpr hz_pos), min_eq_left]
          have h1 : (1 : ℝ) ≤ z ^ (-(1 : ℝ) / 2) := by
            rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hz_pos _)).mpr
              (Real.rpow_le_one hz_pos.le hz1 (by norm_num))
          linarith
        rw [hW_eq, mul_pow]
        have hd1 : diskMultiplier z ^ 2 ≤ 1 := by
          rw [← sq_abs]
          calc |diskMultiplier z| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_diskMultiplier_le_one z) 2
            _ = 1 := one_pow 2
        have hdiff : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤ z := by
          unfold Graham.FourierDecay.gaussM
          have h1 : Real.exp (-(z ^ 2)) ≤ Real.exp (-(w ^ 2)) := Real.exp_le_exp.mpr (by nlinarith)
          have h2 : Real.exp (-(w ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          have h3 : 1 - z ^ 2 ≤ Real.exp (-(z ^ 2)) := by
            have := Real.add_one_le_exp (-(z ^ 2)); linarith
          have h4 : 0 ≤ Real.exp (-(w ^ 2)) - Real.exp (-(z ^ 2)) := sub_nonneg.mpr h1
          have h5 : Real.exp (-(w ^ 2)) - Real.exp (-(z ^ 2)) ≤ z ^ 2 := by linarith
          have h6 : z ^ 2 ≤ z := by nlinarith
          nlinarith
        calc diskMultiplier z ^ 2 * (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2
            ≤ 1 * z := mul_le_mul hd1 hdiff (sq_nonneg _) zero_le_one
          _ ≤ 400 * z := by linarith
      · have hW_eq : Graham.FourierDecay.weightW z = 1 / Real.sqrt z := by
          unfold Graham.FourierDecay.weightW
          rw [ite_eq_right (not_le.mpr hz_pos), min_eq_right]
          · rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz_pos.le,
              ← Real.sqrt_eq_rpow, one_div]
          · have hle1 : z ^ (-(1 : ℝ) / 2) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
            linarith
        rw [hW_eq, mul_pow]
        have hd_bd : diskMultiplier z ^ 2 ≤ 400 / Real.sqrt z := by
          have h1 := abs_diskMultiplier_le hz_pos.le
          have h2 : diskMultiplier z ^ 2 ≤ (20 / Real.sqrt (1 + z)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [div_pow, Real.sq_sqrt (by linarith)] at h2
          have h3 : 20 ^ 2 / (1 + z) ≤ 400 / Real.sqrt z := by
            have hsz : Real.sqrt z ≤ 1 + z := by
              have hsz1 : Real.sqrt z ≤ z := by rw [Real.sqrt_le_left hz_pos.le]; nlinarith
              linarith
            have h400 : (20 : ℝ) ^ 2 = 400 := by norm_num
            rw [h400]
            exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hz_pos) hsz
          exact h2.trans h3
        have hdiff1 : (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2 ≤ 1 := by
          have h1 : 0 < Graham.FourierDecay.gaussM w := Real.exp_pos _
          have h2 : Graham.FourierDecay.gaussM w ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          have h3 : 0 < Graham.FourierDecay.gaussM z := Real.exp_pos _
          have h4 : Graham.FourierDecay.gaussM z ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          nlinarith
        calc diskMultiplier z ^ 2 * (Graham.FourierDecay.gaussM w - Graham.FourierDecay.gaussM z) ^ 2
            ≤ (400 / Real.sqrt z) * 1 := mul_le_mul hd_bd hdiff1 (sq_nonneg _) (by positivity)
          _ = 400 * (1 / Real.sqrt z) := by ring
    have := mul_le_mul_of_nonneg_right hfac (sq_nonneg (‖fCoeff f k‖))
    simpa [energy, mul_assoc] using this
  calc ∑' k, energy (fun x => torusDiskAvg L r (gaussAvg L s f) x - torusDiskAvg L r (gaussAvg L r f) x) k
      ≤ ∑' k, 400 * (Graham.FourierDecay.weightW (r * 1 * freqNorm L k) * energy f k) :=
        (summable_energy hsub_mem).tsum_le_tsum hpt
          ((summable_specU L 1 r (memLp_of_Icc hf hf01)).mul_left 400)
    _ = 400 * specU L 1 r f := tsum_mul_left

/-! ### 5. Simultaneous shift selection on `T2` (`exists_torus_shift_U_E`) -/

/-- Discrete spectral energy measure on `[0, ∞)` associated to `f : T2 → ℝ` at scale `D`. -/
noncomputable def spectralMeasure (L D : ℝ) (f : T2 → ℝ) : Measure ℝ :=
  Measure.sum fun k : Fin 2 → ℤ => ENNReal.ofReal (energy f k) • Measure.dirac (D * freqNorm L k)

private lemma spectralMeasure_univ_le_one {L D : ℝ} {f : T2 → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    spectralMeasure L D f Set.univ ≤ 1 := by
  unfold spectralMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => energy_nonneg f k) (summable_energy (memLp_of_Icc hf hf01)),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (tsum_energy_le_one hf hf01)

private lemma spectralMeasure_Iio_zero {L D : ℝ} (hD : 0 ≤ D) (f : T2 → ℝ) :
    spectralMeasure L D f (Set.Iio 0) = 0 := by
  unfold spectralMeasure
  rw [Measure.sum_apply _ measurableSet_Iio]
  refine ENNReal.tsum_eq_zero.mpr fun k => ?_
  have hnot : D * freqNorm L k ∉ Set.Iio (0 : ℝ) :=
    not_lt.mpr (mul_nonneg hD (freqNorm_nonneg L k))
  simp [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem hnot]

private lemma integral_spectralMeasure (L D : ℝ) (f : T2 → ℝ) (g : ℝ → ℝ) :
    ∫ ρ, g ρ ∂(spectralMeasure L D f) = ∑' k : Fin 2 → ℤ, g (D * freqNorm L k) * energy f k := by
  unfold spectralMeasure
  rw [MeasureTheory.integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  congr 1; ext k
  rw [smul_eq_mul, ENNReal.toReal_ofReal (energy_nonneg f k), mul_comm]

/-- On `T2`: for any `H ≥ 2`, `R > 0`, and three measurable
functions `f₁, f₂, f₃ : T2 → [0, 1]`, there exists a single shift `θ ∈ [0, 1]` making both
infinite series `∑' j, U_{j+1}(θ) ≤ 9 / log (H^(1/20))` and `∑' j, E_j(θ) ≤ 249` converge
with uniform bounds. -/
theorem exists_torus_shift_U_E {L H R : ℝ} (hH : 2 ≤ H) (hR : 0 < R)
    {f₁ f₂ f₃ : T2 → ℝ}
    (hf₁ : Measurable f₁) (hf₁01 : ∀ x, f₁ x ∈ Set.Icc 0 1)
    (hf₂ : Measurable f₂) (hf₂01 : ∀ x, f₂ x ∈ Set.Icc 0 1)
    (hf₃ : Measurable f₃) (hf₃01 : ∀ x, f₃ x ∈ Set.Icc 0 1) :
    let Q := H ^ ((1 : ℝ) / 20)
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let r := Graham.TriangleMotion.rScale R Q θ
      Summable (fun j : ℕ => specU L 1 (r (j + 1)) f₁ + specU L 1 (r (j + 1)) f₂ +
        specU L H (r (j + 1)) f₃) ∧
      Summable (fun j : ℕ => specE L 1 H (r j) (r (j + 1)) f₁ + specE L 1 H (r j) (r (j + 1)) f₂ +
        specE L H H (r j) (r (j + 1)) f₃) ∧
      (∑' j : ℕ, (specU L 1 (r (j + 1)) f₁ + specU L 1 (r (j + 1)) f₂ +
        specU L H (r (j + 1)) f₃)) ≤ 9 / Real.log Q ∧
      (∑' j : ℕ, (specE L 1 H (r j) (r (j + 1)) f₁ + specE L 1 H (r j) (r (j + 1)) f₂ +
        specE L H H (r j) (r (j + 1)) f₃)) ≤ 249 := by
  intro Q
  have hHpos : 0 < H := by linarith
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hHpos _
  let μ₁ : Measure ℝ := spectralMeasure L 1 f₁
  let μ₂ : Measure ℝ := spectralMeasure L 1 f₂
  let μ₃ : Measure ℝ := spectralMeasure L H f₃
  let μ : Measure ℝ := μ₁ + μ₂ + μ₃
  have hμ₁_le : μ₁ Set.univ ≤ 1 := spectralMeasure_univ_le_one hf₁ hf₁01
  have hμ₂_le : μ₂ Set.univ ≤ 1 := spectralMeasure_univ_le_one hf₂ hf₂01
  have hμ₃_le : μ₃ Set.univ ≤ 1 := spectralMeasure_univ_le_one hf₃ hf₃01
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨hμ₁_le.trans_lt ENNReal.one_lt_top⟩
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨hμ₂_le.trans_lt ENNReal.one_lt_top⟩
  have hμ₃_fin : IsFiniteMeasure μ₃ := ⟨hμ₃_le.trans_lt ENNReal.one_lt_top⟩
  have hμ_fin : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hμ_mass : (μ Set.univ).toReal ≤ 3 := by
    have hle : μ Set.univ ≤ 3 := by
      dsimp only [μ]
      simp only [Measure.coe_add, Pi.add_apply]
      calc μ₁ Set.univ + μ₂ Set.univ + μ₃ Set.univ ≤ 1 + 1 + 1 := add_le_add (add_le_add hμ₁_le hμ₂_le) hμ₃_le
        _ = 3 := by norm_num
    calc (μ Set.univ).toReal ≤ (3 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hle
      _ = 3 := by norm_num
  have hμ_supp : μ (Set.Iio 0) = 0 := by
    dsimp only [μ, μ₁, μ₂, μ₃]
    simp only [Measure.coe_add, Pi.add_apply,
      spectralMeasure_Iio_zero zero_le_one, spectralMeasure_Iio_zero hHpos.le, add_zero]
  -- Continuity of `weightW` for bounded integrability and compactness limit.
  have hW_cont : Continuous (fun z : ℝ => Graham.FourierDecay.weightW z) := by
    unfold Graham.FourierDecay.weightW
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
  -- Identify `∫ ... ∂μ` with the sum of `specU` / `specE` for `f₁, f₂, f₃`.
  have hint_U_eq : ∀ (θ : ℝ) (j : ℕ),
      ∫ ρ, Graham.FourierDecay.weightW (Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ∂μ =
        specU L 1 (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₁ +
        specU L 1 (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₂ +
        specU L H (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₃ := by
    intro θ j
    have hint_m : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        Integrable (fun ρ => Graham.FourierDecay.weightW (Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ)) ν := by
      intro ν _
      exact ⟨(hW_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ρ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (weightW_nonneg _)]; exact weightW_le_one _)⟩
    dsimp only [μ]
    rw [integral_add_measure ((hint_m μ₁).add_measure (hint_m μ₂)) (hint_m μ₃),
      integral_add_measure (hint_m μ₁) (hint_m μ₂)]
    dsimp only [μ₁, μ₂, μ₃]
    rw [integral_spectralMeasure, integral_spectralMeasure, integral_spectralMeasure]
    unfold specU
    simp only [mul_assoc]
  have hint_E_eq : ∀ (θ : ℝ) (j : ℕ),
      ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ =
        specE L 1 H (Graham.TriangleMotion.rScale R Q θ j) (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₁ +
        specE L 1 H (Graham.TriangleMotion.rScale R Q θ j) (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₂ +
        specE L H H (Graham.TriangleMotion.rScale R Q θ j) (Graham.TriangleMotion.rScale R Q θ (j + 1)) f₃ := by
    intro θ j
    have hint_m : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        Integrable (fun ρ => min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2))) ν := by
      intro ν _
      refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ρ => ?_)⟩
      have hnn : 0 ≤ min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) :=
        mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (mul_le_mul (min_le_left _ _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
        (Real.exp_pos _).le zero_le_one).trans (by norm_num)
    dsimp only [μ]
    rw [integral_add_measure ((hint_m μ₁).add_measure (hint_m μ₂)) (hint_m μ₃),
      integral_add_measure (hint_m μ₁) (hint_m μ₂)]
    dsimp only [μ₁, μ₂, μ₃]
    rw [integral_spectralMeasure, integral_spectralMeasure, integral_spectralMeasure]
    unfold specE Graham.FourierDecay.gaussM
    simp only [mul_assoc]
  -- For each `N : ℕ`, `TriangleMotion.exists_shift_U_and_E_bounds` gives `θ_N ∈ [0, 1]`.
  have hfin : ∀ N : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (∑ j ∈ Finset.range N, ∫ ρ, Graham.FourierDecay.weightW
        (Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ∂μ) ≤ 9 / Real.log Q ∧
      (∑ j ∈ Finset.range N, ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
        Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ) ≤ 249 := fun N =>
    Graham.TriangleMotion.exists_shift_U_and_E_bounds μ hμ_mass hμ_supp hH hR N
  choose θseq hθmem hθU hθE using hfin
  -- By compactness of `[0, 1]`, extract a convergent subsequence `θseq ∘ φ → θ₀ ∈ [0, 1]`.
  obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hθmem
  -- Continuity of each summand in `θ`.
  have hcont_U : ∀ j : ℕ, Continuous (fun θ : ℝ =>
      ∫ ρ, Graham.FourierDecay.weightW (Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ∂μ) := by
    intro j
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun θ => (hW_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (fun θ => Eventually.of_forall fun ρ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weightW_nonneg _)]; exact weightW_le_one _)
      (integrable_const 1)
      (Eventually.of_forall fun ρ => ?_)
    refine hW_cont.comp (Continuous.mul ?_ continuous_const)
    unfold Graham.TriangleMotion.rScale
    exact continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
      (fun _ => Or.inl hQpos.ne'))
  have hcont_E : ∀ j : ℕ, Continuous (fun θ : ℝ =>
      ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
        Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ) := by
    intro j
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun θ => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun θ => Eventually.of_forall fun ρ => by
        have hnn : 0 ≤ min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
            Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) :=
          mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact (mul_le_mul (min_le_left _ _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
          (Real.exp_pos _).le zero_le_one).trans (by norm_num))
      (integrable_const 1)
      (Eventually.of_forall fun ρ => ?_)
    have hcont_r : ∀ m : ℕ, Continuous (fun θ : ℝ => Graham.TriangleMotion.rScale R Q θ m) := fun m => by
      cases m with
      | zero => exact continuous_const
      | succ m' =>
        unfold Graham.TriangleMotion.rScale
        exact continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ => Or.inl hQpos.ne'))
    exact (continuous_const.min (((continuous_const.mul (hcont_r j)).mul continuous_const).pow 2)).mul
      (Real.continuous_exp.comp ((((hcont_r (j + 1)).mul continuous_const).pow 2).neg))
  -- For every fixed `M : ℕ`, pass the partial sum bound to `θ₀` along `φ n` (`φ n ≥ M`).
  have hM_U : ∀ M : ℕ,
      (∑ j ∈ Finset.range M,
        (specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
         specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
         specU L H (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃)) ≤ 9 / Real.log Q := by
    intro M
    simp_rw [← hint_U_eq θ₀]
    have hcont_sum : Continuous (fun θ : ℝ =>
        ∑ j ∈ Finset.range M, ∫ ρ, Graham.FourierDecay.weightW
          (Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ∂μ) :=
      continuous_finsetSum _ fun j _ => hcont_U j
    refine le_of_tendsto (hcont_sum.continuousAt.tendsto.comp hφ_lim) ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    have hMle : M ≤ φ n := hn.trans (hφ_mono.id_le n)
    calc ∑ j ∈ Finset.range M, ∫ ρ, Graham.FourierDecay.weightW
            (Graham.TriangleMotion.rScale R Q (θseq (φ n)) (j + 1) * ρ) ∂μ
        ≤ ∑ j ∈ Finset.range (φ n), ∫ ρ, Graham.FourierDecay.weightW
            (Graham.TriangleMotion.rScale R Q (θseq (φ n)) (j + 1) * ρ) ∂μ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMle) fun j _ _ =>
            integral_nonneg fun _ => weightW_nonneg _
      _ ≤ 9 / Real.log Q := hθU (φ n)
  have hM_E : ∀ M : ℕ,
      (∑ j ∈ Finset.range M,
        (specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
         specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
         specE L H H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃)) ≤ 249 := by
    intro M
    simp_rw [← hint_E_eq θ₀]
    have hcont_sum : Continuous (fun θ : ℝ =>
        ∑ j ∈ Finset.range M, ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q θ j * ρ) ^ 2) *
          Real.exp (-((Graham.TriangleMotion.rScale R Q θ (j + 1) * ρ) ^ 2)) ∂μ) :=
      continuous_finsetSum _ fun j _ => hcont_E j
    refine le_of_tendsto (hcont_sum.continuousAt.tendsto.comp hφ_lim) ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    have hMle : M ≤ φ n := hn.trans (hφ_mono.id_le n)
    calc ∑ j ∈ Finset.range M, ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q (θseq (φ n)) j * ρ) ^ 2) *
            Real.exp (-((Graham.TriangleMotion.rScale R Q (θseq (φ n)) (j + 1) * ρ) ^ 2)) ∂μ
        ≤ ∑ j ∈ Finset.range (φ n), ∫ ρ, min 1 ((H ^ 2 * Graham.TriangleMotion.rScale R Q (θseq (φ n)) j * ρ) ^ 2) *
            Real.exp (-((Graham.TriangleMotion.rScale R Q (θseq (φ n)) (j + 1) * ρ) ^ 2)) ∂μ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMle) fun j _ _ =>
            integral_nonneg fun _ => mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.exp_pos _).le
      _ ≤ 249 := hθE (φ n)
  have hnn_U : ∀ j : ℕ, 0 ≤ specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
      specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
      specU L H (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃ := fun _ =>
    add_nonneg (add_nonneg (specU_nonneg _ _ _ _) (specU_nonneg _ _ _ _)) (specU_nonneg _ _ _ _)
  have hnn_E : ∀ j : ℕ, 0 ≤ specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
      specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
      specE L H H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃ := fun _ =>
    add_nonneg (add_nonneg (specE_nonneg _ _ _ _ _ _) (specE_nonneg _ _ _ _ _ _)) (specE_nonneg _ _ _ _ _ _)
  have hsum_U : Summable (fun j : ℕ =>
      specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
      specU L 1 (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
      specU L H (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃) :=
    summable_of_sum_range_le hnn_U hM_U
  have hsum_E : Summable (fun j : ℕ =>
      specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₁ +
      specE L 1 H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₂ +
      specE L H H (Graham.TriangleMotion.rScale R Q θ₀ j) (Graham.TriangleMotion.rScale R Q θ₀ (j + 1)) f₃) :=
    summable_of_sum_range_le hnn_E hM_E
  refine ⟨θ₀, hθ₀_mem, hsum_U, hsum_E, ?_, ?_⟩
  · exact hsum_U.tsum_le_of_sum_range_le hM_U
  · exact hsum_E.tsum_le_of_sum_range_le hM_E

#print axioms integral_gaussKernel
#print axioms gaussAvg_mem_Icc
#print axioms gaussAvg_measurable
#print axioms gaussAvg_continuous
#print axioms hasDerivAt_gaussAvg_shiftL
#print axioms mFourierCoeff_gaussAvg
#print axioms gaussAvg_L2_tendsto
#print axioms torusDiskAvg_mem_Icc
#print axioms torusDiskAvg_measurable
#print axioms mFourierCoeff_torusDiskAvg
#print axioms abs_diskMultiplier_sub_one_le
#print axioms abs_diskMultiplier_le
#print axioms torusDiskAvg_sub_gaussAvg_L2_le
#print axioms gaussAvg_shift_L2_le_U
#print axioms gaussAvg_shift_L2_le_E
#print axioms gaussAvg_diff_L2_le_E
#print axioms gaussAvg_dirDeriv_L2_le
#print axioms coarse_inv_grad_pairing
#print axioms interval_test_L2_le_U
#print axioms interval_test_L2_le_U_shifted
#print axioms arc_avg_diff_L2_le_U
#print axioms disk_avg_diff_L2_le_U
#print axioms exists_torus_shift_U_E

end Graham.TorusFourier

