import DiskAvg
import FourierDecay
import GapSelection
import MeasureBridge
import PathLimit
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Part II: Periodization, Bounded-Density Transport, and Bad-Set Plancherel Bound

Formalizes Appendix B:

1. **Planar-to-torus map and periodization** (`toTorus`, `fromTorus`, `periodize`):
   - `fromTorus_toTorus`, `periodize_mem_Icc`, `periodize_measurable`,
   - `integral_T2_eq_integral_box`: `∫ x : T2, g x = (1 / L^2) * ∫ z in box L, g (toTorus L z)`,
   - `torusDiskAvg_periodize_eq_diskAvg`: exact agreement of `torusDiskAvg` with `diskAvg` inside `B(0, R - r)`,
   - `phi_periodize_integral_eq`: torus `Φ`-integral of periodized functions bounded by `(1 / L^2)` times the planar `B(0, R)` integral,
   - `local_phi_le_torus_phi`: local planar smoothed `Φ`-average on `B(0, R_in)` bounded by `(L^2 / (π R_in^2))` times the torus smoothed `Φ`-integral,
   - `phi_colorInd_integral_eq_zero` & `phi_periodize_colorInd_integral_eq_zero`: null monochromatic placements imply zero planar and torus `Φ`-integrals.
2. **Exact-measure subset lemma** (`exists_subset_ball_measure_eq`):
   every measurable `S ⊆ B(0, R)` contains a measurable subset `S'` of any prescribed measure `0 < m ≤ MeasureTheory.volume.real S`.
3. **Covering `B(0, N H)` by `H`-disks** (`volume_bad_ball_mul_le`, `volume_bad_ball10_le`):
   if every `H`-disk has bad measure `≤ η π H²`, then `B(0, 10 H)` has bad measure `≤ 500 η π H²`.
4. **Bad-set Plancherel bound** (`bad_set_circle_step_bound`, lines 745–764):
   uniform `C_bad * η^(1/5)` bound for the circle-step average from a root set of measure `(η/3) π H²` into a globally `η`-sparse bad set `B_set`, proved via Parseval on `T2` with period `100 H`, `circleMultiplier_norm_le`, `plancherel_cutoff_bound`, and `bad_set_eta_exponent`.
5. **Torus smoothing interface & local smoothing corollary** (`TorusSmoothingProp`, `bounded_density_transport`, `local_smoothing_of_torus`, `local_smoothing_of_torus_zero`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ComplexConjugate ENNReal Interval

namespace Graham.Periodization

open Graham.PathLimit (Phi Phi_continuous Phi_nonneg Phi_eq_zero_iff Phi_indicators)
open Graham.DiskAvg (diskAvg colorInd colorInd_measurable colorInd_mem_Icc
  volume_ball_complex_toReal volume_ball_complex_eq_ofReal integrableOn_ball_of_bounded
  diskAvg_measurable diskAvg_mem_Icc)
open Graham.FourierDecay (circleMultiplier circleMultiplier_norm_le
  plancherel_cutoff_bound bad_set_eta_exponent)

/-! ### Measure instances on `UnitAddCircle` and `T2` (matching `AddCircleMulti`) -/

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (MeasureTheory.volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Core torus definitions (matching `TorusFourier`) -/

abbrev T2 : Type := UnitAddTorus (Fin 2)

def shiftL (L : ℝ) (v : ℂ) (x : T2) : T2 :=
  fun i => x i + (if i = 0 then (v.re / L : ℝ) else (v.im / L : ℝ) : AddCircle (1 : ℝ))

def freqVec (L : ℝ) (k : Fin 2 → ℤ) : ℂ :=
  ⟨(2 * Real.pi / L) * (k 0 : ℝ), (2 * Real.pi / L) * (k 1 : ℝ)⟩

noncomputable def freqNorm (L : ℝ) (k : Fin 2 → ℤ) : ℝ := ‖freqVec L k‖

noncomputable def torusDiskAvg (L r : ℝ) (f : T2 → ℝ) (x : T2) : ℝ :=
  (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x)

/-! ### 1. Planar-to-torus map, periodization, and integral bridges -/

/-- Projection `ℂ → T2` modulo the square lattice `L ℤ²`. -/
def toTorus (L : ℝ) (z : ℂ) : T2 :=
  fun i => if i = 0 then ((z.re / L : ℝ) : AddCircle (1 : ℝ)) else ((z.im / L : ℝ) : AddCircle (1 : ℝ))

/-- Fundamental-domain representative `T2 → (-L/2, L/2] × (-L/2, L/2] ⊆ ℂ`. -/
noncomputable def fromTorus (L : ℝ) (x : T2) : ℂ :=
  ⟨L * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x 0)).1,
   L * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x 1)).1⟩

/-- Truncated periodization of `f : ℂ → ℝ` from `B(0, R)` onto `T2` of side length `L`. -/
noncomputable def periodize (L : ℝ) (R : ℝ) (f : ℂ → ℝ) (x : T2) : ℝ :=
  if fromTorus L x ∈ Metric.ball (0 : ℂ) R then f (fromTorus L x) else 0

/-- The centred fundamental square `(-L/2, L/2] × (-L/2, L/2]` in `ℂ`. -/
def box (L : ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)}

lemma measurableSet_box (L : ℝ) : MeasurableSet (box L) :=
  (measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioc.preimage Complex.continuous_im.measurable)

lemma shiftL_eq_add_toTorus (L : ℝ) (v : ℂ) (x : T2) :
    shiftL L v x = x + toTorus L v := by
  ext i
  simp [shiftL, toTorus]

lemma shiftL_toTorus (L : ℝ) (w z : ℂ) :
    shiftL L w (toTorus L z) = toTorus L (z + w) := by
  ext i
  fin_cases i
  · simp [shiftL, toTorus, add_div, QuotientAddGroup.mk_add]
  · simp [shiftL, toTorus, add_div, QuotientAddGroup.mk_add]

lemma toTorus_add (L : ℝ) (z w : ℂ) :
    toTorus L (z + w) = toTorus L z + toTorus L w := by
  rw [← shiftL_toTorus, shiftL_eq_add_toTorus]

lemma measurable_toTorus (L : ℝ) : Measurable (toTorus L) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · change Measurable (fun c : ℂ => ((c.re / L : ℝ) : AddCircle (1 : ℝ)))
    exact AddCircle.measurable_mk'.comp (Complex.continuous_re.measurable.div_const L)
  · change Measurable (fun c : ℂ => ((c.im / L : ℝ) : AddCircle (1 : ℝ)))
    exact AddCircle.measurable_mk'.comp (Complex.continuous_im.measurable.div_const L)

lemma measurable_shiftL_right (L : ℝ) (v : ℂ) : Measurable (shiftL L v) := by
  have heq : shiftL L v = fun x : T2 => x + toTorus L v := funext (shiftL_eq_add_toTorus L v)
  rw [heq]
  exact measurable_id.add measurable_const

lemma measurable_shiftL_prod (L : ℝ) : Measurable (fun p : ℂ × T2 => shiftL L p.1 p.2) := by
  have heq : (fun p : ℂ × T2 => shiftL L p.1 p.2) = fun p : ℂ × T2 => p.2 + toTorus L p.1 := by
    ext ⟨v, x⟩ i; exact congrFun (shiftL_eq_add_toTorus L v x) i
  rw [heq]
  exact measurable_snd.add ((measurable_toTorus L).comp measurable_fst)

lemma measurable_fromTorus (L : ℝ) : Measurable (fromTorus L) := by
  have hcoord : ∀ i : Fin 2,
      Measurable (fun x : T2 => L * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x i)).1) := by
    intro i
    have hm : Measurable (fun y : UnitAddCircle => (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ)) y).1) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable
    exact measurable_const.mul (hm.comp (measurable_pi_apply i))
  have heq : fromTorus L = fun x =>
      Complex.measurableEquivRealProd.symm
        (L * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x 0)).1,
         L * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x 1)).1) := rfl
  rw [heq]
  exact Complex.measurableEquivRealProd.symm.measurable.comp ((hcoord 0).prodMk (hcoord 1))

lemma fromTorus_toTorus_of_mem_box {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ box L) :
    fromTorus L (toTorus L z) = z := by
  have hre : z.re / L ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    constructor
    · rw [lt_div_iff₀ hL]; linarith [hz.1.1]
    · rw [div_le_iff₀ hL]; linarith [hz.1.2]
  have him : z.im / L ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    constructor
    · rw [lt_div_iff₀ hL]; linarith [hz.2.1]
    · rw [div_le_iff₀ hL]; linarith [hz.2.2]
  apply Complex.ext
  · simp only [fromTorus, toTorus, ite_true]
    rw [AddCircle.equivIoc_coe_eq hre]
    exact mul_div_cancel₀ z.re hL.ne'
  · simp only [fromTorus, toTorus, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [AddCircle.equivIoc_coe_eq him]
    exact mul_div_cancel₀ z.im hL.ne'

theorem fromTorus_toTorus {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hre : |z.re| < L / 2) (him : |z.im| < L / 2) :
    fromTorus L (toTorus L z) = z := by
  apply fromTorus_toTorus_of_mem_box hL
  rw [abs_lt] at hre him
  exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩

lemma ball_subset_box {L R : ℝ} (hRL : R < L / 2) : Metric.ball (0 : ℂ) R ⊆ box L := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : |z.re| < L / 2 := (Complex.abs_re_le_norm z).trans_lt (hz.trans hRL)
  have him : |z.im| < L / 2 := (Complex.abs_im_le_norm z).trans_lt (hz.trans hRL)
  rw [abs_lt] at hre him
  exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩

theorem periodize_mem_Icc {L R : ℝ} {f : ℂ → ℝ} (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (x : T2) :
    periodize L R f x ∈ Icc (0 : ℝ) 1 := by
  unfold periodize
  split_ifs
  · exact hf _
  · exact ⟨le_rfl, zero_le_one⟩

theorem periodize_measurable {L R : ℝ} {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (periodize L R f) := by
  unfold periodize
  exact Measurable.ite (measurableSet_ball.preimage (measurable_fromTorus L))
    (hf.comp (measurable_fromTorus L)) measurable_const

lemma periodize_toTorus_of_mem_ball {L R : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (f : ℂ → ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    periodize L R f (toTorus L z) = f z := by
  unfold periodize
  rw [fromTorus_toTorus_of_mem_box hL (ball_subset_box hRL hz)]
  simp [hz]

lemma periodize_toTorus_of_not_mem_ball {L R : ℝ} (hL : 0 < L)
    (f : ℂ → ℝ) {z : ℂ} (hzb : z ∈ box L) (hz : z ∉ Metric.ball (0 : ℂ) R) :
    periodize L R f (toTorus L z) = 0 := by
  unfold periodize
  rw [fromTorus_toTorus_of_mem_box hL hzb]
  simp [hz]

lemma periodize_toTorus_le {L R : ℝ} (hL : 0 < L) {f : ℂ → ℝ} (hf : ∀ w, 0 ≤ f w)
    {z : ℂ} (hzb : z ∈ box L) :
    periodize L R f (toTorus L z) ≤ f z := by
  unfold periodize
  rw [fromTorus_toTorus_of_mem_box hL hzb]
  split_ifs
  · exact le_rfl
  · exact hf z

/-- Fundamental box change of variables on `T2`:
`∫ x : T2, g x = (1 / L^2) * ∫ z in box L, g (toTorus L z)`. -/
theorem integral_T2_eq_integral_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (g : T2 → E) :
    ∫ x : T2, g x =
      (1 / L ^ 2) • ∫ z in {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)},
        g (toTorus L z) := by
  -- Step 1: Rewrite `∫ x : T2, g x` over `Ioc (-1/2) (1/2) ⊆ (Fin 2 → ℝ)`.
  rw [UnitAddTorus.integral_preimage g (fun _ : Fin 2 => -(1 / 2 : ℝ))]
  -- Step 2: Transport via `Complex.volume_preserving_equiv_pi` to `box 1 ⊆ ℂ`.
  let U : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hpre_U : Complex.measurableEquivPi ⁻¹' U = box 1 := by
    ext z
    simp only [U, box, mem_preimage, mem_ofPred_eq, Complex.measurableEquivPi_apply]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      constructor <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · change z.re ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change z.im ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hstep1 : ∫ (x : Fin 2 → ℝ) in U, g (fun i => (x i : UnitAddCircle)) =
      ∫ w in box 1, g (toTorus 1 w) := by
    have hmp := Complex.volume_preserving_equiv_pi
    have h := hmp.setIntegral_preimage_emb Complex.measurableEquivPi.measurableEmbedding
      (fun x : Fin 2 → ℝ => g (fun i => (x i : UnitAddCircle))) U
    rw [hpre_U] at h
    rw [← h]
    refine setIntegral_congr_fun (measurableSet_box 1) fun w _ => ?_
    congr 1; ext i; fin_cases i <;> simp [toTorus]
  rw [hstep1]
  -- Step 3: Scale `w ∈ box 1` to `z = L • w ∈ box L` using `MeasureTheory.integral_comp_smul`.
  have hpre_L : (fun w : ℂ => (L : ℝ) • w) ⁻¹' box L = box 1 := by
    ext w
    simp only [box, mem_preimage, mem_ofPred_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (MeasureTheory.volume : Measure ℂ)
    ((box L).indicator (fun z : ℂ => g (toTorus L z))) L (hR := hL.le)
  have hfinrank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hfinrank] at hcomp
  change ∫ w in box 1, g (toTorus 1 w) = (1 / L ^ 2) • ∫ z in box L, g (toTorus L z)
  rw [← integral_indicator (measurableSet_box 1), ← integral_indicator (measurableSet_box L)]
  have hind : (fun w : ℂ => (box 1).indicator (fun w => g (toTorus 1 w)) w) =
      fun w : ℂ => (box L).indicator (fun z => g (toTorus L z)) ((L : ℝ) • w) := by
    ext w
    by_cases hw : w ∈ box 1
    · have hwL : (L : ℝ) • w ∈ box L := by rwa [← hpre_L] at hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwL]
      congr 1; ext i; fin_cases i
      · simp [toTorus, Complex.real_smul, mul_div_cancel_left₀ _ hL.ne']
      · simp [toTorus, Complex.real_smul, mul_div_cancel_left₀ _ hL.ne']
    · have hwL : (L : ℝ) • w ∉ box L := by rwa [← hpre_L] at hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hwL]
  rw [hind, hcomp, one_div]

/-- Real-valued scalar form of `integral_T2_eq_integral_box`. -/
theorem integral_T2_eq_integral_box_real {L : ℝ} (hL : 0 < L) (g : T2 → ℝ) :
    ∫ x : T2, g x =
      (1 / L ^ 2) * ∫ z in {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)},
        g (toTorus L z) := by
  simpa [smul_eq_mul] using integral_T2_eq_integral_box hL g

/-- Exact agreement of `torusDiskAvg` of `periodize L R f` with planar `diskAvg` inside `B(0, R - r)`. -/
theorem torusDiskAvg_periodize_eq_diskAvg {L R r : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (f : ℂ → ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (R - r)) :
    torusDiskAvg L r (periodize L R f) (toTorus L z) = diskAvg r f z := by
  unfold torusDiskAvg diskAvg
  rw [one_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
  rw [shiftL_toTorus]
  have hmem : z + w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hz hw ⊢
    calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
      _ < (R - r) + r := add_lt_add hz hw
      _ = R := by ring
  exact periodize_toTorus_of_mem_ball hL hRL f hmem

lemma Phi_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    Phi a₁ b₁ c₁ ≤ Phi a₂ b₂ c₂ := by
  unfold Phi
  refine mul_le_mul ?_ ?_ (le_max_left 0 _) (le_min (ha₁.trans ha) (le_min (hb₁.trans hb) (hc₁.trans hc)))
  · exact min_le_min ha (min_le_min hb hc)
  · exact max_le_max_left 0 (by linarith)

lemma Phi_le_two {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    Phi a b c ≤ 2 := by
  unfold Phi
  have h1 : min a (min b c) ≤ 1 := (min_le_left _ _).trans ha.2
  have h2 : max 0 (a + b + c - 1) ≤ 2 := max_le (by norm_num) (by linarith [ha.2, hb.2, hc.2])
  have h1_nn : 0 ≤ min a (min b c) := le_min ha.1 (le_min hb.1 hc.1)
  nlinarith

lemma measurable_Phi {α : Type*} [MeasurableSpace α] {a b c : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x => Phi (a x) (b x) (c x)) :=
  Phi_continuous.measurable.comp (ha.prodMk (hb.prodMk hc))

lemma torusDiskAvg_mem_Icc {L r : ℝ} (hr : 0 < r) {f : T2 → ℝ}
    (hf : Measurable f) (hmem : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : T2) :
    torusDiskAvg L r f x ∈ Icc (0 : ℝ) 1 := by
  unfold torusDiskAvg
  have hm_w : Measurable (fun w : ℂ => f (shiftL L w x)) :=
    hf.comp ((measurable_shiftL_prod L).comp (measurable_id.prodMk measurable_const))
  have hint : IntegrableOn (fun w : ℂ => f (shiftL L w x)) (Metric.ball (0 : ℂ) r) MeasureTheory.volume :=
    integrableOn_ball_of_bounded hm_w (fun w => abs_le.mpr ⟨by linarith [(hmem (shiftL L w x)).1], (hmem (shiftL L w x)).2⟩) 0 r
  constructor
  · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun w _ => (hmem _).1)
  · have hle : ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x) ≤ Real.pi * r ^ 2 := by
      calc ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x)
          ≤ ∫ _ in Metric.ball (0 : ℂ) r, (1 : ℝ) :=
            setIntegral_mono hint (integrableOn_const (hs := measure_ball_lt_top.ne))
              fun w => (hmem _).2
        _ = Real.pi * r ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
              volume_ball_complex_toReal 0 hr]
    calc (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball (0 : ℂ) r, f (shiftL L w x)
        ≤ (1 / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero, hr.ne']

lemma torusDiskAvg_measurable {L r : ℝ} {f : T2 → ℝ} (hf : Measurable f) :
    Measurable (torusDiskAvg L r f) := by
  unfold torusDiskAvg
  refine measurable_const.mul ?_
  have hprod : Measurable (fun p : T2 × ℂ => f (shiftL L p.2 p.1)) :=
    hf.comp ((measurable_shiftL_prod L).comp measurable_swap)
  exact (StronglyMeasurable.integral_prod_right' hprod.stronglyMeasurable).measurable

/-- Periodization upper bound for the unsmoothed `Φ` triple integral. -/
theorem phi_periodize_integral_eq {L R H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hR : 0 < R) (hRL : R + 2 * H + 2 < L / 2)
    {f₁ f₂ f₃ : ℂ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hm₁ : ∀ z, f₁ z ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ z, f₂ z ∈ Icc (0 : ℝ) 1) (hm₃ : ∀ z, f₃ z ∈ Icc (0 : ℝ) 1) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ x : T2,
        Phi (periodize L R f₁ x)
            (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
    ≤ (1 / L ^ 2) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) R,
          Phi (f₁ z)
              (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hR_lt : R < L / 2 := by linarith
  -- Pointwise inequality for each fixed `θ : ℝ`.
  have hpt : ∀ θ : ℝ,
      ∫ x : T2,
        Phi (periodize L R f₁ x)
            (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
      ≤ (1 / L ^ 2) * ∫ z in Metric.ball (0 : ℂ) R,
          Phi (f₁ z)
              (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    intro θ
    rw [integral_T2_eq_integral_box_real hL]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set t : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have ht_norm : ‖t‖ = 1 := by
      dsimp only [t]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    let g_tor : ℂ → ℝ := fun z =>
      Phi (periodize L R f₁ (toTorus L z))
          (periodize L R f₂ (shiftL L t (toTorus L z)))
          (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * t) (toTorus L z)))
    let g_pln : ℂ → ℝ := fun z =>
      Phi (f₁ z) (f₂ (z + t)) (f₃ (z + Complex.I * (H : ℂ) * t))
    -- On `box L \ ball 0 R`, `g_tor z = 0`.
    have hzero_out : ∀ z ∈ box L, z ∉ Metric.ball (0 : ℂ) R → g_tor z = 0 := by
      intro z hzb hzn
      dsimp only [g_tor]
      rw [periodize_toTorus_of_not_mem_ball hL f₁ hzb hzn]
      exact (Phi_eq_zero_iff le_rfl (periodize_mem_Icc hm₂ _).1 (periodize_mem_Icc hm₃ _).1).mpr
        (Or.inl rfl)
    have hball_sub : Metric.ball (0 : ℂ) R ⊆ box L := ball_subset_box hR_lt
    have hbox_eq_ball : ∫ z in box L, g_tor z = ∫ z in Metric.ball (0 : ℂ) R, g_tor z := by
      rw [← integral_indicator (measurableSet_box L), ← integral_indicator measurableSet_ball]
      congr 1; ext z
      by_cases hzb : z ∈ box L
      · by_cases hzr : z ∈ Metric.ball (0 : ℂ) R
        · simp [hzb, hzr]
        · simp [hzb, hzr, hzero_out z hzb hzr]
      · have hzr : z ∉ Metric.ball (0 : ℂ) R := fun h => hzb (hball_sub h)
        simp [hzb, hzr]
    change ∫ z in box L, g_tor z ≤ ∫ z in Metric.ball (0 : ℂ) R, g_pln z
    rw [hbox_eq_ball]
    have hg_tor_meas : Measurable g_tor :=
      measurable_Phi
        ((periodize_measurable hf₁).comp (measurable_toTorus L))
        ((periodize_measurable hf₂).comp
          ((measurable_shiftL_right L t).comp (measurable_toTorus L)))
        ((periodize_measurable hf₃).comp
          ((measurable_shiftL_right L (Complex.I * (H : ℂ) * t)).comp (measurable_toTorus L)))
    have hg_pln_meas : Measurable g_pln :=
      measurable_Phi hf₁
        (hf₂.comp (measurable_id.add measurable_const))
        (hf₃.comp (measurable_id.add measurable_const))
    have hint_tor : IntegrableOn g_tor (Metric.ball (0 : ℂ) R) MeasureTheory.volume :=
      integrableOn_ball_of_bounded hg_tor_meas (fun z => by
        rw [abs_of_nonneg (Phi_nonneg (periodize_mem_Icc hm₁ _).1
          (periodize_mem_Icc hm₂ _).1 (periodize_mem_Icc hm₃ _).1)]
        exact Phi_le_two (periodize_mem_Icc hm₁ _) (periodize_mem_Icc hm₂ _) (periodize_mem_Icc hm₃ _)) 0 R
    have hint_pln : IntegrableOn g_pln (Metric.ball (0 : ℂ) R) MeasureTheory.volume :=
      integrableOn_ball_of_bounded hg_pln_meas (fun z => by
        rw [abs_of_nonneg (Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
        exact Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)) 0 R
    refine setIntegral_mono_on hint_tor hint_pln measurableSet_ball fun z hz => ?_
    dsimp only [g_tor, g_pln]
    rw [shiftL_toTorus, shiftL_toTorus]
    have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hzt_box : z + t ∈ box L := by
      refine ball_subset_box (R := R + 1) (by linarith) ?_
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z + t‖ ≤ ‖z‖ + ‖t‖ := norm_add_le _ _
        _ < R + 1 := by rw [ht_norm]; linarith
    have hzHt_box : z + Complex.I * (H : ℂ) * t ∈ box L := by
      refine ball_subset_box (R := R + H) (by linarith) ?_
      rw [Metric.mem_ball, dist_zero_right]
      have hIH : ‖Complex.I * (H : ℂ) * t‖ = H := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hH, ht_norm, mul_one]
      calc ‖z + Complex.I * (H : ℂ) * t‖ ≤ ‖z‖ + ‖Complex.I * (H : ℂ) * t‖ := norm_add_le _ _
        _ < R + H := by rw [hIH]; linarith
    exact Phi_mono
      (periodize_mem_Icc hm₁ _).1 (periodize_mem_Icc hm₂ _).1 (periodize_mem_Icc hm₃ _).1
      (periodize_toTorus_le hL (fun w => (hm₁ w).1) (hball_sub hz))
      (periodize_toTorus_le hL (fun w => (hm₂ w).1) hzt_box)
      (periodize_toTorus_le hL (fun w => (hm₃ w).1) hzHt_box)
  -- Integrate `hpt` over `θ ∈ 0..2π`.
  have hInt_L : IntervalIntegrable (fun θ : ℝ =>
      ∫ x : T2,
        Phi (periodize L R f₁ x)
            (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas_prod : Measurable (fun p : ℝ × T2 =>
        Phi (periodize L R f₁ p.2)
            (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2))
            (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))) p.2))) := by
      have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
      exact measurable_Phi
        ((periodize_measurable hf₁).comp measurable_snd)
        ((periodize_measurable hf₂).comp
          ((measurable_shiftL_prod L).comp ((hexp.comp measurable_fst).prodMk measurable_snd)))
        ((periodize_measurable hf₃).comp
          ((measurable_shiftL_prod L).comp
            (((measurable_const.mul (hexp.comp measurable_fst))).prodMk measurable_snd)))
    have hm : Measurable (fun θ : ℝ =>
        ∫ x : T2,
          Phi (periodize L R f₁ x)
              (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))) :=
      (StronglyMeasurable.integral_prod_right' hmeas_prod.stronglyMeasurable).measurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x =>
      Phi_nonneg (periodize_mem_Icc hm₁ _).1 (periodize_mem_Icc hm₂ _).1 (periodize_mem_Icc hm₃ _).1)]
    calc ∫ x : T2,
          Phi (periodize L R f₁ x)
              (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
        ≤ ∫ _ : T2, (2 : ℝ) := by
          refine integral_mono ?_ (integrable_const 2) fun x =>
            Phi_le_two (periodize_mem_Icc hm₁ _) (periodize_mem_Icc hm₂ _) (periodize_mem_Icc hm₃ _)
          refine ⟨(hmeas_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun x => ?_)⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (periodize_mem_Icc hm₁ _).1
            (periodize_mem_Icc hm₂ _).1 (periodize_mem_Icc hm₃ _).1)]
          exact Phi_le_two (periodize_mem_Icc hm₁ _) (periodize_mem_Icc hm₂ _) (periodize_mem_Icc hm₃ _)
      _ = 2 := by simp
  have hInt_R : IntervalIntegrable (fun θ : ℝ =>
      ∫ z in Metric.ball (0 : ℂ) R,
        Phi (f₁ z)
            (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
            (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas_prod : Measurable (fun p : ℝ × ℂ =>
        Phi (f₁ p.2)
            (f₂ (p.2 + Complex.exp (Complex.I * (p.1 : ℂ))))
            (f₃ (p.2 + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))))) := by
      have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
      exact measurable_Phi
        (hf₁.comp measurable_snd)
        (hf₂.comp (measurable_snd.add (hexp.comp measurable_fst)))
        (hf₃.comp (measurable_snd.add (measurable_const.mul (hexp.comp measurable_fst))))
    have hm : Measurable (fun θ : ℝ =>
        ∫ z in Metric.ball (0 : ℂ) R,
          Phi (f₁ z)
              (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
      (StronglyMeasurable.integral_prod_right' hmeas_prod.stronglyMeasurable).measurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := 2 * (Real.pi * R ^ 2)) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
      Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
    calc ∫ z in Metric.ball (0 : ℂ) R,
          Phi (f₁ z)
              (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        ≤ ∫ _ in Metric.ball (0 : ℂ) R, (2 : ℝ) := by
          refine setIntegral_mono ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
            fun z => Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)
          exact integrableOn_ball_of_bounded (M := 2)
            (hmeas_prod.comp (measurable_const.prodMk measurable_id))
            (fun z => by
              dsimp only [Function.comp_def, id_eq]
              rw [abs_of_nonneg (Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
              exact Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)) 0 R
      _ = 2 * (Real.pi * R ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            volume_ball_complex_toReal 0 hR]
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hInt_L (hInt_R.const_mul (1 / L ^ 2)) (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const_mul] at hmono
  calc (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2,
          Phi (periodize L R f₁ x)
              (periodize L R f₂ (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (periodize L R f₃ (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
      ≤ (1 / (2 * Real.pi)) * ((1 / L ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) R,
            Phi (f₁ z)
                (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / L ^ 2) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) R,
            Phi (f₁ z)
                (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by ring

/-- Local planar smoothed `Φ`-average on `B(0, R_in)` bounded by `(L² / (π R_in²))` times
the torus smoothed `Φ`-integral of the periodized functions. -/
theorem local_phi_le_torus_phi {L R R_in H r : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hr : 0 < r) (hR_in : 0 < R_in)
    (hmargin : R_in + H + 1 + r + H * r < R) (hRL : R < L / 2)
    {f₁ f₂ f₃ : ℂ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hm₁ : ∀ z, f₁ z ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ z, f₂ z ∈ Icc (0 : ℝ) 1) (hm₃ : ∀ z, f₃ z ∈ Icc (0 : ℝ) 1) :
    (1 / (Real.pi * R_in ^ 2)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ z in Metric.ball (0 : ℂ) R_in,
        Phi (diskAvg r f₁ z)
            (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
            (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
    ≤ (L ^ 2 / (Real.pi * R_in ^ 2)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2,
          Phi (torusDiskAvg L r (periodize L R f₁) x)
              (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg L (H * r) (periodize L R f₃)
                (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))) := by
  have hHr : 0 < H * r := mul_pos hH hr
  have hR_in_lt : R_in < L / 2 := by linarith
  -- Pointwise comparison for each `θ : ℝ`.
  have hpt : ∀ θ : ℝ,
      ∫ z in Metric.ball (0 : ℂ) R_in,
        Phi (diskAvg r f₁ z)
            (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
            (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      ≤ L ^ 2 * ∫ x : T2,
          Phi (torusDiskAvg L r (periodize L R f₁) x)
              (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg L (H * r) (periodize L R f₃)
                (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) := by
    intro θ
    set t : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have ht_norm : ‖t‖ = 1 := by
      dsimp only [t]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hIH_norm : ‖Complex.I * (H : ℂ) * t‖ = H := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hH, ht_norm, mul_one]
    let g_tor : ℂ → ℝ := fun z =>
      Phi (torusDiskAvg L r (periodize L R f₁) (toTorus L z))
          (torusDiskAvg L r (periodize L R f₂) (shiftL L t (toTorus L z)))
          (torusDiskAvg L (H * r) (periodize L R f₃) (shiftL L (Complex.I * (H : ℂ) * t) (toTorus L z)))
    have hbox_eq : L ^ 2 * ∫ x : T2,
          Phi (torusDiskAvg L r (periodize L R f₁) x)
              (torusDiskAvg L r (periodize L R f₂) (shiftL L t x))
              (torusDiskAvg L (H * r) (periodize L R f₃) (shiftL L (Complex.I * (H : ℂ) * t) x)) =
        ∫ z in box L, g_tor z := by
      rw [integral_T2_eq_integral_box_real hL]
      have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
      rw [← mul_assoc, mul_one_div_cancel hL2, one_mul]
      rfl
    rw [hbox_eq]
    have heq_on : ∫ z in Metric.ball (0 : ℂ) R_in,
          Phi (diskAvg r f₁ z) (diskAvg r f₂ (z + t)) (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * t)) =
        ∫ z in Metric.ball (0 : ℂ) R_in, g_tor z := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz_norm : ‖z‖ < R_in := by simpa [Metric.mem_ball, dist_zero_right] using hz
      dsimp only [g_tor]
      rw [shiftL_toTorus, shiftL_toTorus]
      have h1 : torusDiskAvg L r (periodize L R f₁) (toTorus L z) = diskAvg r f₁ z :=
        torusDiskAvg_periodize_eq_diskAvg hL hRL f₁ (by
          rw [Metric.mem_ball, dist_zero_right]; linarith)
      have h2 : torusDiskAvg L r (periodize L R f₂) (toTorus L (z + t)) = diskAvg r f₂ (z + t) :=
        torusDiskAvg_periodize_eq_diskAvg hL hRL f₂ (by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖z + t‖ ≤ ‖z‖ + ‖t‖ := norm_add_le _ _
            _ < R - r := by rw [ht_norm]; linarith)
      have h3 : torusDiskAvg L (H * r) (periodize L R f₃) (toTorus L (z + Complex.I * (H : ℂ) * t)) =
          diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * t) :=
        torusDiskAvg_periodize_eq_diskAvg hL hRL f₃ (by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖z + Complex.I * (H : ℂ) * t‖ ≤ ‖z‖ + ‖Complex.I * (H : ℂ) * t‖ := norm_add_le _ _
            _ < R - H * r := by rw [hIH_norm]; linarith)
      rw [h1, h2, h3]
    rw [heq_on]
    have hg_tor_meas : Measurable g_tor :=
      measurable_Phi
        ((torusDiskAvg_measurable (periodize_measurable hf₁)).comp (measurable_toTorus L))
        ((torusDiskAvg_measurable (periodize_measurable hf₂)).comp
          ((measurable_shiftL_right L t).comp (measurable_toTorus L)))
        ((torusDiskAvg_measurable (periodize_measurable hf₃)).comp
          ((measurable_shiftL_right L (Complex.I * (H : ℂ) * t)).comp (measurable_toTorus L)))
    have hbox_sub_ball : box L ⊆ Metric.ball (0 : ℂ) L := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      have hre : |z.re| ≤ L / 2 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
      have him : |z.im| ≤ L / 2 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
      have hsq : ‖z‖ ^ 2 ≤ (L / 2) ^ 2 + (L / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : z.re * z.re ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp hre]
        have h2 : z.im * z.im ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp him]
        linarith
      nlinarith [norm_nonneg z]
    have hint_box : IntegrableOn g_tor (box L) MeasureTheory.volume := by
      refine (integrableOn_ball_of_bounded (M := 2) hg_tor_meas (fun z => ?_) 0 L).mono_set hbox_sub_ball
      have hm1 := torusDiskAvg_mem_Icc (L := L) hr (periodize_measurable (L := L) (R := R) hf₁)
        (periodize_mem_Icc (L := L) (R := R) hm₁) (toTorus L z)
      have hm2 := torusDiskAvg_mem_Icc (L := L) hr (periodize_measurable (L := L) (R := R) hf₂)
        (periodize_mem_Icc (L := L) (R := R) hm₂) (shiftL L t (toTorus L z))
      have hm3 := torusDiskAvg_mem_Icc (L := L) hHr (periodize_measurable (L := L) (R := R) hf₃)
        (periodize_mem_Icc (L := L) (R := R) hm₃)
        (shiftL L (Complex.I * (H : ℂ) * t) (toTorus L z))
      dsimp only [g_tor]
      rw [abs_of_nonneg (Phi_nonneg hm1.1 hm2.1 hm3.1)]
      exact Phi_le_two hm1 hm2 hm3
    refine setIntegral_mono_set hint_box (Eventually.of_forall fun z => ?_)
      (Eventually.of_forall (ball_subset_box hR_in_lt))
    exact Phi_nonneg
      (torusDiskAvg_mem_Icc hr (periodize_measurable hf₁) (periodize_mem_Icc hm₁) _).1
      (torusDiskAvg_mem_Icc hr (periodize_measurable hf₂) (periodize_mem_Icc hm₂) _).1
      (torusDiskAvg_mem_Icc hHr (periodize_measurable hf₃) (periodize_mem_Icc hm₃) _).1
  -- Integrate `hpt` over `θ ∈ 0..2π`.
  have hInt_L : IntervalIntegrable (fun θ : ℝ =>
      ∫ z in Metric.ball (0 : ℂ) R_in,
        Phi (diskAvg r f₁ z)
            (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
            (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas_prod : Measurable (fun p : ℝ × ℂ =>
        Phi (diskAvg r f₁ p.2)
            (diskAvg r f₂ (p.2 + Complex.exp (Complex.I * (p.1 : ℂ))))
            (diskAvg (H * r) f₃ (p.2 + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))))) := by
      have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
      exact measurable_Phi
        ((diskAvg_measurable hf₁).comp measurable_snd)
        ((diskAvg_measurable hf₂).comp (measurable_snd.add (hexp.comp measurable_fst)))
        ((diskAvg_measurable hf₃).comp (measurable_snd.add (measurable_const.mul (hexp.comp measurable_fst))))
    have hm : Measurable (fun θ : ℝ =>
        ∫ z in Metric.ball (0 : ℂ) R_in,
          Phi (diskAvg r f₁ z)
              (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
      (StronglyMeasurable.integral_prod_right' hmeas_prod.stronglyMeasurable).measurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := 2 * (Real.pi * R_in ^ 2)) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
      Phi_nonneg (diskAvg_mem_Icc hr hf₁ hm₁ _).1 (diskAvg_mem_Icc hr hf₂ hm₂ _).1
        (diskAvg_mem_Icc hHr hf₃ hm₃ _).1)]
    calc ∫ z in Metric.ball (0 : ℂ) R_in,
          Phi (diskAvg r f₁ z)
              (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        ≤ ∫ _ in Metric.ball (0 : ℂ) R_in, (2 : ℝ) := by
          refine setIntegral_mono ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
            fun z => Phi_le_two (diskAvg_mem_Icc hr hf₁ hm₁ _) (diskAvg_mem_Icc hr hf₂ hm₂ _)
              (diskAvg_mem_Icc hHr hf₃ hm₃ _)
          exact integrableOn_ball_of_bounded (M := 2)
            (hmeas_prod.comp (measurable_const.prodMk measurable_id))
            (fun z => by
              dsimp only [Function.comp_def, id_eq]
              rw [abs_of_nonneg (Phi_nonneg (diskAvg_mem_Icc hr hf₁ hm₁ _).1
                (diskAvg_mem_Icc hr hf₂ hm₂ _).1 (diskAvg_mem_Icc hHr hf₃ hm₃ _).1)]
              exact Phi_le_two (diskAvg_mem_Icc hr hf₁ hm₁ _) (diskAvg_mem_Icc hr hf₂ hm₂ _)
                (diskAvg_mem_Icc hHr hf₃ hm₃ _)) 0 R_in
      _ = 2 * (Real.pi * R_in ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            volume_ball_complex_toReal 0 hR_in]
  have hInt_R : IntervalIntegrable (fun θ : ℝ =>
      ∫ x : T2,
        Phi (torusDiskAvg L r (periodize L R f₁) x)
            (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (torusDiskAvg L (H * r) (periodize L R f₃)
              (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas_prod : Measurable (fun p : ℝ × T2 =>
        Phi (torusDiskAvg L r (periodize L R f₁) p.2)
            (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2))
            (torusDiskAvg L (H * r) (periodize L R f₃)
              (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))) p.2))) := by
      have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
      exact measurable_Phi
        ((torusDiskAvg_measurable (periodize_measurable hf₁)).comp measurable_snd)
        ((torusDiskAvg_measurable (periodize_measurable hf₂)).comp
          ((measurable_shiftL_prod L).comp ((hexp.comp measurable_fst).prodMk measurable_snd)))
        ((torusDiskAvg_measurable (periodize_measurable hf₃)).comp
          ((measurable_shiftL_prod L).comp
            (((measurable_const.mul (hexp.comp measurable_fst))).prodMk measurable_snd)))
    have hm : Measurable (fun θ : ℝ =>
        ∫ x : T2,
          Phi (torusDiskAvg L r (periodize L R f₁) x)
              (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg L (H * r) (periodize L R f₃)
                (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))) :=
      (StronglyMeasurable.integral_prod_right' hmeas_prod.stronglyMeasurable).measurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x =>
      Phi_nonneg (torusDiskAvg_mem_Icc hr (periodize_measurable hf₁) (periodize_mem_Icc hm₁) _).1
        (torusDiskAvg_mem_Icc hr (periodize_measurable hf₂) (periodize_mem_Icc hm₂) _).1
        (torusDiskAvg_mem_Icc hHr (periodize_measurable hf₃) (periodize_mem_Icc hm₃) _).1)]
    calc ∫ x : T2,
          Phi (torusDiskAvg L r (periodize L R f₁) x)
              (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg L (H * r) (periodize L R f₃)
                (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
        ≤ ∫ _ : T2, (2 : ℝ) := by
          refine integral_mono ?_ (integrable_const 2) fun x =>
            Phi_le_two
              (torusDiskAvg_mem_Icc hr (periodize_measurable hf₁) (periodize_mem_Icc hm₁) _)
              (torusDiskAvg_mem_Icc hr (periodize_measurable hf₂) (periodize_mem_Icc hm₂) _)
              (torusDiskAvg_mem_Icc hHr (periodize_measurable hf₃) (periodize_mem_Icc hm₃) _)
          refine ⟨(hmeas_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun x => ?_)⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg
            (torusDiskAvg_mem_Icc hr (periodize_measurable hf₁) (periodize_mem_Icc hm₁) _).1
            (torusDiskAvg_mem_Icc hr (periodize_measurable hf₂) (periodize_mem_Icc hm₂) _).1
            (torusDiskAvg_mem_Icc hHr (periodize_measurable hf₃) (periodize_mem_Icc hm₃) _).1)]
          exact Phi_le_two
            (torusDiskAvg_mem_Icc hr (periodize_measurable hf₁) (periodize_mem_Icc hm₁) _)
            (torusDiskAvg_mem_Icc hr (periodize_measurable hf₂) (periodize_mem_Icc hm₂) _)
            (torusDiskAvg_mem_Icc hHr (periodize_measurable hf₃) (periodize_mem_Icc hm₃) _)
      _ = 2 := by simp
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hInt_L (hInt_R.const_mul (L ^ 2)) (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const_mul] at hmono
  calc (1 / (Real.pi * R_in ^ 2)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) R_in,
          Phi (diskAvg r f₁ z)
              (diskAvg r f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (diskAvg (H * r) f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      ≤ (1 / (Real.pi * R_in ^ 2)) * ((1 / (2 * Real.pi)) * (L ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2,
            Phi (torusDiskAvg L r (periodize L R f₁) x)
                (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
                (torusDiskAvg L (H * r) (periodize L R f₃)
                  (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity)
    _ = (L ^ 2 / (Real.pi * R_in ^ 2)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2,
            Phi (torusDiskAvg L r (periodize L R f₁) x)
                (torusDiskAvg L r (periodize L R f₂) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
                (torusDiskAvg L (H * r) (periodize L R f₃)
                  (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))) := by ring

/-- If a Borel 3-colouring `c : Colouring ℝ` has `MeasureTheory.volume (monoComplex H c) = 0`, then for every
colour `k : Fin 3` and every `R > 0`, the planar `Φ`-integral of `colorInd` over `B(0, R) × [0, 2π]`
is `0`. -/
theorem phi_colorInd_integral_eq_zero {H R : ℝ} (_hR : 0 < R)
    {c : Colouring ℝ} (hc : Measurable c)
    (hnull : MeasureTheory.volume (Graham.MeasureBridge.monoComplex H c) = 0) (k : Fin 3) :
    let cC : ℂ → Fin 3 := fun z => c (z.re, z.im)
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ z in Metric.ball (0 : ℂ) R,
        Phi (colorInd cC k z)
            (colorInd cC k (z + Complex.exp (Complex.I * (θ : ℂ))))
            (colorInd cC k (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 := by
  intro cC
  have hcC : Measurable cC := hc.comp Complex.measurableEquivRealProd.measurable
  let F : ℂ → ℝ → ℝ := fun z θ =>
    Phi (colorInd cC k z)
        (colorInd cC k (z + Complex.exp (Complex.I * (θ : ℂ))))
        (colorInd cC k (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
  have hF_per : ∀ z θ, F z (θ + 2 * Real.pi) = F z θ := fun z θ => by
    dsimp only [F]
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have h1 : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hF_meas : Measurable (Function.uncurry F) := by
    have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    exact measurable_Phi
      ((colorInd_measurable hcC k).comp measurable_fst)
      ((colorInd_measurable hcC k).comp (measurable_fst.add (hexp.comp measurable_snd)))
      ((colorInd_measurable hcC k).comp
        (measurable_fst.add (measurable_const.mul (hexp.comp measurable_snd))))
  -- On `ℂ × Ioo (-π) π`, `F z θ = 0` outside `monoComplex H c`.
  have hF_zero_of_not_mem : ∀ z θ, θ ∈ Ioo (-Real.pi) Real.pi →
      (z, θ) ∉ Graham.MeasureBridge.monoComplex H c → F z θ = 0 := by
    intro z θ hθ hnot
    dsimp only [F]
    have h01 : ∀ w, colorInd cC k w = 0 ∨ colorInd cC k w = 1 := fun w => by
      unfold colorInd; split_ifs <;> simp
    rw [Phi_indicators (h01 _) (h01 _) (h01 _)]
    by_contra hne
    have h1 : colorInd cC k z ≠ 0 := by intro h; apply hne; simp [h]
    have h2 : colorInd cC k (z + Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
      intro h; apply hne; simp [h]
    have h3 : colorInd cC k (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
      intro h; apply hne; simp [h]
    have hc1 : cC z = k := by
      unfold colorInd at h1; split_ifs at h1 with h; exact h; exact (h1 rfl).elim
    have hc2 : cC (z + Complex.exp (Complex.I * (θ : ℂ))) = k := by
      unfold colorInd at h2; split_ifs at h2 with h; exact h; exact (h2 rfl).elim
    have hc3 : cC (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = k := by
      unfold colorInd at h3; split_ifs at h3 with h; exact h; exact (h3 rfl).elim
    apply hnot
    refine ⟨hθ, ?_, ?_⟩
    · rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
      exact hc1.trans hc2.symm
    · rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
      exact hc1.trans hc3.symm
  -- Shift `∫ θ in 0..2π` to `∫ θ in (-π)..π` by `2π`-periodicity!
  let G : ℝ → ℝ := fun θ => ∫ z in Metric.ball (0 : ℂ) R, F z θ
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ => by
    dsimp only [G]; congr 1; ext z; exact hF_per z θ
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ = ∫ θ in (-Real.pi)..Real.pi, G θ := by
    have h := hG_per.intervalIntegral_add_eq (t := 0) (s := -Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h
  rw [hshift]
  -- Evaluate `∫ θ in (-π)..π, ∫ z in ball 0 R, F z θ = 0` via Fubini on `ball 0 R × Ioo (-π) π`.
  have hIoc_Ioo : ∫ θ in (-Real.pi)..Real.pi, G θ = ∫ θ in Ioo (-Real.pi) Real.pi, G θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoc_Ioo]
  have hInt_prod : Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) R)).prod (MeasureTheory.volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hF_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2)
      (Eventually.of_forall fun p => ?_)⟩
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (colorInd_mem_Icc cC k _).1
      (colorInd_mem_Icc cC k _).1 (colorInd_mem_Icc cC k _).1)]
    exact Phi_le_two (colorInd_mem_Icc cC k _) (colorInd_mem_Icc cC k _) (colorInd_mem_Icc cC k _)
  have hfub : ∫ θ in Ioo (-Real.pi) Real.pi, G θ =
      ∫ p in Metric.ball (0 : ℂ) R ×ˢ Ioo (-Real.pi) Real.pi, Function.uncurry F p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hInt_prod]
    rfl
  rw [hfub]
  have hae_zero : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) R ×ˢ Ioo (-Real.pi) Real.pi)),
      Function.uncurry F p = 0 := by
    have hnot_ae : ∀ᵐ p ∂(MeasureTheory.volume : Measure (ℂ × ℝ)), p ∉ Graham.MeasureBridge.monoComplex H c := by
      rw [ae_iff]
      simpa using hnull
    have hres := ae_restrict_of_ae (s := Metric.ball (0 : ℂ) R ×ˢ Ioo (-Real.pi) Real.pi) hnot_ae
    have hmem : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) R ×ˢ Ioo (-Real.pi) Real.pi)),
        p ∈ Metric.ball (0 : ℂ) R ×ˢ Ioo (-Real.pi) Real.pi :=
      ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)
    filter_upwards [hres, hmem] with p hnot hmemp
    exact hF_zero_of_not_mem p.1 p.2 hmemp.2 hnot
  rw [integral_eq_zero_of_ae hae_zero, mul_zero]

/-- Corollary: when `MeasureTheory.volume (monoComplex H c) = 0`, the torus `Φ`-integral of `periodize L R (colorInd cC k)`
is `0`. -/
theorem phi_periodize_colorInd_integral_eq_zero {L R H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hR : 0 < R) (hRL : R + 2 * H + 2 < L / 2)
    {c : Colouring ℝ} (hc : Measurable c)
    (hnull : MeasureTheory.volume (Graham.MeasureBridge.monoComplex H c) = 0) (k : Fin 3) :
    let cC : ℂ → Fin 3 := fun z => c (z.re, z.im)
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ x : T2,
        Phi (periodize L R (colorInd cC k) x)
            (periodize L R (colorInd cC k) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (periodize L R (colorInd cC k)
              (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) = 0 := by
  intro cC
  have hcC : Measurable cC := hc.comp Complex.measurableEquivRealProd.measurable
  have hle := phi_periodize_integral_eq hL hH hR hRL
    (colorInd_measurable hcC k) (colorInd_measurable hcC k) (colorInd_measurable hcC k)
    (colorInd_mem_Icc cC k) (colorInd_mem_Icc cC k) (colorInd_mem_Icc cC k)
  have hzero := phi_colorInd_integral_eq_zero hR hc hnull k
  dsimp only at hzero
  rw [hzero, mul_zero] at hle
  have hnn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ x : T2,
        Phi (periodize L R (colorInd cC k) x)
            (periodize L R (colorInd cC k) (shiftL L (Complex.exp (Complex.I * (θ : ℂ))) x))
            (periodize L R (colorInd cC k)
              (shiftL L (Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_)
    exact integral_nonneg fun x => Phi_nonneg
      (periodize_mem_Icc (colorInd_mem_Icc cC k) _).1
      (periodize_mem_Icc (colorInd_mem_Icc cC k) _).1
      (periodize_mem_Icc (colorInd_mem_Icc cC k) _).1
  linarith

/-! ### 2. Exact-measure subset lemma -/

/-- Any measurable `S ⊆ B(0, R)` (`0 < R`) admits a measurable subset `S' ⊆ S` of any
prescribed measure `m` with `0 < m ≤ MeasureTheory.volume.real S`. -/
theorem exists_subset_ball_measure_eq {R m : ℝ} (hR : 0 < R)
    {S : Set ℂ} (hSm : MeasurableSet S) (hSsub : S ⊆ Metric.ball (0 : ℂ) R)
    (hm0 : 0 < m) (hmS : m ≤ MeasureTheory.volume.real S) :
    ∃ S' : Set ℂ, MeasurableSet S' ∧ S' ⊆ S ∧ MeasureTheory.volume.real S' = m := by
  let φ : ℝ → ℝ := fun t => MeasureTheory.volume.real (S ∩ Metric.ball (0 : ℂ) t)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφR : φ R = MeasureTheory.volume.real S := by
    dsimp only [φ]
    rw [Set.inter_eq_left.mpr hSsub]
  -- `φ` is `2 π R`-Lipschitz on `[0, R]`, hence continuous on `[0, R]`.
  have hlip : ∀ t₁ ∈ Icc (0 : ℝ) R, ∀ t₂ ∈ Icc (0 : ℝ) R,
      |φ t₂ - φ t₁| ≤ 2 * Real.pi * R * |t₂ - t₁| := by
    have hmono_diff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R →
        0 ≤ φ b - φ a ∧ φ b - φ a ≤ 2 * Real.pi * R * (b - a) := by
      intro a b ha hab hbR
      have hsub : S ∩ Metric.ball (0 : ℂ) a ⊆ S ∩ Metric.ball (0 : ℂ) b :=
        Set.inter_subset_inter_right S (Metric.ball_subset_ball hab)
      have hfin_b : MeasureTheory.volume (S ∩ Metric.ball (0 : ℂ) b) ≠ ∞ :=
        ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      have hfin_a : MeasureTheory.volume (S ∩ Metric.ball (0 : ℂ) a) ≠ ∞ :=
        ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      have hle_ab : φ a ≤ φ b :=
        ENNReal.toReal_mono hfin_b (measure_mono hsub)
      refine ⟨by linarith, ?_⟩
      have hdiff_eq : φ b - φ a = MeasureTheory.volume.real ((S ∩ Metric.ball (0 : ℂ) b) \ (S ∩ Metric.ball (0 : ℂ) a)) := by
        dsimp only [φ]
        simp only [Measure.real_def]
        rw [measure_sdiff hsub (hSm.inter measurableSet_ball).nullMeasurableSet hfin_a,
          ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_b]
      rw [hdiff_eq]
      have hdiff_sub : (S ∩ Metric.ball (0 : ℂ) b) \ (S ∩ Metric.ball (0 : ℂ) a) ⊆
          Metric.ball (0 : ℂ) b \ Metric.ball (0 : ℂ) a := by
        rintro z ⟨⟨hzS, hzb⟩, hza⟩
        exact ⟨hzb, fun h => hza ⟨hzS, h⟩⟩
      have hfin_ball_b : MeasureTheory.volume (Metric.ball (0 : ℂ) b) ≠ ∞ := measure_ball_lt_top.ne
      have hfin_ball_a : MeasureTheory.volume (Metric.ball (0 : ℂ) a) ≠ ∞ := measure_ball_lt_top.ne
      have hvol_t : ∀ t ≥ (0 : ℝ), MeasureTheory.volume.real (Metric.ball (0 : ℂ) t) = Real.pi * t ^ 2 := by
        intro t ht
        rcases ht.eq_or_lt with rfl | hpos
        · simp
        · exact volume_ball_complex_toReal 0 hpos
      calc MeasureTheory.volume.real ((S ∩ Metric.ball (0 : ℂ) b) \ (S ∩ Metric.ball (0 : ℂ) a))
          ≤ MeasureTheory.volume.real (Metric.ball (0 : ℂ) b \ Metric.ball (0 : ℂ) a) :=
            ENNReal.toReal_mono ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
              (measure_mono hdiff_sub)
        _ = MeasureTheory.volume.real (Metric.ball (0 : ℂ) b) - MeasureTheory.volume.real (Metric.ball (0 : ℂ) a) := by
            simp only [Measure.real_def]
            rw [measure_sdiff (Metric.ball_subset_ball hab) measurableSet_ball.nullMeasurableSet hfin_ball_a,
              ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hab)) hfin_ball_b]
        _ = Real.pi * b ^ 2 - Real.pi * a ^ 2 := by rw [hvol_t b (ha.trans hab), hvol_t a ha]
        _ = Real.pi * (b + a) * (b - a) := by ring
        _ ≤ Real.pi * (2 * R) * (b - a) := by
            have h1 : b + a ≤ 2 * R := by linarith
            have h2 : 0 ≤ b - a := by linarith
            gcongr
        _ = 2 * Real.pi * R * (b - a) := by ring
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · obtain ⟨h0, hbd⟩ := hmono_diff ht₁.1 hle ht₂.2
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd
    · obtain ⟨h0, hbd⟩ := hmono_diff ht₂.1 hle ht₁.2
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd
  have hcont : ContinuousOn φ (Icc (0 : ℝ) R) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (2 * Real.pi * R + 1), by positivity, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |φ x - φ t|
        ≤ 2 * Real.pi * R * |x - t| := hlip t ht x hx
      _ ≤ (2 * Real.pi * R + 1) * |x - t| := by
          have : 0 ≤ |x - t| := abs_nonneg _; linarith
      _ < (2 * Real.pi * R + 1) * (ε / (2 * Real.pi * R + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hm_mem : m ∈ Icc (φ 0) (φ R) := ⟨by rw [hφ0]; exact hm0.le, by rw [hφR]; exact hmS⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hR.le hcont hm_mem
  exact ⟨S ∩ Metric.ball (0 : ℂ) t, hSm.inter measurableSet_ball, Set.inter_subset_left, ht⟩

/-! ### 3. Covering `B(0, N H)` by `H`-disks -/

/-- General grid-covering bound: if every `H`-disk intersects `B` in measure `≤ η π H²`,
then `B ∩ B(0, N H)` has measure `≤ (2 N + 1)² η π H²`. -/
theorem volume_bad_ball_mul_le (N : ℕ) {H η : ℝ} (hH : 0 < H) (_hη : 0 ≤ η)
    {B : Set ℂ} (hB : ∀ x₀ : ℂ, MeasureTheory.volume.real (B ∩ Metric.ball x₀ H) ≤ η * (Real.pi * H ^ 2)) :
    MeasureTheory.volume.real (B ∩ Metric.ball (0 : ℂ) ((N : ℝ) * H)) ≤
      ((2 * N + 1 : ℕ) : ℝ) ^ 2 * η * (Real.pi * H ^ 2) := by
  let G : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let center : ℤ × ℤ → ℂ := fun p => ⟨(p.1 : ℝ) * H, (p.2 : ℝ) * H⟩
  have hcov : B ∩ Metric.ball (0 : ℂ) ((N : ℝ) * H) ⊆
      ⋃ p ∈ G, (B ∩ Metric.ball (center p) H) := by
    intro z ⟨hzB, hzball⟩
    rw [Metric.mem_ball, dist_zero_right] at hzball
    let a : ℤ := round (z.re / H)
    let b : ℤ := round (z.im / H)
    have ha_round : |z.re / H - (a : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hb_round : |z.im / H - (b : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hre_lt : |z.re / H| < (N : ℝ) := by
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH]
      exact (Complex.abs_re_le_norm z).trans_lt hzball
    have him_lt : |z.im / H| < (N : ℝ) := by
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH]
      exact (Complex.abs_im_le_norm z).trans_lt hzball
    have ha_mem : a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      rw [abs_le] at ha_round
      rw [abs_lt] at hre_lt
      constructor
      · have h1 : (-(N : ℤ) : ℝ) - 1 < (a : ℝ) := by push_cast; linarith
        exact_mod_cast Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (-(N : ℤ) : ℝ) < (a : ℝ) + 1))
      · have h2 : (a : ℝ) < (N : ℝ) + 1 := by linarith
        exact Int.le_of_lt_add_one (by exact_mod_cast h2)
    have hb_mem : b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      rw [abs_le] at hb_round
      rw [abs_lt] at him_lt
      constructor
      · have h1 : (-(N : ℤ) : ℝ) < (b : ℝ) + 1 := by push_cast; linarith
        exact Int.le_of_lt_add_one (by exact_mod_cast h1)
      · have h2 : (b : ℝ) < (N : ℝ) + 1 := by linarith
        exact Int.le_of_lt_add_one (by exact_mod_cast h2)
    refine Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hzB, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdx : |z.re - (a : ℝ) * H| ≤ H / 2 := by
      have h1 : z.re - (a : ℝ) * H = H * (z.re / H - (a : ℝ)) := by field_simp [hH.ne']
      rw [h1, abs_mul, abs_of_pos hH]
      linarith [mul_le_mul_of_nonneg_left ha_round hH.le]
    have hdy : |z.im - (b : ℝ) * H| ≤ H / 2 := by
      have h1 : z.im - (b : ℝ) * H = H * (z.im / H - (b : ℝ)) := by field_simp [hH.ne']
      rw [h1, abs_mul, abs_of_pos hH]
      linarith [mul_le_mul_of_nonneg_left hb_round hH.le]
    have hsq : ‖z - center (a, b)‖ ^ 2 < H ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, center]
      have hx2 : (z.re - (a : ℝ) * H) ^ 2 ≤ (H / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.re - (a : ℝ) * H)]) hdx
      have hy2 : (z.im - (b : ℝ) * H) ^ 2 ≤ (H / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.im - (b : ℝ) * H)]) hdy
      nlinarith
    nlinarith [norm_nonneg (z - center (a, b))]
  have hfin_piece : ∀ p ∈ G, MeasureTheory.volume (B ∩ Metric.ball (center p) H) ≠ ∞ := fun p _ =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hle_enn : MeasureTheory.volume (B ∩ Metric.ball (0 : ℂ) ((N : ℝ) * H)) ≤
      ∑ p ∈ G, MeasureTheory.volume (B ∩ Metric.ball (center p) H) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le G _)
  have hfin_sum : ∑ p ∈ G, MeasureTheory.volume (B ∩ Metric.ball (center p) H) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun p hp => (hfin_piece p hp).lt_top).ne
  have hcard : (G.card : ℝ) = ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by
    have hIcc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]; omega
    simp only [G, Finset.card_product, hIcc]
    push_cast; ring
  calc MeasureTheory.volume.real (B ∩ Metric.ball (0 : ℂ) ((N : ℝ) * H))
      ≤ (∑ p ∈ G, MeasureTheory.volume (B ∩ Metric.ball (center p) H)).toReal :=
        ENNReal.toReal_mono hfin_sum hle_enn
    _ = ∑ p ∈ G, MeasureTheory.volume.real (B ∩ Metric.ball (center p) H) := by
        rw [ENNReal.toReal_sum hfin_piece]; rfl
    _ ≤ ∑ _p ∈ G, (η * (Real.pi * H ^ 2)) := Finset.sum_le_sum fun p _ => hB (center p)
    _ = (G.card : ℝ) * (η * (Real.pi * H ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 * N + 1 : ℕ) : ℝ) ^ 2 * η * (Real.pi * H ^ 2) := by rw [hcard]; ring

/-- Covering `B(0, 10 H)` by `21 × 21 = 441 ≤ 500` disks of radius `H`. -/
theorem volume_bad_ball10_le {H η : ℝ} (hH : 0 < H) (hη : 0 ≤ η)
    {B : Set ℂ} (hB : ∀ x₀ : ℂ, MeasureTheory.volume.real (B ∩ Metric.ball x₀ H) ≤ η * (Real.pi * H ^ 2)) :
    MeasureTheory.volume.real (B ∩ Metric.ball (0 : ℂ) (10 * H)) ≤ 500 * η * (Real.pi * H ^ 2) := by
  have h := volume_bad_ball_mul_le 10 hH hη hB
  norm_num at h
  have hnn : 0 ≤ η * (Real.pi * H ^ 2) := by positivity
  nlinarith

/-! ### 4. Bad-set Plancherel bound -/

/-- Explicit absolute constant for `bad_set_circle_step_bound`. -/
def C_bad : ℝ := 10 ^ 7

private lemma mFourier_add_arg (k : Fin 2 → ℤ) (x y : T2) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourier_neg_arg (k : Fin 2 → ℤ) (x : T2) :
    UnitAddTorus.mFourier k (-x) = UnitAddTorus.mFourier (-k) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
    fourier_apply, zsmul_neg, neg_zsmul]

private lemma norm_mFourier_apply (k : Fin 2 → ℤ) (x : T2) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply,
    norm_prod, Circle.norm_coe, Finset.prod_const_one]

/-- Translation identity for multivariate Fourier coefficients on `T2`. -/
private lemma mFourierCoeff_shiftL (L : ℝ) (v : ℂ) (g : T2 → ℂ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => g (shiftL L v x)) k =
      UnitAddTorus.mFourier k (toTorus L v) * UnitAddTorus.mFourierCoeff g k := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [shiftL_eq_add_toTorus, smul_eq_mul]
  let w : T2 := toTorus L v
  have hsub := MeasureTheory.integral_add_right_eq_self
    (μ := (MeasureTheory.volume : Measure T2)) (fun u : T2 => UnitAddTorus.mFourier (-k) (u - w) * g u) w
  have heq : (fun t : T2 => UnitAddTorus.mFourier (-k) t * g (t + w)) =
      fun t : T2 => UnitAddTorus.mFourier (-k) (t + w - w) * g (t + w) := by
    ext t; simp
  rw [heq, hsub]
  have hfact : ∀ u : T2,
      UnitAddTorus.mFourier (-k) (u - w) * g u =
        UnitAddTorus.mFourier k w * (UnitAddTorus.mFourier (-k) u * g u) := fun u => by
    rw [sub_eq_add_neg, mFourier_add_arg, mFourier_neg_arg, neg_neg]
    ring
  simp_rw [hfact]
  exact MeasureTheory.integral_const_mul _ _

/-- Explicit exponential formula for `mFourier k (toTorus L z)` in terms of `freqVec L k`. -/
private lemma mFourier_toTorus_eq_exp (L : ℝ) (k : Fin 2 → ℤ) (z : ℂ) :
    UnitAddTorus.mFourier k (toTorus L z) =
      Complex.exp (Complex.I * (((freqVec L k).re * z.re + (freqVec L k).im * z.im : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, toTorus,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [freqVec]
  push_cast
  ring

/-- Angular average of `mFourier k (toTorus L (w + ρ e^{iθ}))` equals
`mFourier k (toTorus L w) * circleMultiplier (ρ * freqNorm L k)`. -/
private lemma angular_avg_mFourier_toTorus (L : ℝ) (k : Fin 2 → ℤ) (w : ℂ) (ρ : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        UnitAddTorus.mFourier k (toTorus L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      UnitAddTorus.mFourier k (toTorus L w) * circleMultiplier (ρ * freqNorm L k) := by
  have hsplit : ∀ θ : ℝ,
      UnitAddTorus.mFourier k (toTorus L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        UnitAddTorus.mFourier k (toTorus L w) *
          UnitAddTorus.mFourier k (toTorus L ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    intro θ
    rw [toTorus_add, mFourier_add_arg]
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc]
  congr 1
  unfold circleMultiplier
  congr 1
  set ξ : ℂ := freqVec L k
  -- Express `ξ.re * cos θ + ξ.im * sin θ = ‖ξ‖ * cos (θ - φ)`.
  have hexp_eval : ∀ θ : ℝ,
      UnitAddTorus.mFourier k (toTorus L ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        Complex.exp (Complex.I * ((ρ * (ξ.re * Real.cos θ + ξ.im * Real.sin θ) : ℝ) : ℂ)) := by
    intro θ
    rw [mFourier_toTorus_eq_exp]
    have he : ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he]
    congr 2; congr 1
    simp only [ξ]; ring
  simp_rw [hexp_eval]
  set φ : ℝ := Complex.arg ξ
  have hre : ξ.re = ‖ξ‖ * Real.cos φ := (Complex.norm_mul_cos_arg ξ).symm
  have him : ξ.im = ‖ξ‖ * Real.sin φ := (Complex.norm_mul_sin_arg ξ).symm
  have hcos : ∀ θ : ℝ,
      ξ.re * Real.cos θ + ξ.im * Real.sin θ = ‖ξ‖ * Real.cos (θ - φ) := fun θ => by
    rw [hre, him, Real.cos_sub]; ring
  simp_rw [hcos]
  let h : ℝ → ℂ := fun u => Complex.exp (Complex.I * ((ρ * freqNorm L k : ℝ) : ℂ) * (Real.cos u : ℂ))
  have hper : Function.Periodic h (2 * Real.pi) := fun u => by
    dsimp only [h]; rw [Real.cos_add_two_pi]
  have heq_h : ∀ θ : ℝ,
      Complex.exp (Complex.I * ((ρ * (‖ξ‖ * Real.cos (θ - φ)) : ℝ) : ℂ)) = h (θ - φ) := fun θ => by
    dsimp only [h, freqNorm, ξ]
    congr 1; push_cast; ring
  simp_rw [heq_h]
  have hshift := intervalIntegral.integral_comp_sub_right h φ (a := 0) (b := 2 * Real.pi)
  rw [hshift, zero_sub]
  have hper_eq := hper.intervalIntegral_add_eq (t := -φ) (s := 0)
  rw [zero_add, show -φ + 2 * Real.pi = 2 * Real.pi - φ by ring] at hper_eq
  exact hper_eq

private lemma norm_circleMultiplier_le_one (r : ℝ) : ‖circleMultiplier r‖ ≤ 1 := by
  unfold circleMultiplier
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (r : ℂ) * (Real.cos θ : ℂ))‖ ≤ 2 * Real.pi := by
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (r : ℂ) * (Real.cos θ : ℂ))‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Complex.exp (Complex.I * (r : ℂ) * (Real.cos θ : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      _ = 2 * Real.pi := by simp
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (r : ℂ) * (Real.cos θ : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma mFourierCoeff_toLp_eq {f : T2 → ℂ} (hf : MemLp f 2 (MeasureTheory.volume : Measure T2))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (hf.toLp f) k = UnitAddTorus.mFourierCoeff f k := by
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- bad-set Plancherel circle-step bound.
For a root set `R_set ⊆ B(0, H)` of measure `(η / 3) π H²` and a globally `η`-sparse bad set `B_set`,
the average hit probability after stepping by `w + ρ e^{iθ}` (`‖w‖ ≤ 8 H`, `H / 2 ≤ ρ ≤ 2 H`)
is at most `C_bad * η^(1/5)`. -/
theorem bad_set_circle_step_bound {H η ρ : ℝ} (hH : 2 ≤ H) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {R_set B_set : Set ℂ} (hRm : MeasurableSet R_set) (hRsub : R_set ⊆ Metric.ball (0 : ℂ) H)
    (hRvol : MeasureTheory.volume.real R_set = (η / 3) * (Real.pi * H ^ 2))
    (hBm : MeasurableSet B_set)
    (hB_sparse : ∀ x₀ : ℂ, MeasureTheory.volume.real (B_set ∩ Metric.ball x₀ H) ≤ η * (Real.pi * H ^ 2))
    (w : ℂ) (hw : ‖w‖ ≤ 8 * H) (hρ_lo : H / 2 ≤ ρ) (hρ_hi : ρ ≤ 2 * H) :
    (1 / MeasureTheory.volume.real R_set) * (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x in R_set,
          (if x + w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ B_set then (1 : ℝ) else 0)
    ≤ C_bad * η ^ ((1 : ℝ) / 5) := by
  have hHpos : 0 < H := by linarith
  have hρpos : 0 < ρ := by linarith
  let L : ℝ := 100 * H
  have hLpos : 0 < L := by dsimp only [L]; positivity
  -- Periodize `1_{R_set}` (on `B(0, H)`) and `1_{B_set}` (on `B(0, 12 H)`) onto `T2` with period `L = 100 H`.
  let fR : ℂ → ℝ := fun z => if z ∈ R_set then 1 else 0
  let gB : ℂ → ℝ := fun z => if z ∈ B_set then 1 else 0
  have hfR_meas : Measurable fR := Measurable.ite hRm measurable_const measurable_const
  have hgB_meas : Measurable gB := Measurable.ite hBm measurable_const measurable_const
  let f : T2 → ℝ := periodize L H fR
  let g : T2 → ℝ := periodize L (12 * H) gB
  have hf_meas : Measurable f := periodize_measurable hfR_meas
  have hg_meas : Measurable g := periodize_measurable hgB_meas
  have hf_01 : ∀ x : T2, f x = 0 ∨ f x = 1 := fun x => by
    dsimp only [f, periodize, fR]; split_ifs <;> simp
  have hg_01 : ∀ x : T2, g x = 0 ∨ g x = 1 := fun x => by
    dsimp only [g, periodize, gB]; split_ifs <;> simp
  have hf_mem : ∀ x : T2, f x ∈ Icc (0 : ℝ) 1 := fun x => by
    rcases hf_01 x with h | h <;> simp [h]
  have hg_mem : ∀ x : T2, g x ∈ Icc (0 : ℝ) 1 := fun x => by
    rcases hg_01 x with h | h <;> simp [h]
  -- Step 1: Identify the inner planar integral with `L^2 * ∫_{T2} f(x) g(shiftL L (w + ρ e^{iθ}) x)`.
  have hinner_eq : ∀ θ : ℝ,
      ∫ x in R_set,
        (if x + w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ B_set then (1 : ℝ) else 0) =
      L ^ 2 * ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) := by
    intro θ
    rw [integral_T2_eq_integral_box_real hLpos]
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
    rw [← mul_assoc, mul_one_div_cancel hL2, one_mul]
    change ∫ x in R_set,
        (if x + w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ B_set then (1 : ℝ) else 0) =
      ∫ z in box L, f (toTorus L z) * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (toTorus L z))
    rw [← integral_indicator hRm, ← integral_indicator (measurableSet_box L)]
    congr 1; ext z
    have hR_box : R_set ⊆ box L := hRsub.trans (ball_subset_box (by dsimp only [L]; linarith))
    by_cases hzR : z ∈ R_set
    · have hzb : z ∈ box L := hR_box hzR
      have hzH : z ∈ Metric.ball (0 : ℂ) H := hRsub hzR
      have hf_val : f (toTorus L z) = 1 := by
        dsimp only [f]
        rw [periodize_toTorus_of_mem_ball hLpos (by dsimp only [L]; linarith) fR hzH]
        simp [fR, hzR]
      have hstep_ball : z + (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈
          Metric.ball (0 : ℂ) (12 * H) := by
        rw [Metric.mem_ball, dist_zero_right] at hzH ⊢
        have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        calc ‖z + (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖
            ≤ ‖z‖ + ‖w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := norm_add_le _ _
          _ ≤ ‖z‖ + (‖w‖ + ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) := by
              gcongr; exact norm_add_le _ _
          _ = ‖z‖ + (‖w‖ + ρ) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hexp1, mul_one]
          _ < 12 * H := by linarith
      have hg_val : g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (toTorus L z)) =
          if z + w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ B_set then 1 else 0 := by
        dsimp only [g]
        rw [shiftL_toTorus,
          periodize_toTorus_of_mem_ball hLpos (by dsimp only [L]; linarith) gB hstep_ball]
        simp only [gB, add_assoc]
      rw [Set.indicator_of_mem hzR, Set.indicator_of_mem hzb, hf_val, one_mul, hg_val]
    · rw [Set.indicator_of_notMem hzR]
      by_cases hzb : z ∈ box L
      · rw [Set.indicator_of_mem hzb]
        have hf_val : f (toTorus L z) = 0 := by
          dsimp only [f, periodize]
          rw [fromTorus_toTorus_of_mem_box hLpos hzb]
          split_ifs
          · simp [fR, hzR]
          · rfl
        rw [hf_val, zero_mul]
      · rw [Set.indicator_of_notMem hzb]
  -- Step 2: Compute `L¹` and `L²` norms of `f` and `g` on `T2`.
  have hf_int_eq : ∫ x : T2, f x = (1 / L ^ 2) * MeasureTheory.volume.real R_set := by
    rw [integral_T2_eq_integral_box_real hLpos]
    congr 1
    have hR_box : R_set ⊆ box L := hRsub.trans (ball_subset_box (by dsimp only [L]; linarith))
    have heq : ∫ z in box L, f (toTorus L z) = ∫ _ in R_set, (1 : ℝ) := by
      rw [← integral_indicator (measurableSet_box L), ← integral_indicator hRm]
      congr 1; ext z
      by_cases hzR : z ∈ R_set
      · have hzb : z ∈ box L := hR_box hzR
        rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzR]
        dsimp only [f]
        rw [periodize_toTorus_of_mem_ball hLpos (by dsimp only [L]; linarith) fR (hRsub hzR)]
        simp [fR, hzR]
      · rw [Set.indicator_of_notMem hzR]
        by_cases hzb : z ∈ box L
        · rw [Set.indicator_of_mem hzb]
          dsimp only [f, periodize]
          rw [fromTorus_toTorus_of_mem_box hLpos hzb]
          split_ifs <;> simp [fR, hzR]
        · rw [Set.indicator_of_notMem hzb]
    change ∫ z in box L, f (toTorus L z) = MeasureTheory.volume.real R_set
    rw [heq, setIntegral_const, smul_eq_mul, mul_one]
  have hf_int_le : ∫ x : T2, f x ≤ η := by
    rw [hf_int_eq, hRvol]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hcalc : (1 / L ^ 2) * ((η / 3) * (Real.pi * H ^ 2)) = (Real.pi / 30000) * η := by
      dsimp only [L]; field_simp [hHpos.ne']; ring
    rw [hcalc]
    nlinarith
  have hg_int_eq : ∫ x : T2, g x = (1 / L ^ 2) * MeasureTheory.volume.real (B_set ∩ Metric.ball (0 : ℂ) (12 * H)) := by
    rw [integral_T2_eq_integral_box_real hLpos]
    congr 1
    have hB12_box : B_set ∩ Metric.ball (0 : ℂ) (12 * H) ⊆ box L :=
      Set.inter_subset_right.trans (ball_subset_box (by dsimp only [L]; linarith))
    have heq : ∫ z in box L, g (toTorus L z) = ∫ _ in B_set ∩ Metric.ball (0 : ℂ) (12 * H), (1 : ℝ) := by
      rw [← integral_indicator (measurableSet_box L), ← integral_indicator (hBm.inter measurableSet_ball)]
      congr 1; ext z
      by_cases hz : z ∈ B_set ∩ Metric.ball (0 : ℂ) (12 * H)
      · have hzb : z ∈ box L := hB12_box hz
        rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hz]
        dsimp only [g]
        rw [periodize_toTorus_of_mem_ball hLpos (by dsimp only [L]; linarith) gB hz.2]
        simp [gB, hz.1]
      · rw [Set.indicator_of_notMem hz]
        by_cases hzb : z ∈ box L
        · rw [Set.indicator_of_mem hzb]
          dsimp only [g, periodize]
          rw [fromTorus_toTorus_of_mem_box hLpos hzb]
          split_ifs with hb
          · have hnotB : z ∉ B_set := fun hB => hz ⟨hB, hb⟩
            simp [gB, hnotB]
          · rfl
        · rw [Set.indicator_of_notMem hzb]
    change ∫ z in box L, g (toTorus L z) = MeasureTheory.volume.real (B_set ∩ Metric.ball (0 : ℂ) (12 * H))
    rw [heq, setIntegral_const, smul_eq_mul, mul_one]
  have hg_int_le : ∫ x : T2, g x ≤ η := by
    rw [hg_int_eq]
    have hcov12 := volume_bad_ball_mul_le 12 hHpos hη0.le hB_sparse
    norm_num at hcov12
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc (1 / L ^ 2) * MeasureTheory.volume.real (B_set ∩ Metric.ball (0 : ℂ) (12 * H))
        ≤ (1 / L ^ 2) * (625 * η * (Real.pi * H ^ 2)) :=
          mul_le_mul_of_nonneg_left hcov12 (by positivity)
      _ = (625 * Real.pi / 10000) * η := by
          dsimp only [L]; field_simp [hHpos.ne']; ring
      _ ≤ η := by nlinarith
  -- Step 3: Lift `f, g` to `L²(T2, ℂ)` and apply Parseval.
  let fc : T2 → ℂ := fun x => (f x : ℂ)
  let gc : T2 → ℂ := fun x => (g x : ℂ)
  have hfc_Lp : MemLp fc 2 (MeasureTheory.volume : Measure T2) :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hf_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        simp only [fc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]
        exact (hf_mem x).2)
  have hgc_Lp : MemLp gc 2 (MeasureTheory.volume : Measure T2) :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        simp only [gc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_mem x).1]
        exact (hg_mem x).2)
  let fhat : (Fin 2 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff fc
  let ghat : (Fin 2 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff gc
  -- `L¹` sup bounds on Fourier coefficients: `‖fhat k‖ ≤ η`, `‖ghat k‖ ≤ η`.
  have hfhat_le : ∀ k, ‖fhat k‖ ≤ η := fun k => by
    dsimp only [fhat, UnitAddTorus.mFourierCoeff]
    calc ‖∫ t : T2, UnitAddTorus.mFourier (-k) t • fc t‖
        ≤ ∫ t : T2, ‖UnitAddTorus.mFourier (-k) t • fc t‖ := norm_integral_le_integral_norm _
      _ = ∫ t : T2, f t := by
          congr 1; ext t
          rw [norm_smul, norm_mFourier_apply, one_mul]
          simp [fc, abs_of_nonneg (hf_mem t).1]
      _ ≤ η := hf_int_le
  have hghat_le : ∀ k, ‖ghat k‖ ≤ η := fun k => by
    dsimp only [ghat, UnitAddTorus.mFourierCoeff]
    calc ‖∫ t : T2, UnitAddTorus.mFourier (-k) t • gc t‖
        ≤ ∫ t : T2, ‖UnitAddTorus.mFourier (-k) t • gc t‖ := norm_integral_le_integral_norm _
      _ = ∫ t : T2, g t := by
          congr 1; ext t
          rw [norm_smul, norm_mFourier_apply, one_mul]
          simp [gc, abs_of_nonneg (hg_mem t).1]
      _ ≤ η := hg_int_le
  -- `L²` Parseval bounds: `∑' k, ‖fhat k‖² ≤ η` and `∑' k, ‖ghat k‖² ≤ η`.
  have hf_parseval : HasSum (fun k => ‖fhat k‖ ^ 2) (∫ t : T2, f t) := by
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff (hfc_Lp.toLp fc)
    have hcoeff : (fun k => ‖UnitAddTorus.mFourierCoeff (hfc_Lp.toLp fc) k‖ ^ 2) =
        fun k => ‖fhat k‖ ^ 2 := by
      ext k; dsimp only [fhat]; rw [mFourierCoeff_toLp_eq hfc_Lp k]
    have hint : ∫ t : T2, ‖(hfc_Lp.toLp fc) t‖ ^ 2 = ∫ t : T2, f t := by
      refine integral_congr_ae ?_
      filter_upwards [hfc_Lp.coeFn_toLp] with t ht
      rw [ht]
      simp only [fc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rcases hf_01 t with h | h <;> simp [h]
    rwa [hcoeff, hint] at hp
  have hg_parseval : HasSum (fun k => ‖ghat k‖ ^ 2) (∫ t : T2, g t) := by
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff (hgc_Lp.toLp gc)
    have hcoeff : (fun k => ‖UnitAddTorus.mFourierCoeff (hgc_Lp.toLp gc) k‖ ^ 2) =
        fun k => ‖ghat k‖ ^ 2 := by
      ext k; dsimp only [ghat]; rw [mFourierCoeff_toLp_eq hgc_Lp k]
    have hint : ∫ t : T2, ‖(hgc_Lp.toLp gc) t‖ ^ 2 = ∫ t : T2, g t := by
      refine integral_congr_ae ?_
      filter_upwards [hgc_Lp.coeFn_toLp] with t ht
      rw [ht]
      simp only [gc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rcases hg_01 t with h | h <;> simp [h]
    rwa [hcoeff, hint] at hp
  have hprod_summable : Summable (fun k : Fin 2 → ℤ => ‖fhat k‖ * ‖ghat k‖) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((hf_parseval.summable.add hg_parseval.summable).mul_left (1 / 2 : ℝ))
    have := sq_nonneg (‖fhat k‖ - ‖ghat k‖)
    nlinarith
  -- Step 4: Parseval expansion for each `θ`, followed by `integral_tsum_of_summable_integral_norm`.
  have hparseval_θ : ∀ θ : ℝ,
      ((∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) : ℝ) : ℂ) =
        ∑' k : Fin 2 → ℤ,
          conj (fhat k) * ghat k *
            UnitAddTorus.mFourier k (toTorus L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    intro θ
    set v : ℂ := w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let gv : T2 → ℂ := fun x => gc (shiftL L v x)
    have hgv_Lp : MemLp gv 2 (MeasureTheory.volume : Measure T2) :=
      MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp hg_meas).comp
        (measurable_shiftL_right L v)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          simp only [gv, gc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_mem _).1]
          exact (hg_mem _).2)
    have hp := UnitAddTorus.hasSum_prod_mFourierCoeff (hfc_Lp.toLp fc) (hgv_Lp.toLp gv)
    have hcoeff : (fun k => conj (UnitAddTorus.mFourierCoeff (hfc_Lp.toLp fc) k) *
        UnitAddTorus.mFourierCoeff (hgv_Lp.toLp gv) k) =
      fun k => conj (fhat k) * ghat k * UnitAddTorus.mFourier k (toTorus L v) := by
      ext k
      rw [mFourierCoeff_toLp_eq hfc_Lp k, mFourierCoeff_toLp_eq hgv_Lp k]
      dsimp only [fhat, ghat, gv]
      rw [mFourierCoeff_shiftL L v gc k]
      ring
    have hint : ∫ t : T2, conj ((hfc_Lp.toLp fc) t) * (hgv_Lp.toLp gv) t =
        ((∫ x : T2, f x * g (shiftL L v x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hfc_Lp.coeFn_toLp, hgv_Lp.coeFn_toLp] with t h1 h2
      rw [h1, h2]
      simp [fc, gv, gc]
    rw [hcoeff, hint] at hp
    exact hp.tsum_eq.symm
  -- Integrate the Parseval series over `θ ∈ 0..2π`.
  have htsum_int :
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) : ℝ) : ℂ) =
        ∑' k : Fin 2 → ℤ,
          conj (fhat k) * ghat k * UnitAddTorus.mFourier k (toTorus L w) *
            circleMultiplier (ρ * freqNorm L k) := by
    let term : (Fin 2 → ℤ) → ℝ → ℂ := fun k θ =>
      conj (fhat k) * ghat k *
        UnitAddTorus.mFourier k (toTorus L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    have hterm_norm : ∀ k θ, ‖term k θ‖ = ‖fhat k‖ * ‖ghat k‖ := fun k θ => by
      dsimp only [term]
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_mFourier_apply, mul_one]
    have hterm_meas : ∀ k, Measurable (term k) := fun k => by
      dsimp only [term]
      refine measurable_const.mul ?_
      have harg : Measurable (fun θ : ℝ => w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        fun_prop
      exact (UnitAddTorus.mFourier k).continuous.measurable.comp ((measurable_toTorus L).comp harg)
    have hterm_int : ∀ k, Integrable (term k) (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun k => by
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine ⟨(hterm_meas k).aestronglyMeasurable, HasFiniteIntegral.of_bounded
        (C := ‖fhat k‖ * ‖ghat k‖) (Eventually.of_forall fun θ => by rw [hterm_norm])⟩
    have hnorm_sum : Summable (fun k => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖term k θ‖) := by
      have heq : (fun k => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖term k θ‖) =
          fun k => (2 * Real.pi) * (‖fhat k‖ * ‖ghat k‖) := by
        ext k
        simp_rw [hterm_norm]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
      rw [heq]
      exact hprod_summable.mul_left (2 * Real.pi)
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hnorm_sum
    have hLHS : (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∑' k, term k θ := by
      push_cast
      rw [one_div, intervalIntegral.integral_of_le (by positivity), ← integral_complex_ofReal]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => hparseval_θ θ
    rw [hLHS, ← hswap, ← tsum_mul_left]
    congr 1; ext k
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, angular_avg_mFourier_toTorus]
    ring
  -- Step 5: Bound the `tsum` via `plancherel_cutoff_bound` and `bad_set_eta_exponent`.
  have htsum_bound :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) ≤
      109 * η ^ ((6 : ℝ) / 5) := by
    let u : (Fin 2 → ℤ) → ℝ := fun k =>
      ‖fhat k‖ * ‖ghat k‖ * ‖circleMultiplier (ρ * freqNorm L k)‖
    have hu_nn : ∀ k, 0 ≤ u k := fun k => by dsimp only [u]; positivity
    have hu_sum : Summable u := by
      refine Summable.of_nonneg_of_le hu_nn (fun k => ?_) hprod_summable
      dsimp only [u]
      calc ‖fhat k‖ * ‖ghat k‖ * ‖circleMultiplier (ρ * freqNorm L k)‖
          ≤ ‖fhat k‖ * ‖ghat k‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_circleMultiplier_le_one _) (by positivity)
        _ = ‖fhat k‖ * ‖ghat k‖ := mul_one _
    have hnorm_le_tsum :
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) ≤
        ∑' k : Fin 2 → ℤ, u k := by
      have hnn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) := by
        refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_)
        exact integral_nonneg fun x => mul_nonneg (hf_mem x).1 (hg_mem _).1
      have h1 : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) =
          ‖(((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [h1, htsum_int]
      refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
      · refine hu_sum.congr fun k => ?_
        dsimp only [u]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mFourier_apply, mul_one]
      · congr 1; ext k
        dsimp only [u]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mFourier_apply, mul_one]
    refine hnorm_le_tsum.trans ?_
    -- Choose cutoff `K = η^(-2/5) ≥ 1`, `N = ⌊K⌋₊`, `Low = [-N, N]²`.
    let K : ℝ := η ^ (-(2 : ℝ) / 5)
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)
    have hK_pos : 0 < K := by linarith
    let N : ℕ := Nat.floor K
    have hN_le : (N : ℝ) ≤ K := Nat.floor_le hK_pos.le
    have hK_lt : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
    let Low : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hLow_card : (Low.card : ℝ) ≤ 9 * K ^ 2 := by
      have hIcc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        rw [Int.card_Icc]; omega
      have hc : Low.card = (2 * N + 1) ^ 2 := by
        simp [Low, Fintype.card_piFinset, hIcc]
      rw [hc]; push_cast
      nlinarith
    -- Apply `plancherel_cutoff_bound` to every finite `S ⊇ Low`.
    refine hu_sum.tsum_le_of_sum_le fun S' => ?_
    let S : Finset (Fin 2 → ℤ) := S' ∪ Low
    have hS'_le : ∑ k ∈ S', u k ≤ ∑ k ∈ S, u k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ => hu_nn k
    refine hS'_le.trans ?_
    have hf_l2 : ∑ k ∈ S, ‖fhat k‖ ^ 2 ≤ η := by
      have h1 : ∑ k ∈ S, ‖fhat k‖ ^ 2 ≤ ∑' k, ‖fhat k‖ ^ 2 :=
        hf_parseval.summable.sum_le_tsum S (fun k _ => sq_nonneg _)
      rw [hf_parseval.tsum_eq] at h1
      exact h1.trans hf_int_le
    have hg_l2 : ∑ k ∈ S, ‖ghat k‖ ^ 2 ≤ η := by
      have h1 : ∑ k ∈ S, ‖ghat k‖ ^ 2 ≤ ∑' k, ‖ghat k‖ ^ 2 :=
        hg_parseval.summable.sum_le_tsum S (fun k _ => sq_nonneg _)
      rw [hg_parseval.tsum_eq] at h1
      exact h1.trans hg_int_le
    have hm_hi : ∀ k ∈ S \ Low, ‖circleMultiplier (ρ * freqNorm L k)‖ ≤ 100 / Real.sqrt K := by
      intro k hk
      have hnot : k ∉ Low := (Finset.mem_sdiff.mp hk).2
      have hk_large : K < max |(k 0 : ℝ)| |(k 1 : ℝ)| := by
        by_contra hle
        push Not at hle
        apply hnot
        rw [Fintype.mem_piFinset]
        intro i
        have hi_le : |(k i : ℝ)| ≤ K := by
          fin_cases i
          · exact (le_max_left _ _).trans hle
          · exact (le_max_right _ _).trans hle
        have hi_int : |(k i : ℝ)| < (N : ℝ) + 1 := hi_le.trans_lt hK_lt
        rw [abs_lt] at hi_int
        rw [Finset.mem_Icc]
        constructor
        · have h1 : (-(N : ℤ) : ℝ) < (k i : ℝ) + 1 := by push_cast; linarith
          exact Int.le_of_lt_add_one (by exact_mod_cast h1)
        · exact Int.le_of_lt_add_one (by exact_mod_cast hi_int.2)
      have hfn_lb : (2 * Real.pi / L) * K ≤ freqNorm L k := by
        have hre_le : |(freqVec L k).re| ≤ freqNorm L k := Complex.abs_re_le_norm (freqVec L k)
        have him_le : |(freqVec L k).im| ≤ freqNorm L k := Complex.abs_im_le_norm (freqVec L k)
        have hpos_c : 0 < 2 * Real.pi / L := by positivity
        have hre_eq : |(freqVec L k).re| = (2 * Real.pi / L) * |(k 0 : ℝ)| := by
          simp only [freqVec, abs_mul, abs_of_pos hpos_c]
        have him_eq : |(freqVec L k).im| = (2 * Real.pi / L) * |(k 1 : ℝ)| := by
          simp only [freqVec, abs_mul, abs_of_pos hpos_c]
        have hmax_le : (2 * Real.pi / L) * max |(k 0 : ℝ)| |(k 1 : ℝ)| ≤ freqNorm L k := by
          rw [mul_max_of_nonneg _ _ hpos_c.le]
          exact max_le (hre_eq ▸ hre_le) (him_eq ▸ him_le)
        exact (mul_le_mul_of_nonneg_left hk_large.le hpos_c.le).trans hmax_le
      have hρfn_lb : (3 / 100 : ℝ) * K ≤ ρ * freqNorm L k := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        calc (3 / 100 : ℝ) * K
            ≤ (Real.pi / 100) * K := by nlinarith
          _ = (H / 2) * ((2 * Real.pi / L) * K) := by dsimp only [L]; field_simp [hHpos.ne']
          _ ≤ ρ * freqNorm L k := mul_le_mul hρ_lo hfn_lb (by positivity) hρpos.le
      have hsqrt_lb : (1 / 10 : ℝ) * Real.sqrt K ≤ Real.sqrt (1 + ρ * freqNorm L k) := by
        have h1 : (1 / 100 : ℝ) * K ≤ 1 + ρ * freqNorm L k := by linarith
        calc (1 / 10 : ℝ) * Real.sqrt K
            = Real.sqrt (1 / 100 : ℝ) * Real.sqrt K := by
              rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt ((1 / 100 : ℝ) * K) := (Real.sqrt_mul (by norm_num) K).symm
          _ ≤ Real.sqrt (1 + ρ * freqNorm L k) := Real.sqrt_le_sqrt h1
      have hcm := circleMultiplier_norm_le (mul_nonneg hρpos.le (norm_nonneg (freqVec L k)))
      calc ‖circleMultiplier (ρ * freqNorm L k)‖
          ≤ 10 / Real.sqrt (1 + ρ * freqNorm L k) := hcm
        _ ≤ 10 / ((1 / 10 : ℝ) * Real.sqrt K) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lb
        _ = 100 / Real.sqrt K := by ring
    have hpc := plancherel_cutoff_bound S Low Finset.subset_union_right
      (a := fun k => ‖fhat k‖) (b := fun k => ‖ghat k‖)
      (m := fun k => ‖circleMultiplier (ρ * freqNorm L k)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hK_pos (by norm_num : (0 : ℝ) ≤ 100) hη0.le hη0.le
      (fun k _ => hfhat_le k) (fun k _ => hghat_le k)
      (fun k _ => norm_circleMultiplier_le_one _)
      hm_hi hf_l2 hg_l2
    have hopt := bad_set_eta_exponent (C₁ := 9) (C₂ := 100) hη0
    dsimp only at hopt
    have hsq_η : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0.le
    calc ∑ k ∈ S, u k
        ≤ (Low.card : ℝ) * η * η + (100 / Real.sqrt K) * Real.sqrt η * Real.sqrt η := hpc
      _ = (Low.card : ℝ) * η ^ 2 + (100 / Real.sqrt K) * η := by
          rw [mul_assoc (100 / Real.sqrt K), hsq_η]; ring
      _ ≤ 9 * K ^ 2 * η ^ 2 + (100 / Real.sqrt K) * η := by
          have h1 : (Low.card : ℝ) * η ^ 2 ≤ (9 * K ^ 2) * η ^ 2 :=
            mul_le_mul_of_nonneg_right hLow_card (sq_nonneg η)
          linarith
      _ = (9 + 100) * η ^ ((6 : ℝ) / 5) := hopt
      _ = 109 * η ^ ((6 : ℝ) / 5) := by norm_num
  -- Step 6: Combine with `L^2 / MeasureTheory.volume.real R_set ≤ 10000 / η`.
  simp_rw [hinner_eq]
  rw [intervalIntegral.integral_const_mul]
  have hfactor : (1 / MeasureTheory.volume.real R_set) * L ^ 2 ≤ 10000 / η := by
    rw [hRvol]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have heq : (1 / ((η / 3) * (Real.pi * H ^ 2))) * L ^ 2 = 30000 / (Real.pi * η) := by
      dsimp only [L]; field_simp [Real.pi_ne_zero, hη0.ne', hHpos.ne']; ring
    rw [heq]
    calc 30000 / (Real.pi * η)
        ≤ 30000 / (3 * η) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 10000 / η := by field_simp [hη0.ne']; ring
  have hnn_int : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_)
    exact integral_nonneg fun x => mul_nonneg (hf_mem x).1 (hg_mem _).1
  have hrpow : (1 / η) * η ^ ((6 : ℝ) / 5) = η ^ ((1 : ℝ) / 5) := by
    rw [one_div, ← Real.rpow_neg_one η, ← Real.rpow_add hη0]
    congr 1; norm_num
  calc (1 / MeasureTheory.volume.real R_set) * (1 / (2 * Real.pi)) *
        (L ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x))
      = ((1 / MeasureTheory.volume.real R_set) * L ^ 2) *
          ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ x : T2, f x * g (shiftL L (w + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)) := by
        ring
    _ ≤ (10000 / η) * (109 * η ^ ((6 : ℝ) / 5)) :=
        mul_le_mul hfactor htsum_bound hnn_int (by positivity)
    _ = 1090000 * ((1 / η) * η ^ ((6 : ℝ) / 5)) := by ring
    _ = 1090000 * η ^ ((1 : ℝ) / 5) := by rw [hrpow]
    _ ≤ C_bad * η ^ ((1 : ℝ) / 5) := by
        dsimp only [C_bad]
        have hpos : 0 ≤ η ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hη0.le _
        nlinarith

/-! ### 5. Bounded-density transport, `TorusSmoothingProp`, and local smoothing corollary -/

/-- Bounded-density transport:
if `S ⊆ B(0, R)` has density `≥ c > 0` inside `B(0, R)`, then the average of any nonnegative
integrable function `g` on `S` is at most `c⁻¹` times its average on `B(0, R)`. -/
theorem bounded_density_transport {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    {S : Set ℂ} (hSsub : S ⊆ Metric.ball (0 : ℂ) R)
    (hSvol : c * (Real.pi * R ^ 2) ≤ MeasureTheory.volume.real S)
    {g : ℂ → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g (Metric.ball (0 : ℂ) R) MeasureTheory.volume) :
    (1 / MeasureTheory.volume.real S) * ∫ z in S, g z ≤
      (1 / c) * ((1 / (Real.pi * R ^ 2)) * ∫ z in Metric.ball (0 : ℂ) R, g z) := by
  have hSpos : 0 < MeasureTheory.volume.real S := lt_of_lt_of_le (by positivity) hSvol
  have hint_le : ∫ z in S, g z ≤ ∫ z in Metric.ball (0 : ℂ) R, g z :=
    setIntegral_mono_set hg_int (Eventually.of_forall hg_nn) (Eventually.of_forall hSsub)
  have hint_nn : 0 ≤ ∫ z in S, g z := setIntegral_nonneg_of_ae (Eventually.of_forall fun z => hg_nn z)
  have hinv_le : 1 / MeasureTheory.volume.real S ≤ 1 / (c * (Real.pi * R ^ 2)) :=
    one_div_le_one_div_of_le (by positivity) hSvol
  calc (1 / MeasureTheory.volume.real S) * ∫ z in S, g z
      ≤ (1 / (c * (Real.pi * R ^ 2))) * ∫ z in Metric.ball (0 : ℂ) R, g z :=
        mul_le_mul hinv_le hint_le hint_nn (by positivity)
    _ = (1 / c) * ((1 / (Real.pi * R ^ 2)) * ∫ z in Metric.ball (0 : ℂ) R, g z) := by ring

#print axioms fromTorus_toTorus
#print axioms periodize_mem_Icc
#print axioms periodize_measurable
#print axioms integral_T2_eq_integral_box
#print axioms torusDiskAvg_periodize_eq_diskAvg
#print axioms phi_periodize_integral_eq
#print axioms local_phi_le_torus_phi
#print axioms phi_colorInd_integral_eq_zero
#print axioms phi_periodize_colorInd_integral_eq_zero
#print axioms exists_subset_ball_measure_eq
#print axioms volume_bad_ball_mul_le
#print axioms volume_bad_ball10_le
#print axioms bad_set_circle_step_bound
#print axioms bounded_density_transport

end Graham.Periodization
