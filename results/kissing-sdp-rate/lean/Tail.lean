import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed concentration bound (`lem:tail`)

Formalizes Lemma 2 (`lem:tail`) of the paper: extending Salmon's concentration
argument to arbitrary finite real linear combinations of Gegenbauer polynomials
with signed coefficients, conditional on the Perron subharmonic envelope domination
and Salmon's vertical-integral and slope estimates (arXiv:2610.21263v1, Lemma 3.9
and Theorem 4.8).
-/

open MeasureTheory Filter Topology Real
open scoped FourierTransform ComplexConjugate ENNReal NNReal

namespace KissingSDP

/-- The probability measure `ν` on `ℝ` with density `ω` supported on `[-1, 1]`. -/
noncomputable def sphericalPairMeasure (ω : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1) ω t))

/-- The spherical Laplace transform `ĝ(z) = ∫ exp(n z t) g(t) dν(t)`. -/
noncomputable def laplaceTransform (n : ℕ) (ν : Measure ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp ((n : ℂ) * z * (t : ℂ)) * (g t : ℂ) ∂ν

/-- The `j`-th mode transform `I_j(z) = ∫ exp(n z t) P_j(t) dν(t)`. -/
noncomputable def modeTransform (n : ℕ) (ν : Measure ℝ) (P : ℕ → ℝ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  laplaceTransform n ν (P j) z

/-! ### Part 0: Extended-real exp/log, subharmonicity on `ℂ`, Perron envelope, and Salmon's definitions -/

/-- Monotone exponential map `EReal → ℝ≥0∞`, sending `⊥ ↦ 0`, `(r : ℝ) ↦ ofReal (exp r)`, `⊤ ↦ ⊤`. -/
noncomputable def erealExp : EReal → ℝ≥0∞
  | ⊥ => 0
  | ⊤ => ⊤
  | (r : ℝ) => ENNReal.ofReal (Real.exp r)

/-- Monotone logarithm map `ℝ≥0∞ → EReal`, sending `0 ↦ ⊥`, `⊤ ↦ ⊤`,
and positive finite `x ↦ (Real.log x.toReal : EReal)`. -/
noncomputable def erealLog (x : ℝ≥0∞) : EReal :=
  if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal)

@[simp] lemma erealExp_bot : erealExp ⊥ = 0 := rfl
@[simp] lemma erealExp_top : erealExp ⊤ = ⊤ := rfl
@[simp] lemma erealExp_coe (r : ℝ) : erealExp (r : EReal) = ENNReal.ofReal (Real.exp r) := rfl

@[simp] lemma erealLog_zero : erealLog 0 = ⊥ := by simp [erealLog]
@[simp] lemma erealLog_top : erealLog ⊤ = ⊤ := by simp [erealLog]

lemma erealLog_ofReal_pos {r : ℝ} (hr : 0 < r) :
    erealLog (ENNReal.ofReal r) = (Real.log r : EReal) := by
  have h0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  have ht : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  simp [erealLog, h0, ht, ENNReal.toReal_ofReal hr.le]

lemma erealExp_mono : Monotone erealExp := by
  intro a b hab
  cases a using EReal.rec with
  | bot => simp
  | top =>
    have hb : b = ⊤ := top_unique hab
    subst hb; simp
  | coe ra =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le.mpr (EReal.bot_lt_coe ra))
    | top => simp
    | coe rb =>
      simp only [erealExp_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (EReal.coe_le_coe_iff.mp hab))

lemma erealLog_mono : Monotone erealLog := by
  intro a b hab
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hbtop : b = ⊤
  · subst hbtop; simp
  have hb0 : b ≠ 0 := fun h => ha0 (le_antisymm (hab.trans h.le) zero_le)
  have hatop : a ≠ ⊤ := fun h => hbtop (top_unique (h ▸ hab))
  simp only [erealLog, ha0, hb0, hatop, hbtop, ↓reduceIte]
  exact EReal.coe_le_coe_iff.mpr (Real.log_le_log (ENNReal.toReal_pos ha0 hatop)
    (ENNReal.toReal_mono hbtop hab))

@[simp] lemma erealExp_erealLog (x : ℝ≥0∞) : erealExp (erealLog x) = x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hxtop : x = ⊤
  · subst hxtop; simp
  simp only [erealLog, hx0, hxtop, ↓reduceIte, erealExp_coe]
  rw [Real.exp_log (ENNReal.toReal_pos hx0 hxtop), ENNReal.ofReal_toReal hxtop]

lemma ereal_div_pos_eq_mul_inv (x : EReal) {c : ℝ} (_hc : 0 < c) :
    x / (c : EReal) = x * ((c⁻¹ : ℝ) : EReal) := by
  have hinv : (c : EReal)⁻¹ = ((c⁻¹ : ℝ) : EReal) := rfl
  rw [div_eq_mul_inv, hinv]

lemma ereal_mul_le_mul_of_nonneg_left {c : ℝ} (hc : 0 ≤ c) {a b : EReal} (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  cases a using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hcpos]; exact bot_le
  | top =>
    have hb : b = ⊤ := top_unique hab
    subst hb; rfl
  | coe ra =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le.mpr (EReal.bot_lt_coe ra))
    | top => rw [EReal.coe_mul_top_of_pos hcpos]; exact le_top
    | coe rb =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hcpos.le

/-- A function `u : ℂ → [-∞, ∞)` is subharmonic on `ℂ` if it is upper semicontinuous,
never takes the value `+∞`, is not identically `-∞`, and satisfies the sub-mean-value
inequality on every circle against every continuous majorant. -/
structure IsSubharmonicOnC (u : ℂ → EReal) : Prop where
  lt_top : ∀ z, u z < ⊤
  not_identically_bot : ∃ z, u z ≠ ⊥
  usc : UpperSemicontinuous u
  submean : ∀ (c : ℂ) {r : ℝ}, 0 < r →
    ∀ (φ : ℂ → ℝ), Continuous φ → (∀ z ∈ Metric.sphere c r, u z ≤ (φ z : EReal)) →
      u c ≤ ((Real.circleAverage φ c r : ℝ) : EReal)

/-- Upper semicontinuous regularization `u*(z) = limsup_{ζ → z} u(ζ)` on `ℂ`. -/
noncomputable def uscReg (u : ℂ → EReal) (z : ℂ) : EReal :=
  Filter.limsup u (𝓝 z)

lemma le_uscReg (u : ℂ → EReal) (z : ℂ) : u z ≤ uscReg u z := by
  rw [uscReg, Filter.limsup_eq]
  refine le_sInf ?_
  rintro a ha
  exact ha.self_of_nhds

/-- Perron regularized subharmonic envelope `V = (sup { v subharmonic on ℂ : v ≤ ψ })*`. -/
noncomputable def perronV (ψ : ℂ → EReal) : ℂ → EReal :=
  uscReg (fun z => ⨆ (v : ℂ → EReal) (_ : IsSubharmonicOnC v) (_ : ∀ ζ, v ζ ≤ ψ ζ), v z)

lemma le_perronV {ψ v : ℂ → EReal} (hv : IsSubharmonicOnC v) (hψ : ∀ ζ, v ζ ≤ ψ ζ) (z : ℂ) :
    v z ≤ perronV ψ z := by
  refine le_trans ?_ (le_uscReg _ z)
  exact le_iSup₂_of_le v hv (le_iSup_of_le hψ le_rfl)

/-- Normalized log-modulus `n⁻¹ log (‖f z‖ / M)` in `EReal` (with value `⊥ = -∞` at zeros). -/
noncomputable def normLogMod (M : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : EReal :=
  if f z = 0 then ⊥ else (((Real.log ‖f z‖ - Real.log M) / (n : ℝ) : ℝ) : EReal)

lemma erealExp_two_mul_normLogMod {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℂ) (z : ℂ) :
    erealExp (((2 * (n : ℝ) : ℝ) : EReal) * normLogMod M n f z) =
      ENNReal.ofReal ((‖f z‖ / M) ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  by_cases hfz : f z = 0
  · simp only [normLogMod, hfz, ↓reduceIte]
    rw [EReal.coe_mul_bot_of_pos h2n]
    simp
  · simp only [normLogMod, hfz, ↓reduceIte, ← EReal.coe_mul, erealExp_coe]
    have hnorm : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
    have hEq : (2 * (n : ℝ)) * ((Real.log ‖f z‖ - Real.log M) / (n : ℝ)) =
        Real.log ((‖f z‖ / M) ^ 2) := by
      rw [Real.log_pow, Real.log_div hnorm.ne' hM.ne']
      push_cast
      field_simp [hnR.ne']
    rw [hEq, Real.exp_log (by positivity)]

lemma normLogMod_le_of_norm_le {M : ℝ} {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} {z : ℂ} {B : ℝ} (h : ‖f z‖ ≤ B) :
    normLogMod M n f z ≤ (((Real.log B - Real.log M) / (n : ℝ) : ℝ) : EReal) := by
  by_cases hfz : f z = 0
  · simp [normLogMod, hfz]
  · simp only [normLogMod, hfz, ↓reduceIte, EReal.coe_le_coe_iff]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnorm : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log hnorm h) _) hnR.le

/-- Upper semicontinuity of `normLogMod M n f` for any continuous `f : ℂ → ℂ`. -/
lemma upperSemicontinuous_normLogMod {M : ℝ} {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Continuous f) :
    UpperSemicontinuous (normLogMod M n f) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro z a ha
  cases a using EReal.rec with
  | bot => exact absurd ha (not_lt.mpr bot_le)
  | top =>
    exact Filter.Eventually.of_forall fun w => by
      by_cases h : f w = 0 <;> simp [normLogMod, h]
  | coe r =>
    have hnorm_lt : ‖f z‖ < Real.exp ((n : ℝ) * r + Real.log M) := by
      by_cases hfz : f z = 0
      · rw [hfz, norm_zero]; exact Real.exp_pos _
      · simp only [normLogMod, hfz, ↓reduceIte, EReal.coe_lt_coe_iff] at ha
        have h1 : Real.log ‖f z‖ < (n : ℝ) * r + Real.log M := by
          have := (div_lt_iff₀ hnR).mp ha
          linarith
        exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hfz)).mp h1
    have hopen : IsOpen {w : ℂ | ‖f w‖ < Real.exp ((n : ℝ) * r + Real.log M)} :=
      isOpen_lt (continuous_norm.comp hf) continuous_const
    filter_upwards [hopen.mem_nhds hnorm_lt] with w hw
    by_cases hfw : f w = 0
    · simp [normLogMod, hfw]
    · simp only [normLogMod, hfw, ↓reduceIte, EReal.coe_lt_coe_iff]
      have hlog : Real.log ‖f w‖ < (n : ℝ) * r + Real.log M :=
        (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hfw)).mpr hw
      exact (div_lt_iff₀ hnR).mpr (by linarith)

/-- For any nonzero entire function `f : ℂ → ℂ`, `M > 0`, and `n ≥ 1`, its normalized
log-modulus `n⁻¹ log (‖f z‖ / M)` is subharmonic on `ℂ` via Jensen's formula
(paper.tex, lines 132–133). -/
theorem isSubharmonicOnC_normLogMod {M : ℝ} {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hf0 : ∃ z₀, f z₀ ≠ 0) :
    IsSubharmonicOnC (normLogMod M n f) where
  lt_top z := by
    by_cases h : f z = 0 <;> simp [normLogMod, h]
  not_identically_bot := by
    rcases hf0 with ⟨z₀, hz₀⟩
    exact ⟨z₀, by simp [normLogMod, hz₀]⟩
  usc := upperSemicontinuous_normLogMod hn hf.continuous
  submean c r hr φ hφ hle := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    by_cases hfc : f c = 0
    · simp [normLogMod, hfc]
    simp only [normLogMod, hfc, ↓reduceIte, EReal.coe_le_coe_iff]
    have hf_cb : AnalyticOnNhd ℂ f (Metric.closedBall c |r|) := hf.mono (Set.subset_univ _)
    have hjensen : Real.log ‖f c‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) c r := by
      have hEq := hf_cb.circleAverage_log_norm hr.ne' hfc
      rw [hEq]
      have hsum_nonneg :
          0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall c |r|) u : ℝ) *
            Real.log (r * ‖c - u‖⁻¹) := by
        refine finsum_nonneg fun u => ?_
        by_cases hu : u ∈ Metric.closedBall c |r|
        · by_cases huc : u = c
          · have hdiv0 : MeromorphicOn.divisor f (Metric.closedBall c |r|) u = 0 := by
              subst huc
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_cb hu]
              simp [(hf_cb u hu).analyticOrderAt_eq_zero.mpr hfc]
            rw [hdiv0]; simp
          · have hdiv_nn : 0 ≤ (MeromorphicOn.divisor f (Metric.closedBall c |r|) u : ℝ) := by
              exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_cb u
            have hdist_pos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
            have hdist_le : ‖c - u‖ ≤ r := by
              have hmem : dist u c ≤ |r| := Metric.mem_closedBall.mp hu
              rw [abs_of_pos hr, dist_eq_norm, norm_sub_rev] at hmem
              exact hmem
            have hratio : 1 ≤ r * ‖c - u‖⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div hdist_pos]
              exact hdist_le
            exact mul_nonneg hdiv_nn (Real.log_nonneg hratio)
        · have hdiv0 : MeromorphicOn.divisor f (Metric.closedBall c |r|) u = 0 := by
            by_contra hne
            exact hu ((MeromorphicOn.divisor f (Metric.closedBall c |r|)).supportWithinDomain hne)
          rw [hdiv0]; simp
      linarith
    let g₁ : ℂ → ℝ := fun z => (Real.log ‖f z‖ - Real.log M) / (n : ℝ)
    let g₂ : ℂ → ℝ := fun z => if f z = 0 then φ z else g₁ z
    have hlog_int : CircleIntegrable (fun z => Real.log ‖f z‖) c r :=
      (hf_cb.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hsub_int : CircleIntegrable (fun z => Real.log ‖f z‖ - Real.log M) c r :=
      hlog_int.sub (circleIntegrable_const _ _ _)
    have hg₁_int : CircleIntegrable g₁ c r := by
      have hsm : CircleIntegrable (fun z => (n : ℝ)⁻¹ • (Real.log ‖f z‖ - Real.log M)) c r :=
        hsub_int.smul (n : ℝ)⁻¹
      simpa [g₁, div_eq_mul_inv, smul_eq_mul, mul_comm] using hsm
    have hg₁_avg :
        Real.circleAverage g₁ c r =
          (Real.circleAverage (fun z => Real.log ‖f z‖) c r - Real.log M) / (n : ℝ) := by
      have hsub : Real.circleAverage (fun z => Real.log ‖f z‖ - Real.log M) c r =
          Real.circleAverage (fun z => Real.log ‖f z‖) c r - Real.log M := by
        have := Real.circleAverage_sub hlog_int (circleIntegrable_const (Real.log M) c r)
        simpa [Pi.sub_def, Real.circleAverage_const] using this
      have hsm : Real.circleAverage ((n : ℝ)⁻¹ • (fun z => Real.log ‖f z‖ - Real.log M)) c r =
          (n : ℝ)⁻¹ • Real.circleAverage (fun z => Real.log ‖f z‖ - Real.log M) c r :=
        Real.circleAverage_smul
      have hEq : g₁ = (n : ℝ)⁻¹ • (fun z => Real.log ‖f z‖ - Real.log M) := by
        ext z; simp [g₁, div_eq_mul_inv, mul_comm]
      rw [hEq, hsm, hsub, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hne_codisc : ∀ᶠ z in codiscreteWithin (Metric.sphere c |r|), f z ≠ 0 := by
      have hcb_ne : ∃ u : Metric.closedBall c |r|, meromorphicOrderAt f ↑u ≠ ⊤ :=
        ⟨⟨c, Metric.mem_closedBall_self (abs_nonneg r)⟩, by
          rw [(hf_cb c (Metric.mem_closedBall_self (abs_nonneg r))).meromorphicOrderAt_eq]
          simp [(hf_cb c (Metric.mem_closedBall_self (abs_nonneg r))).analyticOrderAt_eq_zero.mpr hfc]⟩
      have hall : ∀ u : Metric.closedBall c |r|, meromorphicOrderAt f ↑u ≠ ⊤ :=
        (hf_cb.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
          ⟨Metric.nonempty_closedBall.mpr (abs_nonneg r),
            (convex_closedBall c |r|).isPreconnected⟩).mp hcb_ne
      have hzero_codisc :
          ∀ᶠ z in codiscreteWithin (Metric.closedBall c |r|), meromorphicOrderAt f z = 0 := by
        filter_upwards [hf_cb.meromorphicOn.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top
            (fun u hu => hall ⟨u, hu⟩),
          self_mem_codiscreteWithin (Metric.closedBall c |r|)] with z hz1 hz2
        exact hz1.2.resolve_right (hall ⟨z, hz2⟩)
      have hmono := Filter.codiscreteWithin_mono (s := Metric.closedBall c |r|)
        Metric.sphere_subset_closedBall
      filter_upwards [hmono hzero_codisc, self_mem_codiscreteWithin (Metric.sphere c |r|)]
        with z hz hzs
      intro hfz0
      have hord_eq := (hf_cb z (Metric.sphere_subset_closedBall hzs)).meromorphicOrderAt_eq
      rw [hz] at hord_eq
      have hne0 : analyticOrderAt f z ≠ 0 :=
        mt (hf_cb z (Metric.sphere_subset_closedBall hzs)).analyticOrderAt_eq_zero.mp
          (not_not.mpr hfz0)
      cases ho : analyticOrderAt f z with
      | top => rw [ho] at hord_eq; simp at hord_eq
      | coe k =>
        rw [ho] at hord_eq hne0
        have hk : k ≠ 0 := by simpa using hne0
        have hk0 : (k : ℤ) = 0 := by simpa using hord_eq.symm
        exact hk (Int.ofNat_eq_zero.mp hk0)
    have hcongr : g₁ =ᶠ[codiscreteWithin (Metric.sphere c |r|)] g₂ := by
      filter_upwards [hne_codisc] with z hz
      simp [g₂, hz]
    have hg₂_int : CircleIntegrable g₂ c r :=
      hg₁_int.congr_codiscreteWithin hcongr
    have hφ_int : CircleIntegrable φ c r := hφ.continuousOn.circleIntegrable'
    have hle_sphere : ∀ z ∈ Metric.sphere c |r|, g₂ z ≤ φ z := by
      intro z hz
      rw [abs_of_pos hr] at hz
      by_cases hfz : f z = 0
      · simp [g₂, hfz]
      · have hle_z := hle z hz
        simp only [g₂, g₁, hfz, ↓reduceIte]
        simpa [normLogMod, hfz] using hle_z
    calc
      (Real.log ‖f c‖ - Real.log M) / (n : ℝ)
          ≤ (Real.circleAverage (fun z => Real.log ‖f z‖) c r - Real.log M) / (n : ℝ) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hjensen _) hnR.le
      _ = Real.circleAverage g₁ c r := hg₁_avg.symm
      _ = Real.circleAverage g₂ c r := Real.circleAverage_congr_codiscreteWithin hcongr hr.ne'
      _ ≤ Real.circleAverage φ c r := Real.circleAverage_mono hg₂_int hφ_int hle_sphere

/-- Salmon's `Ξ_n(z) = n⁻¹ log (sup_{j ≥ 0} |I_j(z)|)` in `EReal` [S, §2]. -/
noncomputable def salmonXi (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (z : ℂ) : EReal :=
  erealLog (⨆ j : ℕ, ENNReal.ofReal ‖modeTransform n (sphericalPairMeasure ω) P j z‖) /
    ((n : ℝ) : EReal)

/-- Salmon's limiting function `Θ = (limsup_n Ξ_n)*` [S, §2]. -/
noncomputable def salmonTheta (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) : ℂ → EReal :=
  uscReg (fun z => Filter.limsup (fun n => salmonXi n (ω n) (P n) z) atTop)

/-- Finite-dimensional obstacle `ψ_{n,R}(z) = min(|Re z|, R + Ξ_n(z))` [S, §3]. -/
noncomputable def salmonObstacle (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (R : ℝ) (z : ℂ) : EReal :=
  min ((|z.re| : ℝ) : EReal) ((R : EReal) + salmonXi n ω P z)

/-- Finite-dimensional Perron solution `V_{n,R} = perronV ψ_{n,R}` [S, §3]. -/
noncomputable def salmonVFinite (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (R : ℝ) : ℂ → EReal :=
  perronV (salmonObstacle n ω P R)

/-- Limiting obstacle `ψ_R(z) = min(|Re z|, R + Θ(z))` [S, §3]. -/
noncomputable def salmonLimitObstacle (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) (R : ℝ)
    (z : ℂ) : EReal :=
  min ((|z.re| : ℝ) : EReal) ((R : EReal) + salmonTheta ω P z)

/-- Limiting Perron solution `V_R = perronV ψ_R` [S, §3]. -/
noncomputable def salmonVLimit (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) (R : ℝ) : ℂ → EReal :=
  perronV (salmonLimitObstacle ω P R)

/-- Spherical Fourier factor squared `Q_{n,R}(σ)^2 = (n / π) ∫_ℝ exp(2 n V_{n,R}(σ + iη)) dη`
[S, eq. (3.2)]. -/
noncomputable def salmonQsq (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (R σ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) / Real.pi) *
    ∫⁻ η : ℝ, erealExp (((2 * (n : ℝ) : ℝ) : EReal) * salmonVFinite n ω P R ⟨σ, η⟩)

/-- Normalized logarithmic vertical-line rate `q_{n,R}(σ) = (2n)⁻¹ log (Q_{n,R}(σ)^2)`
[S, §3]. -/
noncomputable def salmonq (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (R σ : ℝ) : EReal :=
  erealLog (salmonQsq n ω P R σ) / ((2 * (n : ℝ) : ℝ) : EReal)

/-- Limiting vertical supremum `m_R(σ) = sup_{η ∈ ℝ} V_R(σ + iη)` [S, §3]. -/
noncomputable def salmonm (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) (R σ : ℝ) : EReal :=
  ⨆ η : ℝ, salmonVLimit ω P R ⟨σ, η⟩

/-- **Explicit Salmon Hypothesis 1** (Salmon `arXiv:2610.21263v1`, Lemma 3.9, p. 12):
for fixed `R` and `σ > 0`, `limsup_{n → ∞} q_{n,R}(σ) ≤ m_R(σ)`. -/
def SalmonLemma3_9 (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ →
    Filter.limsup (fun n => salmonq n (ω n) (P n) R σ) atTop ≤ salmonm ω P R σ

/-- **Explicit Salmon Hypothesis 2** (Salmon `arXiv:2610.21263v1`, Theorem 4.8, p. 17):
for `u ∈ (0, 1)` and `R = F_S(u)`, `inf_{σ > 0} m_R(σ) / σ = u`. -/
def SalmonTheorem4_8 (ω : ℕ → ℝ → ℝ) (P : ℕ → ℕ → ℝ → ℝ) (u R : ℝ) : Prop :=
  (⨅ σ : Set.Ioi (0 : ℝ), salmonm ω P R σ / ((σ : ℝ) : EReal)) = (u : EReal)

/-! ### Part 1: Plancherel identity on `L¹ ∩ L²(ℝ)` from Mathlib's `L²` Fourier transform -/

private lemma schwartz_of_contDiff_compactSupport (g : ℝ → ℝ)
    (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    ∃ φ : SchwartzMap ℝ ℂ, ∀ x, φ x = (g x : ℂ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  have h2 : HasCompactSupport (fun x : ℝ => (g x : ℂ)) :=
    hg_supp.comp_left Complex.ofReal_zero
  exact ⟨h2.toSchwartzMap h1, fun _ => rfl⟩

/-- Classical Plancherel identity for `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
`∫ t, ‖f t‖^2 = ∫ ξ, ‖𝓕 f ξ‖^2`. Proved directly from Mathlib's `Lp.norm_fourier_eq`
and tempered-distribution uniqueness. -/
theorem plancherel_L1_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
  set fL2 : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  set FL2 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 fL2
  have h_ae : (FL2 : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    have hFL2_loc : LocallyIntegrable (FL2 : ℝ → ℂ) volume :=
      (Lp.memLp FL2).locallyIntegrable (by norm_num)
    have hFf_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by fun_prop) hf1
    have hFf_loc : LocallyIntegrable (𝓕 f) volume := hFf_cont.locallyIntegrable
    apply ae_eq_of_integral_contDiff_smul_eq hFL2_loc hFf_loc
    intro g hg_diff hg_supp
    obtain ⟨φ, hφ⟩ := schwartz_of_contDiff_compactSupport g hg_diff hg_supp
    have htd := congr_arg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq fL2)
    have h_rhs : ((FL2 : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ) φ =
        ∫ ξ : ℝ, g ξ • (FL2 : ℝ → ℂ) ξ := by
      simp only [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hφ ξ, Complex.real_smul, smul_eq_mul]
    have h_lhs : (𝓕 ((fL2 : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ)) φ =
        ∫ x : ℝ, (𝓕 φ) x • f x := by
      change ((fL2 : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ) (𝓕 φ) = _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    have h_flip : ∫ x : ℝ, (𝓕 φ) x • f x = ∫ ξ : ℝ, g ξ • (𝓕 f) ξ := by
      have h_int_φ : Integrable (fun x : ℝ => φ x) volume := φ.integrable
      have h_eq := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := Real.fourierChar) (μ := volume) (ν := volume)
        (L := LinearMap.mul ℝ ℝ) (f := fun x => φ x) (g := f)
        Real.continuous_fourierChar continuous_mul h_int_φ hf1
      have h_flip_L : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ := by
        ext; simp
      rw [h_flip_L] at h_eq
      have h_left : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume
          (LinearMap.mul ℝ ℝ) (fun t => φ t) x = (𝓕 φ) x := fun x => by
        change VectorFourier.fourierIntegral Real.fourierChar volume (LinearMap.mul ℝ ℝ) (fun t => φ t) x =
          𝓕 (fun t => φ t) x
        rw [Real.fourier_real_eq, VectorFourier.fourierIntegral]; rfl
      have h_right : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
          (LinearMap.mul ℝ ℝ) f ξ = 𝓕 f ξ := fun ξ => by
        rw [Real.fourier_real_eq, VectorFourier.fourierIntegral]; rfl
      simp_rw [h_left, h_right] at h_eq
      rw [h_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hφ ξ, Complex.real_smul, smul_eq_mul]
    rw [← h_rhs, ← htd, h_lhs, h_flip]
  have hnorm : ‖FL2‖ = ‖fL2‖ := Lp.norm_fourier_eq fL2
  have hsq : ‖fL2‖ ^ 2 = ‖FL2‖ ^ 2 := by rw [hnorm]
  have h_toReal : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)),
      ‖u‖ ^ 2 = ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 := by
    intro u
    rw [Lp.norm_def]
    have h2ne : (2 : ENNReal) ≠ 0 := by norm_num
    have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2ne h2top (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    have hint : Integrable (fun x : ℝ => ‖(u : ℝ → ℂ) x‖ ^ 2) volume :=
      MemLp.integrable_norm_pow (Lp.memLp u) (by norm_num)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hf_eq : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t : ℝ, ‖(fL2 : ℝ → ℂ) t‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  have hF_eq : ∫ ξ : ℝ, ‖(FL2 : ℝ → ℂ) ξ‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with ξ hξ
    rw [hξ]
  rw [hf_eq, ← h_toReal fL2, hsq, h_toReal FL2, hF_eq]

/-! ### Part 2: Elementary Cauchy–Schwarz on `[-1, 1]` -/

/-- Cauchy–Schwarz on `[-1, 1]`: `(∫_{[-1,1]} |p|)^2 ≤ 2 ∫_{[-1,1]} p^2`. -/
theorem cauchy_schwarz_Icc {p : ℝ → ℝ}
    (hp1 : IntegrableOn (fun t => |p t|) (Set.Icc (-1 : ℝ) 1) volume)
    (hp2 : IntegrableOn (fun t => (p t) ^ 2) (Set.Icc (-1 : ℝ) 1) volume) :
    (∫ t in Set.Icc (-1 : ℝ) 1, |p t|) ^ 2 ≤ 2 * ∫ t in Set.Icc (-1 : ℝ) 1, (p t) ^ 2 := by
  set I1 := ∫ t in Set.Icc (-1 : ℝ) 1, |p t|
  set I2 := ∫ t in Set.Icc (-1 : ℝ) 1, (p t) ^ 2
  have h_quad : ∀ c : ℝ, 0 ≤ 2 * c ^ 2 - 2 * c * I1 + I2 := by
    intro c
    have hvol : ∫ _ in Set.Icc (-1 : ℝ) 1, (c ^ 2 : ℝ) = 2 * c ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      ring
    have h_nonneg : 0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, (c - |p t|) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
    have h_exp : ∫ t in Set.Icc (-1 : ℝ) 1, (c - |p t|) ^ 2 =
        ∫ t in Set.Icc (-1 : ℝ) 1, (c ^ 2 - 2 * c * |p t| + (p t) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [sub_sq, sq_abs]
    have h_const : IntegrableOn (fun _ : ℝ => c ^ 2) (Set.Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h_mid : IntegrableOn (fun t : ℝ => 2 * c * |p t|) (Set.Icc (-1 : ℝ) 1) volume :=
      hp1.const_mul (2 * c)
    have h_sub : IntegrableOn (fun t : ℝ => c ^ 2 - 2 * c * |p t|) (Set.Icc (-1 : ℝ) 1) volume :=
      h_const.sub h_mid
    rw [h_exp] at h_nonneg
    have h_add : ∫ t in Set.Icc (-1 : ℝ) 1, (c ^ 2 - 2 * c * |p t| + (p t) ^ 2) =
        (∫ t in Set.Icc (-1 : ℝ) 1, (c ^ 2 - 2 * c * |p t|)) + I2 :=
      integral_add h_sub hp2
    have h_sub_eq : ∫ t in Set.Icc (-1 : ℝ) 1, (c ^ 2 - 2 * c * |p t|) =
        (∫ _ in Set.Icc (-1 : ℝ) 1, c ^ 2) - ∫ t in Set.Icc (-1 : ℝ) 1, 2 * c * |p t| :=
      integral_sub h_const h_mid
    rw [h_add, h_sub_eq, integral_const_mul, hvol] at h_nonneg
    exact h_nonneg
  have hspec := h_quad (I1 / 2)
  nlinarith

/-! ### Part 3: Properties of the Laplace transform on `[-1, 1]` -/

lemma measure_Icc_compl_zero (ω : ℝ → ℝ) :
    sphericalPairMeasure ω (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [sphericalPairMeasure, withDensity_apply _ measurableSet_Icc.compl]
  have : ∀ t ∈ (Set.Icc (-1 : ℝ) 1)ᶜ,
      ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1) ω t) = 0 := by
    intro t ht
    rw [Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl this, lintegral_zero]

lemma ae_mem_Icc (ω : ℝ → ℝ) : ∀ᵐ t ∂(sphericalPairMeasure ω), t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  exact measure_Icc_compl_zero ω

/-- Pointwise bound `|ĝ(z)| ≤ M exp(n |Re z|)`. -/
theorem laplace_bound_re (n : ℕ) (ω g : ℝ → ℝ) (z : ℂ)
    (hg : Integrable g (sphericalPairMeasure ω)) :
    ‖laplaceTransform n (sphericalPairMeasure ω) g z‖ ≤
      (∫ t, |g t| ∂(sphericalPairMeasure ω)) * Real.exp ((n : ℝ) * |z.re|) := by
  rw [laplaceTransform]
  calc
    ‖∫ t, Complex.exp ((n : ℂ) * z * (t : ℂ)) * (g t : ℂ) ∂(sphericalPairMeasure ω)‖
      ≤ ∫ t, ‖Complex.exp ((n : ℂ) * z * (t : ℂ)) * (g t : ℂ)‖ ∂(sphericalPairMeasure ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, |g t| * Real.exp ((n : ℝ) * |z.re|) ∂(sphericalPairMeasure ω) := by
        refine integral_mono_ae ?_ (hg.norm.mul_const _) ?_
        · refine (hg.norm.mul_const (Real.exp ((n : ℝ) * |z.re|))).mono' ?_ ?_
          · exact ((Complex.continuous_exp.comp
              (by fun_prop : Continuous fun t : ℝ => (n : ℂ) * z * (t : ℂ))).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)).norm
          · filter_upwards [ae_mem_Icc ω] with t ht
            rw [norm_norm, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
            have hre : ((n : ℂ) * z * (t : ℂ)).re = (n : ℝ) * z.re * t := by
              simp [Complex.mul_re]
            rw [hre, mul_comm]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply Real.exp_le_exp.mpr
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
            have h1 : z.re * t ≤ |z.re| * 1 :=
              (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
            nlinarith
        · filter_upwards [ae_mem_Icc ω] with t ht
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          have hre : ((n : ℂ) * z * (t : ℂ)).re = (n : ℝ) * z.re * t := by
            simp [Complex.mul_re]
          rw [hre, mul_comm]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply Real.exp_le_exp.mpr
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
          have h1 : z.re * t ≤ |z.re| * 1 :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
          nlinarith
    _ = (∫ t, |g t| ∂(sphericalPairMeasure ω)) * Real.exp ((n : ℝ) * |z.re|) :=
        integral_mul_const _ _

/-- Signed triangle-inequality bound `|ĝ(z)| ≤ A · sup_j |I_j(z)|`, replacing the
nonnegativity step of Salmon's Lemma 2.10. -/
theorem laplace_bound_modes (n : ℕ) (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ)
    (hν_fin : IsProbabilityMeasure (sphericalPairMeasure ω))
    (hP_cont : ∀ j, Continuous (P j))
    (hP_bd : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P j t| ≤ 1)
    (S : Finset ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ‖laplaceTransform n (sphericalPairMeasure ω) (fun t => ∑ j ∈ S, a j * P j t) z‖ ≤
      (∑ j ∈ S, |a j|) * (⨆ j : ℕ, ‖modeTransform n (sphericalPairMeasure ω) P j z‖) := by
  set ν := sphericalPairMeasure ω
  have hbdd : BddAbove (Set.range fun j : ℕ => ‖modeTransform n ν P j z‖) := by
    refine ⟨Real.exp ((n : ℝ) * |z.re|), ?_⟩
    rintro _ ⟨j, rfl⟩
    have hPj_int : Integrable (P j) ν := by
      refine Integrable.of_bound (hP_cont j).aestronglyMeasurable 1 ?_
      filter_upwards [ae_mem_Icc ω] with t ht
      simpa [Real.norm_eq_abs] using hP_bd j t ht
    have h1 := laplace_bound_re n ω (P j) z hPj_int
    have h2 : ∫ t, |P j t| ∂ν ≤ 1 := by
      calc ∫ t, |P j t| ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
            refine integral_mono_ae hPj_int.norm (integrable_const 1) ?_
            filter_upwards [ae_mem_Icc ω] with t ht
            exact hP_bd j t ht
        _ = 1 := by simp
    exact h1.trans (by nlinarith [Real.exp_pos ((n : ℝ) * |z.re|)])
  have hterm_int : ∀ j ∈ S,
      Integrable (fun t : ℝ => Complex.exp ((n : ℂ) * z * (t : ℂ)) * ((a j * P j t : ℝ) : ℂ)) ν := by
    intro j _
    have hcont : Continuous (fun t : ℝ =>
        Complex.exp ((n : ℂ) * z * (t : ℂ)) * ((a j * P j t : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℂ) * z * (t : ℂ))).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (hP_cont j)))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (|a j| * Real.exp ((n : ℝ) * |z.re|)) ?_
    filter_upwards [ae_mem_Icc ω] with t ht
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hre : ((n : ℂ) * z * (t : ℂ)).re = (n : ℝ) * z.re * t := by simp [Complex.mul_re]
    rw [hre]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hexp : Real.exp ((n : ℝ) * z.re * t) ≤ Real.exp ((n : ℝ) * |z.re|) := by
      apply Real.exp_le_exp.mpr
      have h1 : z.re * t ≤ |z.re| * 1 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
      nlinarith
    have hP1 : |P j t| ≤ 1 := hP_bd j t ht
    have hmul : |a j| * |P j t| ≤ |a j| := mul_le_of_le_one_right (abs_nonneg _) hP1
    calc Real.exp ((n : ℝ) * z.re * t) * (|a j| * |P j t|)
        ≤ Real.exp ((n : ℝ) * |z.re|) * |a j| :=
          mul_le_mul hexp hmul (by positivity) (Real.exp_pos _).le
      _ = |a j| * Real.exp ((n : ℝ) * |z.re|) := mul_comm _ _
  have hlin : laplaceTransform n ν (fun t => ∑ j ∈ S, a j * P j t) z =
      ∑ j ∈ S, (a j : ℂ) * modeTransform n ν P j z := by
    rw [laplaceTransform]
    have hfun : (fun t : ℝ => Complex.exp ((n : ℂ) * z * (t : ℂ)) * ((∑ j ∈ S, a j * P j t : ℝ) : ℂ)) =
        fun t : ℝ => ∑ j ∈ S, Complex.exp ((n : ℂ) * z * (t : ℂ)) * ((a j * P j t : ℝ) : ℂ) := by
      ext t
      rw [Complex.ofReal_sum, Finset.mul_sum]
    rw [hfun, integral_finsetSum S hterm_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [modeTransform, laplaceTransform, ← integral_const_mul]
    congr 1; ext t; push_cast; ring
  rw [hlin]
  calc ‖∑ j ∈ S, (a j : ℂ) * modeTransform n ν P j z‖
      ≤ ∑ j ∈ S, ‖(a j : ℂ) * modeTransform n ν P j z‖ := norm_sum_le _ _
    _ = ∑ j ∈ S, |a j| * ‖modeTransform n ν P j z‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ S, |a j| * (⨆ k : ℕ, ‖modeTransform n ν P k z‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (le_ciSup hbdd j) (abs_nonneg _)
    _ = (∑ j ∈ S, |a j|) * (⨆ k : ℕ, ‖modeTransform n ν P k z‖) := by
        rw [Finset.sum_mul]

/-- The Laplace transform of a continuous function against a finite measure on `[-1, 1]`
is entire (`Differentiable ℂ`). -/
theorem laplace_differentiable (n : ℕ) (ω g : ℝ → ℝ)
    (hν_fin : IsProbabilityMeasure (sphericalPairMeasure ω))
    (hg_cont : Continuous g) :
    Differentiable ℂ (laplaceTransform n (sphericalPairMeasure ω) g) := by
  set ν := sphericalPairMeasure ω
  intro z₀
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
  set M₀ : ℝ := max Cg 0
  set B : ℝ := (n : ℝ) * Real.exp ((n : ℝ) * (‖z₀‖ + 1)) * M₀
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => Complex.exp ((n : ℂ) * z * (t : ℂ)) * (g t : ℂ)) ν := fun z =>
    ((Complex.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℂ) * z * (t : ℂ))).mul
      (Complex.continuous_ofReal.comp hg_cont)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => ((n : ℂ) * (t : ℂ) * Complex.exp ((n : ℂ) * z₀ * (t : ℂ))) * (g t : ℂ)) ν :=
    (((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℂ) * z₀ * (t : ℂ)))).mul
      (Complex.continuous_ofReal.comp hg_cont)).aestronglyMeasurable
  have h_has : HasDerivAt (laplaceTransform n ν g)
      (∫ t, ((n : ℂ) * (t : ℂ) * Complex.exp ((n : ℂ) * z₀ * (t : ℂ))) * (g t : ℂ) ∂ν) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball z₀ 1)
      (F := fun (z : ℂ) (t : ℝ) => Complex.exp ((n : ℂ) * z * (t : ℂ)) * (g t : ℂ))
      (F' := fun (z : ℂ) (t : ℝ) => ((n : ℂ) * (t : ℂ) * Complex.exp ((n : ℂ) * z * (t : ℂ))) * (g t : ℂ))
      (bound := fun _ => B)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Filter.Eventually.of_forall hF_meas)
      ?_ hF'_meas ?_ (integrable_const B) ?_).2
    · refine Integrable.of_bound (hF_meas z₀) (Real.exp ((n : ℝ) * |z₀.re|) * M₀) ?_
      filter_upwards [ae_mem_Icc ω] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : ((n : ℂ) * z₀ * (t : ℂ)).re = (n : ℝ) * z₀.re * t := by simp [Complex.mul_re]
      rw [hre]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      have hexp : Real.exp ((n : ℝ) * z₀.re * t) ≤ Real.exp ((n : ℝ) * |z₀.re|) := by
        apply Real.exp_le_exp.mpr
        have h1 : z₀.re * t ≤ |z₀.re| * 1 :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
        nlinarith
      exact mul_le_mul hexp ((hCg t ht).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_mem_Icc ω] with t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀
        linarith
      have hre_le : |z.re| ≤ ‖z₀‖ + 1 := (Complex.abs_re_le_norm z).trans hzn
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
      have hre : ((n : ℂ) * z * (t : ℂ)).re = (n : ℝ) * z.re * t := by simp [Complex.mul_re]
      rw [hre]
      have hexp : Real.exp ((n : ℝ) * z.re * t) ≤ Real.exp ((n : ℝ) * (‖z₀‖ + 1)) := by
        apply Real.exp_le_exp.mpr
        have h1 : z.re * t ≤ |z.re| * 1 :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
        nlinarith
      have hg_le : ‖g t‖ ≤ M₀ := (hCg t ht).trans (le_max_left _ _)
      have hnt : (n : ℝ) * |t| ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) ht1
      have hprod1 : (n : ℝ) * |t| * Real.exp ((n : ℝ) * z.re * t) ≤
          (n : ℝ) * Real.exp ((n : ℝ) * (‖z₀‖ + 1)) :=
        mul_le_mul hnt hexp (Real.exp_pos _).le (Nat.cast_nonneg n)
      exact mul_le_mul hprod1 hg_le (norm_nonneg _) (by positivity)
    · filter_upwards [ae_mem_Icc ω] with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => (n : ℂ) * w * (t : ℂ)) ((n : ℂ) * (t : ℂ)) z := by
        have := ((hasDerivAt_id z).const_mul (n : ℂ)).mul_const (t : ℂ)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have h2 := h1.cexp.mul_const (g t : ℂ)
      convert h2 using 1
      ring
  exact h_has.differentiableAt

/-- Iterated derivative of the real-axis Laplace transform `r ↦ ∫ exp(n r t) g(t) dν(t)`
equals `n^k ∫ t^k exp(n r t) g(t) dν(t)`. -/
private lemma real_laplace_iteratedDeriv (n : ℕ) (ω g : ℝ → ℝ)
    (hν_fin : IsProbabilityMeasure (sphericalPairMeasure ω))
    (hg_cont : Continuous g) :
    ∀ k : ℕ, ∀ r : ℝ,
      iteratedDeriv k (fun x : ℝ => ∫ t, Real.exp ((n : ℝ) * x * t) * g t ∂(sphericalPairMeasure ω)) r =
        (n : ℝ) ^ k * ∫ t, t ^ k * Real.exp ((n : ℝ) * r * t) * g t ∂(sphericalPairMeasure ω) := by
  set ν := sphericalPairMeasure ω
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
  set M₀ : ℝ := max Cg 0
  intro k
  induction k with
  | zero =>
    intro r; simp
  | succ k ih =>
    intro r
    rw [iteratedDeriv_succ]
    have hfun_eq : iteratedDeriv k (fun x : ℝ => ∫ t, Real.exp ((n : ℝ) * x * t) * g t ∂ν) =
        fun x => (n : ℝ) ^ k * ∫ t, t ^ k * Real.exp ((n : ℝ) * x * t) * g t ∂ν := by
      ext x; exact ih x
    rw [hfun_eq]
    set B : ℝ := (n : ℝ) * Real.exp ((n : ℝ) * (|r| + 1)) * M₀
    have hF_meas : ∀ x : ℝ, AEStronglyMeasurable
        (fun t : ℝ => t ^ k * Real.exp ((n : ℝ) * x * t) * g t) ν := fun x =>
      (((continuous_pow k).mul
        (Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℝ) * x * t))).mul
        hg_cont).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ => (n : ℝ) * (t ^ (k + 1) * Real.exp ((n : ℝ) * r * t) * g t)) ν :=
      (continuous_const.mul
        (((continuous_pow (k + 1)).mul
          (Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℝ) * r * t))).mul
          hg_cont)).aestronglyMeasurable
    have h_deriv : HasDerivAt
        (fun x : ℝ => ∫ t, t ^ k * Real.exp ((n : ℝ) * x * t) * g t ∂ν)
        (∫ t, (n : ℝ) * (t ^ (k + 1) * Real.exp ((n : ℝ) * r * t) * g t) ∂ν) r := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball r 1)
        (F := fun x t => t ^ k * Real.exp ((n : ℝ) * x * t) * g t)
        (F' := fun x t => (n : ℝ) * (t ^ (k + 1) * Real.exp ((n : ℝ) * x * t) * g t))
        (bound := fun _ => B)
        (Metric.ball_mem_nhds r zero_lt_one)
        (Filter.Eventually.of_forall hF_meas)
        ?_ hF'_meas ?_ (integrable_const B) ?_).2
      · refine Integrable.of_bound (hF_meas r) (Real.exp ((n : ℝ) * |r|) * M₀) ?_
        filter_upwards [ae_mem_Icc ω] with t ht
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have htp : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
        have hexp : Real.exp ((n : ℝ) * r * t) ≤ Real.exp ((n : ℝ) * |r|) := by
          apply Real.exp_le_exp.mpr
          have h1 : r * t ≤ |r| * 1 :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
          nlinarith
        have h1 : |t| ^ k * Real.exp ((n : ℝ) * r * t) ≤ Real.exp ((n : ℝ) * |r|) :=
          (mul_le_mul_of_nonneg_right htp (Real.exp_pos _).le).trans (by simpa using hexp)
        have hgt : |g t| ≤ M₀ := by
          have h0 := hCg t ht
          rw [Real.norm_eq_abs] at h0
          exact h0.trans (le_max_left _ _)
        exact mul_le_mul h1 hgt (abs_nonneg _) (Real.exp_pos _).le
      · filter_upwards [ae_mem_Icc ω] with t ht x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hxn : |x| ≤ |r| + 1 := by
          have := abs_sub_abs_le_abs_sub x r
          linarith
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          abs_pow, abs_of_pos (Real.exp_pos _)]
        have htp : |t| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
        have hexp : Real.exp ((n : ℝ) * x * t) ≤ Real.exp ((n : ℝ) * (|r| + 1)) := by
          apply Real.exp_le_exp.mpr
          have h1 : x * t ≤ |x| * 1 :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
          nlinarith
        have h1 : |t| ^ (k + 1) * Real.exp ((n : ℝ) * x * t) ≤ Real.exp ((n : ℝ) * (|r| + 1)) :=
          (mul_le_mul_of_nonneg_right htp (Real.exp_pos _).le).trans (by simpa using hexp)
        have hgt : |g t| ≤ M₀ := by
          have h0 := hCg t ht
          rw [Real.norm_eq_abs] at h0
          exact h0.trans (le_max_left _ _)
        have h2 : |t| ^ (k + 1) * Real.exp ((n : ℝ) * x * t) * |g t| ≤
            Real.exp ((n : ℝ) * (|r| + 1)) * M₀ :=
          mul_le_mul h1 hgt (abs_nonneg _) (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
        simpa only [B, mul_assoc] using h3
      · filter_upwards [ae_mem_Icc ω] with t _ x _
        have h1 : HasDerivAt (fun w : ℝ => (n : ℝ) * w * t) ((n : ℝ) * t) x := by
          have := ((hasDerivAt_id x).const_mul (n : ℝ)).mul_const t
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have h2 := ((h1.exp.const_mul (t ^ k)).mul_const (g t))
        convert h2 using 1
        rw [pow_succ]; ring
    rw [(h_deriv.const_mul ((n : ℝ) ^ k)).deriv, integral_const_mul]
    rw [pow_succ]; ring

/-- Non-vanishing of the Laplace transform of a nonzero polynomial on `[-1, 1]`:
if `∫ |g| dν > 0` and `g` is a polynomial, then `ĝ` does not vanish identically. -/
theorem laplace_ne_zero (n : ℕ) (hn : 1 ≤ n) (ω g : ℝ → ℝ)
    (hν_fin : IsProbabilityMeasure (sphericalPairMeasure ω))
    (hg_poly : ∃ q : Polynomial ℝ, ∀ t, g t = q.eval t)
    (hM : 0 < ∫ t, |g t| ∂(sphericalPairMeasure ω)) :
    ∃ z : ℂ, laplaceTransform n (sphericalPairMeasure ω) g z ≠ 0 := by
  set ν := sphericalPairMeasure ω
  obtain ⟨q, hq⟩ := hg_poly
  have hg_cont : Continuous g := by
    have : g = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  by_contra h_all
  push Not at h_all
  have h_real_zero : (fun x : ℝ => ∫ t, Real.exp ((n : ℝ) * x * t) * g t ∂ν) = fun _ => 0 := by
    ext x
    have hz := h_all (x : ℂ)
    have hcast : laplaceTransform n ν g (x : ℂ) =
        ((∫ t, Real.exp ((n : ℝ) * x * t) * g t ∂ν : ℝ) : ℂ) := by
      rw [laplaceTransform]
      have h_eq : (fun t : ℝ => Complex.exp ((n : ℂ) * (x : ℂ) * (t : ℂ)) * (g t : ℂ)) =
          fun t : ℝ => ((Real.exp ((n : ℝ) * x * t) * g t : ℝ) : ℂ) := by
        ext t
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast; rfl
      rw [h_eq]
      exact integral_ofReal (f := fun t => Real.exp ((n : ℝ) * x * t) * g t)
    rw [hcast, Complex.ofReal_eq_zero] at hz
    exact hz
  have h_moments : ∀ k : ℕ, ∫ t, t ^ k * g t ∂ν = 0 := by
    intro k
    have hderiv := real_laplace_iteratedDeriv n ω g hν_fin hg_cont k 0
    rw [h_real_zero] at hderiv
    have hz0 : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      intro m
      induction m with
      | zero => ext y; simp
      | succ m ihm => ext y; rw [iteratedDeriv_succ, ihm]; simp
    rw [hz0 k] at hderiv
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at hderiv
    have hnk : ((n : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hderiv.symm).resolve_left hnk
  have h_sq_zero : ∫ t, (g t) ^ 2 ∂ν = 0 := by
    have h_eq : (fun t => (g t) ^ 2) = fun t => ∑ k ∈ q.support, q.coeff k * (t ^ k * g t) := by
      ext t
      rw [sq, hq t, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h_eq, integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul, h_moments k, mul_zero]
    · intro k _
      have hcont : Continuous (fun t => q.coeff k * (t ^ k * g t)) :=
        continuous_const.mul ((continuous_pow k).mul hg_cont)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
      filter_upwards [ae_mem_Icc ω] with t ht
      exact hC t ht
  have h_sq_int : Integrable (fun t => (g t) ^ 2) ν := by
    have hcont : Continuous (fun t => (g t) ^ 2) := hg_cont.pow 2
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_Icc ω] with t ht
    exact hC t ht
  have h_ae_zero : (fun t => (g t) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) h_sq_int).mp h_sq_zero
  have h_abs_zero : ∫ t, |g t| ∂ν = 0 := by
    have : (fun t => |g t|) =ᵐ[ν] fun _ => (0 : ℝ) := by
      filter_upwards [h_ae_zero] with t ht
      simp only [Pi.zero_apply] at ht
      rw [sq_eq_zero_iff.mp ht, abs_zero]
    rw [integral_congr_ae this, integral_zero]
  linarith

/-! ### Part 4: Tilted Plancherel identity and Cauchy–Schwarz tail bound -/

/-- The tilted Plancherel identity for `p(t) = 1_{[-1,1]}(t) e^{nσt} g(t) ω(t)`:
`∫_{[-1,1]} p(t)^2 dt = (n / (2π)) ∫_ℝ |ĝ(σ + iη)|^2 dη`. -/
theorem tilted_plancherel (n : ℕ) (hn : 1 ≤ n) (ω g : ℝ → ℝ) (σ : ℝ)
    (hω_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ω t)
    (hω_meas : Measurable ω)
    (hω_bdd : ∃ Cω, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ω t ≤ Cω)
    (hg_cont : Continuous g) :
    ∫ t in Set.Icc (-1 : ℝ) 1, (Real.exp ((n : ℝ) * σ * t) * g t * ω t) ^ 2 =
      ((n : ℝ) / (2 * Real.pi)) *
        ∫ η : ℝ, ‖laplaceTransform n (sphericalPairMeasure ω) g ⟨σ, η⟩‖ ^ 2 := by
  set p : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1)
    (fun t => Real.exp ((n : ℝ) * σ * t) * g t * ω t)
  set pc : ℝ → ℂ := fun t => (p t : ℂ)
  obtain ⟨Cω, hCω⟩ := hω_bdd
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  set Cp : ℝ := Real.exp ((n : ℝ) * |σ|) * max Cg 0 * max Cω 0
  have hp_meas : Measurable p :=
    (((Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℝ) * σ * t)).mul
      hg_cont).measurable.mul hω_meas).indicator measurableSet_Icc
  have hp_bd : ∀ t, |p t| ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => Cp) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · simp only [p, Set.indicator_of_mem ht]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hω_nonneg t ht)]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      have hexp : Real.exp ((n : ℝ) * σ * t) ≤ Real.exp ((n : ℝ) * |σ|) := by
        apply Real.exp_le_exp.mpr
        have h1 : σ * t ≤ |σ| * 1 :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
        nlinarith
      have hgt : |g t| ≤ max Cg 0 := by
        have h0 := hCg t ht
        rw [Real.norm_eq_abs] at h0
        exact h0.trans (le_max_left _ _)
      have h1 : Real.exp ((n : ℝ) * σ * t) * |g t| ≤ Real.exp ((n : ℝ) * |σ|) * max Cg 0 :=
        mul_le_mul hexp hgt (abs_nonneg _) (Real.exp_pos _).le
      exact mul_le_mul h1 ((hCω t ht).trans (le_max_left _ _)) (hω_nonneg t ht) (by positivity)
    · simp [p, Set.indicator_of_notMem ht]
  have hpc1 : Integrable pc volume := by
    have hdom : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => Cp)) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc
    refine hdom.mono' (Complex.continuous_ofReal.measurable.comp hp_meas).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      simpa [pc, Complex.norm_real, Real.norm_eq_abs] using hp_bd t
  have hpc2 : MemLp pc 2 volume := by
    have hmeas : AEStronglyMeasurable pc volume :=
      (Complex.continuous_ofReal.measurable.comp hp_meas).aestronglyMeasurable
    have hfin : (∫⁻ t : ℝ, ‖pc t‖ₑ ^ (2 : ℝ)) < ⊤ := by
      calc (∫⁻ t : ℝ, ‖pc t‖ₑ ^ (2 : ℝ))
          ≤ ∫⁻ t : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => ENNReal.ofReal (Cp ^ 2)) t := by
            refine lintegral_mono fun t => ?_
            by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
            · rw [Set.indicator_of_mem ht, ← ofReal_norm, Complex.norm_real,
                Real.norm_eq_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
              apply ENNReal.ofReal_le_ofReal
              have hbt := hp_bd t
              rw [Set.indicator_of_mem ht] at hbt
              exact sq_le_sq' (by linarith [abs_nonneg (p t)]) hbt
            · simp [pc, p, Set.indicator_of_notMem ht]
        _ = ENNReal.ofReal (Cp ^ 2) * volume (Set.Icc (-1 : ℝ) 1) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
  have hpl := plancherel_L1_L2 hpc1 hpc2
  have hlhs : ∫ t : ℝ, ‖pc t‖ ^ 2 =
      ∫ t in Set.Icc (-1 : ℝ) 1, (Real.exp ((n : ℝ) * σ * t) * g t * ω t) ^ 2 := by
    have : (fun t : ℝ => ‖pc t‖ ^ 2) = Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun t => (Real.exp ((n : ℝ) * σ * t) * g t * ω t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp only [pc, p, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [pc, p, Set.indicator_of_notMem ht]
    rw [this, integral_indicator measurableSet_Icc]
  have hfour_eq : ∀ η : ℝ,
      laplaceTransform n (sphericalPairMeasure ω) g ⟨σ, η⟩ =
        𝓕 pc (-(n : ℝ) * η / (2 * Real.pi)) := by
    intro η
    rw [laplaceTransform, sphericalPairMeasure, Real.fourier_real_eq_integral_exp_smul]
    rw [integral_withDensity_eq_integral_toReal_smul]
    · have h_eq : (fun t : ℝ => (ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1) ω t)).toReal •
          (Complex.exp ((n : ℂ) * (⟨σ, η⟩ : ℂ) * (t : ℂ)) * (g t : ℂ))) =
        fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * (-(n : ℝ) * η / (2 * Real.pi))) * Complex.I) •
          pc t := by
        ext t
        by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
        · simp only [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (hω_nonneg t ht),
            pc, p, smul_eq_mul, Complex.real_smul]
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hexp_arg : (-2 * Real.pi * t * (-(n : ℝ) * η / (2 * Real.pi))) = (n : ℝ) * η * t := by
            field_simp [hpi]
          rw [hexp_arg]
          have hsplit : (n : ℂ) * (⟨σ, η⟩ : ℂ) * (t : ℂ) =
              (((n : ℝ) * σ * t : ℝ) : ℂ) + (((n : ℝ) * η * t : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
          push_cast; ring
        · simp [pc, p, Set.indicator_of_notMem ht]
      rw [h_eq]
    · exact (hω_meas.indicator measurableSet_Icc).ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h_chg : ∫ ξ : ℝ, ‖𝓕 pc ξ‖ ^ 2 =
      ((n : ℝ) / (2 * Real.pi)) *
        ∫ η : ℝ, ‖laplaceTransform n (sphericalPairMeasure ω) g ⟨σ, η⟩‖ ^ 2 := by
    set c : ℝ := -(n : ℝ) / (2 * Real.pi)
    have hc_abs : |c| = (n : ℝ) / (2 * Real.pi) := by
      simp only [c, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    have hmul := Measure.integral_comp_mul_left (fun ξ : ℝ => ‖𝓕 pc ξ‖ ^ 2) c
    have hca : (0 : ℝ) < (n : ℝ) / (2 * Real.pi) := by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have h1 : ∫ η : ℝ, ‖laplaceTransform n (sphericalPairMeasure ω) g ⟨σ, η⟩‖ ^ 2 =
        ∫ η : ℝ, ‖𝓕 pc (c * η)‖ ^ 2 := by
      congr 1; ext η
      rw [hfour_eq η]
      have : -(n : ℝ) * η / (2 * Real.pi) = c * η := by simp only [c]; ring
      rw [this]
    rw [h1, hmul, smul_eq_mul, abs_inv, hc_abs]
    field_simp [hca.ne']
  rw [← hlhs, hpl, h_chg]

/-! ### Part 5: Proved Perron domination and main theorem of Section 2 (`lem:tail`) -/

/-- **Proved Perron domination step (`paper.tex`, lines 126–133):**
For any finite signed linear combination `g = ∑ j ∈ S, a_j P_j` with `M = ∫ |g| dν > 0`
and `A = ∑ |a_j| ≤ exp(n R) M`, the normalized log-modulus `n⁻¹ log (|ĝ(z)| / M)` is
subharmonic on `ℂ` (via Jensen's formula) and dominated pointwise by the finite obstacle
`min(|Re z|, R + Ξ_n(z))`, hence bounded above by the concrete Perron envelope `V_{n,R}(z)`. -/
theorem laplace_normLogMod_le_salmonVFinite {n : ℕ} (hn : 1 ≤ n)
    (ω : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (R : ℝ)
    (hν_prob : IsProbabilityMeasure (sphericalPairMeasure ω))
    (hP_poly : ∀ j, ∃ q : Polynomial ℝ, ∀ t, P j t = q.eval t)
    (hP_bd : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P j t| ≤ 1)
    (S : Finset ℕ) (a : ℕ → ℝ)
    (hM_pos : 0 < ∫ t, |∑ j ∈ S, a j * P j t| ∂(sphericalPairMeasure ω))
    (hA_le : (∑ j ∈ S, |a j|) ≤
      Real.exp ((n : ℝ) * R) * ∫ t, |∑ j ∈ S, a j * P j t| ∂(sphericalPairMeasure ω))
    (z : ℂ) :
    normLogMod (∫ t, |∑ j ∈ S, a j * P j t| ∂(sphericalPairMeasure ω)) n
      (laplaceTransform n (sphericalPairMeasure ω) (fun t => ∑ j ∈ S, a j * P j t)) z ≤
      salmonVFinite n ω P R z := by
  set ν := sphericalPairMeasure ω
  set g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P j t
  set A : ℝ := ∑ j ∈ S, |a j|
  set M : ℝ := ∫ t, |g t| ∂ν
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hP_cont : ∀ j, Continuous (P j) := fun j => by
    obtain ⟨q, hq⟩ := hP_poly j
    have : P j = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have hg_poly : ∃ q : Polynomial ℝ, ∀ t, g t = q.eval t := by
    choose q hq using hP_poly
    refine ⟨∑ j ∈ S, Polynomial.C (a j) * q j, fun t => ?_⟩
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hq]
  have hg_cont : Continuous g := by
    obtain ⟨q, hq⟩ := hg_poly
    have : g = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have hg_int : Integrable g ν := by
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    refine Integrable.of_bound hg_cont.aestronglyMeasurable Cg ?_
    filter_upwards [ae_mem_Icc ω] with t ht
    exact hCg t ht
  have hdiff : Differentiable ℂ (laplaceTransform n ν g) :=
    laplace_differentiable n ω g hν_prob hg_cont
  have hanal : AnalyticOnNhd ℂ (laplaceTransform n ν g) Set.univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hnz : ∃ w, laplaceTransform n ν g w ≠ 0 :=
    laplace_ne_zero n hn ω g hν_prob hg_poly hM_pos
  have hsubh : IsSubharmonicOnC (normLogMod M n (laplaceTransform n ν g)) :=
    isSubharmonicOnC_normLogMod hn_pos hanal hnz
  refine le_perronV hsubh (fun ζ => ?_) z
  rw [salmonObstacle, le_min_iff]
  constructor
  · have h1 := laplace_bound_re n ω g ζ hg_int
    refine (normLogMod_le_of_norm_le hn_pos h1).trans ?_
    rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hsimp : (Real.log M + (n : ℝ) * |ζ.re| - Real.log M) / (n : ℝ) = |ζ.re| := by
      field_simp [hnR.ne']; ring
    rw [hsimp]
  · by_cases hgz : laplaceTransform n ν g ζ = 0
    · simp [normLogMod, hgz]
    have hmode := laplace_bound_modes n ω P hν_prob hP_cont hP_bd S a ζ
    have hnorm_pos : 0 < ‖laplaceTransform n ν g ζ‖ := norm_pos_iff.mpr hgz
    set supR : ℝ := ⨆ j : ℕ, ‖modeTransform n ν P j ζ‖
    set supE : ℝ≥0∞ := ⨆ j : ℕ, ENNReal.ofReal ‖modeTransform n ν P j ζ‖
    have hbdd : BddAbove (Set.range fun j : ℕ => ‖modeTransform n ν P j ζ‖) := by
      refine ⟨Real.exp ((n : ℝ) * |ζ.re|), ?_⟩
      rintro _ ⟨j, rfl⟩
      have hPj_int : Integrable (P j) ν := by
        refine Integrable.of_bound (hP_cont j).aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Icc ω] with t ht
        simpa [Real.norm_eq_abs] using hP_bd j t ht
      have h1 := laplace_bound_re n ω (P j) ζ hPj_int
      have h2 : ∫ t, |P j t| ∂ν ≤ 1 := by
        calc ∫ t, |P j t| ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
              refine integral_mono_ae hPj_int.norm (integrable_const 1) ?_
              filter_upwards [ae_mem_Icc ω] with t ht
              exact hP_bd j t ht
          _ = 1 := by simp
      exact h1.trans (by nlinarith [Real.exp_pos ((n : ℝ) * |ζ.re|)])
    have hsupR_nn : 0 ≤ supR := Real.iSup_nonneg fun j => norm_nonneg _
    have hsupR_pos : 0 < supR := by
      by_contra hle0
      push Not at hle0
      have h0 : supR = 0 := le_antisymm hle0 hsupR_nn
      rw [h0, mul_zero] at hmode
      linarith
    have hsupE_eq : supE = ENNReal.ofReal supR := by
      apply le_antisymm
      · exact iSup_le fun j => ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)
      · rw [ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (iSup_le fun j => ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)))]
        refine ciSup_le fun j => ?_
        have hle_j : ENNReal.ofReal ‖modeTransform n ν P j ζ‖ ≤ supE :=
          le_iSup (fun j => ENNReal.ofReal ‖modeTransform n ν P j ζ‖) j
        have hfin : supE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun k => ENNReal.ofReal_le_ofReal (le_ciSup hbdd k))
        have := ENNReal.toReal_mono hfin hle_j
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
    have hbound : ‖laplaceTransform n ν g ζ‖ ≤ Real.exp ((n : ℝ) * R) * M * supR :=
      hmode.trans (mul_le_mul_of_nonneg_right hA_le hsupR_nn)
    refine (normLogMod_le_of_norm_le hn_pos hbound).trans ?_
    have hXi_eq : salmonXi n ω P ζ = ((Real.log supR / (n : ℝ) : ℝ) : EReal) := by
      unfold salmonXi
      change erealLog supE / ((n : ℝ) : EReal) = _
      rw [hsupE_eq, erealLog_ofReal_pos hsupR_pos, ← EReal.coe_div]
    rw [hXi_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hM_pos).ne' hsupR_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hM_pos.ne', Real.log_exp]
    have hsimp : ((n : ℝ) * R + Real.log M + Real.log supR - Real.log M) / (n : ℝ) =
        R + Real.log supR / (n : ℝ) := by
      field_simp [hnR.ne']; ring
    rw [hsimp]

/-- General abstract form of Lemma 2 (`lem:tail`, Signed concentration bound);
specialized to concrete `sphericalDensity` and `gegenbauerEval` in `KernelTools.lean`
as `KissingSDP.signed_concentration`. -/
theorem signed_concentration_general
    (s u R : ℝ) (hus : u < s)
    (ω : ℕ → ℝ → ℝ)
    (P : ℕ → ℕ → ℝ → ℝ)
    (hω_nonneg : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ω n t)
    (hω_meas : ∀ n : ℕ, 3 ≤ n → Measurable (ω n))
    (hω_bdd : ∀ n : ℕ, 3 ≤ n → ∃ Cω, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ω n t ≤ Cω)
    (hν_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (sphericalPairMeasure (ω n)))
    (hP_poly : ∀ n : ℕ, 3 ≤ n → ∀ j, ∃ q : Polynomial ℝ, ∀ t, P n j t = q.eval t)
    (hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P n j t| ≤ 1)
    (h_salmon_3_9 : SalmonLemma3_9 ω P R)
    (h_salmon_4_8 : SalmonTheorem4_8 ω P u R) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ),
        let g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P n j t
        let A : ℝ := ∑ j ∈ S, |a j|
        let M : ℝ := ∫ t, |g t| ∂(sphericalPairMeasure (ω n))
        A ≤ Real.exp ((n : ℝ) * R) * M →
        ∫ t in Set.Ioi s, |g t| ∂(sphericalPairMeasure (ω n)) ≤ Real.exp (-γ * (n : ℝ)) * M := by
  -- Step 1: Choose σ > 0 with m_R(σ) < σ * s using Salmon Theorem 4.8.
  have h_inf_lt : (⨅ σ : Set.Ioi (0 : ℝ), salmonm ω P R σ / ((σ : ℝ) : EReal)) < (s : EReal) := by
    rw [h_salmon_4_8]; exact EReal.coe_lt_coe_iff.mpr hus
  rw [iInf_lt_iff] at h_inf_lt
  obtain ⟨⟨σ, hσ_pos⟩, hσ_lt⟩ := h_inf_lt
  have hm_lt : salmonm ω P R σ < ((σ * s : ℝ) : EReal) := by
    cases hm : salmonm ω P R σ using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | top =>
      rw [hm, ereal_div_pos_eq_mul_inv _ hσ_pos,
        EReal.top_mul_coe_of_pos (inv_pos.mpr hσ_pos)] at hσ_lt
      exact absurd hσ_lt (not_lt.mpr le_top)
    | coe m =>
      rw [hm] at hσ_lt
      have hreal : m / σ < s := by simpa [← EReal.coe_div] using hσ_lt
      have hmul : m < σ * s := by
        have := (div_lt_iff₀ hσ_pos).mp hreal
        linarith
      exact EReal.coe_lt_coe_iff.mpr hmul
  -- Pick γ > 0 so that m_R(σ) < (σ * s - 2 * γ : EReal).
  have hexists_γ : ∃ γ : ℝ, 0 < γ ∧ salmonm ω P R σ < ((σ * s - 2 * γ : ℝ) : EReal) := by
    cases hm : salmonm ω P R σ using EReal.rec with
    | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
    | top => rw [hm] at hm_lt; exact absurd hm_lt (not_lt.mpr le_top)
    | coe m =>
      rw [hm, EReal.coe_lt_coe_iff] at hm_lt
      refine ⟨(σ * s - m) / 3, by linarith, ?_⟩
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨γ, hγ_pos, hγ_lt⟩ := hexists_γ
  -- Step 2: By Salmon Lemma 3.9, eventually q_{n,R}(σ) < σ * s - γ.
  have hlimsup_lt : Filter.limsup (fun n => salmonq n (ω n) (P n) R σ) atTop <
      ((σ * s - γ : ℝ) : EReal) := by
    refine (h_salmon_3_9 σ hσ_pos).trans_lt (hγ_lt.trans ?_)
    rw [EReal.coe_lt_coe_iff]; linarith
  have hq_ev : ∀ᶠ n : ℕ in atTop, salmonq n (ω n) (P n) R σ < ((σ * s - γ : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt hlimsup_lt
  have h_ev_all : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ salmonq n (ω n) (P n) R σ ≤ ((σ * s - γ : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hq_ev] with n hn3 hq
    exact ⟨hn3, hq.le⟩
  rw [Filter.eventually_atTop] at h_ev_all
  obtain ⟨N₀, hN₀⟩ := h_ev_all
  refine ⟨γ, hγ_pos, N₀, fun n hn S a => ?_⟩
  dsimp only
  intro hA_le
  obtain ⟨hn3, hq_le⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set ν := sphericalPairMeasure (ω n)
  have : IsProbabilityMeasure ν := hν_prob n hn3
  set g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P n j t
  set A : ℝ := ∑ j ∈ S, |a j|
  set M : ℝ := ∫ t, |g t| ∂ν
  have hP_cont : ∀ j, Continuous (P n j) := fun j => by
    obtain ⟨q, hq⟩ := hP_poly n hn3 j
    have : P n j = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have hg_poly : ∃ q : Polynomial ℝ, ∀ t, g t = q.eval t := by
    choose q hq using hP_poly n hn3
    refine ⟨∑ j ∈ S, Polynomial.C (a j) * q j, fun t => ?_⟩
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hq]
  have hg_cont : Continuous g := by
    obtain ⟨q, hq⟩ := hg_poly
    have : g = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have hg_int : Integrable g ν := by
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    refine Integrable.of_bound hg_cont.aestronglyMeasurable Cg ?_
    filter_upwards [ae_mem_Icc (ω n)] with t ht
    exact hCg t ht
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  by_cases hM_zero : M = 0
  · rw [hM_zero, mul_zero]
    have hle : ∫ t in Set.Ioi s, |g t| ∂ν ≤ ∫ t, |g t| ∂ν :=
      setIntegral_le_integral hg_int.norm (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    linarith
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_zero)
  -- Step 3: Proved Perron envelope domination on the vertical line σ + iη.
  have h_env_enn : ∀ η : ℝ,
      ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) ≤
        ENNReal.ofReal (M ^ 2) *
          erealExp (((2 * (n : ℝ) : ℝ) : EReal) * salmonVFinite n (ω n) (P n) R ⟨σ, η⟩) := by
    intro η
    have hperr := laplace_normLogMod_le_salmonVFinite hn1 (ω n) (P n) R (hν_prob n hn3)
      (hP_poly n hn3) (hP_bd n hn3) S a hM_pos hA_le ⟨σ, η⟩
    have hexp_le : erealExp (((2 * (n : ℝ) : ℝ) : EReal) *
          normLogMod M n (laplaceTransform n ν g) ⟨σ, η⟩) ≤
        erealExp (((2 * (n : ℝ) : ℝ) : EReal) * salmonVFinite n (ω n) (P n) R ⟨σ, η⟩) :=
      erealExp_mono (ereal_mul_le_mul_of_nonneg_left h2n_pos.le hperr)
    rw [erealExp_two_mul_normLogMod hM_pos (by omega)] at hexp_le
    have hmul : ENNReal.ofReal (M ^ 2) * ENNReal.ofReal ((‖laplaceTransform n ν g ⟨σ, η⟩‖ / M) ^ 2) ≤
        ENNReal.ofReal (M ^ 2) *
          erealExp (((2 * (n : ℝ) : ℝ) : EReal) * salmonVFinite n (ω n) (P n) R ⟨σ, η⟩) := by
      gcongr
    rw [← ENNReal.ofReal_mul (sq_nonneg M)] at hmul
    have hsimp : M ^ 2 * (‖laplaceTransform n ν g ⟨σ, η⟩‖ / M) ^ 2 =
        ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2 := by
      field_simp [hM_pos.ne']
    rwa [hsimp] at hmul
  -- Bound salmonQsq n (ω n) (P n) R σ ≤ ENNReal.ofReal (exp (2 n (σ s - γ))).
  have hQsq_le : salmonQsq n (ω n) (P n) R σ ≤
      ENNReal.ofReal (Real.exp (2 * (n : ℝ) * (σ * s - γ))) := by
    have hlog_le : erealLog (salmonQsq n (ω n) (P n) R σ) ≤
        ((2 * (n : ℝ) * (σ * s - γ) : ℝ) : EReal) := by
      have hmul := ereal_mul_le_mul_of_nonneg_left h2n_pos.le hq_le
      have hlhs : ((2 * (n : ℝ) : ℝ) : EReal) * salmonq n (ω n) (P n) R σ =
          erealLog (salmonQsq n (ω n) (P n) R σ) := by
        unfold salmonq
        cases hL : erealLog (salmonQsq n (ω n) (P n) R σ) using EReal.rec with
        | bot =>
          rw [ereal_div_pos_eq_mul_inv _ h2n_pos,
            EReal.bot_mul_coe_of_pos (inv_pos.mpr h2n_pos), EReal.coe_mul_bot_of_pos h2n_pos]
        | top =>
          rw [ereal_div_pos_eq_mul_inv _ h2n_pos,
            EReal.top_mul_coe_of_pos (inv_pos.mpr h2n_pos), EReal.coe_mul_top_of_pos h2n_pos]
        | coe r =>
          rw [← EReal.coe_div, ← EReal.coe_mul, mul_div_cancel₀ _ h2n_pos.ne']
      rw [hlhs, ← EReal.coe_mul] at hmul
      exact hmul
    have h1 := erealExp_mono hlog_le
    rwa [erealExp_erealLog, erealExp_coe] at h1
  -- Step 4: Bound the tilted L² norm via Plancherel and lintegral monotonicity.
  set p : ℝ → ℝ := fun t => Real.exp ((n : ℝ) * σ * t) * g t * ω n t
  have hpl := tilted_plancherel n hn1 (ω n) g σ (hω_nonneg n hn3) (hω_meas n hn3)
    (hω_bdd n hn3) hg_cont
  have h_lint_le : ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) ≤
      ENNReal.ofReal (M ^ 2) *
        ∫⁻ η : ℝ, erealExp (((2 * (n : ℝ) : ℝ) : EReal) * salmonVFinite n (ω n) (P n) R ⟨σ, η⟩) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono h_env_enn
  have h_pl_bound : ∫ t in Set.Icc (-1 : ℝ) 1, (p t) ^ 2 ≤
      (1 / 2) * M ^ 2 * Real.exp (2 * (n : ℝ) * (σ * s - γ)) := by
    have h_meas_lap : AEStronglyMeasurable
        (fun η : ℝ => ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) volume := by
      have hdiff := laplace_differentiable n (ω n) g (hν_prob n hn3) hg_cont
      have hline : Continuous (fun η : ℝ => (⟨σ, η⟩ : ℂ)) := by
        have : (fun η : ℝ => (⟨σ, η⟩ : ℂ)) = fun η : ℝ => (σ : ℂ) + (η : ℂ) * Complex.I := by
          ext η; apply Complex.ext <;> simp
        rw [this]
        exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
      exact ((hdiff.continuous.comp hline).norm.pow 2).aestronglyMeasurable
    have h_fac_pos : (0 : ℝ) < (n : ℝ) / Real.pi := div_pos hn_pos Real.pi_pos
    have h_mul_enn : ENNReal.ofReal ((n : ℝ) / Real.pi) *
        ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) ≤
        ENNReal.ofReal (M ^ 2 * Real.exp (2 * (n : ℝ) * (σ * s - γ))) := by
      calc ENNReal.ofReal ((n : ℝ) / Real.pi) *
            ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2)
          ≤ ENNReal.ofReal ((n : ℝ) / Real.pi) * (ENNReal.ofReal (M ^ 2) *
              ∫⁻ η : ℝ, erealExp (((2 * (n : ℝ) : ℝ) : EReal) *
                salmonVFinite n (ω n) (P n) R ⟨σ, η⟩)) := by
            gcongr
        _ = ENNReal.ofReal (M ^ 2) * salmonQsq n (ω n) (P n) R σ := by
            unfold salmonQsq; ring
        _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.exp (2 * (n : ℝ) * (σ * s - γ))) := by
            gcongr
        _ = ENNReal.ofReal (M ^ 2 * Real.exp (2 * (n : ℝ) * (σ * s - γ))) :=
            (ENNReal.ofReal_mul (sq_nonneg M)).symm
    have h_lint_lt_top : ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) < ⊤ := by
      have hlt : ENNReal.ofReal ((n : ℝ) / Real.pi) *
          ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) < ⊤ :=
        lt_of_le_of_lt h_mul_enn ENNReal.ofReal_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h_fac_pos).ne'] at hlt
      exact lt_irrefl ⊤ hlt
    have h_lap_int : Integrable (fun η : ℝ => ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) volume := by
      refine ⟨h_meas_lap, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun η : ℝ => ‖‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2‖ₑ) =
          fun η : ℝ => ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) := by
        ext η
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [heq]
      exact h_lint_lt_top
    have h_ofReal_int : ENNReal.ofReal (∫ η : ℝ, ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) =
        ∫⁻ η : ℝ, ENNReal.ofReal (‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal h_lap_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [← h_ofReal_int, ← ENNReal.ofReal_mul h_fac_pos.le] at h_mul_enn
    have h_real_le : ((n : ℝ) / Real.pi) * ∫ η : ℝ, ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2 ≤
        M ^ 2 * Real.exp (2 * (n : ℝ) * (σ * s - γ)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_mul_enn
    rw [hpl]
    have hsplit : (n : ℝ) / (2 * Real.pi) * ∫ η : ℝ, ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2 =
        (1 / 2) * (((n : ℝ) / Real.pi) * ∫ η : ℝ, ‖laplaceTransform n ν g ⟨σ, η⟩‖ ^ 2) := by
      ring
    rw [hsplit]
    linarith
  -- Step 5: Bound the tail integral by exp(-n σ s) ∫_{[-1,1]} |p| dt and apply Cauchy–Schwarz.
  obtain ⟨Cω, hCω⟩ := hω_bdd n hn3
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hp_meas : Measurable p :=
    ((Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => (n : ℝ) * σ * t)).mul
      hg_cont).measurable.mul (hω_meas n hn3)
  have hp_bd_Icc : ∃ Cp, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p t| ≤ Cp := by
    refine ⟨Real.exp ((n : ℝ) * |σ|) * max Cg 0 * max Cω 0, fun t ht => ?_⟩
    simp only [p]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hω_nonneg n hn3 t ht)]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hexp : Real.exp ((n : ℝ) * σ * t) ≤ Real.exp ((n : ℝ) * |σ|) := by
      apply Real.exp_le_exp.mpr
      have h1 : σ * t ≤ |σ| * 1 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
      nlinarith
    have hgt : |g t| ≤ max Cg 0 := by
      have h0 := hCg t ht
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left _ _)
    have h1 : Real.exp ((n : ℝ) * σ * t) * |g t| ≤ Real.exp ((n : ℝ) * |σ|) * max Cg 0 :=
      mul_le_mul hexp hgt (abs_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul h1 ((hCω t ht).trans (le_max_left _ _)) (hω_nonneg n hn3 t ht) (by positivity)
  obtain ⟨Cp, hCp⟩ := hp_bd_Icc
  have hp1_int : IntegrableOn (fun t => |p t|) (Set.Icc (-1 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (continuous_abs.measurable.comp hp_meas).aestronglyMeasurable Cp ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_eq_abs] using hCp t ht
  have hp2_int : IntegrableOn (fun t => (p t) ^ 2) (Set.Icc (-1 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (hp_meas.pow_const 2).aestronglyMeasurable (Cp ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (p t)]
    have h1 := hCp t ht
    exact sq_le_sq' (by linarith [abs_nonneg (p t)]) h1
  have hcs := cauchy_schwarz_Icc hp1_int hp2_int
  have h_p1_bound : ∫ t in Set.Icc (-1 : ℝ) 1, |p t| ≤
      M * Real.exp ((n : ℝ) * (σ * s - γ)) := by
    have hsq_le : (∫ t in Set.Icc (-1 : ℝ) 1, |p t|) ^ 2 ≤
        (M * Real.exp ((n : ℝ) * (σ * s - γ))) ^ 2 := by
      have hexp2 : Real.exp (2 * (n : ℝ) * (σ * s - γ)) =
          (Real.exp ((n : ℝ) * (σ * s - γ))) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc (∫ t in Set.Icc (-1 : ℝ) 1, |p t|) ^ 2
          ≤ 2 * ∫ t in Set.Icc (-1 : ℝ) 1, (p t) ^ 2 := hcs
        _ ≤ 2 * ((1 / 2) * M ^ 2 * Real.exp (2 * (n : ℝ) * (σ * s - γ))) := by
            linarith [h_pl_bound]
        _ = (M * Real.exp ((n : ℝ) * (σ * s - γ))) ^ 2 := by
            rw [hexp2, mul_pow]; ring
    have hrhs_nn : 0 ≤ M * Real.exp ((n : ℝ) * (σ * s - γ)) := by positivity
    have h_p1_nn : 0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, |p t| :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    nlinarith [sq_nonneg (∫ t in Set.Icc (-1 : ℝ) 1, |p t| - M * Real.exp ((n : ℝ) * (σ * s - γ))),
      h_p1_nn]
  have h_tail_le : ∫ t in Set.Ioi s, |g t| ∂ν ≤
      Real.exp (-(n : ℝ) * σ * s) * ∫ t in Set.Icc (-1 : ℝ) 1, |p t| := by
    have h_rew : ∫ t in Set.Ioi s, |g t| ∂ν =
        ∫ t in Set.Ioi s, (Set.indicator (Set.Icc (-1 : ℝ) 1) (ω n) t) * |g t| := by
      change ∫ t in Set.Ioi s, |g t| ∂(sphericalPairMeasure (ω n)) = _
      rw [← integral_indicator measurableSet_Ioi, sphericalPairMeasure,
        integral_withDensity_eq_integral_toReal_smul]
      · rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases hts : t ∈ Set.Ioi s
        · rw [Set.indicator_of_mem hts, Set.indicator_of_mem hts, smul_eq_mul]
          by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
          · simp [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (hω_nonneg n hn3 t ht)]
          · simp [Set.indicator_of_notMem ht]
        · simp [Set.indicator_of_notMem hts]
      · exact ((hω_meas n hn3).indicator measurableSet_Icc).ennreal_ofReal
      · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [h_rew]
    have h_sub : ∫ t in Set.Ioi s, (Set.indicator (Set.Icc (-1 : ℝ) 1) (ω n) t) * |g t| =
        ∫ t in Set.Ioi s ∩ Set.Icc (-1 : ℝ) 1, ω n t * |g t| := by
      have : (fun t => Set.indicator (Set.Icc (-1 : ℝ) 1) (ω n) t * |g t|) =
          Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t => ω n t * |g t|) := by
        ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht]
      rw [this, setIntegral_indicator measurableSet_Icc]
    rw [h_sub, ← integral_const_mul]
    have h_sub_le : ∫ t in Set.Ioi s ∩ Set.Icc (-1 : ℝ) 1, ω n t * |g t| ≤
        ∫ t in Set.Ioi s ∩ Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * σ * s) * |p t| := by
      refine setIntegral_mono_on ?_ ((hp1_int.mono_set Set.inter_subset_right).const_mul _)
        (measurableSet_Ioi.inter measurableSet_Icc) fun t ht => ?_
      · refine IntegrableOn.of_bound
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
          ((hω_meas n hn3).mul (continuous_abs.comp hg_cont).measurable).aestronglyMeasurable
          (max Cω 0 * max Cg 0) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter measurableSet_Icc)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nonneg n hn3 t ht.2), abs_abs]
        have hgt : |g t| ≤ max Cg 0 := by
          have h0 := hCg t ht.2
          rw [Real.norm_eq_abs] at h0
          exact h0.trans (le_max_left _ _)
        exact mul_le_mul ((hCω t ht.2).trans (le_max_left _ _)) hgt
          (abs_nonneg _) (le_max_right _ _)
      · simp only [p, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hω_nonneg n hn3 t ht.2)]
        have hts : s < t := ht.1
        have hexp_ge : 1 ≤ Real.exp (-(n : ℝ) * σ * s) * Real.exp ((n : ℝ) * σ * t) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have : 0 < (n : ℝ) * σ * (t - s) := mul_pos (mul_pos hn_pos hσ_pos) (sub_pos.mpr hts)
          linarith
        calc ω n t * |g t| = 1 * (|g t| * ω n t) := by ring
          _ ≤ (Real.exp (-(n : ℝ) * σ * s) * Real.exp ((n : ℝ) * σ * t)) * (|g t| * ω n t) :=
              mul_le_mul_of_nonneg_right hexp_ge
                (mul_nonneg (abs_nonneg _) (hω_nonneg n hn3 t ht.2))
          _ = Real.exp (-(n : ℝ) * σ * s) * (Real.exp ((n : ℝ) * σ * t) * |g t| * ω n t) := by
              ring
    exact h_sub_le.trans (setIntegral_mono_set (hp1_int.const_mul _)
      (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (Filter.Eventually.of_forall fun _ ht => ht.2))
  -- Step 6: Combine to obtain exp(-γ n) * M.
  calc ∫ t in Set.Ioi s, |g t| ∂ν
      ≤ Real.exp (-(n : ℝ) * σ * s) * ∫ t in Set.Icc (-1 : ℝ) 1, |p t| := h_tail_le
    _ ≤ Real.exp (-(n : ℝ) * σ * s) * (M * Real.exp ((n : ℝ) * (σ * s - γ))) :=
        mul_le_mul_of_nonneg_left h_p1_bound (Real.exp_pos _).le
    _ = Real.exp (-γ * (n : ℝ)) * M := by
        rw [mul_left_comm, ← Real.exp_add, mul_comm]
        congr 2; ring

end KissingSDP
