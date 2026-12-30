import Product
import Tail
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and spectral norm of the nearly-flat pair density (`lem:density`)

Formalizes Lemma 3 (`lem:density`) of the paper:
1. Support-function bound (eq. (2)) from `lem:tail` via `ProductWitness.support_estimate`.
2. Weak-star compactness in `(L¹(ν))^*` (`WeakDual.isCompact_closedBall`), finite separation
   (`ProductWitness.finite_separation`), and Cantor intersection for all polynomial moments.
3. Radon–Nikodym representation (`Measure.withDensity_rnDeriv_eq`) and pointwise clamping
   to obtain a Borel density `b` with `0 ≤ b ≤ C`, `b = 0` on `(s, ∞)`, `∫ b dν = 1`, and
   `|∫ b P_j dν| ≤ ρ` for all `j ≥ 1`.
4. Hilbert–Schmidt `L²(ν)` approximation from polynomial kernels (Salmon (2.1)) to bounded
   Borel kernels, and completeness of spherical harmonics giving `‖T - J‖ ≤ ρ`.
-/

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace KissingSDP

/-- The unit sphere `S^{n-1} ⊆ ℝ^n`. -/
abbrev Sphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Inner product of two unit vectors on `S^{n-1}`. -/
noncomputable def sphereDot {n : ℕ} (x y : Sphere n) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫

lemma sphereDot_mem_Icc {n : ℕ} (x y : Sphere n) : sphereDot x y ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using y.2
  have hcs : |sphereDot x y| ≤ 1 := by
    calc |sphereDot x y|
        ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖(y : EuclideanSpace ℝ (Fin n))‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 := by rw [hx, hy, mul_one]
  exact abs_le.mp hcs

lemma sphereDot_self {n : ℕ} (x : Sphere n) : sphereDot x x = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  rw [sphereDot, real_inner_self_eq_norm_sq, hx, one_pow]

lemma sphereDot_symm {n : ℕ} (x y : Sphere n) : sphereDot x y = sphereDot y x :=
  real_inner_comm _ _

lemma continuous_sphereDot {n : ℕ} :
    Continuous (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) :=
  continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-! ### Part 1: Support function estimate (eq. (2)) -/

/-- The explicit sign-aligned witness `b_g` in the box `[1-ε, 1+ε]` on `t ≤ s`, `0` on `t > s`. -/
noncomputable def signWitness (s ε : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ s then (if 0 ≤ g t then 1 + ε else 1 - ε) else 0

lemma measurable_signWitness {s ε : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (signWitness s ε g) := by
  unfold signWitness
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  exact Measurable.ite (measurableSet_Ici.preimage hg) measurable_const measurable_const

lemma signWitness_bounds {s ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (g : ℝ → ℝ) (t : ℝ) :
    (t ≤ s → 1 - ε ≤ signWitness s ε g t ∧ signWitness s ε g t ≤ 1 + ε) ∧
    (s < t → signWitness s ε g t = 0) ∧
    0 ≤ signWitness s ε g t ∧ signWitness s ε g t ≤ 1 + ε := by
  unfold signWitness
  by_cases hts : t ≤ s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hts h)]
    split_ifs <;> refine ⟨fun _ => ⟨by linarith, by linarith⟩, fun h => by linarith,
      by linarith, by linarith⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hts)]
    exact ⟨fun h => absurd h hts, fun _ => rfl, le_refl 0, by linarith⟩

/-- Support-function inequality (eq. (2)) from the concentration implication `lem:tail`. -/
theorem support_from_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s ε h : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hh0 : 0 < h)
    {g : ℝ → ℝ} (hg : Integrable g ν) {A : ℝ} (hA0 : 0 ≤ A)
    (htail : h * A ≤ ∫ t, |g t| ∂ν →
      2 * (∫ t in Set.Ioi s, |g t| ∂ν) ≤ ε * (∫ t, |g t| ∂ν)) :
    -h * A ≤ ∫ t, (signWitness s ε g t - 1) * g t ∂ν := by
  have hg_abs : Integrable (fun t => |g t|) ν := hg.norm
  have hsplit_abs : ∫ t, |g t| ∂ν =
      (∫ t in Set.Iic s, |g t| ∂ν) + (∫ t in Set.Ioi s, |g t| ∂ν) := by
    have hcomp : (Set.Iic s)ᶜ = Set.Ioi s := Set.compl_Iic
    rw [← hcomp]
    exact (integral_add_compl measurableSet_Iic hg_abs).symm
  have hpoint : ∀ t, (signWitness s ε g t - 1) * g t =
      Set.indicator (Set.Iic s) (fun t => ε * |g t|) t -
      Set.indicator (Set.Ioi s) g t := by
    intro t
    unfold signWitness
    by_cases hts : t ≤ s
    · have h1 : t ∈ Set.Iic s := hts
      have h2 : t ∉ Set.Ioi s := not_lt.mpr hts
      simp only [hts, ↓reduceIte, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      by_cases hgt : 0 ≤ g t
      · simp only [hgt, ↓reduceIte, abs_of_nonneg hgt]; ring
      · simp only [hgt, ↓reduceIte, abs_of_neg (lt_of_not_ge hgt)]; ring
    · have h1 : t ∉ Set.Iic s := hts
      have h2 : t ∈ Set.Ioi s := lt_of_not_ge hts
      simp only [hts, ↓reduceIte, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; ring
  have hint_eq : ∫ t, (signWitness s ε g t - 1) * g t ∂ν =
      ε * (∫ t in Set.Iic s, |g t| ∂ν) - (∫ t in Set.Ioi s, g t ∂ν) := by
    simp_rw [hpoint]
    rw [integral_sub
      ((hg_abs.const_mul ε).integrableOn.integrable_indicator measurableSet_Iic)
      (hg.integrableOn.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_const_mul]
  rw [hint_eq]
  have hgood_nn : 0 ≤ ∫ t in Set.Iic s, |g t| ∂ν :=
    setIntegral_nonneg measurableSet_Iic fun _ _ => abs_nonneg _
  have htail_le : ∫ t in Set.Ioi s, g t ∂ν ≤ ∫ t in Set.Ioi s, |g t| ∂ν :=
    setIntegral_mono_on hg.integrableOn hg_abs.integrableOn measurableSet_Ioi fun _ _ => le_abs_self _
  have hres := ProductWitness.support_estimate (good := ∫ t in Set.Iic s, |g t| ∂ν)
    (bad := ∫ t in Set.Ioi s, |g t| ∂ν) (tail := ∫ t in Set.Ioi s, g t ∂ν)
    (ε := ε) (budget := h * A) hgood_nn htail_le hε0 hε1 (mul_nonneg hh0.le hA0)
    (by rw [← hsplit_abs]; exact htail)
  linarith

/-! ### Part 2: Weak-star compact convex box in `(L¹(ν))^*` and infinite moment separation -/

/-- The weak-star compact convex box of functionals in `(L¹(ν))^*` corresponding to
densities in `[1-ε, 1+ε]` on `(-∞, s]` and `0` on `(s, ∞)`. -/
def DualBox (ν : Measure ℝ) (s ε : ℝ) : Set (WeakDual ℝ (Lp ℝ 1 ν)) :=
  { φ | ∀ f : Lp ℝ 1 ν, (∀ᵐ t ∂ν, 0 ≤ (f : ℝ → ℝ) t) →
          (1 - ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν) ≤ φ f ∧
          φ f ≤ (1 + ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν) }

private lemma lp1_integrable {ν : Measure ℝ} (f : Lp ℝ 1 ν) : Integrable (f : ℝ → ℝ) ν :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

private lemma lp_coeFn_finsetSum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → E) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

private lemma integral_norm_eq_lp_norm {ν : Measure ℝ} (f : Lp ℝ 1 ν) :
    ∫ t, |(f : ℝ → ℝ) t| ∂ν = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  have hint : Integrable (fun t => |(f : ℝ → ℝ) t|) ν := (lp1_integrable f).norm
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Real.norm_eq_abs, ofReal_norm]

lemma dualBox_convex (ν : Measure ℝ) (s ε : ℝ) : Convex ℝ (DualBox ν s ε) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab f hf
  obtain ⟨h1l, h1u⟩ := hφ₁ f hf
  obtain ⟨h2l, h2u⟩ := hφ₂ f hf
  change (1 - ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν) ≤ a * φ₁ f + b * φ₂ f ∧
    a * φ₁ f + b * φ₂ f ≤ (1 + ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν)
  set I := ∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_left h1l ha) (mul_le_mul_of_nonneg_left h2l hb)
    have heq : a * ((1 - ε) * I) + b * ((1 - ε) * I) = (1 - ε) * I := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left h1u ha) (mul_le_mul_of_nonneg_left h2u hb)
    have heq : a * ((1 + ε) * I) + b * ((1 + ε) * I) = (1 + ε) * I := by
      rw [← add_mul, hab, one_mul]
    linarith

lemma dualBox_isClosed (ν : Measure ℝ) (s ε : ℝ) : IsClosed (DualBox ν s ε) := by
  have h_eq : DualBox ν s ε =
      ⋂ (f : { f : Lp ℝ 1 ν // ∀ᵐ t ∂ν, 0 ≤ (f : ℝ → ℝ) t }),
        { φ : WeakDual ℝ (Lp ℝ 1 ν) |
          (1 - ε) * (∫ t in Set.Iic s, (f.1 : ℝ → ℝ) t ∂ν) ≤ φ f.1 } ∩
        { φ : WeakDual ℝ (Lp ℝ 1 ν) |
          φ f.1 ≤ (1 + ε) * (∫ t in Set.Iic s, (f.1 : ℝ → ℝ) t ∂ν) } := by
    ext φ; simp [DualBox]
  rw [h_eq]
  refine isClosed_iInter fun f => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (WeakDual.eval_continuous f.1)
  · exact isClosed_le (WeakDual.eval_continuous f.1) continuous_const

lemma dualBox_subset_closedBall (ν : Measure ℝ) (s ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DualBox ν s ε ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (1 + ε) := by
  intro φ hφ
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun f => ?_
  have hf_int : Integrable (f : ℝ → ℝ) ν := lp1_integrable f
  have hpos_int : Integrable (fun t => max ((f : ℝ → ℝ) t) 0) ν := hf_int.pos_part
  have hneg_int : Integrable (fun t => max (-(f : ℝ → ℝ) t) 0) ν := hf_int.neg.pos_part
  set fp : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hpos_int).toLp _
  set fn : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hneg_int).toLp _
  have hfp_nn : ∀ᵐ t ∂ν, 0 ≤ (fp : ℝ → ℝ) t := by
    filter_upwards [(memLp_one_iff_integrable.mpr hpos_int).coeFn_toLp] with t ht
    rw [ht]; exact le_max_right _ _
  have hfn_nn : ∀ᵐ t ∂ν, 0 ≤ (fn : ℝ → ℝ) t := by
    filter_upwards [(memLp_one_iff_integrable.mpr hneg_int).coeFn_toLp] with t ht
    rw [ht]; exact le_max_right _ _
  have hdecomp : f = fp - fn := by
    apply Lp.ext
    filter_upwards [(memLp_one_iff_integrable.mpr hpos_int).coeFn_toLp,
      (memLp_one_iff_integrable.mpr hneg_int).coeFn_toLp, Lp.coeFn_sub fp fn] with t h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    rcases le_total 0 ((f : ℝ → ℝ) t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  obtain ⟨hpl, hpu⟩ := hφ fp hfp_nn
  obtain ⟨hnl, hnu⟩ := hφ fn hfn_nn
  have hfp_int_nn : 0 ≤ ∫ t in Set.Iic s, (fp : ℝ → ℝ) t ∂ν :=
    setIntegral_nonneg_of_ae hfp_nn
  have hfn_int_nn : 0 ≤ ∫ t in Set.Iic s, (fn : ℝ → ℝ) t ∂ν :=
    setIntegral_nonneg_of_ae hfn_nn
  have hfp_le_full : ∫ t in Set.Iic s, (fp : ℝ → ℝ) t ∂ν ≤ ∫ t, (fp : ℝ → ℝ) t ∂ν :=
    setIntegral_le_integral (lp1_integrable fp) hfp_nn
  have hfn_le_full : ∫ t in Set.Iic s, (fn : ℝ → ℝ) t ∂ν ≤ ∫ t, (fn : ℝ → ℝ) t ∂ν :=
    setIntegral_le_integral (lp1_integrable fn) hfn_nn
  have hsum_abs : (∫ t, (fp : ℝ → ℝ) t ∂ν) + (∫ t, (fn : ℝ → ℝ) t ∂ν) = ‖f‖ := by
    rw [← integral_add (lp1_integrable fp) (lp1_integrable fn), ← integral_norm_eq_lp_norm f]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.mpr hpos_int).coeFn_toLp,
      (memLp_one_iff_integrable.mpr hneg_int).coeFn_toLp] with t h1 h2
    rw [h1, h2]
    rcases le_total 0 ((f : ℝ → ℝ) t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hval : WeakDual.toStrongDual φ f = φ fp - φ fn := by
    change φ f = φ fp - φ fn
    rw [hdecomp, map_sub]
  rw [hval, Real.norm_eq_abs]
  have hp0 : 0 ≤ φ fp := le_trans (mul_nonneg (by linarith) hfp_int_nn) hpl
  have hn0 : 0 ≤ φ fn := le_trans (mul_nonneg (by linarith) hfn_int_nn) hnl
  have h1 : φ fp ≤ (1 + ε) * ∫ t, (fp : ℝ → ℝ) t ∂ν :=
    hpu.trans (mul_le_mul_of_nonneg_left hfp_le_full (by linarith))
  have h2 : φ fn ≤ (1 + ε) * ∫ t, (fn : ℝ → ℝ) t ∂ν :=
    hnu.trans (mul_le_mul_of_nonneg_left hfn_le_full (by linarith))
  rw [abs_le]
  constructor <;> nlinarith

lemma dualBox_isCompact (ν : Measure ℝ) (s ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsCompact (DualBox ν s ε) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 1 ν)) (1 + ε)).of_isClosed_subset
    (dualBox_isClosed ν s ε) (dualBox_subset_closedBall ν s ε hε0 hε1)

/-- Continuous linear functional on `L¹(ν)` induced by a bounded measurable function `b₀`. -/
noncomputable def functionalOfBounded {ν : Measure ℝ} {b₀ : ℝ → ℝ} {C : ℝ}
    (hb_meas : Measurable b₀) (_hC : 0 ≤ C) (hb_bd : ∀ t, |b₀ t| ≤ C) :
    WeakDual ℝ (Lp ℝ 1 ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν
      map_add' := fun f g => by
        have hint : ∀ u : Lp ℝ 1 ν, Integrable (fun t => b₀ t * (u : ℝ → ℝ) t) ν := fun u => by
          refine ((lp1_integrable u).norm.const_mul C).mono'
            (hb_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
          exact Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hb_bd t) (abs_nonneg _)
        rw [← integral_add (hint f) (hint g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    C
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν|
          ≤ ∫ t, |b₀ t * (f : ℝ → ℝ) t| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ t, C * |(f : ℝ → ℝ) t| ∂ν := by
            refine integral_mono_ae ?_ ((lp1_integrable f).norm.const_mul C) ?_
            · refine ((lp1_integrable f).norm.const_mul C).mono'
                (hb_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).norm ?_
              exact Filter.Eventually.of_forall fun t => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hb_bd t) (abs_nonneg _)
            · exact Filter.Eventually.of_forall fun t => by
                dsimp only; rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hb_bd t) (abs_nonneg _)
        _ = C * ‖f‖ := by rw [integral_const_mul, integral_norm_eq_lp_norm f])

lemma functionalOfBounded_mem_dualBox {ν : Measure ℝ} {s ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    {b₀ : ℝ → ℝ} (hb_meas : Measurable b₀)
    (hb_box : ∀ t, (t ≤ s → 1 - ε ≤ b₀ t ∧ b₀ t ≤ 1 + ε) ∧ (s < t → b₀ t = 0)) :
    functionalOfBounded hb_meas (by linarith : (0 : ℝ) ≤ 1 + ε)
      (fun t => by
        by_cases h : t ≤ s
        · have := (hb_box t).1 h; rw [abs_le]; constructor <;> linarith
        · rw [(hb_box t).2 (lt_of_not_ge h), abs_zero]; linarith) ∈ DualBox ν s ε := by
  intro f hf_nn
  change (1 - ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν) ≤ ∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν ∧
    ∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν ≤ (1 + ε) * (∫ t in Set.Iic s, (f : ℝ → ℝ) t ∂ν)
  have hf_int : Integrable (f : ℝ → ℝ) ν := lp1_integrable f
  have hprod_int : Integrable (fun t => b₀ t * (f : ℝ → ℝ) t) ν := by
    refine (hf_int.norm.const_mul (1 + ε)).mono'
      (hb_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases h : t ≤ s
      · have := (hb_box t).1 h; rw [abs_le]; constructor <;> linarith
      · rw [(hb_box t).2 (lt_of_not_ge h), abs_zero]; linarith
  have h_eq_Iic : ∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν = ∫ t in Set.Iic s, b₀ t * (f : ℝ → ℝ) t ∂ν := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases h : t ≤ s
    · rw [Set.indicator_of_mem (show t ∈ Set.Iic s from h)]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iic s from h), (hb_box t).2 (lt_of_not_ge h), zero_mul]
  rw [h_eq_Iic, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_ae_restrict (hf_int.integrableOn.const_mul _) hprod_int.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hf_nn, ae_restrict_mem measurableSet_Iic] with t ht hts
    exact mul_le_mul_of_nonneg_right ((hb_box t).1 hts).1 ht
  · refine setIntegral_mono_ae_restrict hprod_int.integrableOn (hf_int.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae hf_nn, ae_restrict_mem measurableSet_Iic] with t ht hts
    exact mul_le_mul_of_nonneg_right ((hb_box t).1 hts).2 ht

/-- Existence of a functional `φ ∈ DualBox ν s ε` matching all polynomial moments
within tolerance `h`, proved via `ProductWitness.finite_separation` and Cantor intersection. -/
theorem exists_dual_box_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s ε h : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hh0 : 0 < h)
    {P : ℕ → ℝ → ℝ} (hP_meas : ∀ j, Measurable (P j))
    (hP_int : ∀ j, Integrable (P j) ν)
    (htail : ∀ (S : Finset ℕ) (a : ℕ → ℝ),
      let g := fun t => ∑ j ∈ S, a j * P j t
      h * (∑ j ∈ S, |a j|) ≤ ∫ t, |g t| ∂ν →
      2 * (∫ t in Set.Ioi s, |g t| ∂ν) ≤ ε * (∫ t, |g t| ∂ν)) :
    ∃ φ ∈ DualBox ν s ε, ∀ j : ℕ,
      |φ ((memLp_one_iff_integrable.mpr (hP_int j)).toLp (P j)) - ∫ t, P j t ∂ν| ≤ h := by
  let PL1 : ℕ → Lp ℝ 1 ν := fun j => (memLp_one_iff_integrable.mpr (hP_int j)).toLp (P j)
  -- For each N, define the closed subset K_N of DualBox satisfying the first N constraints.
  let K : ℕ → Set (WeakDual ℝ (Lp ℝ 1 ν)) := fun N =>
    DualBox ν s ε ∩ ⋂ (j : Fin N), { φ | |φ (PL1 j.1) - ∫ t, P j.1 t ∂ν| ≤ h }
  have hK_anti : ∀ N, K (N + 1) ⊆ K N := by
    intro N φ ⟨h1, h2⟩
    refine ⟨h1, Set.mem_iInter.mpr fun j => ?_⟩
    have := Set.mem_iInter.mp h2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    exact this
  have hK_closed : ∀ N, IsClosed (K N) := by
    intro N
    refine (dualBox_isClosed ν s ε).inter (isClosed_iInter fun j => ?_)
    have hcont : Continuous (fun φ : WeakDual ℝ (Lp ℝ 1 ν) => |φ (PL1 j.1) - ∫ t, P j.1 t ∂ν|) :=
      ((WeakDual.eval_continuous (PL1 j.1)).sub continuous_const).abs
    exact isClosed_le hcont continuous_const
  have hK0_compact : IsCompact (K 0) := by
    have : K 0 = DualBox ν s ε := by ext φ; simp [K]
    rw [this]
    exact dualBox_isCompact ν s ε hε0 hε1
  have hK_nonempty : ∀ N, (K N).Nonempty := by
    intro N
    let Φ : WeakDual ℝ (Lp ℝ 1 ν) → (Fin N → ℝ) :=
      fun φ j => φ (PL1 j.1) - ∫ t, P j.1 t ∂ν
    have hΦ_cont : Continuous Φ :=
      continuous_pi fun j => (WeakDual.eval_continuous (PL1 j.1)).sub continuous_const
    let S : Set (Fin N → ℝ) := Φ '' DualBox ν s ε
    have hS_comp : IsCompact S := (dualBox_isCompact ν s ε hε0 hε1).image hΦ_cont
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      obtain ⟨φ₁, hφ₁, rfl⟩ := hx
      obtain ⟨φ₂, hφ₂, rfl⟩ := hy
      refine ⟨a • φ₁ + b • φ₂, dualBox_convex ν s ε hφ₁ hφ₂ ha hb hab, ?_⟩
      ext j
      change (a * φ₁ (PL1 j.1) + b * φ₂ (PL1 j.1)) - ∫ t, P j.1 t ∂ν =
        a * (φ₁ (PL1 j.1) - ∫ t, P j.1 t ∂ν) + b * (φ₂ (PL1 j.1) - ∫ t, P j.1 t ∂ν)
      linear_combination (∫ t, P j.1 t ∂ν) * hab
    have h_sup : ∀ a : Fin N → ℝ, ∃ x ∈ S, -h * (∑ j, |a j|) ≤ ∑ j, a j * x j := by
      intro a
      let a' : ℕ → ℝ := fun k => if hk : k < N then a ⟨k, hk⟩ else 0
      let g : ℝ → ℝ := fun t => ∑ j : Fin N, a j * P j.1 t
      have hg_eq : g = fun t => ∑ k ∈ Finset.range N, a' k * P k t := by
        ext t
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [a', j.2]
      have hA_eq : ∑ j : Fin N, |a j| = ∑ k ∈ Finset.range N, |a' k| := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [a', j.2]
      have hg_meas : Measurable g :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (hP_meas j.1)
      have hg_int : Integrable g ν :=
        integrable_finsetSum _ fun j _ => (hP_int j.1).const_mul (a j)
      let b_w := signWitness s ε g
      have hbw_meas : Measurable b_w := measurable_signWitness hg_meas
      have hbw_box : ∀ t, (t ≤ s → 1 - ε ≤ b_w t ∧ b_w t ≤ 1 + ε) ∧ (s < t → b_w t = 0) :=
        fun t => ⟨(signWitness_bounds hε0 hε1 g t).1, (signWitness_bounds hε0 hε1 g t).2.1⟩
      let φ := functionalOfBounded (ν := ν) hbw_meas (by linarith : (0 : ℝ) ≤ 1 + ε)
        (fun t => by
          have hb := signWitness_bounds (s := s) hε0 hε1 g t
          dsimp only [b_w]
          rw [abs_of_nonneg hb.2.2.1]; exact hb.2.2.2)
      have hφ_mem : φ ∈ DualBox ν s ε := functionalOfBounded_mem_dualBox hε0 hε1 hbw_meas hbw_box
      refine ⟨Φ φ, ⟨φ, hφ_mem, rfl⟩, ?_⟩
      have h_lin : ∑ j : Fin N, a j * Φ φ j = ∫ t, (b_w t - 1) * g t ∂ν := by
        have hterm : ∀ j : Fin N, a j * Φ φ j = ∫ t, (b_w t - 1) * (a j * P j.1 t) ∂ν := by
          intro j
          change a j * ((∫ t, b_w t * (PL1 j.1 : ℝ → ℝ) t ∂ν) - ∫ t, P j.1 t ∂ν) = _
          have h1 : ∫ t, b_w t * (PL1 j.1 : ℝ → ℝ) t ∂ν = ∫ t, b_w t * P j.1 t ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [(memLp_one_iff_integrable.mpr (hP_int j.1)).coeFn_toLp] with t ht
            rw [ht]
          rw [h1]
          have hbp_int : Integrable (fun t => b_w t * P j.1 t) ν := by
            refine ((hP_int j.1).norm.const_mul (1 + ε)).mono'
              (hbw_meas.aestronglyMeasurable.mul (hP_meas j.1).aestronglyMeasurable) ?_
            exact Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              have hb := signWitness_bounds (s := s) hε0 hε1 g t
              dsimp only [b_w]
              rw [abs_of_nonneg hb.2.2.1]
              exact mul_le_mul_of_nonneg_right hb.2.2.2 (abs_nonneg _)
          rw [← integral_sub hbp_int (hP_int j.1), ← integral_const_mul]
          congr 1; ext t; ring
        simp_rw [hterm]
        rw [← integral_finsetSum Finset.univ]
        · congr 1; ext t; simp only [g, Finset.mul_sum]
        · intro j _
          refine (((hP_int j.1).const_mul (a j)).norm.const_mul (2 + ε)).mono'
            ((hbw_meas.sub measurable_const).aestronglyMeasurable.mul
              (measurable_const.mul (hP_meas j.1)).aestronglyMeasurable) ?_
          exact Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hb := signWitness_bounds (s := s) hε0 hε1 g t
            dsimp only [b_w]
            rw [abs_le]; constructor <;> linarith [hb.2.2.1, hb.2.2.2]
      rw [h_lin]
      refine support_from_tail hε0 hε1 hh0 hg_int
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
      rw [hA_eq, hg_eq]
      exact htail (Finset.range N) a'
    obtain ⟨x, ⟨φ, hφ_mem, rfl⟩, hx_le⟩ :=
      ProductWitness.finite_separation hS_conv hS_comp hh0.le h_sup
    exact ⟨φ, hφ_mem, Set.mem_iInter.mpr fun j => hx_le j⟩
  obtain ⟨φ, hφ_all⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti hK_nonempty
      hK0_compact hK_closed
  have hφ0 := (Set.mem_iInter.mp hφ_all 0).1
  refine ⟨φ, hφ0, fun j => ?_⟩
  have hφj := (Set.mem_iInter.mp hφ_all (j + 1)).2
  exact Set.mem_iInter.mp hφj ⟨j, Nat.lt_succ_self j⟩

/-! ### Part 3: Radon–Nikodym representation of `φ ∈ DualBox ν s ε` -/

/-- Turn a functional `φ ∈ DualBox ν s ε` into a pointwise-bounded Borel function `b₀`
vanishing strictly above `s` and lying in `[1-ε, 1+ε]` on `(-∞, s]`. -/
theorem radon_nikodym_of_dual_box {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : WeakDual ℝ (Lp ℝ 1 ν)} (hφ : φ ∈ DualBox ν s ε) :
    ∃ b₀ : ℝ → ℝ, Measurable b₀ ∧
      (∀ t ≤ s, 1 - ε ≤ b₀ t ∧ b₀ t ≤ 1 + ε) ∧
      (∀ t > s, b₀ t = 0) ∧
      (∀ f : Lp ℝ 1 ν, φ f = ∫ t, b₀ t * (f : ℝ → ℝ) t ∂ν) := by
  let indL1 : ∀ (E : Set ℝ), MeasurableSet E → Lp ℝ 1 ν :=
    fun E hE => indicatorConstLp 1 hE (measure_ne_top ν E) (1 : ℝ)
  have hind_nn : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      ∀ᵐ t ∂ν, 0 ≤ (indL1 E hE : ℝ → ℝ) t := by
    intro E hE
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hE)
      (hμs := measure_ne_top ν E) (c := (1 : ℝ))] with t ht
    rw [ht]; by_cases h : t ∈ E <;> simp [h]
  have hind_int : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      ∫ t in Set.Iic s, (indL1 E hE : ℝ → ℝ) t ∂ν = (ν (E ∩ Set.Iic s)).toReal := by
    intro E hE
    have h1 : ∫ t in Set.Iic s, (indL1 E hE : ℝ → ℝ) t ∂ν =
        ∫ t in Set.Iic s, Set.indicator E (fun _ => (1 : ℝ)) t ∂ν := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hE)
        (hμs := measure_ne_top ν E) (c := (1 : ℝ))] with t ht _
      exact ht
    rw [h1, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Set.inter_comm]
  have hφ_ind_bounds : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      (1 - ε) * (ν (E ∩ Set.Iic s)).toReal ≤ φ (indL1 E hE) ∧
      φ (indL1 E hE) ≤ (1 + ε) * (ν (E ∩ Set.Iic s)).toReal := by
    intro E hE
    have h := hφ (indL1 E hE) (hind_nn E hE)
    rwa [hind_int E hE] at h
  have hφ_ind_nn : ∀ (E : Set ℝ) (hE : MeasurableSet E), 0 ≤ φ (indL1 E hE) := by
    intro E hE
    exact le_trans (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (hφ_ind_bounds E hE).1
  -- Build the finite measure μ_φ via Measure.ofMeasurable.
  let m : ∀ (E : Set ℝ), MeasurableSet E → ENNReal :=
    fun E hE => ENNReal.ofReal (φ (indL1 E hE))
  have hm0 : m ∅ MeasurableSet.empty = 0 := by
    have hzero : indL1 ∅ MeasurableSet.empty = 0 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := MeasurableSet.empty)
        (hμs := measure_ne_top ν ∅) (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 ν] with t ht hz
      rw [ht, hz]; simp
    simp [m, hzero]
  have hm_union : ∀ (f : ℕ → Set ℝ) (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) → m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hdisj
    -- Show partial sums S N = ∑_{i < N} indL1 (f i) converge in L¹(ν) to indL1 (⋃ i, f i).
    have h_tendsto_Lp : Tendsto (fun N => ∑ i ∈ Finset.range N, indL1 (f i) (hf i)) atTop
        (𝓝 (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_norm_eq : ∀ N, ‖(∑ i ∈ Finset.range N, indL1 (f i) (hf i)) -
          indL1 (⋃ i, f i) (MeasurableSet.iUnion hf)‖ =
          (ν ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i)).toReal := by
        intro N
        rw [← integral_norm_eq_lp_norm]
        have h_sum_ae : ((∑ i ∈ Finset.range N, indL1 (f i) (hf i) : Lp ℝ 1 ν) : ℝ → ℝ) =ᵐ[ν]
            fun t => ∑ i ∈ Finset.range N, Set.indicator (f i) (fun _ => (1 : ℝ)) t := by
          have h1 := lp_coeFn_finsetSum (Finset.range N) (fun i => indL1 (f i) (hf i))
          have h2 : ∀ i ∈ Finset.range N,
              ((indL1 (f i) (hf i) : Lp ℝ 1 ν) : ℝ → ℝ) =ᵐ[ν]
                Set.indicator (f i) (fun _ => (1 : ℝ)) :=
            fun i _ => indicatorConstLp_coeFn
          filter_upwards [h1, ae_ball_iff (Finset.countable_toSet _) |>.mpr h2] with t ht1 ht2
          rw [ht1]
          exact Finset.sum_congr rfl fun i hi => ht2 i hi
        have h_diff_ae : (fun t => |(((∑ i ∈ Finset.range N, indL1 (f i) (hf i)) -
              indL1 (⋃ i, f i) (MeasurableSet.iUnion hf) : Lp ℝ 1 ν) : ℝ → ℝ) t|) =ᵐ[ν]
            Set.indicator ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) (fun _ => (1 : ℝ)) := by
          filter_upwards [Lp.coeFn_sub (∑ i ∈ Finset.range N, indL1 (f i) (hf i))
            (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf)), h_sum_ae,
            indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := MeasurableSet.iUnion hf)
              (hμs := measure_ne_top ν (⋃ i, f i)) (c := (1 : ℝ))] with t hsub hsum hun
          rw [hsub, Pi.sub_apply, hsum, hun]
          by_cases hmem : t ∈ ⋃ i, f i
          · rw [Set.indicator_of_mem hmem]
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
            have huniq : ∀ j, t ∈ f j → j = k := fun j hj => by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) hj hk
            by_cases hkN : k < N
            · have hmemN : t ∈ ⋃ i ∈ Finset.range N, f i :=
                Set.mem_biUnion (Finset.mem_range.mpr hkN) hk
              rw [Set.indicator_of_notMem (fun h => h.2 hmemN)]
              have hsum1 : ∑ i ∈ Finset.range N, Set.indicator (f i) (fun _ => (1 : ℝ)) t = 1 := by
                rw [Finset.sum_eq_single k]
                · exact Set.indicator_of_mem hk _
                · intro j _ hjk
                  exact Set.indicator_of_notMem (fun hj => hjk (huniq j hj)) _
                · intro h; exact absurd (Finset.mem_range.mpr hkN) h
              rw [hsum1]; norm_num
            · have hnotN : t ∉ ⋃ i ∈ Finset.range N, f i := by
                intro hmemN
                obtain ⟨j, hjN, hjt⟩ := Set.mem_iUnion₂.mp hmemN
                rw [huniq j hjt] at hjN
                exact hkN (Finset.mem_range.mp hjN)
              rw [Set.indicator_of_mem (show t ∈ (⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i from ⟨hmem, hnotN⟩)]
              have hsum0 : ∑ i ∈ Finset.range N, Set.indicator (f i) (fun _ => (1 : ℝ)) t = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                exact Set.indicator_of_notMem (fun hjt => hnotN (Set.mem_biUnion hj hjt)) _
              rw [hsum0]; norm_num
          · have hnotN : t ∉ ⋃ i ∈ Finset.range N, f i := by
              intro h; obtain ⟨j, _, hjt⟩ := Set.mem_iUnion₂.mp h
              exact hmem (Set.mem_iUnion.mpr ⟨j, hjt⟩)
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem h.1)]
            have hsum0 : ∑ i ∈ Finset.range N, Set.indicator (f i) (fun _ => (1 : ℝ)) t = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              exact Set.indicator_of_notMem (fun hjt => hmem (Set.mem_iUnion.mpr ⟨j, hjt⟩)) _
            rw [hsum0]; norm_num
        have hdiff_meas : MeasurableSet ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i) :=
          (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun i _ => hf i)
        rw [integral_congr_ae h_diff_ae, integral_indicator hdiff_meas,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      simp_rw [h_norm_eq]
      have h_meas_diff : ∀ N, (ν ((⋃ i, f i) \ ⋃ i ∈ Finset.range N, f i)).toReal =
          (ν (⋃ i, f i)).toReal - (ν (⋃ i ∈ Finset.range N, f i)).toReal := by
        intro N
        have hsub : (⋃ i ∈ Finset.range N, f i) ⊆ ⋃ i, f i := by
          intro x hx; obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hx; exact Set.mem_iUnion.mpr ⟨j, hj⟩
        have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
          Finset.measurableSet_biUnion _ fun i _ => hf i
        rw [measure_sdiff hsub hmeasN.nullMeasurableSet (measure_ne_top ν _),
          ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _)]
      simp_rw [h_meas_diff]
      have h_tend : Tendsto (fun N => ν (⋃ i ∈ Finset.range N, f i)) atTop (𝓝 (ν (⋃ i, f i))) := by
        have h_eq_u : (⋃ i, f i) = ⋃ N : ℕ, (⋃ i ∈ Finset.range N, f i) := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨i, hi⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
        rw [h_eq_u]
        exact tendsto_measure_iUnion_atTop (fun a b hab =>
          Set.biUnion_subset_biUnion_left (Finset.range_mono hab))
      have h_tend_real : Tendsto (fun N => (ν (⋃ i ∈ Finset.range N, f i)).toReal) atTop
          (𝓝 ((ν (⋃ i, f i)).toReal)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h_tend
      have h_sub_tend := (tendsto_const_nhds (x := (ν (⋃ i, f i)).toReal)).sub h_tend_real
      simpa only [sub_self] using h_sub_tend
    have h_tendsto_real : Tendsto (fun N => ∑ i ∈ Finset.range N, φ (indL1 (f i) (hf i))) atTop
        (𝓝 (φ (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf)))) := by
      have hcont := (WeakDual.toStrongDual φ).continuous.tendsto
        (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf))
      have hcomp : Tendsto (fun N => ∑ i ∈ Finset.range N, (WeakDual.toStrongDual φ) (indL1 (f i) (hf i))) atTop
          (𝓝 ((WeakDual.toStrongDual φ) (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf)))) := by
        simpa only [Function.comp_def, map_sum] using hcont.comp h_tendsto_Lp
      exact hcomp
    have h_hasSum_real : HasSum (fun i => φ (indL1 (f i) (hf i)))
        (φ (indL1 (⋃ i, f i) (MeasurableSet.iUnion hf))) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun i => hφ_ind_nn (f i) (hf i)) _).mpr h_tendsto_real
    have h_hasSum_enn : HasSum (fun i => m (f i) (hf i))
        (m (⋃ i, f i) (MeasurableSet.iUnion hf)) := by
      rw [ENNReal.hasSum_iff_tendsto_nat]
      have hcont_ofReal : Continuous ENNReal.ofReal := ENNReal.continuous_ofReal
      have h1 := (hcont_ofReal.tendsto _).comp h_tendsto_real
      refine h1.congr fun N => ?_
      dsimp only [Function.comp_def, m]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hφ_ind_nn (f i) (hf i)]
    exact h_hasSum_enn.tsum_eq.symm
  let μ_φ : Measure ℝ := Measure.ofMeasurable m hm0 hm_union
  have hμ_le : μ_φ ≤ ENNReal.ofReal (1 + ε) • ν := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.ofMeasurable_apply _ hE, Measure.smul_apply, smul_eq_mul]
    simp only [m]
    have h1 : φ (indL1 E hE) ≤ (1 + ε) * (ν E).toReal :=
      (hφ_ind_bounds E hE).2.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top ν E) (measure_mono Set.inter_subset_left)) (by linarith))
    calc ENNReal.ofReal (φ (indL1 E hE))
        ≤ ENNReal.ofReal ((1 + ε) * (ν E).toReal) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (1 + ε) * ENNReal.ofReal (ν E).toReal :=
          ENNReal.ofReal_mul (by linarith)
      _ = ENNReal.ofReal (1 + ε) * ν E := by rw [ENNReal.ofReal_toReal (measure_ne_top ν E)]
  have hsmul_fin : IsFiniteMeasure (ENNReal.ofReal (1 + ε) • ν) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have hμ_fin : IsFiniteMeasure μ_φ :=
    isFiniteMeasure_of_le (ENNReal.ofReal (1 + ε) • ν) hμ_le
  have hμ_ac : μ_φ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hνE => ?_
    have h1 := hμ_le E
    rw [Measure.smul_apply, smul_eq_mul, hνE, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  -- Extract the Radon–Nikodym derivative g_rn and clamp it pointwise to obtain b₀.
  let g_rn : ℝ → ℝ := fun t => (μ_φ.rnDeriv ν t).toReal
  have hg_meas : Measurable g_rn := (μ_φ.measurable_rnDeriv ν).ennreal_toReal
  have hg_int_eq : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      ∫ t in E, g_rn t ∂ν = φ (indL1 E hE) := by
    intro E hE
    have h_wd := Measure.withDensity_rnDeriv_eq μ_φ ν hμ_ac
    have h_set : ∫⁻ t in E, μ_φ.rnDeriv ν t ∂ν = μ_φ E := by
      rw [← withDensity_apply _ hE, h_wd]
    have h_lt : ∀ᵐ t ∂ν, μ_φ.rnDeriv ν t < ⊤ := Measure.rnDeriv_lt_top μ_φ ν
    have h_int_eq_lint : ∫ t in E, g_rn t ∂ν = (∫⁻ t in E, μ_φ.rnDeriv ν t ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hg_meas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h_lt] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    rw [h_int_eq_lint, h_set, Measure.ofMeasurable_apply _ hE]
    exact ENNReal.toReal_ofReal (hφ_ind_nn E hE)
  have hg_int : Integrable g_rn ν := by
    have h_wd := Measure.withDensity_rnDeriv_eq μ_φ ν hμ_ac
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : ∫⁻ t, ‖g_rn t‖ₑ ∂ν = ∫⁻ t, μ_φ.rnDeriv ν t ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ_φ ν] with t ht
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ht.ne]
    rw [this, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h_wd]
    exact measure_lt_top μ_φ Set.univ
  -- Helper: strict integral inequality on a positive-measure set.
  have h_strict_int : ∀ {E : Set ℝ} (hE : MeasurableSet E) (hpos : 0 < ν E)
      {f₁ f₂ : ℝ → ℝ} (hf1 : IntegrableOn f₁ E ν) (hf2 : IntegrableOn f₂ E ν),
      (∀ t ∈ E, f₁ t < f₂ t) → ∫ t in E, f₁ t ∂ν < ∫ t in E, f₂ t ∂ν := by
    intro E hE hpos f₁ f₂ hf1 hf2 hlt
    have hdiff_pos : 0 < ∫ t in E, (f₂ t - f₁ t) ∂ν := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : E ⊆ Function.support (fun t => f₂ t - f₁ t) := fun t ht =>
          ne_of_gt (sub_pos.mpr (hlt t ht))
        have h1 : ν E = (ν.restrict E) E := by rw [Measure.restrict_apply hE, Set.inter_self]
        rw [h1] at hpos
        exact lt_of_lt_of_le hpos (measure_mono hsub)
      · filter_upwards [ae_restrict_mem hE] with t ht
        exact sub_nonneg.mpr (hlt t ht).le
      · exact hf2.sub hf1
    rw [integral_sub hf2 hf1] at hdiff_pos
    linarith
  -- Show g_rn lies in [1-ε, 1+ε] a.e. on (-∞, s] and equals 0 a.e. on (s, ∞).
  have h_ae_low : ∀ᵐ t ∂ν, t ≤ s → 1 - ε ≤ g_rn t := by
    rw [ae_iff]
    set E := { t : ℝ | t ≤ s ∧ g_rn t < 1 - ε }
    have hE_eq : { t : ℝ | ¬(t ≤ s → 1 - ε ≤ g_rn t) } = E := by
      ext t; simp only [Set.mem_ofPred_eq, not_imp, not_le, E]
    rw [hE_eq]
    have hE_meas : MeasurableSet E :=
      measurableSet_Iic.inter (measurableSet_lt hg_meas measurable_const)
    have hE_sub : E ∩ Set.Iic s = E := Set.inter_eq_left.mpr fun _ h => h.1
    by_contra hne
    have hpos : 0 < ν E := pos_iff_ne_zero.mpr hne
    have h_lt : ∫ t in E, g_rn t ∂ν < ∫ t in E, (1 - ε) ∂ν :=
      h_strict_int hE_meas hpos hg_int.integrableOn (integrableOn_const (measure_ne_top ν E))
        (fun t ht => ht.2)
    rw [hg_int_eq E hE_meas, setIntegral_const, smul_eq_mul, Measure.real] at h_lt
    have h_ge := (hφ_ind_bounds E hE_meas).1
    rw [hE_sub] at h_ge
    linarith
  have h_ae_high : ∀ᵐ t ∂ν, t ≤ s → g_rn t ≤ 1 + ε := by
    rw [ae_iff]
    set E := { t : ℝ | t ≤ s ∧ 1 + ε < g_rn t }
    have hE_eq : { t : ℝ | ¬(t ≤ s → g_rn t ≤ 1 + ε) } = E := by
      ext t; simp [E]
    rw [hE_eq]
    have hE_meas : MeasurableSet E :=
      measurableSet_Iic.inter (measurableSet_lt measurable_const hg_meas)
    have hE_sub : E ∩ Set.Iic s = E := Set.inter_eq_left.mpr fun _ h => h.1
    by_contra hne
    have hpos : 0 < ν E := pos_iff_ne_zero.mpr hne
    have h_gt : ∫ t in E, (1 + ε) ∂ν < ∫ t in E, g_rn t ∂ν :=
      h_strict_int hE_meas hpos (integrableOn_const (measure_ne_top ν E)) hg_int.integrableOn
        (fun t ht => ht.2)
    rw [hg_int_eq E hE_meas, setIntegral_const, smul_eq_mul, Measure.real] at h_gt
    have h_le := (hφ_ind_bounds E hE_meas).2
    rw [hE_sub] at h_le
    linarith
  have h_ae_zero : ∀ᵐ t ∂ν, s < t → g_rn t = 0 := by
    rw [ae_iff]
    set E := { t : ℝ | s < t ∧ 0 < g_rn t }
    have hE_eq : { t : ℝ | ¬(s < t → g_rn t = 0) } = E := by
      ext t
      simp only [Set.mem_ofPred_eq, not_imp, E]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h2)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.ne'⟩
    rw [hE_eq]
    have hE_meas : MeasurableSet E :=
      measurableSet_Ioi.inter (measurableSet_lt measurable_const hg_meas)
    have hE_inter : E ∩ Set.Iic s = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and, E]
      rintro ⟨h1, _⟩ h2; linarith
    by_contra hne
    have hpos : 0 < ν E := pos_iff_ne_zero.mpr hne
    have h_gt : ∫ t in E, (0 : ℝ) ∂ν < ∫ t in E, g_rn t ∂ν :=
      h_strict_int hE_meas hpos (integrableOn_const (measure_ne_top ν E)) hg_int.integrableOn
        (fun t ht => ht.2)
    rw [hg_int_eq E hE_meas, integral_zero] at h_gt
    have h_le := (hφ_ind_bounds E hE_meas).2
    rw [hE_inter, measure_empty, ENNReal.toReal_zero, mul_zero] at h_le
    linarith
  -- Define pointwise-clamped Borel representative b₀.
  let b₀ : ℝ → ℝ := fun t => if t ≤ s then max (1 - ε) (min (1 + ε) (g_rn t)) else 0
  have hb₀_meas : Measurable b₀ :=
    Measurable.ite measurableSet_Iic
      (measurable_const.max (measurable_const.min hg_meas)) measurable_const
  have hb₀_ae : b₀ =ᵐ[ν] g_rn := by
    filter_upwards [h_ae_low, h_ae_high, h_ae_zero] with t hlow hhigh hzero
    by_cases hts : t ≤ s
    · simp only [b₀, hts, ↓reduceIte, min_eq_right (hhigh hts), max_eq_right (hlow hts)]
    · simp only [b₀, hts, ↓reduceIte, hzero (lt_of_not_ge hts)]
  have hb₀_le_Iic : ∀ t ≤ s, 1 - ε ≤ b₀ t ∧ b₀ t ≤ 1 + ε := fun t hts => by
    simp only [b₀, hts, ↓reduceIte]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hb₀_gt : ∀ t > s, b₀ t = 0 := fun t hts => by
    simp [b₀, not_le.mpr hts]
  have hb₀_bd : ∀ t, |b₀ t| ≤ 1 + ε := fun t => by
    by_cases hts : t ≤ s
    · have h := hb₀_le_Iic t hts; rw [abs_le]; constructor <;> linarith
    · rw [hb₀_gt t (lt_of_not_ge hts), abs_zero]; linarith
  -- Both φ and f ↦ ∫ b₀ * f dν are continuous linear functionals on L¹(ν) agreeing on indicators.
  let ψ := functionalOfBounded (ν := ν) hb₀_meas (by linarith : (0 : ℝ) ≤ 1 + ε) hb₀_bd
  have h_eq_all : ∀ f : Lp ℝ 1 ν, φ f = ψ f := by
    have h_eq_clm : WeakDual.toStrongDual φ = WeakDual.toStrongDual ψ := by
      refine ContinuousLinearMap.ext fun f => ?_
      have h_closed : IsClosed { f : Lp ℝ 1 ν | WeakDual.toStrongDual φ f = WeakDual.toStrongDual ψ f } :=
        isClosed_eq (WeakDual.toStrongDual φ).continuous (WeakDual.toStrongDual ψ).continuous
      have h_ind : ∀ (c : ℝ) {E : Set ℝ} (hE : MeasurableSet E) (hνE : ν E < ⊤),
          WeakDual.toStrongDual φ (indicatorConstLp 1 hE hνE.ne c) =
          WeakDual.toStrongDual ψ (indicatorConstLp 1 hE hνE.ne c) := by
        intro c E hE _
        have hsmul : indicatorConstLp 1 hE (measure_ne_top ν E) c = c • indL1 E hE := by
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hE)
              (hμs := measure_ne_top ν E) (c := c),
            Lp.coeFn_smul c (indL1 E hE),
            indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hE)
              (hμs := measure_ne_top ν E) (c := (1 : ℝ))] with t h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
          by_cases ht : t ∈ E <;> simp [ht]
        rw [hsmul, map_smul, map_smul]
        congr 1
        change φ (indL1 E hE) = ∫ t, b₀ t * (indL1 E hE : ℝ → ℝ) t ∂ν
        rw [← hg_int_eq E hE]
        have h_eq_rhs : ∫ t, b₀ t * (indL1 E hE : ℝ → ℝ) t ∂ν = ∫ t in E, b₀ t ∂ν := by
          rw [← integral_indicator hE]
          refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := ν) (hs := hE)
            (hμs := measure_ne_top ν E) (c := (1 : ℝ))] with t ht
          rw [ht]; by_cases h : t ∈ E <;> simp [h]
        rw [h_eq_rhs]
        exact setIntegral_congr_ae hE (hb₀_ae.mono fun t ht _ => ht.symm)
      exact Lp.induction (p := 1) (by norm_num)
        (motive := fun f => WeakDual.toStrongDual φ f = WeakDual.toStrongDual ψ f)
        (fun c E hE hνE => h_ind c hE hνE)
        (fun f g hf hg _ h1 h2 => by
          rw [map_add, map_add, h1, h2])
        h_closed f
    intro f
    exact congr_arg (fun T => T f) h_eq_clm
  exact ⟨b₀, hb₀_meas, hb₀_le_Iic, hb₀_gt, h_eq_all⟩

/-! ### Part 4: Hilbert–Schmidt kernel operators and spectral norm on `L²(μ)` -/

/-- The integral kernel function `(K_b f)(x) = ∫ y, b(x ⬝ y) f(y) dμ(y)`. -/
noncomputable def kernelFun {n : ℕ} (μ : Measure (Sphere n)) (b : ℝ → ℝ)
    (f : Sphere n → ℝ) (x : Sphere n) : ℝ :=
  ∫ y, b (sphereDot x y) * f y ∂μ

/-- Cauchy–Schwarz on any measure space: `(∫ |u v| dμ)^2 ≤ (∫ u^2 dμ) (∫ v^2 dμ)`. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu2 : Integrable (fun x => (u x) ^ 2) μ)
    (hv2 : Integrable (fun x => (v x) ^ 2) μ)
    (huv : Integrable (fun x => |u x * v x|) μ) :
    (∫ x, |u x * v x| ∂μ) ^ 2 ≤ (∫ x, (u x) ^ 2 ∂μ) * (∫ x, (v x) ^ 2 ∂μ) := by
  set A := ∫ x, (u x) ^ 2 ∂μ
  set B := ∫ x, |u x * v x| ∂μ
  set C := ∫ x, (v x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * |u x| - |v x|) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ x, (t * |u x| - |v x|) ^ 2 =
        t ^ 2 * (u x) ^ 2 - 2 * t * |u x * v x| + (v x) ^ 2 := fun x => by
      rw [sub_sq, mul_pow, sq_abs, sq_abs, abs_mul]; ring
    simp_rw [hexp] at hnn
    have h_add : ∫ x, (t ^ 2 * (u x) ^ 2 - 2 * t * |u x * v x| + (v x) ^ 2) ∂μ =
        (∫ x, (t ^ 2 * (u x) ^ 2 - 2 * t * |u x * v x|) ∂μ) + ∫ x, (v x) ^ 2 ∂μ :=
      integral_add ((hu2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))) hv2
    have h_sub : ∫ x, (t ^ 2 * (u x) ^ 2 - 2 * t * |u x * v x|) ∂μ =
        (∫ x, t ^ 2 * (u x) ^ 2 ∂μ) - ∫ x, 2 * t * |u x * v x| ∂μ :=
      integral_sub (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t))
    rw [h_add, h_sub, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hq1 := hquad (B + 1)
    have hq2 := hquad (-(B + 1))
    rw [hA0] at hq1 hq2
    have hB0 : B = 0 := by
      by_contra hBn
      have hq3 := hquad ((C + 1) / (2 * B))
      rw [hA0] at hq3
      have : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by field_simp [hBn]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hspec := hquad (B / A)
    have h1 : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [h1, div_nonneg_iff] at hspec
    rcases hspec with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

/-- Helper: `L²` norm squared equals `∫ (f x)^2 ∂μ`. -/
lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, ((u : α → ℝ) x) ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hint : Integrable (fun x => ((u : α → ℝ) x) ^ 2) μ := by
    have h := MemLp.integrable_norm_pow (Lp.memLp u) (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← sq_abs ((u : α → ℝ) x), ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]

private lemma kernelOp_memLp {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    (f : Lp ℝ 2 μ) :
    MemLp (kernelFun μ b (f : Sphere n → ℝ)) 2 μ ∧
      ∫ x, (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2 ∂μ ≤
        (∫ t, (b t) ^ 2 ∂ν) * ‖f‖ ^ 2 := by
  have hC_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |b t| ≤ C := by
    obtain ⟨C, hC⟩ := hb_bd
    exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩
  obtain ⟨C, hC0, hCbd⟩ := hC_ex
  have hb_prod_meas : Measurable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2)) :=
    hb_meas.comp continuous_sphereDot.measurable
  have h_hs_sq : ∫ x, (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) ∂μ = ∫ t, (b t) ^ 2 ∂ν := by
    have hprod_int : Integrable (fun p : Sphere n × Sphere n => (b (sphereDot p.1 p.2)) ^ 2)
        (μ.prod μ) := by
      refine Integrable.of_bound (hb_prod_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (b (sphereDot p.1 p.2))]) (hCbd _)
    rw [← integral_prod _ hprod_int, ← hlaw,
      integral_map continuous_sphereDot.measurable.aemeasurable
        (hb_meas.pow_const 2).aestronglyMeasurable]
  have hf2 : Integrable (fun y => ((f : Sphere n → ℝ) y) ^ 2) μ := by
    have h := MemLp.integrable_norm_pow (Lp.memLp f) (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hf1 : Integrable (f : Sphere n → ℝ) μ :=
    (Lp.memLp f).integrable (by norm_num)
  have hprod_meas : AEStronglyMeasurable
      (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2) * (f : Sphere n → ℝ) p.2)
      (μ.prod μ) :=
    hb_prod_meas.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_snd)
  have hkf_meas : AEStronglyMeasurable (kernelFun μ b (f : Sphere n → ℝ)) μ :=
    hprod_meas.integral_prod_right'
  have hpt : ∀ x, (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2 ≤
      (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
    intro x
    have hbx_meas : Measurable (fun y => b (sphereDot x y)) :=
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    have hbx2 : Integrable (fun y => (b (sphereDot x y)) ^ 2) μ := by
      refine Integrable.of_bound (hbx_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (b (sphereDot x y))]) (hCbd _)
    have hbf_abs : Integrable (fun y => |b (sphereDot x y) * (f : Sphere n → ℝ) y|) μ := by
      refine (hf1.norm.const_mul C).mono'
        (hbx_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).norm ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCbd _) (abs_nonneg _)
    have hcs := integral_mul_sq_le hbx2 hf2 hbf_abs
    rw [← lp_norm_sq_eq_integral f] at hcs
    have habs : |kernelFun μ b (f : Sphere n → ℝ) x| ≤
        ∫ y, |b (sphereDot x y) * (f : Sphere n → ℝ) y| ∂μ :=
      abs_integral_le_integral_abs
    calc (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2
        = |kernelFun μ b (f : Sphere n → ℝ) x| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ y, |b (sphereDot x y) * (f : Sphere n → ℝ) y| ∂μ) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (kernelFun μ b (f : Sphere n → ℝ) x)]) habs
      _ ≤ (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) * ‖f‖ ^ 2 := hcs
  have hdom_int : Integrable (fun x => (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) * ‖f‖ ^ 2) μ := by
    have hprod_int : Integrable (fun p : Sphere n × Sphere n => (b (sphereDot p.1 p.2)) ^ 2)
        (μ.prod μ) := by
      refine Integrable.of_bound (hb_prod_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (b (sphereDot p.1 p.2))]) (hCbd _)
    exact hprod_int.integral_prod_left.mul_const (‖f‖ ^ 2)
  have hsq_int : Integrable (fun x => (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2) μ := by
    refine hdom_int.mono' (hkf_meas.pow 2) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x
  have h_int_le : ∫ x, (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2 ∂μ ≤
      (∫ t, (b t) ^ 2 ∂ν) * ‖f‖ ^ 2 := by
    calc ∫ x, (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2 ∂μ
        ≤ ∫ x, (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) * ‖f‖ ^ 2 ∂μ :=
          integral_mono hsq_int hdom_int hpt
      _ = (∫ x, (∫ y, (b (sphereDot x y)) ^ 2 ∂μ) ∂μ) * ‖f‖ ^ 2 := integral_mul_const _ _
      _ = (∫ t, (b t) ^ 2 ∂ν) * ‖f‖ ^ 2 := by rw [h_hs_sq]
  have hmem : MemLp (kernelFun μ b (f : Sphere n → ℝ)) 2 μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hkf_meas]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hfin : (∫⁻ x, ‖kernelFun μ b (f : Sphere n → ℝ) x‖ₑ ^ (2 : ℝ) ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((kernelFun μ b (f : Sphere n → ℝ) x) ^ 2) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← sq_abs (kernelFun μ b (f : Sphere n → ℝ) x), ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.norm_eq_abs, ofReal_norm, ENNReal.rpow_two]
    rw [hfin]
    exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
      hsq_int.hasFiniteIntegral).ne
  exact ⟨hmem, h_int_le⟩

private lemma kernelOp_map_add {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    (f g : Lp ℝ 2 μ) :
    (kernelOp_memLp μ hlaw b hb_meas hb_bd (f + g)).1.toLp
        (kernelFun μ b ((f + g : Lp ℝ 2 μ) : Sphere n → ℝ)) =
      (kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp (kernelFun μ b (f : Sphere n → ℝ)) +
      (kernelOp_memLp μ hlaw b hb_meas hb_bd g).1.toLp (kernelFun μ b (g : Sphere n → ℝ)) := by
  obtain ⟨C, hC⟩ := hb_bd
  apply Lp.ext
  filter_upwards [(kernelOp_memLp μ hlaw b hb_meas ⟨C, hC⟩ (f + g)).1.coeFn_toLp,
    Lp.coeFn_add ((kernelOp_memLp μ hlaw b hb_meas ⟨C, hC⟩ f).1.toLp _)
      ((kernelOp_memLp μ hlaw b hb_meas ⟨C, hC⟩ g).1.toLp _),
    (kernelOp_memLp μ hlaw b hb_meas ⟨C, hC⟩ f).1.coeFn_toLp,
    (kernelOp_memLp μ hlaw b hb_meas ⟨C, hC⟩ g).1.coeFn_toLp] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  unfold kernelFun
  have hbf : Integrable (fun y => b (sphereDot x y) * (f : Sphere n → ℝ) y) μ := by
    have hbx_meas : Measurable (fun y => b (sphereDot x y)) :=
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    refine (((Lp.memLp f).integrable (by norm_num)).norm.const_mul (max C 0)).mono'
      (hbx_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (abs_nonneg _)
  have hbg : Integrable (fun y => b (sphereDot x y) * (g : Sphere n → ℝ) y) μ := by
    have hbx_meas : Measurable (fun y => b (sphereDot x y)) :=
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    refine (((Lp.memLp g).integrable (by norm_num)).norm.const_mul (max C 0)).mono'
      (hbx_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (abs_nonneg _)
  rw [← integral_add hbf hbg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, mul_add]

private lemma kernelOp_map_smul {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    (c : ℝ) (f : Lp ℝ 2 μ) :
    (kernelOp_memLp μ hlaw b hb_meas hb_bd (c • f)).1.toLp
        (kernelFun μ b ((c • f : Lp ℝ 2 μ) : Sphere n → ℝ)) =
      (RingHom.id ℝ) c •
        (kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp (kernelFun μ b (f : Sphere n → ℝ)) := by
  simp only [RingHom.id_apply]
  apply Lp.ext
  filter_upwards [(kernelOp_memLp μ hlaw b hb_meas hb_bd (c • f)).1.coeFn_toLp,
    Lp.coeFn_smul c ((kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp _),
    (kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.coeFn_toLp] with x hcf hsmul hf
  rw [hcf, hsmul, Pi.smul_apply, hf, smul_eq_mul]
  unfold kernelFun
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]; ring

private lemma kernelOp_bound {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    (f : Lp ℝ 2 μ) :
    ‖(kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
        (kernelFun μ b (f : Sphere n → ℝ))‖ ≤
      Real.sqrt (∫ t, (b t) ^ 2 ∂ν) * ‖f‖ := by
  have hsq : ‖(kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
      (kernelFun μ b (f : Sphere n → ℝ))‖ ^ 2 ≤
      (Real.sqrt (∫ t, (b t) ^ 2 ∂ν) * ‖f‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have heq : ∫ x, (((kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
        (kernelFun μ b (f : Sphere n → ℝ)) : Sphere n → ℝ) x) ^ 2 ∂μ =
        ∫ x, (kernelFun μ b (f : Sphere n → ℝ) x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.coeFn_toLp] with x hx
      rw [hx]
    rw [heq]
    exact (kernelOp_memLp μ hlaw b hb_meas hb_bd f).2
  have h1 : 0 ≤ ‖(kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
      (kernelFun μ b (f : Sphere n → ℝ))‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (∫ t, (b t) ^ 2 ∂ν) * ‖f‖ := by positivity
  nlinarith [sq_nonneg (‖(kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
    (kernelFun μ b (f : Sphere n → ℝ))‖ - Real.sqrt (∫ t, (b t) ^ 2 ∂ν) * ‖f‖)]

/-- The bounded linear integral operator `T_b` on `L²(μ)` with kernel `b(x ⬝ y)`,
together with its Hilbert–Schmidt operator norm bound `‖T_b‖ ≤ √(∫ b^2 dν)`. -/
noncomputable def kernelOp {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.toLp
        (kernelFun μ b (f : Sphere n → ℝ))
      map_add' := kernelOp_map_add μ hlaw b hb_meas hb_bd
      map_smul' := kernelOp_map_smul μ hlaw b hb_meas hb_bd }
    (Real.sqrt (∫ t, (b t) ^ 2 ∂ν))
    (kernelOp_bound μ hlaw b hb_meas hb_bd)

lemma kernelOp_norm_le {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C) :
    ‖kernelOp μ hlaw b hb_meas hb_bd‖ ≤ Real.sqrt (∫ t, (b t) ^ 2 ∂ν) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

lemma kernelOp_apply_ae {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C) (f : Lp ℝ 2 μ) :
    (kernelOp μ hlaw b hb_meas hb_bd f : Sphere n → ℝ) =ᵐ[μ] kernelFun μ b (f : Sphere n → ℝ) :=
  (kernelOp_memLp μ hlaw b hb_meas hb_bd f).1.coeFn_toLp

lemma kernelOp_sub {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {b₁ b₂ : ℝ → ℝ} (h1m : Measurable b₁) (h1b : ∃ C, ∀ t, |b₁ t| ≤ C)
    (h2m : Measurable b₂) (h2b : ∃ C, ∀ t, |b₂ t| ≤ C) :
    kernelOp μ hlaw b₁ h1m h1b - kernelOp μ hlaw b₂ h2m h2b =
      kernelOp μ hlaw (fun t => b₁ t - b₂ t) (h1m.sub h2m) (by
        obtain ⟨C₁, hC₁⟩ := h1b; obtain ⟨C₂, hC₂⟩ := h2b
        exact ⟨C₁ + C₂, fun t => (abs_sub _ _).trans (add_le_add (hC₁ t) (hC₂ t))⟩) := by
  ext1 f
  apply Lp.ext
  obtain ⟨C₁, hC₁⟩ := h1b
  obtain ⟨C₂, hC₂⟩ := h2b
  change ((kernelOp μ hlaw b₁ h1m ⟨C₁, hC₁⟩ f - kernelOp μ hlaw b₂ h2m ⟨C₂, hC₂⟩ f : Lp ℝ 2 μ) :
    Sphere n → ℝ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (kernelOp μ hlaw b₁ h1m ⟨C₁, hC₁⟩ f) (kernelOp μ hlaw b₂ h2m ⟨C₂, hC₂⟩ f),
    kernelOp_apply_ae μ hlaw b₁ h1m ⟨C₁, hC₁⟩ f,
    kernelOp_apply_ae μ hlaw b₂ h2m ⟨C₂, hC₂⟩ f,
    kernelOp_apply_ae μ hlaw (fun t => b₁ t - b₂ t) (h1m.sub h2m) _ f] with x hsub h1 h2 h12
  rw [hsub, Pi.sub_apply, h1, h2, h12]
  unfold kernelFun
  have hf1 : Integrable (f : Sphere n → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hint1 : Integrable (fun y => b₁ (sphereDot x y) * (f : Sphere n → ℝ) y) μ := by
    have hmeas : Measurable (fun y => b₁ (sphereDot x y)) :=
      h1m.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    refine (hf1.norm.const_mul (max C₁ 0)).mono'
      (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC₁ _).trans (le_max_left _ _)) (abs_nonneg _)
  have hint2 : Integrable (fun y => b₂ (sphereDot x y) * (f : Sphere n → ℝ) y) μ := by
    have hmeas : Measurable (fun y => b₂ (sphereDot x y)) :=
      h2m.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    refine (hf1.norm.const_mul (max C₂ 0)).mono'
      (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC₂ _).trans (le_max_left _ _)) (abs_nonneg _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext y; ring

lemma kernelOp_finset_sum {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (S : Finset ℕ) (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
    (hPm : ∀ j, Measurable (P j)) (hPb : ∀ j, ∃ C, ∀ t, |P j t| ≤ C)
    (hsm : Measurable (fun t => ∑ j ∈ S, a j * P j t))
    (hsb : ∃ C, ∀ t, |∑ j ∈ S, a j * P j t| ≤ C) :
    kernelOp μ hlaw (fun t => ∑ j ∈ S, a j * P j t) hsm hsb =
      ∑ j ∈ S, a j • kernelOp μ hlaw (P j) (hPm j) (hPb j) := by
  ext1 f
  apply Lp.ext
  have h1 := kernelOp_apply_ae μ hlaw (fun t => ∑ j ∈ S, a j * P j t) hsm hsb f
  have h2 : ((∑ j ∈ S, a j • kernelOp μ hlaw (P j) (hPm j) (hPb j)) f : Sphere n → ℝ) =ᵐ[μ]
      fun x => ∑ j ∈ S, a j * kernelFun μ (P j) (f : Sphere n → ℝ) x := by
    have hsum_apply : (∑ j ∈ S, a j • kernelOp μ hlaw (P j) (hPm j) (hPb j)) f =
        ∑ j ∈ S, a j • (kernelOp μ hlaw (P j) (hPm j) (hPb j) f) := by
      simp
    rw [hsum_apply]
    have hcsum := lp_coeFn_finsetSum S (fun j => a j • kernelOp μ hlaw (P j) (hPm j) (hPb j) f)
    have hterm : ∀ j ∈ S, ((a j • kernelOp μ hlaw (P j) (hPm j) (hPb j) f : Lp ℝ 2 μ) : Sphere n → ℝ) =ᵐ[μ]
        fun x => a j * kernelFun μ (P j) (f : Sphere n → ℝ) x := by
      intro j _
      filter_upwards [Lp.coeFn_smul (a j) (kernelOp μ hlaw (P j) (hPm j) (hPb j) f),
        kernelOp_apply_ae μ hlaw (P j) (hPm j) (hPb j) f] with x hsm hk
      rw [hsm, Pi.smul_apply, smul_eq_mul, hk]
    filter_upwards [hcsum, (ae_ball_iff (Finset.countable_toSet S)).mpr hterm] with x hcs ht
    rw [hcs]
    exact Finset.sum_congr rfl fun j hj => ht j hj
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  unfold kernelFun
  have hf1 : Integrable (f : Sphere n → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hterm_int : ∀ j ∈ S, Integrable (fun y => a j * P j (sphereDot x y) * (f : Sphere n → ℝ) y) μ := by
    intro j _
    obtain ⟨Cj, hCj⟩ := hPb j
    have hmeas : Measurable (fun y => a j * P j (sphereDot x y)) :=
      measurable_const.mul ((hPm j).comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable)
    refine (hf1.norm.const_mul (|a j| * max Cj 0)).mono'
      (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hbd : |a j| * |P j (sphereDot x y)| ≤ |a j| * max Cj 0 :=
        mul_le_mul_of_nonneg_left ((hCj _).trans (le_max_left _ _)) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hfun : (fun y => (∑ j ∈ S, a j * P j (sphereDot x y)) * (f : Sphere n → ℝ) y) =
      fun y => ∑ j ∈ S, a j * P j (sphereDot x y) * (f : Sphere n → ℝ) y := by
    ext y; rw [Finset.sum_mul]
  rw [hfun, integral_finsetSum S hterm_int]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  congr 1; ext y; ring

private lemma const_one_abs_le : ∃ C : ℝ, ∀ _t : ℝ, |(1 : ℝ)| ≤ C :=
  ⟨1, fun _ => by norm_num⟩

/-- The orthogonal projection `J` onto constants in `L²(μ)`, given by `kernelOp` with kernel `1`. -/
noncomputable def constProj {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  kernelOp μ hlaw (fun _ => 1) measurable_const const_one_abs_le

/-- `L²(ν)` density of polynomials on `[-1, 1]` for a probability measure `ν` supported on `[-1, 1]`. -/
theorem exists_poly_L2_approx {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Polynomial ℝ, ∫ t, (b t - q.eval t) ^ 2 ∂ν ≤ δ ^ 2 := by
  obtain ⟨C, hC⟩ := hb_bd
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hb_memLp : MemLp b 2 ν := by
    refine MemLp.of_bound hb_meas.aestronglyMeasurable (max C 0) ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact (hC t).trans (le_max_left _ _)
  -- Step 1: Approximate b in L²(ν) by a continuous function g within δ/2.
  obtain ⟨g, _, hg_close, hg_cont, hg_memLp⟩ :=
    hb_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (show (ENNReal.ofReal (δ / 2)) ≠ 0 by
      simp [ENNReal.ofReal_eq_zero]; linarith)
  -- Step 2: Approximate g uniformly on [-1, 1] by a polynomial q within δ/2 using Weierstrass.
  let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x => g x.1, hg_cont.comp continuous_subtype_val⟩
  have h_mem : gC ∈ closure ((polynomialFunctions (Set.Icc (-1 : ℝ) 1) : Set C(Set.Icc (-1 : ℝ) 1, ℝ))) := by
    have htop := polynomialFunctions_closure_eq_top (-1 : ℝ) 1
    have hmem : gC ∈ (polynomialFunctions (Set.Icc (-1 : ℝ) 1)).topologicalClosure := by
      rw [htop]; trivial
    exact hmem
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp h_mem (δ / 2) (by linarith)
  obtain ⟨q, _, rfl⟩ := hp_mem
  refine ⟨q, ?_⟩
  have hq_memLp : MemLp (fun t => q.eval t) 2 ν := by
    have hcomp := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
    obtain ⟨Cq, hCq⟩ := hcomp.exists_bound_of_continuousOn q.continuous.continuousOn
    refine MemLp.of_bound q.continuous.aestronglyMeasurable (max Cq 0) ?_
    filter_upwards [ae_iff.mpr hν_supp] with t ht
    exact (hCq t ht).trans (le_max_left _ _)
  have hnorm1 : ‖hb_memLp.toLp b - hg_memLp.toLp g‖ ≤ δ / 2 := by
    have h1 : ‖hb_memLp.toLp b - hg_memLp.toLp g‖ = (eLpNorm (b - g) 2 ν).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hb_memLp.toLp b) (hg_memLp.toLp g),
        hb_memLp.coeFn_toLp, hg_memLp.coeFn_toLp] with t hsub hb' hg'
      rw [hsub, Pi.sub_apply, hb', hg', Pi.sub_apply]
    rw [h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_close).trans
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  have hnorm2 : ‖hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t)‖ ≤ δ / 2 := by
    have hsq : ‖hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t)‖ ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      have h_ae : (fun t => (((hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t) : Lp ℝ 2 ν) : ℝ → ℝ) t) ^ 2) =ᵐ[ν]
          fun t => (g t - q.eval t) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hg_memLp.toLp g) (hq_memLp.toLp (fun t => q.eval t)),
          hg_memLp.coeFn_toLp, hq_memLp.coeFn_toLp] with t hsub hg' hq'
        rw [hsub, Pi.sub_apply, hg', hq']
      rw [integral_congr_ae h_ae]
      calc ∫ t, (g t - q.eval t) ^ 2 ∂ν
          ≤ ∫ _ : ℝ, (δ / 2) ^ 2 ∂ν := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · have h := MemLp.integrable_norm_pow (hg_memLp.sub hq_memLp) (by norm_num)
              simpa [Real.norm_eq_abs, sq_abs] using h
            · filter_upwards [ae_iff.mpr hν_supp] with t ht
              have hd := ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Set.Icc (-1 : ℝ) 1) |>.trans hp_dist.le
              rw [Real.dist_eq] at hd
              change |g t - q.eval t| ≤ δ / 2 at hd
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (g t - q.eval t)]) hd
        _ = (δ / 2) ^ 2 := by simp
    nlinarith [norm_nonneg (hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t)),
      sq_nonneg (‖hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t)‖ - δ / 2)]
  have htri : ‖hb_memLp.toLp b - hq_memLp.toLp (fun t => q.eval t)‖ ≤ δ := by
    calc ‖hb_memLp.toLp b - hq_memLp.toLp (fun t => q.eval t)‖
        = ‖(hb_memLp.toLp b - hg_memLp.toLp g) +
           (hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t))‖ := by abel_nf
      _ ≤ ‖hb_memLp.toLp b - hg_memLp.toLp g‖ +
          ‖hg_memLp.toLp g - hq_memLp.toLp (fun t => q.eval t)‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hnorm1 hnorm2
      _ = δ := by ring
  have hsq_eq : ‖hb_memLp.toLp b - hq_memLp.toLp (fun t => q.eval t)‖ ^ 2 =
      ∫ t, (b t - q.eval t) ^ 2 ∂ν := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hb_memLp.toLp b) (hq_memLp.toLp (fun t => q.eval t)),
      hb_memLp.coeFn_toLp, hq_memLp.coeFn_toLp] with t hsub hb' hq'
    rw [hsub, Pi.sub_apply, hb', hq']
  rw [← hsq_eq]
  exact sq_le_sq' (by linarith [norm_nonneg (hb_memLp.toLp b - hq_memLp.toLp (fun t => q.eval t))]) htri

/-- Passing from polynomial eigenvalues (Salmon (2.1)) to an arbitrary bounded Borel kernel `b`
via `L²(ν)` approximation and the Hilbert–Schmidt norm bound. -/
theorem eigenvalue_of_bounded_kernel {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (P : ℕ → ℝ → ℝ)
    (hPm : ∀ j, Measurable (P j))
    (hPb : ∀ j, ∃ C, ∀ t, |P j t| ≤ C)
    (hP_bd1 : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P j t| ≤ 1)
    (hP_span : ∀ q : Polynomial ℝ, ∃ (S : Finset ℕ) (a : ℕ → ℝ),
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, q.eval t = ∑ j ∈ S, a j * P j t)
    (E : ℕ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (h_add_formula : ∀ j k : ℕ, ∀ f : Lp ℝ 2 μ,
      kernelOp μ hlaw (P j) (hPm j) (hPb j) (E k f) = (∫ t, P j t * P k t ∂ν) • E k f)
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ C, ∀ t, |b t| ≤ C)
    (k : ℕ) (f : Lp ℝ 2 μ) :
    kernelOp μ hlaw b hb_meas hb_bd (E k f) = (∫ t, b t * P k t ∂ν) • E k f := by
  have h_zero : ‖kernelOp μ hlaw b hb_meas hb_bd (E k f) - (∫ t, b t * P k t ∂ν) • E k f‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    set M := ‖E k f‖
    set δ : ℝ := ε / (2 * (M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q, hq_approx⟩ := exists_poly_L2_approx hν_supp hb_meas hb_bd hδ
    obtain ⟨S, a, hqa⟩ := hP_span q
    let p : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P j t
    have hpm : Measurable p :=
      Finset.measurable_sum S fun j _ => measurable_const.mul (hPm j)
    have hpb : ∃ C, ∀ t, |p t| ≤ C := by
      refine ⟨∑ j ∈ S, |a j| * max (Classical.choose (hPb j)) 0, fun t => ?_⟩
      calc |∑ j ∈ S, a j * P j t|
          ≤ ∑ j ∈ S, |a j * P j t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ S, |a j| * max (Classical.choose (hPb j)) 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((Classical.choose_spec (hPb j) t).trans (le_max_left _ _)) (abs_nonneg _)
    -- Eigenvalue identity for p by linearity from Salmon's addition formula (2.1).
    have hp_eig : kernelOp μ hlaw p hpm hpb (E k f) = (∫ t, p t * P k t ∂ν) • E k f := by
      rw [kernelOp_finset_sum μ hlaw S a P hPm hPb hpm hpb]
      simp only [sum_apply, smul_apply, h_add_formula,
        smul_smul, ← Finset.sum_smul]
      congr 1
      have hterm_int : ∀ j ∈ S, Integrable (fun t => a j * (P j t * P k t)) ν := by
        intro j _
        refine Integrable.of_bound
          ((measurable_const.mul ((hPm j).mul (hPm k))).aestronglyMeasurable) |a j| ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |P j t| * |P k t| ≤ 1 := by
          calc |P j t| * |P k t| ≤ 1 * 1 :=
                mul_le_mul (hP_bd1 j t ht) (hP_bd1 k t ht) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_right (abs_nonneg _) h1
      have hfun : (fun t => p t * P k t) = fun t => ∑ j ∈ S, a j * (P j t * P k t) := by
        ext t; simp only [p, Finset.sum_mul, mul_assoc]
      rw [hfun, integral_finsetSum S hterm_int]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    -- Bound ∫ (b - p)^2 dν ≤ δ^2 since p = q on [-1, 1].
    have hbp_sq : ∫ t, (b t - p t) ^ 2 ∂ν ≤ δ ^ 2 := by
      have heq : (fun t => (b t - p t) ^ 2) =ᵐ[ν] fun t => (b t - q.eval t) ^ 2 := by
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        rw [hqa t ht]
      rw [integral_congr_ae heq]
      exact hq_approx
    -- Operator norm difference: ‖(T_b - T_p)(E_k f)‖ ≤ δ * M.
    have h_op_diff : ‖kernelOp μ hlaw b hb_meas hb_bd (E k f) -
        kernelOp μ hlaw p hpm hpb (E k f)‖ ≤ δ * M := by
      have hsub : kernelOp μ hlaw b hb_meas hb_bd (E k f) - kernelOp μ hlaw p hpm hpb (E k f) =
          (kernelOp μ hlaw b hb_meas hb_bd - kernelOp μ hlaw p hpm hpb) (E k f) := rfl
      rw [hsub, kernelOp_sub]
      calc ‖kernelOp μ hlaw (fun t => b t - p t) (hb_meas.sub hpm) _ (E k f)‖
          ≤ ‖kernelOp μ hlaw (fun t => b t - p t) (hb_meas.sub hpm) _‖ * M :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.sqrt (∫ t, (b t - p t) ^ 2 ∂ν) * M :=
            mul_le_mul_of_nonneg_right (kernelOp_norm_le _ _ _ _ _) (norm_nonneg _)
        _ ≤ δ * M := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            calc Real.sqrt (∫ t, (b t - p t) ^ 2 ∂ν)
                ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hbp_sq
              _ = δ := Real.sqrt_sq hδ.le
    -- Eigenvalue difference: |∫ (b - p) P_k dν| ≤ δ.
    have h_eig_diff : |(∫ t, b t * P k t ∂ν) - (∫ t, p t * P k t ∂ν)| ≤ δ := by
      obtain ⟨Cb, hCb⟩ := hb_bd
      obtain ⟨Cp, hCp⟩ := hpb
      have hint_b : Integrable (fun t => b t * P k t) ν := by
        refine Integrable.of_bound (hb_meas.mul (hPm k)).aestronglyMeasurable (max Cb 0) ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (le_max_right _ _) (hP_bd1 k t ht) |>
          fun h => (mul_le_mul_of_nonneg_right ((hCb t).trans (le_max_left _ _)) (abs_nonneg _)).trans h
      have hint_p : Integrable (fun t => p t * P k t) ν := by
        refine Integrable.of_bound (hpm.mul (hPm k)).aestronglyMeasurable (max Cp 0) ?_
        filter_upwards [ae_iff.mpr hν_supp] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (le_max_right _ _) (hP_bd1 k t ht) |>
          fun h => (mul_le_mul_of_nonneg_right ((hCp t).trans (le_max_left _ _)) (abs_nonneg _)).trans h
      rw [← integral_sub hint_b hint_p]
      have h_sub_fun : (fun t => b t * P k t - p t * P k t) = fun t => (b t - p t) * P k t := by
        ext t; ring
      rw [h_sub_fun]
      have hsq_le : |∫ t, (b t - p t) * P k t ∂ν| ^ 2 ≤ δ ^ 2 := by
        have hbp2 : Integrable (fun t => (b t - p t) ^ 2) ν := by
          refine Integrable.of_bound ((hb_meas.sub hpm).pow_const 2).aestronglyMeasurable
            ((max Cb 0 + max Cp 0) ^ 2) ?_
          exact Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |b t - p t| ≤ max Cb 0 + max Cp 0 :=
              (abs_sub _ _).trans (add_le_add ((hCb t).trans (le_max_left _ _))
                ((hCp t).trans (le_max_left _ _)))
            exact sq_le_sq' (by linarith [abs_nonneg (b t - p t)]) h1
        have hPk2 : Integrable (fun t => (P k t) ^ 2) ν := by
          refine Integrable.of_bound ((hPm k).pow_const 2).aestronglyMeasurable 1 ?_
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have := hP_bd1 k t ht
          nlinarith [abs_nonneg (P k t)]
        have hcs := integral_mul_sq_le hbp2 hPk2 ((hint_b.sub hint_p).congr
          (Filter.Eventually.of_forall fun t => by
            change b t * P k t - p t * P k t = (b t - p t) * P k t; ring)).norm
        have hPk2_le : ∫ t, (P k t) ^ 2 ∂ν ≤ 1 := by
          calc ∫ t, (P k t) ^ 2 ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
                refine integral_mono_ae hPk2 (integrable_const 1) ?_
                filter_upwards [ae_iff.mpr hν_supp] with t ht
                have := hP_bd1 k t ht
                rw [← sq_abs]; nlinarith [abs_nonneg (P k t)]
            _ = 1 := by simp
        calc |∫ t, (b t - p t) * P k t ∂ν| ^ 2
            ≤ (∫ t, |(b t - p t) * P k t| ∂ν) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (∫ t, (b t - p t) * P k t ∂ν),
                abs_integral_le_integral_abs (f := fun t => (b t - p t) * P k t) (μ := ν)])
                abs_integral_le_integral_abs
          _ ≤ (∫ t, (b t - p t) ^ 2 ∂ν) * (∫ t, (P k t) ^ 2 ∂ν) := hcs
          _ ≤ δ ^ 2 * 1 :=
              mul_le_mul hbp_sq hPk2_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg δ)
          _ = δ ^ 2 := mul_one _
      nlinarith [sq_nonneg (|∫ t, (b t - p t) * P k t ∂ν| - δ),
        abs_nonneg (∫ t, (b t - p t) * P k t ∂ν)]
    -- Combine via triangle inequality.
    calc ‖kernelOp μ hlaw b hb_meas hb_bd (E k f) - (∫ t, b t * P k t ∂ν) • E k f‖
        = ‖(kernelOp μ hlaw b hb_meas hb_bd (E k f) - kernelOp μ hlaw p hpm hpb (E k f)) +
           ((∫ t, p t * P k t ∂ν) - (∫ t, b t * P k t ∂ν)) • E k f‖ := by
            rw [hp_eig, sub_smul]; abel_nf
      _ ≤ ‖kernelOp μ hlaw b hb_meas hb_bd (E k f) - kernelOp μ hlaw p hpm hpb (E k f)‖ +
          ‖((∫ t, p t * P k t ∂ν) - (∫ t, b t * P k t ∂ν)) • E k f‖ := norm_add_le _ _
      _ ≤ δ * M + δ * M := by
            apply add_le_add h_op_diff
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right h_eig_diff (norm_nonneg _)
      _ ≤ ε := by
            have hM1 : 0 < M + 1 := by positivity
            have h1 : 2 * δ * M ≤ 2 * δ * (M + 1) := by nlinarith
            have h2 : 2 * δ * (M + 1) = ε := by simp only [δ]; field_simp [hM1.ne']
            linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h_zero)

/-- Operator norm bound `‖T - E 0‖ ≤ ρ` from complete pairwise orthogonal eigenspace
projections `E_k` with eigenvalue `1` on `E_0` and `|λ_k| ≤ ρ` for `k ≥ 1`. -/
theorem spectral_norm_of_eigenvalues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (E : ℕ → (H →L[ℝ] H)) (ev : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hE_orth : ∀ j k, j ≠ k → ∀ u v, ⟪E j u, E k v⟫ = 0)
    (hE_proj : ∀ j k u, E j (E k u) = if j = k then E j u else 0)
    (hE_complete : ∀ u, HasSum (fun j => E j u) u)
    (hT_eig : ∀ j u, T (E j u) = ev j • E j u)
    (hev0 : ev 0 = 1)
    (hev_pos : ∀ j ≥ 1, |ev j| ≤ ρ) :
    ‖T - E 0‖ ≤ ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun u => ?_
  have hsum_u : Tendsto (fun N => ∑ j ∈ Finset.range N, E j u) atTop (𝓝 u) :=
    (hE_complete u).tendsto_sum_nat
  have hsum_Tu : Tendsto (fun N => ∑ j ∈ Finset.range N, (T - E 0) (E j u)) atTop
      (𝓝 ((T - E 0) u)) := by
    have h1 := ((T - E 0).continuous.tendsto u).comp hsum_u
    simpa only [Function.comp_def, map_sum] using h1
  have h_orth_sum : ∀ (N : ℕ) (c : ℕ → ℝ),
      ‖∑ j ∈ Finset.range N, c j • E j u‖ ^ 2 = ∑ j ∈ Finset.range N, (c j) ^ 2 * ‖E j u‖ ^ 2 := by
    intro N c
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj_mem => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, hE_orth j k (Ne.symm hkj) u u]; simp
    · intro hj; exact absurd hj_mem hj
  have h_fin_le : ∀ N, ‖∑ j ∈ Finset.range N, (T - E 0) (E j u)‖ ^ 2 ≤
      ρ ^ 2 * ‖∑ j ∈ Finset.range N, E j u‖ ^ 2 := by
    intro N
    have h_term : ∀ j, (T - E 0) (E j u) = (if j = 0 then (0 : ℝ) else ev j) • E j u := by
      intro j
      change T (E j u) - E 0 (E j u) = _
      rw [hT_eig j u, hE_proj 0 j u]
      by_cases hj : j = 0
      · subst hj; simp [hev0]
      · simp [hj, Ne.symm hj]
    simp_rw [h_term]
    rw [h_orth_sum N (fun j => if j = 0 then 0 else ev j)]
    have h1_sum : ∑ j ∈ Finset.range N, E j u = ∑ j ∈ Finset.range N, (1 : ℝ) • E j u := by
      simp
    rw [h1_sum, h_orth_sum N (fun _ => 1), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp; positivity
    · simp only [hj, ↓reduceIte, one_pow, one_mul]
      have hle : (ev j) ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (ev j)]) (hev_pos j (Nat.pos_of_ne_zero hj))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h_lim_lhs : Tendsto (fun N => ‖∑ j ∈ Finset.range N, (T - E 0) (E j u)‖ ^ 2) atTop
      (𝓝 (‖(T - E 0) u‖ ^ 2)) := (hsum_Tu.norm).pow 2
  have h_lim_rhs : Tendsto (fun N => ρ ^ 2 * ‖∑ j ∈ Finset.range N, E j u‖ ^ 2) atTop
      (𝓝 (ρ ^ 2 * ‖u‖ ^ 2)) := ((hsum_u.norm).pow 2).const_mul (ρ ^ 2)
  have hsq_le : ‖(T - E 0) u‖ ^ 2 ≤ ρ ^ 2 * ‖u‖ ^ 2 :=
    le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs (Filter.Eventually.of_forall h_fin_le)
  have h_rhs_nn : 0 ≤ ρ * ‖u‖ := mul_nonneg hρ (norm_nonneg u)
  nlinarith [sq_nonneg (‖(T - E 0) u‖ - ρ * ‖u‖), norm_nonneg ((T - E 0) u)]

/-! ### Part 5: Main theorem of Section 2 (`lem:density`) -/

/-- Classical orthonormal spherical harmonic decomposition on `S^{n-1}` and addition formula
(Salmon `arXiv:2610.21263v1` §2, eq. (2.1); Bachoc–Vallentin §2):
for each `n ≥ 3`, there exist harmonic subspace dimensions `d j > 0` (`d 0 = 1`) and continuous
orthonormal functions `e j r : Sphere n → ℝ` (`e 0 0 = 1`) satisfying the addition formula
`P n j (x ⬝ y) = (1 / d j) ∑_r e j r x * e j r y` and Parseval's identity for every bounded
measurable function `f : Sphere n → ℝ`. -/
def SphericalHarmonicsSetup (P : ℕ → ℕ → ℝ → ℝ) (μ : ∀ n, Measure (Sphere n)) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ (d : ℕ → ℕ) (e : ∀ j : ℕ, Fin (d j) → Sphere n → ℝ),
      (∀ j, 0 < d j) ∧
      (d 0 = 1) ∧
      (∀ j r, Continuous (e j r)) ∧
      (∀ (h0 : 0 < d 0) (x : Sphere n), e 0 ⟨0, h0⟩ x = 1) ∧
      (∀ j k (r : Fin (d j)) (s : Fin (d k)),
        ∫ x, e j r x * e k s x ∂(μ n) =
          if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then 1 else 0) ∧
      (∀ j (x y : Sphere n),
        P n j (sphereDot x y) =
          (1 / (d j : ℝ)) * ∑ r : Fin (d j), e j r x * e j r y) ∧
      (∀ (f : Sphere n → ℝ), Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
        HasSum (fun j : ℕ => ∑ r : Fin (d j), (∫ x, f x * e j r x ∂(μ n)) ^ 2)
          (∫ x, (f x) ^ 2 ∂(μ n)))

private lemma memLp_of_bounded_measurable {n : ℕ} {μ : Measure (Sphere n)} [IsProbabilityMeasure μ]
    {f : Sphere n → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ x, |f x| ≤ M) :
    MemLp f 2 μ := by
  obtain ⟨M, hM⟩ := hf_bd
  exact MemLp.of_bound hf_meas.aestronglyMeasurable (max M 0)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (hM x).trans (le_max_left _ _))

private lemma integrable_of_bounded_measurable {n : ℕ} {μ : Measure (Sphere n)} [IsProbabilityMeasure μ]
    {f : Sphere n → ℝ} (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  (memLp_of_bounded_measurable hf_meas hf_bd).integrable (by norm_num)

private lemma bounded_of_continuous_sphere {n : ℕ} {f : Sphere n → ℝ} (hf : Continuous f) :
    ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ x)⟩

/-- From Salmon's addition formula (2.1) and spherical harmonic orthonormality, derive
`∫ P_j P_k dν = δ_{jk} / d_k`, Funk–Hecke for bounded Borel kernels `b` on each harmonic `e_{k,r}`,
and the operator norm bound `‖T_b - J‖ ≤ ρ` on `L²(μ)`. -/
private lemma spectral_norm_of_harmonics {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (P : ℕ → ℝ → ℝ)
    (hP_poly : ∀ j, ∃ q : Polynomial ℝ, ∀ t, P j t = q.eval t)
    (hP_zero : ∀ t, P 0 t = 1)
    (hP_bd : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P j t| ≤ 1)
    (hP_span : ∀ q : Polynomial ℝ, ∃ (S : Finset ℕ) (a : ℕ → ℝ),
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, q.eval t = ∑ j ∈ S, a j * P j t)
    (d : ℕ → ℕ) (e : ∀ j : ℕ, Fin (d j) → Sphere n → ℝ)
    (hd_pos : ∀ j, 0 < d j)
    (hd0 : d 0 = 1)
    (he_cont : ∀ j r, Continuous (e j r))
    (he0 : ∀ (h0 : 0 < d 0) (x : Sphere n), e 0 ⟨0, h0⟩ x = 1)
    (he_orth : ∀ j k (r : Fin (d j)) (s : Fin (d k)),
      ∫ x, e j r x * e k s x ∂μ =
        if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then 1 else 0)
    (h_add : ∀ j (x y : Sphere n),
      P j (sphereDot x y) = (1 / (d j : ℝ)) * ∑ r : Fin (d j), e j r x * e j r y)
    (h_parseval : ∀ (f : Sphere n → ℝ), Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      HasSum (fun j : ℕ => ∑ r : Fin (d j), (∫ x, f x * e j r x ∂μ) ^ 2)
        (∫ x, (f x) ^ 2 ∂μ))
    (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hb_int1 : ∫ t, b t ∂ν = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb_mom : ∀ j ≥ 1, |∫ t, b t * P j t ∂ν| ≤ ρ) :
    ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ := by
  have hP_cont : ∀ j, Continuous (P j) := fun j => by
    obtain ⟨q, hq⟩ := hP_poly j
    have : P j = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have he_bd : ∀ j r, ∃ M, ∀ x, |e j r x| ≤ M := fun j r => bounded_of_continuous_sphere (he_cont j r)
  have he_memLp : ∀ j r, MemLp (e j r) 2 μ := fun j r =>
    memLp_of_bounded_measurable (he_cont j r).measurable (he_bd j r)
  -- Truncated Gegenbauer kernels agreeing with P on [-1, 1].
  let P_tr : ℕ → ℝ → ℝ := fun j t => Set.indicator (Set.Icc (-1 : ℝ) 1) (P j) t
  have hPtr_meas : ∀ j, Measurable (P_tr j) := fun j => (hP_cont j).measurable.indicator measurableSet_Icc
  have hPtr_bd : ∀ j, ∃ M, ∀ t, |P_tr j t| ≤ M := fun j =>
    ⟨1, fun t => by
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp [P_tr, Set.indicator_of_mem ht]; exact hP_bd j t ht
      · simp [P_tr, Set.indicator_of_notMem ht]⟩
  have hPtr_eq_dot : ∀ j (x y : Sphere n), P_tr j (sphereDot x y) = P j (sphereDot x y) := fun j x y =>
    Set.indicator_of_mem (sphereDot_mem_Icc x y) (P j)
  -- Step 1: ∫ P_j P_k dν = if j = k then 1 / d k else 0.
  have hP_inner : ∀ j k : ℕ, ∫ t, P j t * P k t ∂ν = if j = k then 1 / (d k : ℝ) else 0 := by
    intro j k
    have h1 : ∫ t, P j t * P k t ∂ν =
        ∫ p : Sphere n × Sphere n, P j (sphereDot p.1 p.2) * P k (sphereDot p.1 p.2) ∂(μ.prod μ) := by
      rw [← hlaw, integral_map continuous_sphereDot.measurable.aemeasurable
        (show AEStronglyMeasurable (fun t => P j t * P k t) _ from
          ((hP_cont j).mul (hP_cont k)).aestronglyMeasurable)]
    rw [h1]
    have hprod_int : Integrable (fun p : Sphere n × Sphere n =>
        P j (sphereDot p.1 p.2) * P k (sphereDot p.1 p.2)) (μ.prod μ) := by
      refine Integrable.of_bound
        (((hP_cont j).comp continuous_sphereDot).mul ((hP_cont k).comp continuous_sphereDot)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hP_bd j _ (sphereDot_mem_Icc p.1 p.2)) (hP_bd k _ (sphereDot_mem_Icc p.1 p.2))
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    rw [integral_prod _ hprod_int]
    have he_prod_int : ∀ a b (r : Fin (d a)) (s : Fin (d b)),
        Integrable (fun y => e a r y * e b s y) μ := fun a b r s =>
      integrable_of_bounded_measurable ((he_cont a r).mul (he_cont b s)).measurable
        (bounded_of_continuous_sphere ((he_cont a r).mul (he_cont b s)))
    have hinner_y : ∀ x : Sphere n,
        ∫ y, P j (sphereDot x y) * P k (sphereDot x y) ∂μ =
          (1 / (d j : ℝ)) * (1 / (d k : ℝ)) *
            ∑ r : Fin (d j), ∑ s : Fin (d k),
              (e j r x * e k s x) * (if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then 1 else 0) := by
      intro x
      have hexp : (fun y => P j (sphereDot x y) * P k (sphereDot x y)) =
          fun y => (1 / (d j : ℝ)) * (1 / (d k : ℝ)) *
            ∑ r : Fin (d j), ∑ s : Fin (d k), (e j r x * e k s x) * (e j r y * e k s y) := by
        ext y; rw [h_add j x y, h_add k x y]
        rw [mul_mul_mul_comm, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hexp, integral_const_mul]
      congr 1
      rw [integral_finsetSum Finset.univ (fun r _ =>
        integrable_finsetSum Finset.univ fun s _ => (he_prod_int j k r s).const_mul _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum Finset.univ (fun s _ => (he_prod_int j k r s).const_mul _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, he_orth j k r s]
    simp_rw [hinner_y]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (fun r _ =>
        integrable_finsetSum Finset.univ fun s _ => (he_prod_int j k r s).mul_const _)]
    have hsum_eq : (∑ r : Fin (d j), ∫ x, ∑ s : Fin (d k),
          (e j r x * e k s x) * (if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then 1 else 0) ∂μ) =
        if j = k then (d k : ℝ) else 0 := by
      have hterm : ∀ r : Fin (d j),
          (∫ x, ∑ s : Fin (d k),
            (e j r x * e k s x) * (if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then 1 else 0) ∂μ) =
          ∑ s : Fin (d k),
            (if (⟨j, r⟩ : Sigma fun m => Fin (d m)) = ⟨k, s⟩ then (1 : ℝ) else 0) := by
        intro r
        rw [integral_finsetSum Finset.univ (fun s _ => (he_prod_int j k r s).mul_const _)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_mul_const, he_orth j k r s]
        split_ifs <;> ring
      simp_rw [hterm]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Sigma.mk.injEq, heq_eq_eq, true_and]
        simp [Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [hjk, ↓reduceIte, Sigma.mk.injEq, false_and, Finset.sum_const_zero]
    rw [hsum_eq]
    by_cases hjk : j = k
    · subst hjk
      have hdk : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_pos j).ne'
      simp only [↓reduceIte]
      field_simp [hdk]
    · simp [hjk]
  -- Step 2: Action of P_tr j on e_{k,r}.
  have hPtr_eig : ∀ j k (r : Fin (d k)),
      kernelOp μ hlaw (P_tr j) (hPtr_meas j) (hPtr_bd j) ((he_memLp k r).toLp (e k r)) =
        (∫ t, P j t * P k t ∂ν) • (he_memLp k r).toLp (e k r) := by
    intro j k r
    apply Lp.ext
    filter_upwards [kernelOp_apply_ae μ hlaw (P_tr j) (hPtr_meas j) (hPtr_bd j) ((he_memLp k r).toLp (e k r)),
      Lp.coeFn_smul (∫ t, P j t * P k t ∂ν) ((he_memLp k r).toLp (e k r)),
      (he_memLp k r).coeFn_toLp] with x hkx hsmul hek
    rw [hkx, hsmul, Pi.smul_apply, smul_eq_mul, hek, hP_inner j k]
    unfold kernelFun
    have hae_y : (fun y => P_tr j (sphereDot x y) * (((he_memLp k r).toLp (e k r) : Lp ℝ 2 μ) : Sphere n → ℝ) y) =ᵐ[μ]
        fun y => (1 / (d j : ℝ)) * ∑ s : Fin (d j), e j s x * (e j s y * e k r y) := by
      filter_upwards [(he_memLp k r).coeFn_toLp] with y hy
      rw [hy, hPtr_eq_dot, h_add j x y, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [integral_congr_ae hae_y, integral_const_mul,
      integral_finsetSum Finset.univ (fun s _ =>
        (integrable_of_bounded_measurable
          (show Measurable (fun y => e j s y * e k r y) from ((he_cont j s).mul (he_cont k r)).measurable)
          (bounded_of_continuous_sphere ((he_cont j s).mul (he_cont k r)))).const_mul _)]
    have hsum : (∑ s : Fin (d j), ∫ y, e j s x * (e j s y * e k r y) ∂μ) =
        if j = k then e k r x else 0 := by
      have hterm : ∀ s : Fin (d j),
          ∫ y, e j s x * (e j s y * e k r y) ∂μ =
            e j s x * (if (⟨j, s⟩ : Sigma fun m => Fin (d m)) = ⟨k, r⟩ then 1 else 0) := fun s => by
        rw [integral_const_mul, he_orth j k s r]
      simp_rw [hterm]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Sigma.mk.injEq, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero]
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hjk]
    rw [hsum]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  -- Step 3: Pass from P_tr to arbitrary bounded measurable b via L²(ν) polynomial approximation.
  have hb_eig_Lp : ∀ k (r : Fin (d k)),
      kernelOp μ hlaw b hb_meas hb_bd ((he_memLp k r).toLp (e k r)) =
        (∫ t, b t * P k t ∂ν) • (he_memLp k r).toLp (e k r) := by
    intro k r
    set u : Lp ℝ 2 μ := (he_memLp k r).toLp (e k r)
    have h_zero : ‖kernelOp μ hlaw b hb_meas hb_bd u - (∫ t, b t * P k t ∂ν) • u‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      set M := ‖u‖
      set δ : ℝ := ε / (2 * (M + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨q, hq_approx⟩ := exists_poly_L2_approx hν_supp hb_meas hb_bd hδ
      obtain ⟨S, a, hqa⟩ := hP_span q
      let p : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P_tr j t
      have hpm : Measurable p :=
        Finset.measurable_sum S fun j _ => measurable_const.mul (hPtr_meas j)
      have hpb : ∃ C, ∀ t, |p t| ≤ C := by
        refine ⟨∑ j ∈ S, |a j|, fun t => ?_⟩
        calc |∑ j ∈ S, a j * P_tr j t|
            ≤ ∑ j ∈ S, |a j * P_tr j t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ S, |a j| := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              have h1 : |P_tr j t| ≤ 1 := by
                by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
                · simp [P_tr, Set.indicator_of_mem ht]; exact hP_bd j t ht
                · simp [P_tr, Set.indicator_of_notMem ht]
              exact mul_le_of_le_one_right (abs_nonneg _) h1
      have hpeq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, p t = q.eval t := fun t ht => by
        simp only [p, P_tr, Set.indicator_of_mem ht]; exact (hqa t ht).symm
      have hp_eig : kernelOp μ hlaw p hpm hpb u = (∫ t, p t * P k t ∂ν) • u := by
        rw [kernelOp_finset_sum μ hlaw S a P_tr hPtr_meas hPtr_bd hpm hpb]
        have hsum_u : (∑ j ∈ S, a j • kernelOp μ hlaw (P_tr j) (hPtr_meas j) (hPtr_bd j)) u =
            ∑ j ∈ S, (a j * ∫ t, P j t * P k t ∂ν) • u := by
          simp only [sum_apply, smul_apply]
          refine Finset.sum_congr rfl fun j _ => by rw [hPtr_eig j k r, smul_smul]
        rw [hsum_u, ← Finset.sum_smul]
        congr 1
        have hp_int_eq : (fun t => p t * P k t) =ᵐ[ν] fun t => ∑ j ∈ S, a j * (P j t * P k t) := by
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          simp only [p, P_tr, Set.indicator_of_mem ht, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [integral_congr_ae hp_int_eq, integral_finsetSum S fun j _ => by
          refine Integrable.of_bound
            (measurable_const.mul ((hP_cont j).measurable.mul (hP_cont k).measurable)).aestronglyMeasurable
            |a j| ?_
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            ((mul_le_mul (hP_bd j t ht) (hP_bd k t ht) (abs_nonneg _) zero_le_one).trans (by norm_num))]
        refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
      have hdiff_L2 : ∫ t, (b t - p t) ^ 2 ∂ν ≤ δ ^ 2 := by
        have hae : (fun t => (b t - p t) ^ 2) =ᵐ[ν] fun t => (b t - q.eval t) ^ 2 := by
          filter_upwards [ae_iff.mpr hν_supp] with t ht
          rw [hpeq t ht]
        rw [integral_congr_ae hae]; exact hq_approx
      have hterm1 : ‖kernelOp μ hlaw b hb_meas hb_bd u - kernelOp μ hlaw p hpm hpb u‖ ≤ δ * M := by
        rw [← sub_apply]
        rw [kernelOp_sub]
        calc ‖kernelOp μ hlaw (fun t => b t - p t) _ _ u‖
            ≤ ‖kernelOp μ hlaw (fun t => b t - p t) _ _‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ Real.sqrt (∫ t, (b t - p t) ^ 2 ∂ν) * M :=
              mul_le_mul_of_nonneg_right (kernelOp_norm_le _ _ _ _ _) (norm_nonneg _)
          _ ≤ Real.sqrt (δ ^ 2) * M :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff_L2) (norm_nonneg _)
          _ = δ * M := by rw [Real.sqrt_sq hδ.le]
      have hterm2 : ‖(∫ t, b t * P k t ∂ν) • u - (∫ t, p t * P k t ∂ν) • u‖ ≤ δ * M := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        obtain ⟨Cb, hCb⟩ := hb_bd
        obtain ⟨Cp, hCp⟩ := hpb
        have hbp_int : Integrable (fun t => b t * P k t) ν :=
          Integrable.of_bound (hb_meas.mul (hP_cont k).measurable).aestronglyMeasurable (max Cb 0)
            (by
              filter_upwards [ae_iff.mpr hν_supp] with t ht
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (le_max_right _ _) (hP_bd k t ht) |>.trans'
                (mul_le_mul_of_nonneg_right ((hCb t).trans (le_max_left _ _)) (abs_nonneg _)))
        have hpp_int : Integrable (fun t => p t * P k t) ν :=
          Integrable.of_bound (hpm.mul (hP_cont k).measurable).aestronglyMeasurable (max Cp 0)
            (by
              filter_upwards [ae_iff.mpr hν_supp] with t ht
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (le_max_right _ _) (hP_bd k t ht) |>.trans'
                (mul_le_mul_of_nonneg_right ((hCp t).trans (le_max_left _ _)) (abs_nonneg _)))
        rw [← integral_sub hbp_int hpp_int]
        have h_abs_le : |∫ t, (b t * P k t - p t * P k t) ∂ν| ≤ ∫ t, |b t - p t| ∂ν := by
          calc |∫ t, (b t * P k t - p t * P k t) ∂ν|
              ≤ ∫ t, |b t * P k t - p t * P k t| ∂ν := abs_integral_le_integral_abs
            _ ≤ ∫ t, |b t - p t| ∂ν := by
                refine integral_mono_ae (hbp_int.sub hpp_int).norm
                  (Integrable.of_bound (hb_meas.sub hpm).norm.aestronglyMeasurable (max Cb 0 + max Cp 0)
                    (Filter.Eventually.of_forall fun t => by
                      rw [Real.norm_eq_abs, abs_abs]
                      exact (abs_sub _ _).trans (add_le_add ((hCb t).trans (le_max_left _ _))
                        ((hCp t).trans (le_max_left _ _))))) ?_
                filter_upwards [ae_iff.mpr hν_supp] with t ht
                rw [← sub_mul, abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (hP_bd k t ht)
        have hcs : (∫ t, |b t - p t| ∂ν) ^ 2 ≤ ∫ t, (b t - p t) ^ 2 ∂ν := by
          have h1 := integral_mul_sq_le (u := fun t => b t - p t) (v := fun _ => (1 : ℝ))
            (Integrable.of_bound
              (show AEStronglyMeasurable (fun t => (b t - p t) ^ 2) ν from
                ((hb_meas.sub hpm).pow_const 2).aestronglyMeasurable)
              ((max Cb 0 + max Cp 0) ^ 2) (Filter.Eventually.of_forall fun t => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have hle : |b t - p t| ≤ max Cb 0 + max Cp 0 :=
                  (abs_sub _ _).trans (add_le_add ((hCb t).trans (le_max_left _ _))
                    ((hCp t).trans (le_max_left _ _)))
                exact sq_le_sq' (by linarith [abs_nonneg (b t - p t)]) hle))
            (integrable_const ((1 : ℝ) ^ 2))
            (Integrable.of_bound
              (show AEStronglyMeasurable (fun t => |(b t - p t) * 1|) ν from by
                simp_rw [mul_one]; exact (hb_meas.sub hpm).norm.aestronglyMeasurable)
              (max Cb 0 + max Cp 0)
              (Filter.Eventually.of_forall fun t => by
                rw [mul_one, Real.norm_eq_abs, abs_abs]
                exact (abs_sub _ _).trans (add_le_add ((hCb t).trans (le_max_left _ _))
                  ((hCp t).trans (le_max_left _ _)))))
          simpa using h1
        have hsq : (∫ t, |b t - p t| ∂ν) ^ 2 ≤ δ ^ 2 := hcs.trans hdiff_L2
        have hle_δ : ∫ t, |b t - p t| ∂ν ≤ δ := by
          have hnn : 0 ≤ ∫ t, |b t - p t| ∂ν := integral_nonneg fun _ => abs_nonneg _
          nlinarith [sq_nonneg (∫ t, |b t - p t| ∂ν - δ)]
        exact h_abs_le.trans hle_δ
      have htri : ‖kernelOp μ hlaw b hb_meas hb_bd u - (∫ t, b t * P k t ∂ν) • u‖ ≤
          ‖kernelOp μ hlaw b hb_meas hb_bd u - kernelOp μ hlaw p hpm hpb u‖ +
          ‖(∫ t, p t * P k t ∂ν) • u - (∫ t, b t * P k t ∂ν) • u‖ := by
        rw [← hp_eig]
        calc ‖kernelOp μ hlaw b hb_meas hb_bd u - (∫ t, b t * P k t ∂ν) • u‖
            = ‖(kernelOp μ hlaw b hb_meas hb_bd u - kernelOp μ hlaw p hpm hpb u) +
               (kernelOp μ hlaw p hpm hpb u - (∫ t, b t * P k t ∂ν) • u)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev] at hterm2
      have h2δM : 2 * (δ * M) ≤ ε := by
        have hpos : (0 : ℝ) < M + 1 := by positivity
        have h1 : 2 * (δ * M) = ε * (M / (M + 1)) := by simp only [δ]; field_simp [hpos.ne']
        rw [h1]
        have hfrac : M / (M + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        nlinarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h_zero)
  have hb_eig_ae : ∀ k (r : Fin (d k)),
      kernelFun μ b (e k r) =ᵐ[μ] fun x => (∫ t, b t * P k t ∂ν) * e k r x := by
    intro k r
    have h1 := kernelOp_apply_ae μ hlaw b hb_meas hb_bd ((he_memLp k r).toLp (e k r))
    rw [hb_eig_Lp k r] at h1
    filter_upwards [h1, Lp.coeFn_smul (∫ t, b t * P k t ∂ν) ((he_memLp k r).toLp (e k r)),
      (he_memLp k r).coeFn_toLp] with x hx1 hsmul hek
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hek] at hx1
    have hfun_eq : kernelFun μ b (((he_memLp k r).toLp (e k r) : Lp ℝ 2 μ) : Sphere n → ℝ) x =
        kernelFun μ b (e k r) x := by
      unfold kernelFun
      refine integral_congr_ae ?_
      filter_upwards [(he_memLp k r).coeFn_toLp] with y hy
      rw [hy]
    rw [hfun_eq] at hx1
    exact hx1.symm
  -- Step 4: Bound ‖(T - J) (toLp f)‖ ≤ ρ * ‖toLp f‖ for every bounded measurable f : Sphere n → ℝ.
  set T := kernelOp μ hlaw b hb_meas hb_bd
  set J := constProj μ hlaw
  have hbound_bdd : ∀ (f : Sphere n → ℝ) (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ x, |f x| ≤ M),
      ‖(T - J) ((memLp_of_bounded_measurable (μ := μ) hf_meas hf_bd).toLp f)‖ ≤
        ρ * ‖(memLp_of_bounded_measurable (μ := μ) hf_meas hf_bd).toLp f‖ := by
    intro f hf_meas hf_bd
    obtain ⟨Cb, hCb⟩ := hb_bd
    obtain ⟨Mf, hMf⟩ := hf_bd
    set hf_memLp := memLp_of_bounded_measurable (μ := μ) hf_meas ⟨Mf, hMf⟩
    set u : Lp ℝ 2 μ := hf_memLp.toLp f
    let g : Sphere n → ℝ := fun x => kernelFun μ b f x - ∫ y, f y ∂μ
    have hkf_meas : Measurable (kernelFun μ b f) := by
      have hprod : Measurable (fun p : Sphere n × Sphere n => b (sphereDot p.1 p.2) * f p.2) :=
        (hb_meas.comp continuous_sphereDot.measurable).mul (hf_meas.comp measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hkf_le : ∀ x, |kernelFun μ b f x| ≤ max Cb 0 * max Mf 0 := fun x => by
      calc |∫ y, b (sphereDot x y) * f y ∂μ|
          ≤ ∫ y, |b (sphereDot x y) * f y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, max Cb 0 * max Mf 0 ∂μ := by
            refine integral_mono ?_ (integrable_const _) fun y => ?_
            · exact (integrable_of_bounded_measurable
                (show Measurable (fun y => b (sphereDot x y) * f y) from
                  (hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable).mul hf_meas)
                ⟨max Cb 0 * max Mf 0, fun y => by
                  rw [abs_mul]
                  exact mul_le_mul ((hCb _).trans (le_max_left _ _)) ((hMf y).trans (le_max_left _ _))
                    (abs_nonneg _) (le_max_right _ _)⟩).norm
            · rw [abs_mul]
              exact mul_le_mul ((hCb _).trans (le_max_left _ _)) ((hMf y).trans (le_max_left _ _))
                (abs_nonneg _) (le_max_right _ _)
        _ = max Cb 0 * max Mf 0 := by simp
    have hg_meas : Measurable g := hkf_meas.sub measurable_const
    have hg_bd : ∃ M, ∀ x, |g x| ≤ M := by
      refine ⟨max Cb 0 * max Mf 0 + max Mf 0, fun x => ?_⟩
      have hmean_le : |∫ y, f y ∂μ| ≤ max Mf 0 := by
        calc |∫ y, f y ∂μ| ≤ ∫ y, |f y| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Sphere n, max Mf 0 ∂μ :=
              integral_mono (integrable_of_bounded_measurable hf_meas ⟨Mf, hMf⟩).norm (integrable_const _)
                fun y => (hMf y).trans (le_max_left _ _)
          _ = max Mf 0 := by simp
      exact (abs_sub _ _).trans (add_le_add (hkf_le x) hmean_le)
    -- Compute harmonic coefficients of g.
    have hg_coeff : ∀ j (r : Fin (d j)),
        ∫ x, g x * e j r x ∂μ =
          if j = 0 then 0 else (∫ t, b t * P j t ∂ν) * (∫ y, f y * e j r y ∂μ) := by
      intro j r
      obtain ⟨Me, hMe⟩ := he_bd j r
      have h1_int : Integrable (fun x => kernelFun μ b f x * e j r x) μ :=
        integrable_of_bounded_measurable (hkf_meas.mul (he_cont j r).measurable)
          ⟨(max Cb 0 * max Mf 0) * max Me 0, fun x => by
            rw [abs_mul]
            exact mul_le_mul (hkf_le x) ((hMe x).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)⟩
      have h2_int : Integrable (fun x => (∫ y, f y ∂μ) * e j r x) μ :=
        (integrable_of_bounded_measurable (he_cont j r).measurable ⟨Me, hMe⟩).const_mul _
      have hsplit : (fun x => g x * e j r x) =
          fun x => kernelFun μ b f x * e j r x - (∫ y, f y ∂μ) * e j r x := by
        ext x; simp only [g]; ring
      rw [hsplit, integral_sub h1_int h2_int]
      -- Fubini for the first term.
      have hFub : ∫ x, kernelFun μ b f x * e j r x ∂μ =
          (∫ t, b t * P j t ∂ν) * ∫ y, f y * e j r y ∂μ := by
        have hprod_int : Integrable (fun p : Sphere n × Sphere n =>
            b (sphereDot p.1 p.2) * f p.2 * e j r p.1) (μ.prod μ) := by
          refine Integrable.of_bound
            (((hb_meas.comp continuous_sphereDot.measurable).mul (hf_meas.comp measurable_snd)).mul
              ((he_cont j r).measurable.comp measurable_fst)).aestronglyMeasurable
            (max Cb 0 * max Mf 0 * max Me 0) (Filter.Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul ((hCb _).trans (le_max_left _ _)) ((hMf _).trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _))
            ((hMe _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
        have hrew1 : (fun x => kernelFun μ b f x * e j r x) =
            fun x => ∫ y, b (sphereDot x y) * f y * e j r x ∂μ := by
          ext x; unfold kernelFun; rw [← integral_mul_const]
        rw [hrew1, integral_integral_swap hprod_int]
        have hrew2 : (fun y => ∫ x, b (sphereDot x y) * f y * e j r x ∂μ) =
            fun y => f y * kernelFun μ b (e j r) y := by
          ext y; unfold kernelFun; rw [← integral_const_mul]
          congr 1; ext x; rw [sphereDot_symm x y]; ring
        rw [hrew2]
        have hae_fy : (fun y => f y * kernelFun μ b (e j r) y) =ᵐ[μ]
            fun y => (∫ t, b t * P j t ∂ν) * (f y * e j r y) := by
          filter_upwards [hb_eig_ae j r] with y hy
          rw [hy]; ring
        rw [integral_congr_ae hae_fy, integral_const_mul]
      rw [hFub, integral_const_mul]
      have he_mean : ∫ x, e j r x ∂μ = if j = 0 then 1 else 0 := by
        have h_one : (fun x => e j r x) = fun x => e j r x * e 0 ⟨0, hd_pos 0⟩ x := by
          ext x; rw [he0 (hd_pos 0) x, mul_one]
        rw [h_one, he_orth j 0 r ⟨0, hd_pos 0⟩]
        by_cases hj0 : j = 0
        · subst hj0
          have hr0 : r = ⟨0, hd_pos 0⟩ := by ext; have := r.2; omega
          simp [hr0]
        · simp [hj0]
      rw [he_mean]
      by_cases hj0 : j = 0
      · subst hj0
        have hr0 : r = ⟨0, hd_pos 0⟩ := by ext; have := r.2; omega
        have hb0 : ∫ t, b t * P 0 t ∂ν = 1 := by simp_rw [hP_zero, mul_one]; exact hb_int1
        have hf0 : ∫ y, f y * e 0 r y ∂μ = ∫ y, f y ∂μ := by
          congr 1; ext y; rw [hr0, he0 (hd_pos 0) y, mul_one]
        simp [hb0, hf0]
      · simp [hj0]
    -- Apply Parseval to g and f.
    have hPg := h_parseval g hg_meas hg_bd
    have hPf := h_parseval f hf_meas ⟨Mf, hMf⟩
    have hPf_mul : HasSum (fun j : ℕ => ρ ^ 2 * ∑ r : Fin (d j), (∫ x, f x * e j r x ∂μ) ^ 2)
        (ρ ^ 2 * ∫ x, (f x) ^ 2 ∂μ) := hPf.mul_left (ρ ^ 2)
    have hle_terms : ∀ j : ℕ,
        (∑ r : Fin (d j), (∫ x, g x * e j r x ∂μ) ^ 2) ≤
          ρ ^ 2 * ∑ r : Fin (d j), (∫ x, f x * e j r x ∂μ) ^ 2 := by
      intro j
      simp_rw [hg_coeff j]
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · simp only [hj0, ↓reduceIte, mul_pow, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (∫ t, b t * P j t ∂ν)]) (hb_mom j (Nat.pos_of_ne_zero hj0))
    have hg_sq_le : ∫ x, (g x) ^ 2 ∂μ ≤ ρ ^ 2 * ∫ x, (f x) ^ 2 ∂μ :=
      hasSum_le hle_terms hPg hPf_mul
    -- Identify ((T - J) u) with g a.e.
    have hTJ_ae : (((T - J) u : Lp ℝ 2 μ) : Sphere n → ℝ) =ᵐ[μ] g := by
      have hTu : ((T u : Lp ℝ 2 μ) : Sphere n → ℝ) =ᵐ[μ] kernelFun μ b (u : Sphere n → ℝ) :=
        kernelOp_apply_ae μ hlaw b hb_meas ⟨Cb, hCb⟩ u
      have hJu : ((J u : Lp ℝ 2 μ) : Sphere n → ℝ) =ᵐ[μ] kernelFun μ (fun _ => 1) (u : Sphere n → ℝ) :=
        kernelOp_apply_ae μ hlaw (fun _ => 1) measurable_const const_one_abs_le u
      filter_upwards [Lp.coeFn_sub (T u) (J u), hTu, hJu] with x hsub hT hJ
      change ((T u - J u : Lp ℝ 2 μ) : Sphere n → ℝ) x = g x
      rw [hsub, Pi.sub_apply, hT, hJ]
      simp only [g, kernelFun, one_mul]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hf_memLp.coeFn_toLp] with y hy; exact congrArg (b (sphereDot x y) * ·) hy
      · refine integral_congr_ae ?_
        filter_upwards [hf_memLp.coeFn_toLp] with y hy; exact hy
    have hnorm_sq : ‖(T - J) u‖ ^ 2 ≤ (ρ * ‖u‖) ^ 2 := by
      rw [lp_norm_sq_eq_integral, mul_pow, lp_norm_sq_eq_integral]
      have h1 : ∫ x, (((T - J) u : Lp ℝ 2 μ) : Sphere n → ℝ) x ^ 2 ∂μ = ∫ x, (g x) ^ 2 ∂μ :=
        integral_congr_ae (hTJ_ae.mono fun x hx => by dsimp only; rw [hx])
      have h2 : ∫ x, ((u : Lp ℝ 2 μ) : Sphere n → ℝ) x ^ 2 ∂μ = ∫ x, (f x) ^ 2 ∂μ :=
        integral_congr_ae (hf_memLp.coeFn_toLp.mono fun x hx => by dsimp only [u]; rw [hx])
      rw [h1, h2]
      exact hg_sq_le
    nlinarith [sq_nonneg (‖(T - J) u‖ - ρ * ‖u‖), norm_nonneg ((T - J) u),
      mul_nonneg hρ (norm_nonneg u)]
  -- Step 5: Extend from Lp.simpleFunc (dense in L²(μ)) to all of L²(μ) by continuity.
  refine ContinuousLinearMap.opNorm_le_bound (T - J) hρ fun u => ?_
  have hclosed : IsClosed { v : Lp ℝ 2 μ | ‖(T - J) v‖ ≤ ρ * ‖v‖ } :=
    isClosed_le ((T - J).continuous.norm) (continuous_const.mul continuous_norm)
  have hsub : (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) ⊆ { v : Lp ℝ 2 μ | ‖(T - J) v‖ ≤ ρ * ‖v‖ } := by
    intro v hv
    set sf := Lp.simpleFunc.toSimpleFunc (⟨v, hv⟩ : Lp.simpleFunc ℝ 2 μ)
    have hsf_meas : Measurable (sf : Sphere n → ℝ) := sf.measurable
    have hsf_bd : ∃ M, ∀ x, |sf x| ≤ M := by
      obtain ⟨M, hM⟩ := sf.exists_forall_norm_le
      exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
    have hv_eq : v = (memLp_of_bounded_measurable hsf_meas hsf_bd).toLp sf := by
      apply Lp.ext
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨v, hv⟩ : Lp.simpleFunc ℝ 2 μ),
        (memLp_of_bounded_measurable hsf_meas hsf_bd).coeFn_toLp] with x hx1 hx2
      exact hx1.symm.trans hx2.symm
    change ‖(T - J) v‖ ≤ ρ * ‖v‖
    rw [hv_eq]
    exact hbound_bdd sf hsf_meas hsf_bd
  have hdense : Dense (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) :=
    Lp.simpleFunc.dense (by norm_num : (2 : ENNReal) ≠ ⊤)
  have huniv : Set.univ ⊆ { v : Lp ℝ 2 μ | ‖(T - J) v‖ ≤ ρ * ‖v‖ } := by
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ u)

/-- From Salmon's addition formula (2.1) and orthonormality, `∫ P_{n,j} dν_n = 0` for all `j ≥ 1`. -/
lemma gegenbauer_orth0_of_harmonics {n : ℕ} (hn3 : 3 ≤ n)
    {P : ℕ → ℕ → ℝ → ℝ} {μ : ∀ m, Measure (Sphere m)}
    [IsProbabilityMeasure (μ n)]
    {ν : Measure ℝ}
    (hlaw : ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    (hP_cont : ∀ j, Continuous (P n j))
    (hP_bd : ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P n j t| ≤ 1)
    (h_harmonics : SphericalHarmonicsSetup P μ)
    (j : ℕ) (hj : 1 ≤ j) :
    ∫ t, P n j t ∂ν = 0 := by
  obtain ⟨d, e, hd_pos, _, he_cont, he0, he_orth, h_add, _⟩ := h_harmonics n hn3
  have h1 : ∫ t, P n j t ∂ν =
      ∫ p : Sphere n × Sphere n, P n j (sphereDot p.1 p.2) ∂((μ n).prod (μ n)) := by
    rw [← hlaw, integral_map continuous_sphereDot.measurable.aemeasurable
      (hP_cont j).aestronglyMeasurable]
  rw [h1]
  have hprod_int : Integrable (fun p : Sphere n × Sphere n => P n j (sphereDot p.1 p.2))
      ((μ n).prod (μ n)) :=
    Integrable.of_bound ((hP_cont j).comp continuous_sphereDot).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hP_bd j _ (sphereDot_mem_Icc p.1 p.2))
  rw [integral_prod _ hprod_int]
  have hinner : ∀ x : Sphere n, ∫ y, P n j (sphereDot x y) ∂(μ n) = 0 := fun x => by
    simp_rw [h_add j x]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ =>
      (integrable_of_bounded_measurable (he_cont j r).measurable
        (bounded_of_continuous_sphere (he_cont j r))).const_mul _]
    have hsum : ∑ r : Fin (d j), ∫ y, e j r x * e j r y ∂(μ n) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [integral_const_mul]
      have h_one : (fun y => e j r y) = fun y => e j r y * e 0 ⟨0, hd_pos 0⟩ y := by
        ext y; rw [he0 (hd_pos 0) y, mul_one]
      rw [h_one, he_orth j 0 r ⟨0, hd_pos 0⟩]
      have hj0 : j ≠ 0 := by omega
      simp [hj0]
    rw [hsum, mul_zero]
  simp_rw [hinner, integral_zero]

/-- General abstract form of Lemma 3 (`lem:density`, Existence of nearly-flat pair density
and spectral bound); specialized to concrete `sphericalDensity`, `gegenbauerEval`, and
`0 < s < 1` in `KernelTools.lean` as `KissingSDP.pair_density_existence`. -/
theorem pair_density_existence_general
    (s R γ : ℝ) (hR : 0 < R) (hγ : 0 < γ)
    (ω : ℕ → ℝ → ℝ)
    (P : ℕ → ℕ → ℝ → ℝ)
    (μ : ∀ n, Measure (Sphere n))
    (hν_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (sphericalPairMeasure (ω n)))
    (hμ_prob : ∀ n : ℕ, 3 ≤ n → IsProbabilityMeasure (μ n))
    (hlaw : ∀ n : ℕ, 3 ≤ n →
      ((μ n).prod (μ n)).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) =
        sphericalPairMeasure (ω n))
    (hP_poly : ∀ n : ℕ, 3 ≤ n → ∀ j, ∃ q : Polynomial ℝ, ∀ t, P n j t = q.eval t)
    (hP_zero : ∀ n : ℕ, 3 ≤ n → ∀ t, P n 0 t = 1)
    (hP_bd : ∀ n : ℕ, 3 ≤ n → ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P n j t| ≤ 1)
    (hP_span : ∀ n : ℕ, 3 ≤ n → ∀ q : Polynomial ℝ, ∃ (S : Finset ℕ) (a : ℕ → ℝ),
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, q.eval t = ∑ j ∈ S, a j * P n j t)
    (h_harmonics : SphericalHarmonicsSetup P μ)
    (N_tail : ℕ)
    (h_tail : ∀ n : ℕ, N_tail ≤ n →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ),
        let g : ℝ → ℝ := fun t => ∑ j ∈ S, a j * P n j t
        (∑ j ∈ S, |a j|) ≤ Real.exp ((n : ℝ) * R) *
          (∫ t, |g t| ∂(sphericalPairMeasure (ω n))) →
        ∫ t in Set.Ioi s, |g t| ∂(sphericalPairMeasure (ω n)) ≤
          Real.exp (-γ * (n : ℝ)) *
            (∫ t, |g t| ∂(sphericalPairMeasure (ω n)))) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      ∃ (hn3 : 3 ≤ n),
      letI := hμ_prob n hn3
      let h := Real.exp (-(n : ℝ) * R)
      let ε := 2 * Real.exp (-γ * (n : ℝ))
      let C := (1 + ε) / (1 - h)
      let ρ := h / (1 - h)
      ∃ (b : ℝ → ℝ) (hb_meas : Measurable b) (hb_bd : ∃ M, ∀ t, |b t| ≤ M),
        (∀ t, 0 ≤ b t ∧ b t ≤ C) ∧
        (∀ t > s, b t = 0) ∧
        (∫ t, b t ∂(sphericalPairMeasure (ω n)) = 1) ∧
        (∀ j ≥ 1, |∫ t, b t * P n j t ∂(sphericalPairMeasure (ω n))| ≤ ρ) ∧
        ‖kernelOp (μ n) (hlaw n hn3) b hb_meas hb_bd - constProj (μ n) (hlaw n hn3)‖ ≤ ρ := by
  have hP_orth0 : ∀ n : ℕ, 3 ≤ n → ∀ j ≥ 1, ∫ t, P n j t ∂(sphericalPairMeasure (ω n)) = 0 := by
    intro n hn j hj
    have : IsProbabilityMeasure (μ n) := hμ_prob n hn
    have hP_cont : ∀ m, Continuous (P n m) := fun m => by
      obtain ⟨q, hq⟩ := hP_poly n hn m
      have : P n m = fun t => q.eval t := funext hq
      rw [this]; exact q.continuous
    exact gegenbauer_orth0_of_harmonics hn (hlaw n hn) hP_cont (hP_bd n hn) h_harmonics j hj
  -- Choose N₁ large enough that N₁ ≥ max 3 N_tail and 2 exp(-γ n) ≤ 1.
  have hε_ev : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-γ * (n : ℝ)) ≤ 1 := by
    have h_lim : Tendsto (fun n : ℕ => 2 * Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -γ * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    exact (h_lim.eventually (ge_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hε_ev
  obtain ⟨Nε, hNε⟩ := hε_ev
  refine ⟨max 3 (max N_tail Nε), fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_tail : N_tail ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ε : Nε ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨hn3, ?_⟩
  have : IsProbabilityMeasure (μ n) := hμ_prob n hn3
  have : IsProbabilityMeasure (sphericalPairMeasure (ω n)) := hν_prob n hn3
  dsimp only
  set ν := sphericalPairMeasure (ω n)
  set h := Real.exp (-(n : ℝ) * R)
  set ε := 2 * Real.exp (-γ * (n : ℝ))
  set C := (1 + ε) / (1 - h)
  set ρ := h / (1 - h)
  have hh_pos : 0 < h := Real.exp_pos _
  have hh_lt1 : h < 1 := by
    rw [Real.exp_lt_one_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have h1mh_pos : 0 < 1 - h := sub_pos.mpr hh_lt1
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le1 : ε ≤ 1 := hNε n hn_ε
  have hP_cont : ∀ j, Continuous (P n j) := fun j => by
    obtain ⟨q, hq⟩ := hP_poly n hn3 j
    have : P n j = fun t => q.eval t := funext hq
    rw [this]; exact q.continuous
  have hP_meas : ∀ j, Measurable (P n j) := fun j => (hP_cont j).measurable
  have hP_int : ∀ j, Integrable (P n j) ν := fun j => by
    refine Integrable.of_bound (hP_cont j).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc (ω n)] with t ht
    simpa [Real.norm_eq_abs] using hP_bd n hn3 j t ht
  -- Apply weak-star separation and Radon–Nikodym.
  obtain ⟨φ, hφ_box, hφ_mom⟩ := exists_dual_box_moments (ν := ν) hε_nn hε_le1 hh_pos
    hP_meas hP_int (fun S a hA => by
      dsimp only at hA ⊢
      have hA' : ∑ j ∈ S, |a j| ≤ Real.exp ((n : ℝ) * R) *
          ∫ t, |∑ j ∈ S, a j * P n j t| ∂ν := by
        have hexp_inv : Real.exp ((n : ℝ) * R) * h = 1 := by
          simp only [h]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hmul := mul_le_mul_of_nonneg_left hA (Real.exp_pos ((n : ℝ) * R)).le
        calc ∑ j ∈ S, |a j| = (Real.exp ((n : ℝ) * R) * h) * (∑ j ∈ S, |a j|) := by
              rw [hexp_inv, one_mul]
          _ = Real.exp ((n : ℝ) * R) * (h * ∑ j ∈ S, |a j|) := by ring
          _ ≤ Real.exp ((n : ℝ) * R) * ∫ t, |∑ j ∈ S, a j * P n j t| ∂ν := hmul
      have ht := h_tail n hn_tail S a hA'
      simp only [ε]; linarith)
  obtain ⟨b₀, hb₀_meas, hb₀_Iic, hb₀_gt, hφ_eq⟩ := radon_nikodym_of_dual_box hε_nn hε_le1 hφ_box
  have hb₀_mom : ∀ j : ℕ, |∫ t, b₀ t * P n j t ∂ν - ∫ t, P n j t ∂ν| ≤ h := by
    intro j
    have hj := hφ_mom j
    rw [hφ_eq] at hj
    have heq : ∫ t, b₀ t * ((memLp_one_iff_integrable.mpr (hP_int j)).toLp (P n j) : ℝ → ℝ) t ∂ν =
        ∫ t, b₀ t * P n j t ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.mpr (hP_int j)).coeFn_toLp] with t ht
      rw [ht]
    rwa [heq] at hj
  -- Normalize by Z = ∫ b₀ dν ∈ [1 - h, 1 + h].
  set Z : ℝ := ∫ t, b₀ t ∂ν
  have hZ_close : |Z - 1| ≤ h := by
    have h0 := hb₀_mom 0
    have h1 : ∫ t, b₀ t * P n 0 t ∂ν = Z := by
      simp_rw [hP_zero n hn3, mul_one]; rfl
    have h2 : ∫ t, P n 0 t ∂ν = 1 := by
      simp_rw [hP_zero n hn3]; simp
    rwa [h1, h2] at h0
  have hZ_ge : 1 - h ≤ Z := by linarith [(abs_le.mp hZ_close).1]
  have hZ_pos : 0 < Z := lt_of_lt_of_le h1mh_pos hZ_ge
  let b : ℝ → ℝ := fun t => b₀ t / Z
  have hb_meas : Measurable b := hb₀_meas.div_const Z
  have hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C := by
    intro t
    by_cases hts : t ≤ s
    · obtain ⟨hl, hu⟩ := hb₀_Iic t hts
      constructor
      · exact div_nonneg (by linarith) hZ_pos.le
      · simp only [b, C]
        exact (div_le_div_of_nonneg_right hu hZ_pos.le).trans
          (div_le_div_of_nonneg_left (by linarith) h1mh_pos hZ_ge)
    · have hz := hb₀_gt t (lt_of_not_ge hts)
      simp only [b, hz, zero_div]
      exact ⟨le_refl 0, div_nonneg (by linarith) h1mh_pos.le⟩
  have hb_bd : ∃ M, ∀ t, |b t| ≤ M :=
    ⟨C, fun t => by rw [abs_of_nonneg (hb_bounds t).1]; exact (hb_bounds t).2⟩
  have hb_gt : ∀ t > s, b t = 0 := fun t hts => by simp [b, hb₀_gt t hts]
  have hb_int1 : ∫ t, b t ∂ν = 1 := by
    simp only [b, integral_div]
    exact div_self hZ_pos.ne'
  have hb_mom : ∀ j ≥ 1, |∫ t, b t * P n j t ∂ν| ≤ ρ := by
    intro j hj
    have h_eq : ∫ t, b t * P n j t ∂ν = (∫ t, b₀ t * P n j t ∂ν) / Z := by
      simp only [b, div_mul_eq_mul_div, integral_div]
    rw [h_eq, abs_div, abs_of_pos hZ_pos]
    have hnum : |∫ t, b₀ t * P n j t ∂ν| ≤ h := by
      have h := hb₀_mom j
      rwa [hP_orth0 n hn3 j hj, sub_zero] at h
    exact (div_le_div_of_nonneg_right hnum hZ_pos.le).trans
      (div_le_div_of_nonneg_left hh_pos.le h1mh_pos hZ_ge)
  -- Spectral norm bound via Salmon's addition formula (2.1) and Parseval completeness.
  obtain ⟨d, e, hd_pos, hd0, he_cont, he0, he_orth, h_add, h_parseval⟩ := h_harmonics n hn3
  have h_spec : ‖kernelOp (μ n) (hlaw n hn3) b hb_meas hb_bd - constProj (μ n) (hlaw n hn3)‖ ≤ ρ :=
    spectral_norm_of_harmonics (μ n) (measure_Icc_compl_zero (ω n)) (hlaw n hn3)
      (P n) (hP_poly n hn3) (hP_zero n hn3) (hP_bd n hn3) (hP_span n hn3)
      d e hd_pos hd0 he_cont he0 he_orth h_add h_parseval
      b hb_meas hb_bd hb_int1 (div_nonneg hh_pos.le h1mh_pos.le) hb_mom
  exact ⟨b, hb_meas, hb_bd, hb_bounds, hb_gt, hb_int1, hb_mom, h_spec⟩

end KissingSDP
