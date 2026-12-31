import Finite.Transfer.Parity
import Finite.Transfer.Bridge
import MeasureBridge
import Law
import Density

/-! Appendices D–E.
Combines conditional pair independence (`Frequencies.condDistrib_good`),
parity exclusion (`Parity.half_excluded_ae`), and rectangle rounding
(`Graham.round_probability`) to obtain a rounded colouring on `E`, proves
uniform L² continuity via continuous approximation on the probability cube,
extends to `ℂ` with a jointly measurable version, applies Fubini, and
discharges `Graham.Inputs.transfer` for `ℝ`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Graham.Transfer.RealTransfer
open OAI OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
open Graham.Transfer Graham.Transfer.LabelModel Graham.Transfer.Frequencies Graham.Transfer.Parity

section MeasurableField

/-- Extract a jointly measurable version of a continuous `L²`-valued random field on a
separable Borel space (compare `BorelTransfer.lean`, lines 250–309, in the Lean code for *The Euclidean plane is not five-colorable*). -/
private lemma dense_approx {T X : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [Nonempty T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (t : T) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, dist (f (TopologicalSpace.denseSeq T n)) (f t) < ε := by
  have h := mem_closure_image hf.continuousAt (TopologicalSpace.denseRange_denseSeq T t)
  rw [← Set.range_comp] at h
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp h ε hε
  exact ⟨n, by simpa only [Function.comp_def, dist_comm] using hn⟩

private def approxIndex {T X : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [Nonempty T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (n : ℕ) (t : T) : ℕ :=
  Nat.find (dense_approx μ f hf t ((1 / 2 : ℝ) ^ n) (by positivity))

private lemma index_measurable {T X : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [Nonempty T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (n : ℕ) :
    Measurable (approxIndex μ f hf n) := by
  apply measurable_find
  intro j
  exact (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet

private lemma index_bound {T X : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [Nonempty T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (n : ℕ) (t : T) :
    dist (f (TopologicalSpace.denseSeq T (approxIndex μ f hf n t))) (f t) < (1 / 2 : ℝ) ^ n :=
  Nat.find_spec (dense_approx μ f hf t ((1 / 2 : ℝ) ^ n) (by positivity))

private def approxField {T X : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [Nonempty T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (n : ℕ) (p : T × X) : ℂ :=
  f (TopologicalSpace.denseSeq T (approxIndex μ f hf n p.1)) p.2

private lemma approxField_measurable {T X : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [Nonempty T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace X] (μ : Measure X) (f : T → Lp ℂ 2 μ) (hf : Continuous f) (n : ℕ) :
    Measurable (approxField μ f hf n) := by
  have h : Measurable (fun p : ℕ × X => f (TopologicalSpace.denseSeq T p.1) p.2) :=
    measurable_from_prod_countable_right fun j =>
      (Lp.stronglyMeasurable (f (TopologicalSpace.denseSeq T j))).measurable
  exact h.comp (((index_measurable μ f hf n).comp measurable_fst).prodMk measurable_snd)

private lemma approxField_tendsto {T X : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [Nonempty T] [MeasurableSpace X] (μ : Measure X)
    (f : T → Lp ℂ 2 μ) (hf : Continuous f) (t : T) :
    ∀ᵐ x ∂μ, Tendsto (fun n => approxField μ f hf n (t, x)) atTop (𝓝 (f t x)) := by
  let g : ℕ → Lp ℂ 2 μ := fun n => f (TopologicalSpace.denseSeq T (approxIndex μ f hf n t)) - f t
  have hs : Summable (fun n => ‖g n‖) :=
    summable_geometric_two.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa only [g, dist_eq_norm] using (index_bound μ f hf n t).le)
  have ha : ∀ᵐ x ∂μ, Summable (fun n => ‖g n x‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    simpa only [← Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have he : ∀ᵐ x ∂μ, ∀ n, g n x = approxField μ f hf n (t, x) - f t x :=
    ae_all_iff.mpr fun n => Lp.coeFn_sub _ _
  filter_upwards [ha, he] with x hx he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he] using hx.tendsto_atTop_zero

lemma exists_measurable_field {T X : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [Nonempty T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace X] (μ : Measure X) (f : T → Lp ℂ 2 μ) (hf : Continuous f) :
    ∃ F : T × X → ℂ, Measurable F ∧ ∀ t, (fun x => F (t, x)) =ᵐ[μ] f t := by
  let G : T × X → ℂ := fun p =>
    ⟨limsup (fun n => (approxField μ f hf n p).re) atTop,
     limsup (fun n => (approxField μ f hf n p).im) atTop⟩
  have hGm : Measurable G := by
    have hr := Measurable.limsup fun n =>
      Complex.continuous_re.measurable.comp (approxField_measurable μ f hf n)
    have hi := Measurable.limsup fun n =>
      Complex.continuous_im.measurable.comp (approxField_measurable μ f hf n)
    have hh := (Complex.continuous_ofReal.measurable.comp hr).add
      ((Complex.continuous_ofReal.measurable.comp hi).mul_const Complex.I)
    convert hh using 1
    funext p
    apply Complex.ext <;> simp [G]
  refine ⟨G, hGm, fun t => ?_⟩
  filter_upwards [approxField_tendsto μ f hf t] with x hx
  apply Complex.ext
  · exact (Complex.continuous_re.continuousAt.tendsto.comp hx).limsup_eq
  · exact (Complex.continuous_im.continuousAt.tendsto.comp hx).limsup_eq

end MeasurableField

section RoundedField
variable [HeightParam] (ω₀ : AvoidSpace)

/-- Ordered rounding rule on `Fin 3 → ℝ`, measurably choosing a colour in `Fin 3`. -/
abbrev choose3 : (Fin 3 → ℝ) → Fin 3 := TriangleRound.Law.choose (R := ℝ)

omit [HeightParam] in
lemma measurable_choose3 : Measurable choose3 := Graham.measurable_choice

/-- Almost surely under `avoidMeasure ω₀`, the rounded colouring on `E` avoids
monochromatic `(x, x + t, x + i H t)` triples for every `x ∈ E`, `t ∈ K`. -/
theorem rounded_avoid_ae (hh : 1 < HeightParam.val) (x : E) (t : K) :
    ∀ᵐ η ∂avoidMeasure ω₀,
      choose3 (pMap ω₀ η x) = choose3 (pMap ω₀ η (x + kCoeff t)) →
        choose3 (pMap ω₀ η x) ≠ choose3 (pMap ω₀ η (x + zH * kCoeff t)) := by
  have hv_ae : ∀ᵐ v ∂pLaw ω₀,
      choose3 (v x) = choose3 (v (x + kCoeff t)) →
        choose3 (v x) ≠ choose3 (v (x + zH * kCoeff t)) := by
    filter_upwards [condDistrib_good ω₀, half_excluded_ae ω₀ hh] with v ⟨hmarg, hindep⟩ hhalf
    have hclean := Graham.round_probability (μ := pKernel ω₀ v) (E := E)
      (labels := fun a η => η.val a)
      (hm := fun a => ((continuous_apply a).comp continuous_subtype_val).measurable)
      (hp := fun {a b} hab i j => by
        rw [hmarg a i, hmarg b j]
        exact hindep a b hab i j)
      (z := zH) (h := HeightParam.val) coe_zH (by linarith)
      (avoid := fun a s hs w hw η h1 => by
        let sK : K := ⟨⟨(s : ℂ), mem_sphere_zero_iff_norm.mpr hs⟩, s.property⟩
        exact η.property a sK w hw h1)
      (half := fun a s hs w hw c h1 h2 => by
        rw [hmarg a c] at h1
        rw [hmarg (a + s) c] at h2
        rw [hmarg (a + w * s) c]
        exact hhalf a s hs w hw c h1 h2)
      x (kCoeff t) (Circle.norm_coe t.val)
    have h1 := hclean.1
    have hfun : (fun a : E => choose3 (fun c => (pKernel ω₀ v).real {η : AvoidSpace | η.val a = c})) =
        fun a : E => choose3 (v a) := by
      funext a; congr 1; funext c; exact hmarg a c
    rw [hfun] at h1
    exact h1
  have hm_set : MeasurableSet {v : E → Fin 3 → ℝ |
      choose3 (v x) = choose3 (v (x + kCoeff t)) →
        choose3 (v x) ≠ choose3 (v (x + zH * kCoeff t))} := by
    have h1 : Measurable (fun v : E → Fin 3 → ℝ => choose3 (v x)) :=
      measurable_choose3.comp (measurable_pi_apply x)
    have h2 : Measurable (fun v : E → Fin 3 → ℝ => choose3 (v (x + kCoeff t))) :=
      measurable_choose3.comp (measurable_pi_apply (x + kCoeff t))
    have h3 : Measurable (fun v : E → Fin 3 → ℝ => choose3 (v (x + zH * kCoeff t))) :=
      measurable_choose3.comp (measurable_pi_apply (x + zH * kCoeff t))
    have heq : {v : E → Fin 3 → ℝ |
        choose3 (v x) = choose3 (v (x + kCoeff t)) →
          choose3 (v x) ≠ choose3 (v (x + zH * kCoeff t))} =
        ({v | choose3 (v x) = choose3 (v (x + kCoeff t))} ∩
         {v | choose3 (v x) = choose3 (v (x + zH * kCoeff t))})ᶜ := by
      ext v; simp [imp_iff_not_or]
    rw [heq]
    exact ((measurableSet_eq_fun h1 h2).inter (measurableSet_eq_fun h1 h3)).compl
  exact ae_of_ae_map (measurable_pMap ω₀).aemeasurable (by simpa using hv_ae)

/-- Rounded colour-`i` indicator at site `x ∈ E`. -/
def roundedValue (x : E) (i : Fin 3) (η : AvoidSpace) : ℂ :=
  if choose3 (pMap ω₀ η x) = i then 1 else 0

lemma rounded_memLp (x : E) (i : Fin 3) : MemLp (roundedValue ω₀ x i) 2 (avoidMeasure ω₀) := by
  refine MemLp.of_bound ?_ 1 (.of_forall fun η => by dsimp [roundedValue]; split_ifs <;> simp)
  apply Measurable.aestronglyMeasurable
  exact Measurable.ite
    ((measurableSet_singleton i).preimage (measurable_choose3.comp (measurable_pMap_site ω₀ x)))
    measurable_const measurable_const

abbrev R_vec (x : E) (i : Fin 3) : Hilbert ω₀ :=
  (rounded_memLp ω₀ x i).toLp (roundedValue ω₀ x i)

lemma R_vec_ae (x : E) (i : Fin 3) :
    R_vec ω₀ x i =ᵐ[avoidMeasure ω₀] roundedValue ω₀ x i :=
  (rounded_memLp ω₀ x i).coeFn_toLp

lemma R_vec_trans (x : E) (i : Fin 3) :
    R_vec ω₀ x i = op (representation ω₀) x (R_vec ω₀ 0 i) := by
  rw [op_apply]
  apply Lp.ext
  have hpx : ∀ᵐ η ∂avoidMeasure ω₀, pMap ω₀ (trans x η) 0 = pMap ω₀ η x := by
    filter_upwards [ae_all_iff.mpr fun k => pMap_trans_ae ω₀ x 0 k] with η hη
    funext k; simpa only [zero_add] using hη k
  filter_upwards [R_vec_ae ω₀ x i,
    Lp.coeFn_compMeasurePreserving (R_vec ω₀ 0 i) (trans_preserving ω₀ x),
    (trans_preserving ω₀ x).quasiMeasurePreserving.ae (R_vec_ae ω₀ 0 i), hpx] with η h1 h2 h3 hp
  simp only [Function.comp_apply, h1, h2, h3, roundedValue, hp]

lemma R_vec_sum (x : E) : ∑ i : Fin 3, R_vec ω₀ x i = oneVector ω₀ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (R_vec ω₀ x),
    ae_all_iff.mpr (R_vec_ae ω₀ x), one_ae ω₀] with η h1 h2 h3
  rw [h1, h3]
  simp_rw [h2, roundedValue]
  simp

lemma R_vec_range (x : E) (i : Fin 3) : ∀ᵐ η ∂avoidMeasure ω₀,
    (R_vec ω₀ x i η).im = 0 ∧ 0 ≤ (R_vec ω₀ x i η).re ∧ (R_vec ω₀ x i η).re ≤ 1 := by
  filter_upwards [R_vec_ae ω₀ x i] with η hη
  rw [hη]; dsimp [roundedValue]; split_ifs <;> norm_num

lemma R_vec_triple_zero (hh : 1 < HeightParam.val) (x : E) (t : K) (i : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀,
      (R_vec ω₀ x i η).re * (R_vec ω₀ (x + kCoeff t) i η).re *
        (R_vec ω₀ (x + zH * kCoeff t) i η).re = 0 := by
  filter_upwards [rounded_avoid_ae ω₀ hh x t, R_vec_ae ω₀ x i,
    R_vec_ae ω₀ (x + kCoeff t) i, R_vec_ae ω₀ (x + zH * kCoeff t) i] with η hav h1 h2 h3
  rw [h1, h2, h3]
  dsimp [roundedValue]
  by_cases c1 : choose3 (pMap ω₀ η x) = i
  · by_cases c2 : choose3 (pMap ω₀ η (x + kCoeff t)) = i
    · have c3 : choose3 (pMap ω₀ η (x + zH * kCoeff t)) ≠ i := by
        intro hc3
        exact hav (c1.trans c2.symm) (c1.trans hc3.symm)
      simp [c1, c2, c3]
    · simp [c2]
  · simp [c1]

/-! ### Uniform L² continuity of the rounded indicators -/

private abbrev Cube := Fin 3 → Set.Icc (0 : ℝ) 1

private def clampCube (v : Fin 3 → ℝ) : Cube :=
  fun k => ⟨max 0 (min 1 (v k)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

omit [HeightParam] in
private lemma clampCube_continuous : Continuous clampCube :=
  continuous_pi fun k => Continuous.subtype_mk
    (continuous_const.max (continuous_const.min (continuous_apply k))) _

omit [HeightParam] in
private lemma clampCube_dist_le (u v : Fin 3 → ℝ) (k : Fin 3) :
    |(clampCube u k : ℝ) - (clampCube v k : ℝ)| ≤ |u k - v k| := by
  dsimp [clampCube]
  have hmax (x y : ℝ) : |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact abs_nonneg _
  have hmin (x y : ℝ) : |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, sub_self, abs_zero]
    · exact abs_nonneg _
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact le_rfl
  exact (hmax _ _).trans (hmin _ _)

omit [HeightParam] in
private lemma clampCube_coe_eq {v : Fin 3 → ℝ} (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) :
    (fun k => (clampCube v k : ℝ)) = v := by
  funext k
  dsimp [clampCube]
  rw [min_eq_right (hv k).2, max_eq_right (hv k).1]

omit [HeightParam] in
private lemma l2_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  have h1 : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow]
    exact (Complex.ofReal_re (‖v‖ ^ 2)).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x => ⟪v x, v x⟫_ℂ) μ := L2.integrable_inner v v
  have hc : (∫ x, ⟪v x, v x⟫_ℂ ∂μ).re = ∫ x, (⟪v x, v x⟫_ℂ).re ∂μ := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hc]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K, ← map_pow]
  exact Complex.ofReal_re (‖v x‖ ^ 2)

set_option maxHeartbeats 400000 in
/-- Each rounded indicator `R_vec ω₀ 0 i` has continuous translation orbit in `L²`. -/
theorem R_vec_zero_mem_space (i : Fin 3) :
    R_vec ω₀ 0 i ∈ space (A := E) (representation ω₀) := by
  let μ := avoidMeasure ω₀
  change Tendsto (fun x : E => op (representation ω₀) x (R_vec ω₀ 0 i)) (𝓝 0) (𝓝 (R_vec ω₀ 0 i))
  simp_rw [← R_vec_trans ω₀]
  let cMap (x : E) (η : AvoidSpace) : Cube := clampCube (pMap ω₀ η x)
  have hcMap_m (x : E) : Measurable (cMap x) :=
    clampCube_continuous.measurable.comp (measurable_pMap_site ω₀ x)
  let μ₀ : Measure Cube := μ.map (cMap 0)
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (hcMap_m 0).aemeasurable).mpr inferInstance
  have hlaw (x : E) : μ.map (cMap x) = μ₀ := by
    change μ.map (clampCube ∘ fun η => pMap ω₀ η x) = μ.map (clampCube ∘ fun η => pMap ω₀ η 0)
    rw [← Measure.map_map clampCube_continuous.measurable (measurable_pMap_site ω₀ x),
      ← Measure.map_map clampCube_continuous.measurable (measurable_pMap_site ω₀ 0),
      pMap_one_site_law ω₀ x]
  let indC : Cube → ℂ := fun u => if choose3 (fun k => (u k : ℝ)) = i then 1 else 0
  have hindC_m : Measurable indC :=
    Measurable.ite
      ((measurableSet_singleton i).preimage
        (measurable_choose3.comp (measurable_pi_iff.mpr fun k =>
          continuous_subtype_val.measurable.comp (measurable_pi_apply k))))
      measurable_const measurable_const
  have hindC_mem : MemLp indC 2 μ₀ :=
    MemLp.of_bound hindC_m.aestronglyMeasurable 1 (.of_forall fun u => by dsimp [indC]; split_ifs <;> simp)
  let indCLp : Lp ℂ 2 μ₀ := hindC_mem.toLp indC
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Approximate `indCLp` in `L²(μ₀)` by a continuous function `g : C(Cube, ℂ)`
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := μ₀) (𝕜 := ℂ) (by norm_num)
  obtain ⟨g, hg_dist⟩ := Metric.mem_closure_range_iff.mp (hdense indCLp) (ε / 4) (by positivity)
  have hg_err : ‖indCLp - ContinuousMap.toLp 2 μ₀ ℂ g‖ < ε / 4 := by
    simpa only [dist_eq_norm] using hg_dist
  -- `g` is bounded and uniformly continuous on compact `Cube`
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / 8) (by positivity)
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u : Cube, ‖g u‖ ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    refine ⟨max C 1, by positivity, fun u => (hC u (Set.mem_univ u)).trans (le_max_left _ _)⟩
  -- For any `x : E`, `‖R_vec x i - g ∘ cMap x‖_{L²(μ)} = ‖indCLp - toLp g‖_{L²(μ₀)} < ε / 4`
  have hg_memLp (x : E) : MemLp (fun η => g (cMap x η)) 2 μ :=
    MemLp.of_bound (g.continuous.measurable.comp (hcMap_m x)).aestronglyMeasurable M
      (.of_forall fun η => hM_bound _)
  let gLp (x : E) : Hilbert ω₀ := (hg_memLp x).toLp (fun η => g (cMap x η))
  have happrox_x (x : E) : ‖R_vec ω₀ x i - gLp x‖ < ε / 4 := by
    have hsq_eq : ‖R_vec ω₀ x i - gLp x‖ ^ 2 = ‖indCLp - ContinuousMap.toLp 2 μ₀ ℂ g‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      have h1 : (∫ η, ‖(R_vec ω₀ x i - gLp x) η‖ ^ 2 ∂μ) =
          ∫ η, ‖indC (cMap x η) - g (cMap x η)‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (R_vec ω₀ x i) (gLp x), R_vec_ae ω₀ x i,
          (hg_memLp x).coeFn_toLp, pMap_ae_range ω₀ x] with η hs hR hg hr
        rw [hs, Pi.sub_apply, hR, hg]
        congr 2
        dsimp [roundedValue, indC, cMap]
        rw [clampCube_coe_eq hr.1]
      have h2 : (∫ u, ‖(indCLp - ContinuousMap.toLp 2 μ₀ ℂ g) u‖ ^ 2 ∂μ₀) =
          ∫ u, ‖indC u - g u‖ ^ 2 ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub indCLp (ContinuousMap.toLp 2 μ₀ ℂ g),
          hindC_mem.coeFn_toLp, ContinuousMap.coeFn_toLp (μ := μ₀) (p := 2) (𝕜 := ℂ) g] with u hs hi hg
        rw [hs, Pi.sub_apply, hi, hg]
      rw [h1, h2, ← hlaw x, integral_map (hcMap_m x).aemeasurable]
      exact ((hindC_m.sub g.continuous.measurable).norm.pow_const 2).aestronglyMeasurable
    have hnorm_eq : ‖R_vec ω₀ x i - gLp x‖ = ‖indCLp - ContinuousMap.toLp 2 μ₀ ℂ g‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    rw [hnorm_eq]
    exact hg_err
  -- Control `‖gLp x - gLp 0‖` via Chebyshev and `L²`-continuity of `P_vec`
  have hP_cont (k : Fin 3) : Tendsto (fun x : E => ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have h := tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr ((P_vec_continuous ω₀ k).tendsto 0))
    simpa using h.pow 2
  have hsum_cont : Tendsto (fun x : E => ((2 * M) ^ 2 / δ ^ 2) *
      ∑ k : Fin 3, ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hs : Tendsto (fun x : E => ∑ k : Fin 3, ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ => hP_cont k
    simpa using hs.const_mul ((2 * M) ^ 2 / δ ^ 2)
  have hsmall_nbhd : ∀ᶠ x : E in 𝓝 0,
      ((2 * M) ^ 2 / δ ^ 2) * ∑ k : Fin 3, ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2 < (ε / 4) ^ 2 :=
    hsum_cont.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall_nbhd] with x hx
  have hg_diff_sq : ‖gLp x - gLp 0‖ ^ 2 ≤ (ε / 8) ^ 2 +
      ((2 * M) ^ 2 / δ ^ 2) * ∑ k : Fin 3, ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hlhs : (∫ η, ‖(gLp x - gLp 0) η‖ ^ 2 ∂μ) = ∫ η, ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (gLp x) (gLp 0), (hg_memLp x).coeFn_toLp,
        (hg_memLp 0).coeFn_toLp] with η hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    rw [hlhs]
    have hpt : ∀ᵐ η ∂μ, ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2 ≤
        (ε / 8) ^ 2 + ((2 * M) ^ 2 / δ ^ 2) * ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 := by
      filter_upwards [ae_all_iff.mpr fun k => Lp.coeFn_sub (P_vec ω₀ x k) (P_vec ω₀ 0 k)] with η hsub
      by_cases hdist : dist (cMap x η) (cMap 0 η) < δ
      · have h1 : ‖g (cMap x η) - g (cMap 0 η)‖ < ε / 8 := by
          simpa [dist_eq_norm] using hδ_uc hdist
        have h2 : ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2 ≤ (ε / 8) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1.le 2
        have h3 : 0 ≤ ((2 * M) ^ 2 / δ ^ 2) * ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · push Not at hdist
        have hbd : ‖g (cMap x η) - g (cMap 0 η)‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hM_bound (cMap x η), hM_bound (cMap 0 η)])
        have hbd2 : ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2 ≤ (2 * M) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
        -- `δ ≤ dist (cMap x η) (cMap 0 η) = sup_k |cMap x η k - cMap 0 η k|`
        have hsum_ge : δ ^ 2 ≤ ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 := by
          have hex : ∃ k : Fin 3, δ ≤ dist (cMap x η k) (cMap 0 η k) := by
            by_contra! hall
            have hlt : dist (cMap x η) (cMap 0 η) < δ :=
              (dist_pi_lt_iff hδ).mpr hall
            linarith
          obtain ⟨k₀, hk₀⟩ := hex
          have hk₀_le : δ ≤ ‖(P_vec ω₀ x k₀ - P_vec ω₀ 0 k₀) η‖ := by
            calc
              δ ≤ dist (cMap x η k₀) (cMap 0 η k₀) := hk₀
              _ = |(clampCube (pMap ω₀ η x) k₀ : ℝ) - (clampCube (pMap ω₀ η 0) k₀ : ℝ)| := by
                rw [Subtype.dist_eq, Real.dist_eq]
              _ ≤ |pMap ω₀ η x k₀ - pMap ω₀ η 0 k₀| := clampCube_dist_le _ _ k₀
              _ = |((P_vec ω₀ x k₀ - P_vec ω₀ 0 k₀) η).re| := by
                rw [hsub k₀, Pi.sub_apply]; simp [pMap]
              _ ≤ ‖(P_vec ω₀ x k₀ - P_vec ω₀ 0 k₀) η‖ := Complex.abs_re_le_norm _
          calc
            δ ^ 2 ≤ ‖(P_vec ω₀ x k₀ - P_vec ω₀ 0 k₀) η‖ ^ 2 := pow_le_pow_left₀ hδ.le hk₀_le 2
            _ ≤ ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 :=
              Finset.single_le_sum (f := fun k : Fin 3 => ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
        have hmul : (2 * M) ^ 2 ≤ ((2 * M) ^ 2 / δ ^ 2) *
            ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 := by
          calc
            (2 * M) ^ 2 = ((2 * M) ^ 2 / δ ^ 2) * δ ^ 2 := by field_simp [hδ.ne']
            _ ≤ ((2 * M) ^ 2 / δ ^ 2) * ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        have hε2 : 0 ≤ (ε / 8) ^ 2 := sq_nonneg _
        linarith
    have hint_lhs : Integrable (fun η => ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2) μ :=
      Integrable.of_bound
        ((((g.continuous.measurable.comp (hcMap_m x)).sub
          (g.continuous.measurable.comp (hcMap_m 0))).norm.pow_const 2).aestronglyMeasurable)
        ((2 * M) ^ 2) (.of_forall fun η => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hM_bound (cMap x η), hM_bound (cMap 0 η)])) 2)
    have hint_sum : Integrable (fun η => ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2) μ :=
      integrable_finsetSum _ fun k _ => (Lp.memLp (P_vec ω₀ x k - P_vec ω₀ 0 k)).norm.integrable_sq
    have hint_rhs : Integrable (fun η => (ε / 8) ^ 2 + ((2 * M) ^ 2 / δ ^ 2) *
        ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2) μ :=
      (integrable_const _).add (hint_sum.const_mul _)
    calc
      ∫ η, ‖g (cMap x η) - g (cMap 0 η)‖ ^ 2 ∂μ
          ≤ ∫ η, ((ε / 8) ^ 2 + ((2 * M) ^ 2 / δ ^ 2) *
              ∑ k : Fin 3, ‖(P_vec ω₀ x k - P_vec ω₀ 0 k) η‖ ^ 2) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs hpt
      _ = (ε / 8) ^ 2 + ((2 * M) ^ 2 / δ ^ 2) *
            ∑ k : Fin 3, ‖P_vec ω₀ x k - P_vec ω₀ 0 k‖ ^ 2 := by
        rw [integral_add (integrable_const _) (hint_sum.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun k _ => (Lp.memLp _).norm.integrable_sq]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (l2_norm_sq_eq_integral μ _).symm
  have hg_diff : ‖gLp x - gLp 0‖ < ε / 2 := by
    have hlt : ‖gLp x - gLp 0‖ ^ 2 < (ε / 2) ^ 2 := by
      have : (ε / 8) ^ 2 + (ε / 4) ^ 2 < (ε / 2) ^ 2 := by nlinarith
      linarith
    nlinarith [norm_nonneg (gLp x - gLp 0)]
  rw [dist_eq_norm]
  calc
    ‖R_vec ω₀ x i - R_vec ω₀ 0 i‖
        ≤ ‖R_vec ω₀ x i - gLp x‖ + ‖gLp x - gLp 0‖ + ‖gLp 0 - R_vec ω₀ 0 i‖ := by
      calc
        ‖R_vec ω₀ x i - R_vec ω₀ 0 i‖
            = ‖(R_vec ω₀ x i - gLp x) + (gLp x - gLp 0) + (gLp 0 - R_vec ω₀ 0 i)‖ := by
          congr 1; abel
        _ ≤ ‖(R_vec ω₀ x i - gLp x) + (gLp x - gLp 0)‖ + ‖gLp 0 - R_vec ω₀ 0 i‖ := norm_add_le _ _
        _ ≤ ‖R_vec ω₀ x i - gLp x‖ + ‖gLp x - gLp 0‖ + ‖gLp 0 - R_vec ω₀ 0 i‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by
      have h0 : ‖gLp 0 - R_vec ω₀ 0 i‖ < ε / 4 := by rw [norm_sub_rev]; exact happrox_x 0
      linarith [happrox_x x, hg_diff, h0]
    _ = ε := by ring

/-! ### Uniform extension to `ℂ`, density, and Fubini -/

private lemma dense_E : Dense (E : Set ℂ) := by
  intro z
  obtain ⟨a, ha, hlim⟩ := Graham.Germs.dense_plane (Graham.Height.closed HeightParam.val) z
  exact mem_closure_iff_seq_limit.mpr ⟨a, ha, hlim⟩

private lemma R_vec_uniformContinuous (i : Fin 3) :
    UniformContinuous (fun a : E => R_vec ω₀ a i) := by
  have hcont : Continuous (fun a : E => R_vec ω₀ a i) := by
    have h := orbit_continuous (representation ω₀) (R_vec_zero_mem_space ω₀ i)
    simpa only [← R_vec_trans ω₀] using h
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  have ht : dist (R_vec ω₀ (a - b) i) (R_vec ω₀ 0 i) < ε := by
    apply h
    simpa only [dist_zero_right, dist_eq_norm, sub_zero] using hab
  have heq : dist (R_vec ω₀ a i) (R_vec ω₀ b i) = dist (R_vec ω₀ (a - b) i) (R_vec ω₀ 0 i) := by
    rw [R_vec_trans ω₀ a i, R_vec_trans ω₀ b i, R_vec_trans ω₀ (a - b) i]
    have ha : a = b + (a - b) := by abel
    conv_lhs => rw [ha, op_add (A := E) (representation ω₀)]
    simpa only [op_zero (A := E) (representation ω₀)] using
      dist_op (A := E) (representation ω₀) b (op (representation ω₀) (a - b) (R_vec ω₀ 0 i)) (R_vec ω₀ 0 i)
  rwa [heq]

/-- Uniformly continuous `L²` extension of the rounded colour-`i` indicator to all of `ℂ`. -/
def R_ext (i : Fin 3) : ℂ → Hilbert ω₀ :=
  dense_E.extend (fun a : E => R_vec ω₀ a i)

lemma R_ext_continuous (i : Fin 3) : Continuous (R_ext ω₀ i) :=
  (dense_E.uniformContinuous_extend (R_vec_uniformContinuous ω₀ i)).continuous

lemma R_ext_eq (i : Fin 3) (a : E) : R_ext ω₀ i (a : ℂ) = R_vec ω₀ a i := by
  have hcont : Continuous (fun a : E => R_vec ω₀ a i) := (R_vec_uniformContinuous ω₀ i).continuous
  exact dense_E.extend_eq hcont a

lemma R_ext_sum (x : ℂ) : ∑ i : Fin 3, R_ext ω₀ i x = oneVector ω₀ := by
  refine dense_E.denseRange_val.induction_on x
    (isClosed_eq (continuous_finsetSum _ fun i _ => R_ext_continuous ω₀ i) continuous_const) ?_
  intro a
  simp only [R_ext_eq, R_vec_sum]

lemma R_ext_range (i : Fin 3) (x : ℂ) : ∀ᵐ η ∂avoidMeasure ω₀,
    (R_ext ω₀ i x η).im = 0 ∧ 0 ≤ (R_ext ω₀ i x η).re ∧ (R_ext ω₀ i x η).re ≤ 1 := by
  have he : clamp_lipschitz.compLp clamp_zero (R_ext ω₀ i x) = R_ext ω₀ i x := by
    refine dense_E.denseRange_val.induction_on x
      (isClosed_eq ((clamp_lipschitz.continuous_compLp clamp_zero).comp (R_ext_continuous ω₀ i))
        (R_ext_continuous ω₀ i)) ?_
    intro a
    rw [R_ext_eq]
    apply Lp.ext
    filter_upwards [clamp_lipschitz.coeFn_compLp clamp_zero (R_vec ω₀ a i),
      R_vec_range ω₀ a i] with η h1 h2
    rw [h1]
    exact clamp_eq h2
  have ha := clamp_lipschitz.coeFn_compLp clamp_zero (R_ext ω₀ i x)
  rw [he] at ha
  filter_upwards [ha] with η hη
  exact hη.symm ▸ clamp_range _

omit [HeightParam] in
private lemma integral_norm_le_l2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (v : Lp ℂ 2 μ) :
    ∫ x, ‖v x‖ ∂μ ≤ ‖v‖ := by
  have hm : MemLp (fun x => ‖v x‖) 2 μ := (Lp.memLp v).norm
  let aR : Lp ℝ 2 μ := hm.toLp (fun x => ‖v x‖)
  let oneR : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hinner : ∫ x, ‖v x‖ ∂μ = ⟪aR, oneR⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp] with x ha h1
    rw [ha, h1, RCLike.inner_apply, conj_trivial]; ring
  rw [hinner]
  have ha_norm : ‖aR‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable _
  have h1_norm : ‖oneR‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp
  calc
    ⟪aR, oneR⟫_ℝ ≤ |⟪aR, oneR⟫_ℝ| := le_abs_self _
    _ ≤ ‖aR‖ * ‖oneR‖ := abs_real_inner_le_norm aR oneR
    _ = ‖v‖ := by rw [ha_norm, h1_norm, mul_one]

/-- By density of `E` and `K`, every real placement `(x, x+u, x+iHu)` has
zero triple product a.e. -/
theorem R_ext_triple_zero (hh : 1 < HeightParam.val) (i : Fin 3) (x u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ η ∂avoidMeasure ω₀,
      (R_ext ω₀ i x η).re * (R_ext ω₀ i (x + u) η).re *
        (R_ext ω₀ i (x + Complex.I * (HeightParam.val : ℂ) * u) η).re = 0 := by
  let μ := avoidMeasure ω₀
  let y := x + u
  let z := x + Complex.I * (HeightParam.val : ℂ) * u
  let P (η : AvoidSpace) : ℝ :=
    (R_ext ω₀ i x η).re * (R_ext ω₀ i y η).re * (R_ext ω₀ i z η).re
  have hP_nonneg : ∀ᵐ η ∂μ, 0 ≤ P η := by
    filter_upwards [R_ext_range ω₀ i x, R_ext_range ω₀ i y, R_ext_range ω₀ i z] with η hx hy hz
    exact mul_nonneg (mul_nonneg hx.2.1 hy.2.1) hz.2.1
  have hP_int : Integrable P μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (((Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable (R_ext ω₀ i x)).measurable).mul
        (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable (R_ext ω₀ i y)).measurable)).mul
        (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable (R_ext ω₀ i z)).measurable)).aestronglyMeasurable
    · filter_upwards [R_ext_range ω₀ i x, R_ext_range ω₀ i y, R_ext_range ω₀ i z] with η hx hy hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx.2.1 hy.2.1) hz.2.1)]
      calc
        (R_ext ω₀ i x η).re * (R_ext ω₀ i y η).re * (R_ext ω₀ i z η).re
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hx.2.2 hy.2.2 hy.2.1 zero_le_one)
              hz.2.2 hz.2.1 (by norm_num)
        _ = 1 := by norm_num
  apply (integral_eq_zero_iff_of_nonneg_ae hP_nonneg hP_int).mp
  obtain ⟨a, haE, ha_lim⟩ := Graham.Germs.dense_plane (Graham.Height.closed HeightParam.val) x
  obtain ⟨s, hsU, hs_lim⟩ := Graham.Germs.dense_units (Graham.Height.closed HeightParam.val) hu
  let an (n : ℕ) : E := ⟨a n, haE n⟩
  let sn (n : ℕ) : K := ⟨⟨s n, mem_sphere_zero_iff_norm.mpr (hsU n).2⟩, (hsU n).1⟩
  have h1_lim : Tendsto (fun n => ‖R_ext ω₀ i (an n : ℂ) - R_ext ω₀ i x‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (((R_ext_continuous ω₀ i).tendsto x).comp ha_lim))
  have h2_lim : Tendsto (fun n => ‖R_ext ω₀ i ((an n + kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i y‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ((an n + kCoeff (sn n) : E) : ℂ)) atTop (𝓝 y) := ha_lim.add hs_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (((R_ext_continuous ω₀ i).tendsto y).comp hlim))
  have h3_lim : Tendsto (fun n => ‖R_ext ω₀ i ((an n + zH * kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i z‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ((an n + zH * kCoeff (sn n) : E) : ℂ)) atTop (𝓝 z) := by
      have h := ha_lim.add ((tendsto_const_nhds (x := Complex.I * (HeightParam.val : ℂ))).mul hs_lim)
      refine h.congr fun n => ?_
      change a n + Complex.I * (HeightParam.val : ℂ) * s n =
        (an n : ℂ) + (zH : ℂ) * (kCoeff (sn n) : ℂ)
      rw [coe_zH]; rfl
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (((R_ext_continuous ω₀ i).tendsto z).comp hlim))
  have hmul_le : ∀ {d u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → d * u * v ≤ |d| := by
    intro d u v hu0 hu1 hv0 hv1
    have huv : 0 ≤ u * v ∧ u * v ≤ 1 := ⟨mul_nonneg hu0 hv0, by nlinarith⟩
    calc d * u * v = d * (u * v) := mul_assoc d u v
      _ ≤ |d| * (u * v) := mul_le_mul_of_nonneg_right (le_abs_self d) huv.1
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left huv.2 (abs_nonneg d)
      _ = |d| := mul_one _
  have hbound (n : ℕ) : ∫ η, P η ∂μ ≤
      ‖R_ext ω₀ i (an n : ℂ) - R_ext ω₀ i x‖ +
      ‖R_ext ω₀ i ((an n + kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i y‖ +
      ‖R_ext ω₀ i ((an n + zH * kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i z‖ := by
    let D1 := R_ext ω₀ i (an n : ℂ) - R_ext ω₀ i x
    let D2 := R_ext ω₀ i ((an n + kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i y
    let D3 := R_ext ω₀ i ((an n + zH * kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i z
    have hae_le : ∀ᵐ η ∂μ, P η ≤ ‖D1 η‖ + ‖D2 η‖ + ‖D3 η‖ := by
      filter_upwards [R_vec_triple_zero ω₀ hh (an n) (sn n) i,
        R_ext_range ω₀ i x, R_ext_range ω₀ i y, R_ext_range ω₀ i z,
        R_vec_range ω₀ (an n) i, R_vec_range ω₀ (an n + kCoeff (sn n)) i,
        R_vec_range ω₀ (an n + zH * kCoeff (sn n)) i,
        Lp.coeFn_sub (R_ext ω₀ i (an n : ℂ)) (R_ext ω₀ i x),
        Lp.coeFn_sub (R_ext ω₀ i ((an n + kCoeff (sn n) : E) : ℂ)) (R_ext ω₀ i y),
        Lp.coeFn_sub (R_ext ω₀ i ((an n + zH * kCoeff (sn n) : E) : ℂ)) (R_ext ω₀ i z)] with
          η h0 hx hy hz h1 h2 h3 s1 s2 s3
      have hD1 : D1 η = R_vec ω₀ (an n) i η - R_ext ω₀ i x η := by
        dsimp only [D1]; rw [s1, Pi.sub_apply, R_ext_eq]
      have hD2 : D2 η = R_vec ω₀ (an n + kCoeff (sn n)) i η - R_ext ω₀ i y η := by
        dsimp only [D2]; rw [s2, Pi.sub_apply, R_ext_eq]
      have hD3 : D3 η = R_vec ω₀ (an n + zH * kCoeff (sn n)) i η - R_ext ω₀ i z η := by
        dsimp only [D3]; rw [s3, Pi.sub_apply, R_ext_eq]
      set a₁ := (R_vec ω₀ (an n) i η).re
      set b₁ := (R_vec ω₀ (an n + kCoeff (sn n)) i η).re
      set c₁ := (R_vec ω₀ (an n + zH * kCoeff (sn n)) i η).re
      set a₀ := (R_ext ω₀ i x η).re
      set b₀ := (R_ext ω₀ i y η).re
      set c₀ := (R_ext ω₀ i z η).re
      have hd1 : |a₀ - a₁| ≤ ‖D1 η‖ := by
        rw [abs_sub_comm, hD1]; exact (Complex.sub_re _ _).symm ▸ Complex.abs_re_le_norm _
      have hd2 : |b₀ - b₁| ≤ ‖D2 η‖ := by
        rw [abs_sub_comm, hD2]; exact (Complex.sub_re _ _).symm ▸ Complex.abs_re_le_norm _
      have hd3 : |c₀ - c₁| ≤ ‖D3 η‖ := by
        rw [abs_sub_comm, hD3]; exact (Complex.sub_re _ _).symm ▸ Complex.abs_re_le_norm _
      have hdiff : P η = (a₀ - a₁) * b₀ * c₀ + (b₀ - b₁) * a₁ * c₀ + (c₀ - c₁) * a₁ * b₁ := by
        change a₀ * b₀ * c₀ = _; linarith [h0]
      have ht1 : (a₀ - a₁) * b₀ * c₀ ≤ |a₀ - a₁| := hmul_le hy.2.1 hy.2.2 hz.2.1 hz.2.2
      have ht2 : (b₀ - b₁) * a₁ * c₀ ≤ |b₀ - b₁| := hmul_le h1.2.1 h1.2.2 hz.2.1 hz.2.2
      have ht3 : (c₀ - c₁) * a₁ * b₁ ≤ |c₀ - c₁| := hmul_le h1.2.1 h1.2.2 h2.2.1 h2.2.2
      linarith
    have hi1 : Integrable (fun η => ‖D1 η‖) μ := ((Lp.memLp D1).integrable one_le_two).norm
    have hi2 : Integrable (fun η => ‖D2 η‖) μ := ((Lp.memLp D2).integrable one_le_two).norm
    have hi3 : Integrable (fun η => ‖D3 η‖) μ := ((Lp.memLp D3).integrable one_le_two).norm
    have hi12 : Integrable (fun η => ‖D1 η‖ + ‖D2 η‖) μ := hi1.add hi2
    calc
      ∫ η, P η ∂μ ≤ ∫ η, (‖D1 η‖ + ‖D2 η‖ + ‖D3 η‖) ∂μ :=
        integral_mono_ae hP_int (hi12.add hi3) hae_le
      _ = (∫ η, ‖D1 η‖ ∂μ) + (∫ η, ‖D2 η‖ ∂μ) + (∫ η, ‖D3 η‖ ∂μ) := by
        rw [integral_add hi12 hi3, integral_add hi1 hi2]
      _ ≤ ‖D1‖ + ‖D2‖ + ‖D3‖ := by
        gcongr <;> exact integral_norm_le_l2 μ _
  have hsum0 : Tendsto (fun n =>
      ‖R_ext ω₀ i (an n : ℂ) - R_ext ω₀ i x‖ +
      ‖R_ext ω₀ i ((an n + kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i y‖ +
      ‖R_ext ω₀ i ((an n + zH * kCoeff (sn n) : E) : ℂ) - R_ext ω₀ i z‖) atTop (𝓝 0) := by
    simpa using (h1_lim.add h2_lim).add h3_lim
  have hle0 : ∫ η, P η ∂μ ≤ 0 := ge_of_tendsto' hsum0 hbound
  have hge0 : 0 ≤ ∫ η, P η ∂μ := integral_nonneg_of_ae hP_nonneg
  linarith

/-- Extract a Borel colouring of `Plane ℝ` with zero Lebesgue measure of monochromatic
stereographic placements `(p, t)`. -/
theorem exists_borel_null_colouring (ω₀ : AvoidSpace) (hh : 1 < HeightParam.val) :
    ∃ b : Colouring ℝ, Measurable b ∧
      MeasureTheory.volume {q : Plane ℝ × ℝ | mono HeightParam.val b q.1 q.2} = 0 := by
  let μ := avoidMeasure ω₀
  have hex (i : Fin 3) := exists_measurable_field μ (R_ext ω₀ i) (R_ext_continuous ω₀ i)
  choose F hFm hFae using hex
  let F_re (i : Fin 3) (q : ℂ × AvoidSpace) : ℝ := (F i q).re
  have hF_re_m (i : Fin 3) : Measurable (F_re i) :=
    Complex.continuous_re.measurable.comp (hFm i)
  -- Measurable selection of a colour with positive weight
  let sel (q : ℂ × AvoidSpace) : Fin 3 :=
    if 0 < F_re 0 q then 0 else if 0 < F_re 1 q then 1 else 2
  have hsel_m : Measurable sel :=
    Measurable.ite (measurableSet_lt measurable_const (hF_re_m 0)) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const (hF_re_m 1)) measurable_const measurable_const)
  have hsel_pos (q : ℂ × AvoidSpace) (hsum : ∑ i : Fin 3, F_re i q = 1) :
      0 < F_re (sel q) q := by
    dsimp [sel]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · rw [Fin.sum_univ_three] at hsum
      linarith
  have hsum_ae (x : ℂ) : ∀ᵐ η ∂μ, ∑ i : Fin 3, F_re i (x, η) = 1 := by
    have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => R_ext ω₀ i x)
    rw [R_ext_sum] at hs
    filter_upwards [ae_all_iff.mpr fun i => hFae i x, hs, one_ae ω₀] with η hF hsum h1
    have hc : ∑ i : Fin 3, F i (x, η) = 1 := by
      simp_rw [hF]; exact hsum.symm.trans h1
    have hre := congrArg Complex.re hc
    simpa only [F_re, Complex.re_sum, Complex.one_re] using hre
  -- For every fixed `(p, t) : Plane ℝ × ℝ`, almost every `η` avoids `mono` at `(p, t)`
  have hpt_avoid (q : Plane ℝ × ℝ) :
      ∀ᵐ η ∂μ, ¬ mono HeightParam.val (fun p => sel (point p, η)) q.1 q.2 := by
    let x := point q.1
    let u := stereo q.2
    have hu : ‖u‖ = 1 := stereo_norm q.2
    have htriple : ∀ᵐ η ∂μ, ∀ i : Fin 3,
        F_re i (x, η) * F_re i (x + u, η) *
          F_re i (x + Complex.I * (HeightParam.val : ℂ) * u, η) = 0 := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [hFae i x, hFae i (x + u),
        hFae i (x + Complex.I * (HeightParam.val : ℂ) * u),
        R_ext_triple_zero ω₀ hh i x u hu] with η e1 e2 e3 ht
      simpa only [F_re, e1, e2, e3] using ht
    filter_upwards [hsum_ae x, hsum_ae (x + u),
      hsum_ae (x + Complex.I * (HeightParam.val : ℂ) * u), htriple] with η hs1 hs2 hs3 ht
    intro hmono
    have hmono' := (mono_comp_point_iff HeightParam.val (fun z => sel (z, η)) q.1 q.2).mp hmono
    obtain ⟨he1, he2⟩ := hmono'
    let c := sel (x, η)
    have hp1 : 0 < F_re c (x, η) := hsel_pos (x, η) hs1
    have hp2 : 0 < F_re c (x + u, η) := by
      have := hsel_pos (x + u, η) hs2
      rwa [← he1] at this
    have hp3 : 0 < F_re c (x + Complex.I * (HeightParam.val : ℂ) * u, η) := by
      have := hsel_pos (x + Complex.I * (HeightParam.val : ℂ) * u, η) hs3
      rwa [← he2] at this
    exact (mul_pos (mul_pos hp1 hp2) hp3).ne' (ht c)
  -- Measurability of the bad set in `(Plane ℝ × ℝ) × AvoidSpace` for Fubini
  have hpoint_m : Measurable point := by
    have heq : point = fun p : Plane ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [point]
    rw [heq]
    exact ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
  have hm1 : Measurable (fun r : (Plane ℝ × ℝ) × AvoidSpace => sel (point r.1.1, r.2)) :=
    hsel_m.comp ((hpoint_m.comp measurable_fst.fst).prodMk measurable_snd)
  have hm2 : Measurable (fun r : (Plane ℝ × ℝ) × AvoidSpace =>
      sel (point r.1.1 + stereo r.1.2, r.2)) :=
    hsel_m.comp (((hpoint_m.comp measurable_fst.fst).add
      (continuous_stereo.measurable.comp measurable_fst.snd)).prodMk measurable_snd)
  have hm3 : Measurable (fun r : (Plane ℝ × ℝ) × AvoidSpace =>
      sel (point r.1.1 + Complex.I * (HeightParam.val : ℂ) * stereo r.1.2, r.2)) :=
    hsel_m.comp (((hpoint_m.comp measurable_fst.fst).add
      (measurable_const.mul (continuous_stereo.measurable.comp measurable_fst.snd))).prodMk measurable_snd)
  let bad : Set ((Plane ℝ × ℝ) × AvoidSpace) :=
    {r | mono HeightParam.val (fun p => sel (point p, r.2)) r.1.1 r.1.2}
  have hbad_eq : bad = {r | sel (point r.1.1, r.2) = sel (point r.1.1 + stereo r.1.2, r.2)} ∩
      {r | sel (point r.1.1, r.2) = sel (point r.1.1 + Complex.I * (HeightParam.val : ℂ) * stereo r.1.2, r.2)} := by
    ext r
    exact mono_comp_point_iff HeightParam.val (fun z => sel (z, r.2)) r.1.1 r.1.2
  have hbad_m : MeasurableSet bad := by
    rw [hbad_eq]
    exact (measurableSet_eq_fun hm1 hm2).inter (measurableSet_eq_fun hm1 hm3)
  have hcomm : ∀ᵐ η ∂μ, ∀ᵐ q ∂(MeasureTheory.volume : Measure (Plane ℝ × ℝ)),
      ¬ mono HeightParam.val (fun p => sel (point p, η)) q.1 q.2 :=
    (Measure.ae_ae_comm (μ := (MeasureTheory.volume : Measure (Plane ℝ × ℝ))) (ν := μ)
      hbad_m.compl).mp (.of_forall hpt_avoid)
  obtain ⟨η, hη⟩ := hcomm.exists
  refine ⟨fun p => sel (point p, η),
    hsel_m.comp (hpoint_m.prodMk measurable_const), ?_⟩
  rw [ae_iff] at hη
  simpa only [not_not] using hη

end RoundedField

/-- Discharges the second field `Inputs.transfer` of `Graham.Inputs ℝ` (Appendices C–E). -/
theorem transfer_real :
    ∀ h : ℝ, 1 < h → ∀ c : Colouring ℝ, avoids h c →
      ∃ b : Colouring ℝ, regular b ∧ Null (mono h b) := by
  intro h hh c hc
  let _ : HeightParam := ⟨h⟩
  let ω₀ : AvoidSpace := ofColouring hc
  obtain ⟨b, hb_meas, hb_vol⟩ := exists_borel_null_colouring ω₀ hh
  exact ⟨b, (MeasureBridge.regular_iff_measurable b).mpr hb_meas,
    (MeasureBridge.null_iff_volume_eq_zero (mono h b)).mpr hb_vol⟩

/-- Convenience constructor supplying the discharged `Inputs.transfer` field of `Graham.Inputs ℝ`. -/
theorem inputsOfMeasurable
    (hm : ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      ∀ b : Colouring ℝ, regular b → ¬ Null (mono h b)) : Inputs ℝ where
  measurable := hm
  transfer := transfer_real

#print axioms OAI.PlaneFiveColor.Spectral.wild_fourier
#print axioms OAI.PlaneFiveColor.Spectral.residual_fourier
#print axioms rounded_avoid_ae
#print axioms R_vec_zero_mem_space
#print axioms R_ext_triple_zero
#print axioms exists_borel_null_colouring
#print axioms transfer_real
#print axioms inputsOfMeasurable

end Graham.Transfer.RealTransfer
