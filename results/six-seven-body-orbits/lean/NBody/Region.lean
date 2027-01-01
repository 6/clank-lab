import NBody.Chart
import NBody.Outer

/-!
# The phase space regions of the count, and their volumes

`Model` lists the coordinates of a state: the further pairs, the center of mass, the outer vectors
with the gap last, and the distinguished pair.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter Module
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

abbrev PairPhase := Space × Space

instance pairHaar : Measure.IsAddHaarMeasure (volume : Measure PairPhase) := by
  change Measure.IsAddHaarMeasure ((volume : Measure Space).prod (volume : Measure Space))
  infer_instance

instance pairsHaar {κ : Type} [Fintype κ] :
    Measure.IsAddHaarMeasure (volume : Measure (κ → PairPhase)) := by
  change Measure.IsAddHaarMeasure (Measure.pi fun _ : κ => (volume : Measure PairPhase))
  infer_instance

instance prodHaar {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasureSpace A] [BorelSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasureSpace B] [BorelSpace B]
    [Measure.IsAddHaarMeasure (volume : Measure A)]
    [Measure.IsAddHaarMeasure (volume : Measure B)] :
    Measure.IsAddHaarMeasure (volume : Measure (A × B)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure A).prod (volume : Measure B))
  infer_instance

namespace Matching
variable {ι : Type} [Fintype ι] (μ : Matching ι) {m : ι → ℝ}

abbrev Rest := (μ.F → PairPhase) × PairPhase × (Fin (μ.rest+1) → PairPhase)
abbrev Model := μ.Rest × PairPhase

/-- Position and velocity along one basis vector. -/
def pr (hm : ∀ i, 0 < m i) (z : FullPhase ι) (s : μ.Full) : PairPhase :=
  (μ.comp hm z.1 s, μ.comp hm z.2 s)

lemma comp_add (hm : ∀ i, 0 < m i) (q u : Config ι) (s : μ.Full) :
    μ.comp hm (q+u) s = μ.comp hm q s + μ.comp hm u s := by
  simp [comp, smul_add, Finset.sum_add_distrib]

lemma comp_smul (hm : ∀ i, 0 < m i) (c : ℝ) (q : Config ι) (s : μ.Full) :
    μ.comp hm (c•q) s = c • μ.comp hm q s := by
  simp only [comp, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

/-- The linear change of variables. -/
def chartMap (hm : ∀ i, 0 < m i) : FullPhase ι →ₗ[ℝ] μ.Model where
  toFun z := ((fun f => μ.pr hm z (.inl (.inl f)), μ.pr hm z (.inl (.inr ())),
    fun r => μ.pr hm z (.inr (.inl r))), μ.pr hm z (.inr (.inr ())))
  map_add' x y := by
    simp only [pr, Prod.fst_add, Prod.snd_add, comp_add]
    rfl
  map_smul' c x := by
    simp only [pr, Prod.smul_fst, Prod.smul_snd, comp_smul]
    rfl

lemma config_zero (hm : ∀ i, 0 < m i) {q : Config ι} (h : ∀ s, μ.comp hm q s = 0) : q = 0 := by
  have he := μ.comp_norm hm q
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at he
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hm a).le (sq_nonneg ‖q a‖))).mp he.symm
  funext a
  have := h' a (Finset.mem_univ a)
  simpa [(hm a).ne'] using this

lemma chartMap_injective (hm : ∀ i, 0 < m i) : Function.Injective (μ.chartMap hm) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  simp only [chartMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, pr] at hz
  obtain ⟨⟨h₁,⟨h₂,h₂'⟩,h₃⟩,h₄,h₄'⟩ := hz
  have hs (s : μ.Full) : μ.comp hm z.1 s = 0 ∧ μ.comp hm z.2 s = 0 := by
    rcases s with (f | _) | (r | _)
    · exact Prod.mk_eq_zero.mp (congrFun h₁ f)
    · exact ⟨h₂,h₂'⟩
    · exact Prod.mk_eq_zero.mp (congrFun h₃ r)
    · exact ⟨h₄,h₄'⟩
  exact Prod.ext (μ.config_zero hm fun s => (hs s).1) (μ.config_zero hm fun s => (hs s).2)

lemma finrank_model (hm : ∀ i, 0 < m i) : finrank ℝ (FullPhase ι) = finrank ℝ μ.Model := by
  have h := μ.card_le hm
  have he (n : ℕ) : finrank ℝ (((μ.F → PairPhase) × PairPhase × (Fin (n+1) → PairPhase)) ×
      PairPhase) = (μ.F.card + n + 3) * (2*δ) := by
    simp only [finrank_prod, finrank_pi_fintype, finrank_euclideanSpace, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    ring
  rw [he μ.rest]
  simp only [finrank_prod, finrank_pi_fintype, finrank_euclideanSpace, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [show μ.F.card + μ.rest + 3 = Fintype.card ι by unfold rest; omega]
  ring

/-- The coordinates of a state. -/
def chart (hm : ∀ i, 0 < m i) : FullPhase ι ≃ₗ[ℝ] μ.Model :=
  (μ.chartMap hm).linearEquivOfInjective (μ.chartMap_injective hm) (μ.finrank_model hm)

lemma chart_apply (hm : ∀ i, 0 < m i) (z : FullPhase ι) :
    μ.chart hm z = ((fun f => μ.pr hm z (.inl (.inl f)), μ.pr hm z (.inl (.inr ())),
      fun r => μ.pr hm z (.inr (.inl r))), μ.pr hm z (.inr (.inr ()))) := rfl

/-- Changing variables multiplies integrals by a fixed finite factor. -/
lemma chart_integral (hm : ∀ i, 0 < m i) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ g : μ.Model → ℝ≥0∞, Measurable g → ∫⁻ z, g (μ.chart hm z) = c * ∫⁻ w, g w := by
  let L := μ.chart hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure μ.Model) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c, ENNReal.coe_ne_top, fun g hg => ?_⟩
  rw [← lintegral_map hg hL, hc, ENNReal.smul_def, lintegral_smul_measure]
  simp

/-- The square norms of the velocity coordinates other than the distinguished one. -/
def restSq (w : μ.Rest) : ℝ := ∑ f, ‖(w.1 f).2‖^2 + ‖w.2.1.2‖^2 + ∑ r, ‖(w.2.2 r).2‖^2

lemma kinetic_chart (hm : ∀ i, 0 < m i) (z : FullPhase ι) :
    2 * kinetic m z.2 = μ.restSq (μ.chart hm z).1 + ‖(μ.chart hm z).2.2‖^2 := by
  have h := μ.comp_norm hm z.2
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at h
  rw [kinetic, Finset.mul_sum]
  simp only [chart_apply, restSq, pr]
  have he : ∑ a, 2 * (m a/2 * ‖z.2 a‖^2) = ∑ a, m a * ‖z.2 a‖^2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [he, ← h]
  simp only [PUnit.default_eq_unit]
  ring

/-- The configuration depends only on the position coordinates. -/
lemma config_chart (hm : ∀ i, 0 < m i) (w : μ.Rest) (x p p' : Space) :
    ((μ.chart hm).symm (w,(x,p))).1 = ((μ.chart hm).symm (w,(x,p'))).1 := by
  rw [← sub_eq_zero, ← Prod.fst_sub, ← map_sub]
  set z := (μ.chart hm).symm ((w,(x,p)) - (w,(x,p')))
  have h : μ.chart hm z = (w,(x,p)) - (w,(x,p')) := (μ.chart hm).apply_symm_apply _
  simp only [Prod.mk_sub_mk, sub_self] at h
  rw [chart_apply] at h
  simp only [pr, Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,-⟩ := h
  have h₃ := congrArg Prod.fst h₁
  have h₄ := congrArg (fun y => y.2.1.1) h₁
  have h₅ := congrArg (fun y => y.2.2) h₁
  refine μ.config_zero hm fun s => ?_
  rcases s with (f | _) | (r | _)
  · exact congrArg Prod.fst (congrFun h₃ f)
  · exact h₄
  · exact congrArg Prod.fst (congrFun h₅ r)
  · exact h₂

/-- The total energy in the coordinates. -/
def chartEnergy (hm : ∀ i, 0 < m i) (w : μ.Model) : ℝ :=
  totalEnergy m ((μ.chart hm).symm w).1 ((μ.chart hm).symm w).2

lemma chartEnergy_split (hm : ∀ i, 0 < m i) (w : μ.Rest) (x p : Space) :
    μ.chartEnergy hm (w,(x,p)) = ‖p‖^2/2 + μ.chartEnergy hm (w,(x,0)) := by
  have h₁ := μ.kinetic_chart hm ((μ.chart hm).symm (w,(x,p)))
  have h₂ := μ.kinetic_chart hm ((μ.chart hm).symm (w,(x,0)))
  simp only [LinearEquiv.apply_symm_apply, norm_zero] at h₁ h₂
  simp only [chartEnergy, totalEnergy, μ.config_chart hm w x p 0]
  linarith

lemma measurable_newton : Measurable newton := by
  unfold newton
  fun_prop

lemma measurable_totalEnergy (m : ι → ℝ) :
    Measurable fun z : FullPhase ι => totalEnergy m z.1 z.2 := by
  unfold totalEnergy kinetic potential
  refine Measurable.add (by fun_prop) (Measurable.div_const ?_ _)
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact measurable_const.mul (measurable_newton.comp (by fun_prop))

lemma measurable_chartEnergy (hm : ∀ i, 0 < m i) : Measurable (μ.chartEnergy hm) :=
  (measurable_totalEnergy m).comp (μ.chart hm).symm.toContinuousLinearEquiv.continuous.measurable

/-- The internal states allowed for a further pair: close, with binding energy `O(v²)`. -/
def pairSet (m : ι → ℝ) (K v : ℝ) (f : ι × ι) : Set PairPhase :=
  {z | ‖z.1‖ ≤ K * len v ∧ ‖z.2‖ ≤ K * ‖z.1‖ ^ (-(α/2)) ∧
    |‖z.2‖^2/2 + m f.1 * m f.2 *
      newton ((1 / √(m f.1 * m f.2 / (m f.1 + m f.2))) • z.1)| ≤ K * v^2}

lemma measurable_pairSet (m : ι → ℝ) (K v : ℝ) (f : ι × ι) : MeasurableSet (pairSet m K v f) := by
  have h := (measurable_newton.comp
    (measurable_fst.const_smul (1 / √(m f.1 * m f.2 / (m f.1 + m f.2))) :
      Measurable fun z : PairPhase => (1 / √(m f.1 * m f.2 / (m f.1 + m f.2))) • z.1))
  simp only [pairSet, ofPred_and]
  refine (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le ?_ measurable_const))
  have h' : Measurable fun z : PairPhase => ‖z.2‖^2/2 + m f.1 * m f.2 *
      newton ((1 / √(m f.1 * m f.2 / (m f.1 + m f.2))) • z.1) :=
    (by fun_prop : Measurable fun z : PairPhase => ‖z.2‖^2/2).add (measurable_const.mul h)
  exact continuous_abs.measurable.comp h'

/-- The weight `1 + |p'|/v` of one pair. -/
def pairGain (v : ℝ) (z : PairPhase) : ℝ≥0∞ := ENNReal.ofReal (1 + 1/v * ‖z.2‖)

lemma measurable_pairGain (v : ℝ) : Measurable (pairGain v) := by
  unfold pairGain
  fun_prop

/-- The weighted volume of a further pair is bounded uniformly in `v ≥ 1`. -/
lemma pairSet_integral (m : ι → ℝ) {K : ℝ} (hK : 1 ≤ K) (f : ι × ι) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v : ℝ, 1 ≤ v → ∫⁻ z, (pairSet m K v f).indicator (pairGain v) z ≤ ENNReal.ofReal C := by
  have hc := windowConst_nonneg
  have hK0 : 0 ≤ K := by linarith
  refine ⟨windowConst * K^(δ-2) * (4*K) *
    (K ^ ((δ:ℝ) - α*(δ-2)/2) + K * K ^ ((δ:ℝ) - α*(δ-1)/2)), by positivity, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have hl := len_pos hv0
  have hl1 : len v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv
    (by have := α_pos; rw [neg_nonpos]; positivity)
  rw [lintegral_indicator (measurable_pairSet m K v f)]
  refine (pair_window (ρ := K * len v) (b := K) (w := 4*K*v^2) (κ := 1/v) (by positivity) hK0
    (by positivity) (by positivity) (measurable_pairSet m K v f)
    (fun x => 2*(-(K*v^2) - m f.1 * m f.2 *
      newton ((1 / √(m f.1 * m f.2 / (m f.1 + m f.2))) • x))) ?_).trans ?_
  · rintro x p ⟨h₁,h₂,h₃⟩
    have h := abs_le.mp h₃
    dsimp only at h
    exact ⟨h₁,h₂,by linarith,by linarith⟩
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 ≤ (δ:ℝ) - α*δ/2 := by
    have : (0:ℝ) ≤ δ := by positivity
    nlinarith [α_lt]
  have e₁ : v^2 * len v ^ ((δ:ℝ) - α*(δ-2)/2) ≤ 1 := by
    rw [← len_rpow hv0, ← Real.rpow_add hl]
    refine Real.rpow_le_one hl.le hl1 ?_
    linarith
  have hv1 : v = len v ^ (-(α/2)) := by
    rw [len, ← Real.rpow_mul hv0.le]
    have := α_pos.ne'
    rw [show -(2/α) * -(α/2) = 1 by field_simp, Real.rpow_one]
  have e₂ : v * len v ^ ((δ:ℝ) - α*(δ-1)/2) ≤ 1 := by
    nth_rw 1 [hv1]
    rw [← Real.rpow_add hl]
    refine Real.rpow_le_one hl.le hl1 ?_
    linarith
  rw [Real.mul_rpow hK0 hl.le, Real.mul_rpow hK0 hl.le]
  calc
    _ = windowConst * K^(δ-2) * (4*K) * (K ^ ((δ:ℝ) - α*(δ-2)/2) *
        (v^2 * len v ^ ((δ:ℝ) - α*(δ-2)/2)) + K * K ^ ((δ:ℝ) - α*(δ-1)/2) *
        (v * len v ^ ((δ:ℝ) - α*(δ-1)/2))) := by
      field_simp
    _ ≤ windowConst * K^(δ-2) * (4*K) * (K ^ ((δ:ℝ) - α*(δ-2)/2) * 1 +
        K * K ^ ((δ:ℝ) - α*(δ-1)/2) * 1) := by gcongr
    _ = _ := by ring

/-- The conditions on all coordinates except the distinguished pair. -/
def restSet (m : ι → ℝ) (K v D : ℝ) : Set μ.Rest :=
  {w | (∀ f : μ.F, w.1 f ∈ pairSet m K v f) ∧ (‖w.2.1.1‖ ≤ K ∧ ‖w.2.1.2‖ ≤ K) ∧
    w.2.2 ∈ outerSet μ.rest (K*v) (K*v) D K}

/-- The region attached to a matching, a speed `v`, a distance `ρ` for the distinguished pair
and a distance `D` for the gap. -/
def region (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) : Set μ.Model :=
  {w | w.1 ∈ μ.restSet m K v D ∧ ‖w.2.1‖ ≤ ρ ∧ ‖w.2.2‖ ≤ K * ‖w.2.1‖ ^ (-(α/2)) ∧
    |μ.chartEnergy hm w| ≤ K}

/-- The product of the weights of the further pairs. -/
def gain (v : ℝ) (w : μ.Rest) : ℝ≥0∞ := ∏ f, pairGain v (w.1 f)

lemma measurable_gain (v : ℝ) : Measurable (μ.gain v) :=
  Finset.measurable_fun_prod _ fun f _ => (measurable_pairGain v).comp (by fun_prop)

lemma measurable_restSet (m : ι → ℝ) (K v D : ℝ) : MeasurableSet (μ.restSet m K v D) := by
  simp only [restSet, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun f =>
    (measurable_pairSet m K v f).preimage (by fun_prop)) (MeasurableSet.inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)) ?_)
  exact (isClosed_outerSet _ _ _ _ _).measurableSet.preimage (by fun_prop)

lemma measurable_region (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) :
    MeasurableSet (μ.region hm K v ρ D) := by
  simp only [region, ofPred_and]
  exact ((μ.measurable_restSet m K v D).preimage measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (continuous_abs.measurable.comp (μ.measurable_chartEnergy hm)) measurable_const)))

end Matching

end NBody
