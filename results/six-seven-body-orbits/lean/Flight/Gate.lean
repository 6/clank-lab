import Flight.Packet

/-! # Price of one cone and its sheared outer sections -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} {v z w : ℝ} {b : PairMass}

def gate (b : PairMass) (n : ℕ) (w v z : ℝ) : Set (Space × Space) :=
  {r | 10240*b.total ≤ ‖r.1‖ * w^2 ∧ r.2 ∈ cone b r.1 w ∧
    (r.1,scatter b r) ∈ tube n v z}

lemma measurable_gate (b : PairMass) (n : ℕ) (w v z : ℝ) : MeasurableSet (gate b n w v z) := by
  simp only [gate,cone,ofPred_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (((measurableSet_le measurable_const (by unfold initialU; fun_prop)).inter
      (measurableSet_le (by unfold initialU; fun_prop) (by unfold initialU; fun_prop))).inter
      ((measurable_fst.prodMk (measurable_scatter b)) (measurable_tube n v z)))

lemma gate_average (hα : α = 1) (hw : 0 < w) (hv : 0 < v)
    {g : Space → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, (gate b n w v z).indicator (g ∘ scatter b) r) ≤
      (2:ℝ≥0∞)^Setting.d * (ENNReal.ofReal (tubeCost n v z) * ∫⁻ p, g p) := by
  let G := (tube n v z).indicator (g ∘ Prod.snd)
  have hG : Measurable G := (hg.comp measurable_snd).indicator (measurable_tube _ _ _)
  refine le_trans ?_ (mul_le_mul_right (tube_average hv z n hg) _)
  rw [Measure.volume_eq_prod,lintegral_prod _ ((hg.comp (measurable_scatter b)).indicator
    (measurable_gate _ _ _ _ _)).aemeasurable,lintegral_prod _ hG.aemeasurable,
    ←lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y => ?_
  by_cases hy : 10240*b.total ≤ ‖y‖ * w^2
  · have h := scatter_integral hα hw hy (hG.comp (measurable_prodMk_left (x := y)))
    rw [finrank_space] at h
    refine le_trans ?_ h
    have hc : MeasurableSet (cone b y w) := by
      simp only [cone,initialU,ofPred_and]
      exact (measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))
    rw [←lintegral_indicator hc]
    refine lintegral_mono fun p => ?_
    by_cases he : (y,p) ∈ gate b n w v z
    · rw [indicator_of_mem he,indicator_of_mem he.2.1]
      exact le_of_eq (indicator_of_mem he.2.2 (g ∘ Prod.snd)).symm
    · rw [indicator_of_notMem he]; exact bot_le
  · have he (p : Space) : (y,p) ∉ gate b n w v z := fun h => hy h.1
    simp only [indicator_of_notMem (he _),lintegral_zero,zero_le]

variable {ι : Type} [Fintype ι]

abbrev Packet (ι : Type) [Fintype ι] := (Space × Space) × FullPhase ι

def shiftMap (b : PairMass) (r : Packet ι) : FullPhase ι × Space :=
  (shear (b.μ * along r.1.1 (scatter b r.1)) r.2,scatter b r.1)

lemma measurable_shift_pair {t : Space × Space → ℝ} {f : Space × Space → Space}
    (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun r : Packet ι => (shear (t r.1) r.2, f r.1)) := by
  unfold shear
  exact ((measurable_snd.fst.sub ((ht.comp measurable_fst).smul measurable_snd.snd)).prodMk measurable_snd.snd).prodMk (hf.comp measurable_fst)

lemma measurable_shift_fun {g : Space → Space → ℝ} (hg : Measurable (fun r : Space × Space => g r.1 r.2)) (μ : ℝ) {f : Space × Space → Space} (hf : Measurable f) :
    Measurable (fun r : Packet ι => (shear (μ * g r.1.1 (f r.1)) r.2, f r.1)) := by
  have ht : Measurable (fun r : Space × Space => μ * g r.1 (f r)) :=
    measurable_const.mul (hg.comp (measurable_fst.prodMk hf))
  exact measurable_shift_pair ht hf

lemma measurable_shiftMap (b : PairMass) : Measurable (shiftMap (ι := ι) b) :=
  measurable_shift_fun (g := along) along_measurable b.μ (measurable_scatter b)

def payload (b : PairMass) (n : ℕ) (w v z : ℝ) (A : Set (FullPhase ι × Space)) :
    Set (Packet ι) :=
  (Prod.fst ⁻¹' gate b n w v z) ∩ (shiftMap b ⁻¹' A)

lemma measurable_payload {A : Set (FullPhase ι × Space)} (ha : MeasurableSet A) :
    MeasurableSet (payload b n w v z A) :=
  (measurable_fst (measurable_gate _ _ _ _ _)).inter (measurable_shiftMap _ ha)

theorem payload_volume (hα : α = 1) (hw : 0 < w) (hv : 0 < v)
    {A : Set (FullPhase ι × Space)} (ha : MeasurableSet A) :
    volume (payload b n w v z A) ≤
      (2:ℝ≥0∞)^Setting.d * (ENNReal.ofReal (tubeCost n v z) * volume A) := by
  let g := fun p => volume ((fun x => (x,p)) ⁻¹' A)
  have hg : Measurable g := measurable_measure_prodMk_right ha
  rw [Measure.volume_eq_prod,Measure.prod_apply (measurable_payload ha),
    Measure.volume_eq_prod (α := FullPhase ι),Measure.prod_apply_symm ha]
  refine le_trans ?_ (gate_average (b := b) hα hw hv hg)
  refine lintegral_mono fun r => ?_
  by_cases he : r ∈ gate b n w v z
  · rw [indicator_of_mem he]
    let t := b.μ * along r.1 (scatter b r)
    have eq : Prod.mk r ⁻¹' payload b n w v z A =
        shear t ⁻¹' ((fun x => (x,scatter b r)) ⁻¹' A) := by
      ext x
      simp only [payload,mem_preimage,mem_inter_iff,shiftMap,he,true_and,t]
    rw [eq]
    exact ((shear_preserving t).measure_preimage (measurable_prodMk_right ha).nullMeasurableSet).le
  · have eq : Prod.mk r ⁻¹' payload b n w v z A = ∅ :=
      eq_empty_of_forall_notMem fun _ h => he h.1
    rw [eq,measure_empty]
    exact bot_le

end SixSeven.Flight.Twin
