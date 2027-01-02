import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Flight.Dyadic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Summable upper rates on a bounded range of dyadic shells

Each shell costs at most a constant times v^(-.03). A geometric sum
absorbs the number of shells between the base and v times the base. -/

noncomputable section
namespace SixSeven.Flight
open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [MeasureSpace X] {F G : ℝ → X → ℝ≥0∞}

def SmallRate (F : ℝ → X → ℝ≥0∞) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ v in atTop, Measurable (F v) ∧
    (∫⁻ z, F v z) ≤ ENNReal.ofReal (A * v^(-0.02:ℝ))

lemma SmallRate.add (hf : SmallRate F) (hg : SmallRate G) :
    SmallRate (fun v z => F v z + G v z) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 0] with v hf hg hv
  refine ⟨hf.1.add hg.1,?_⟩
  rw [lintegral_add_left hf.1,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hf.2 hg.2

lemma small_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → X → ℝ≥0∞}
    (h : ∀ i, SmallRate (f i)) : SmallRate (fun v z => ∑ i, f i v z) := by
  unfold SmallRate at h
  choose A ha hf using h
  refine ⟨∑ i, A i, Finset.sum_nonneg fun i _ => ha i,?_⟩
  filter_upwards [eventually_all.mpr hf,eventually_gt_atTop 0] with v h hv
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).1),?_⟩
  rw [lintegral_finsetSum _ (fun i _ => (h i).1),Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (by positivity))]
  exact Finset.sum_le_sum fun i _ => (h i).2

def tagged (S : Set X) (r : ℝ) := S.indicator (fun _ => ENNReal.ofReal r)

lemma tagged_cost {S : Set X} {r c : ℝ} (hs : MeasurableSet S) (hr : 0 ≤ r)
    (hc : volume S ≤ ENNReal.ofReal c) :
    (∫⁻ z, tagged S r z) ≤ ENNReal.ofReal (r*c) := by
  rw [tagged,lintegral_indicator hs,setLIntegral_const,ENNReal.ofReal_mul hr]
  exact mul_le_mul_right hc _

def bins (b : ℝ → ℝ) (L : ℝ → ℝ) (f : ℝ → ℝ → X → ℝ≥0∞) (v : ℝ) (z : X) :=
  ∑' j : ℕ, if scale (b v) j ≤ L v then f v (scale (b v) j) z else 0

omit [MeasureSpace X] in
lemma bins_le {b L : ℝ → ℝ} {f : ℝ → ℝ → X → ℝ≥0∞} {v Q : ℝ}
    {z : X} {r : ℝ≥0∞} (hb : 0 < b v) (hq : b v ≤ Q) (hl : Q ≤ L v)
    (h : ∀ U, b v ≤ U → U ≤ Q → Q < 2*U → r ≤ f v U z) :
    r ≤ bins b L f v z := by
  obtain ⟨j,⟨hj,hj'⟩,_⟩ := existsUnique_scale hb hq
  unfold bins
  refine le_trans ?_ (ENNReal.le_tsum j)
  rw [ite_eq_left (hj.trans hl)]
  exact h _ (le_scale hb.le j) hj hj'

lemma small_bins {b L : ℝ → ℝ} {f : ℝ → ℝ → X → ℝ≥0∞} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ᶠ v in atTop, 0 < b v ∧ L v ≤ v*b v ∧
      ∀ U, b v ≤ U → U ≤ L v → Measurable (f v U) ∧
        (∫⁻ z, f v U z) ≤ ENNReal.ofReal (A * v^(-0.03:ℝ))) :
    SmallRate (bins b L f) := by
  let r : ℝ := -0.01
  have hr : r < 0 := by norm_num [r]
  have hr' := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr
  have hp : 0 < (1-(2:ℝ)^r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr')
  refine ⟨(1-(2:ℝ)^r)⁻¹*A,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with v hv hv'
  obtain ⟨hb,hl,hf⟩ := hv
  have hv₀ := zero_lt_one.trans_le hv'
  let g (j : ℕ) := if scale (b v) j ≤ L v then f v (scale (b v) j) else (0 : X → ℝ≥0∞)
  have hg (j : ℕ) : Measurable (g j) := by
    unfold g
    split
    · next h => exact (hf _ (le_scale hb.le j) h).1
    exact measurable_zero
  have he : bins b L f v = fun z => ∑' j, g j z := by
    ext z
    simp [bins,g,ite_apply]
  rw [he]
  refine ⟨Measurable.tsum hg,?_⟩
  let C := A * v^(-0.02:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  have H := hasSum_scale zero_lt_one hr C
  rw [lintegral_tsum (fun j => (hg j).aemeasurable),mul_assoc,
    show (1-(2:ℝ)^r)⁻¹*(A*v^(-0.02:ℝ)) = (1-(2:ℝ)^r)⁻¹*(C*(1:ℝ)^r) by simp [C],
    ← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg hc (Real.rpow_nonneg (scale_pos zero_lt_one j).le _)) H.summable]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold g
  split
  · next h =>
    refine (hf _ (le_scale hb.le j) h).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : scale 1 j ≤ v := by
      simpa [scale] using le_of_mul_le_mul_right (h.trans hl) hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (scale_pos zero_lt_one j) he hr.le) hc)
    unfold C r
    rw [mul_assoc,← Real.rpow_add hv₀]
    norm_num
  simp

end SixSeven.Flight
