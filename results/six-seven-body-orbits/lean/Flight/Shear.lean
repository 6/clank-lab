import Common.Basic
import NBody.Splitting
import Flight.ShearPowers

/-!
# Change of outer positions at fixed longitudinal coordinate

The O wedge and velocity tests survive unchanged. The short O distance
test is used with the enlarged radius. For an F edge we retain the
transverse error in the exact vector identity.
-/

noncomputable section
namespace SixSeven.Flight
open NBody MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable [Setting] {ι : Type*} [Fintype ι]

def shear (b : ℝ) (z : FullPhase ι) : FullPhase ι := (z.1 - b • z.2, z.2)

theorem shear_preserving (b : ℝ) : MeasurePreserving (shear (ι := ι) b) := by
  have h : shear (ι := ι) b = Splitting.drift (-b) := by
    funext z
    simp [shear, Splitting.drift, sub_eq_add_neg, add_comm]
  rw [h]
  exact Splitting.drift_preserving _

theorem shear_with_parameter {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)]
    {b : X → ℝ} (hb : Measurable b) :
    MeasurePreserving (fun z : X × FullPhase ι => (z.1, shear (b z.1) z.2)) := by
  let : SFinite (volume : Measure (FullPhase ι)) := by
    change SFinite ((volume : Measure (Config ι)).prod (volume : Measure (Config ι)))
    exact Measure.prod.instSFinite (μ := (volume : Measure (Config ι))) (ν := (volume : Measure (Config ι)))
  refine (MeasurePreserving.id (volume : Measure X)).skew_product (μc := (volume : Measure (FullPhase ι))) (μd := volume) (g := fun x => shear (b x)) ?_ ?_
  · unfold Function.uncurry shear
    fun_prop
  exact Eventually.of_forall fun _ => (shear_preserving _).map_eq

lemma shear_wedge (x u a c : Space) (b : ℝ) :
    wedge (x - b • u) u a c = wedge x u a c := by
  simp only [wedge, inner_sub_left, real_inner_smul_left]
  ring

lemma shear_spin (m : ι → ℝ) (z : FullPhase ι) (b : ℝ) :
    totalSpin m (shear b z).1 (shear b z).2 = totalSpin m z.1 z.2 := by
  funext a c
  simp only [totalSpin, shear, Pi.sub_apply, Pi.smul_apply, shear_wedge]

omit [Fintype ι] in
lemma shear_edge (z : FullPhase ι) (i j : ι) (b : ℝ) :
    (shear b z).1 j - (shear b z).1 i = z.1 j - z.1 i - b • (z.2 j - z.2 i) := by
  simp only [shear, Pi.sub_apply, Pi.smul_apply]
  module

lemma slow_edge {x u : Space} {v b : ℝ} (hv : 1 ≤ v)
    (hx : ‖x‖ ≤ v ^ (0.42 : ℝ)) (hu : ‖u‖ ≤ speedCut v) (hb : |b| * speedCut v ≤ 1) :
    ‖x - b • u‖ ≤ 2 * v ^ (0.42 : ℝ) ∧ ‖u‖ ≤ speedCut v := by
  refine ⟨(norm_sub_le _ _).trans ?_, hu⟩
  rw [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg b),
    Real.one_le_rpow hv (by norm_num : (0:ℝ) ≤ 0.42)]

omit [Setting] in
lemma shear_small (n : ℕ) (K : ℝ) :
    ∀ᶠ v in atTop, ∀ w : ℝ, speedCut v ≤ w → K * s n v * v / w ≤ 1 := by
  have ha : 0 < a n + 0.40 - 1 := by unfold a; split <;> norm_num
  have ht := (tendsto_rpow_neg_atTop ha).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with v h hv w hw
  have hp : 0 < speedCut v := Real.rpow_pos_of_pos hv _
  have he : K * s n v * v / speedCut v = K * v ^ (-(a n + 0.40 - 1)) := by
    unfold s speedCut
    rw [mul_assoc, mul_div_assoc, ← Real.rpow_add_one hv.ne', ← Real.rpow_sub hv]
    ring_nf
  apply (div_le_iff₀ (hp.trans_le hw)).mpr
  exact ((div_le_iff₀ hp).mp (he.trans_le h.le)).trans (by simpa)

lemma corrected_edge (X u p e : Space) (k t μ : ℝ) (hμ : 0 < μ) :
    X - k • (t • p + e) - (μ*t) • (u - (k/μ) • p) = X - (μ*t) • u - k • e := by
  rw [smul_sub (μ*t), smul_smul, show μ*t*(k/μ) = k*t by field_simp]
  module

lemma corrected_wedge (X u p e a c : Space) (k t μ : ℝ) (hμ : 0 < μ) :
    wedge (X - (μ*t) • u) (u - (k/μ) • p) a c =
      wedge (X - k • (t • p + e)) (u - (k/μ) • p) a c +
      k * wedge e (u - (k/μ) • p) a c := by
  rw [← shear_wedge (X - k • (t • p + e)) _ a c (μ*t), corrected_edge X u p e k t μ hμ]
  simp only [wedge, inner_sub_left, real_inner_smul_left]
  ring

end SixSeven.Flight
