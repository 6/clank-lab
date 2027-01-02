import Common.Single
import NBody.Splitting

/-! Use a canonical quarter turn with reciprocal dilations after a longitudinal
shear. On the marked column this exchanges the two box widths and preserves
the wedge. The three elementary shears also prove preservation of volume. -/
noncomputable section
namespace SixSeven.Edge
open NBody Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def turn (a t : ℝ) (z : Space × Space) : Space × Space :=
  (a • (z.2 - t • z.1), -a⁻¹ • z.1)

lemma turn_preserving {a : ℝ} (ha : 0 < a) (t : ℝ) : MeasurePreserving (turn a t) := by
  have h (s : ℝ) : MeasurePreserving (fun z : Space × Space => (z.1,s • z.1 + z.2)) :=
    Splitting.shear (g := fun x : Space => s • x) (by fun_prop)
  have he : turn a t = (Splitting.drift a) ∘
      (fun z : Space × Space => (z.1,-a⁻¹ • z.1 + z.2)) ∘ (Splitting.drift a) ∘
      (fun z : Space × Space => (z.1,(-t) • z.1 + z.2)) := by
    funext z
    simp only [turn,Function.comp_apply,Splitting.drift,smul_add,neg_smul,
      inv_smul_smul₀ ha.ne',smul_neg,smul_inv_smul₀ ha.ne',smul_sub]
    congr 1 <;> abel
  rw [he]
  exact (Splitting.drift_preserving _).comp ((h _).comp
    ((Splitting.drift_preserving _).comp (h _)))

lemma turn_wedge {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Space × Space) (u w : Space) :
    wedge (turn a t z).1 (turn a t z).2 u w = wedge z.1 z.2 u w := by
  simp only [turn,wedge,real_inner_smul_left,inner_sub_left]
  field_simp
  ring

def rotate (k : ℕ) (a t : ℝ) (l : Fin (k+1)) : Space × Space → Space × Space :=
  if l = Fin.last k then turn a t else id

lemma slice_bound (hk : k+1 ≤ d) {H W U Q : ℝ} (hh : 0 ≤ H)
    (hw : 0 < W) (hu : 0 < U) (hq : 0 < Q) (t : ℝ) (A : Space → Space → ℝ) :
    volume {z ∈ spinSet (fun _ : Fin (k+1) => W) W H A |
      ‖(z (Fin.last k)).1‖ ≤ U ∧ ‖(z (Fin.last k)).2 - t • (z (Fin.last k)).1‖ ≤ Q} ≤
        ENNReal.ofReal (spinConst H d (k+1) * W^((k+1)*k) * (U*Q)^(k+1)) := by
  let a := U/W
  have ha : 0 < a := div_pos hu hw
  have hp (l : Fin (k+1)) : MeasurePreserving (rotate k a t l) := by
    unfold rotate
    split
    · exact turn_preserving ha t
    · exact MeasurePreserving.id _
  let R := radii k W (a*Q)
  have hr (l) : 0 < R l := by
    refine Fin.lastCases ?_ (fun i => ?_) l <;> simp [R,radii,hw,mul_pos ha hq]
  have h := volume_spinSet_le hh d (k+1) Space finrank_space R W A hr hw
  rw [Fin.prod_univ_castSucc] at h
  simp only [R,radii,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,
    prod_const_radii,min_eq_left hk] at h
  rw [← sq, ← pow_mul,twice_sumMin (by omega : k ≤ d),Nat.mul_comm k (k+1),
    show a*Q*W = U*Q by unfold a; field_simp,← mul_assoc] at h
  rw [← (volume_preserving_pi hp).measure_preimage (isClosed_spinSet (Fin.snoc (fun _ : Fin k => W) (a * Q)) W H A).measurableSet.nullMeasurableSet] at h
  refine (measure_mono ?_).trans h
  rintro z ⟨⟨hz,hs⟩,hx,hp'⟩
  refine ⟨fun i => ?_,fun u w hu' hw' => ?_⟩
  · change ‖(rotate k a t i (z i)).1‖ ≤ R i ∧ ‖(rotate k a t i (z i)).2‖ ≤ W
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [R,radii,Fin.snoc_last,rotate,ite_true,turn,norm_smul,Real.norm_eq_abs,
        abs_neg,abs_inv,abs_of_pos ha]
      exact ⟨mul_le_mul_of_nonneg_left hp' ha.le,(mul_le_mul_of_nonneg_left hx
        (inv_nonneg.mpr ha.le)).trans_eq (by unfold a; field_simp)⟩
    · simpa [rotate,R,radii] using hz i.castSucc
  · have he (i) : wedge (rotate k a t i (z i)).1 (rotate k a t i (z i)).2 u w =
        wedge (z i).1 (z i).2 u w := by
      unfold rotate
      split
      · exact turn_wedge ha t (z i) u w
      · rfl
    change |(∑ i, wedge (rotate k a t i (z i)).1 (rotate k a t i (z i)).2 u w) - A u w| ≤ H
    simpa only [he] using hs u w hu' hw'

end SixSeven.Edge
