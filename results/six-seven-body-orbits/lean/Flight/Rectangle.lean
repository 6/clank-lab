import Flight.Rows

/-! # Two columns with separate position and momentum widths -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def rect (k : ℕ) (H W U V P Q : ℝ) := {z : Phase k | angular z H ∧
  (∀ i : Fin k, ‖z.1 i.castSucc.castSucc‖ ≤ W ∧ ‖z.2 i.castSucc.castSucc‖ ≤ W) ∧
  ‖z.1 (a k)‖ ≤ U ∧ ‖z.2 (a k)‖ ≤ P ∧ ‖z.1 (b k)‖ ≤ V ∧ ‖z.2 (b k)‖ ≤ Q}

open Edge in
theorem rect_bound (hk : k+2 ≤ d) {H W U V P Q : ℝ}
    (hh : 0 ≤ H) (hw : 0 < W) (hu : 0 < U) (hv : 0 < V) (hp : 0 < P) (hq : 0 < Q) :
    volume (rect k H W U V P Q) ≤ ENNReal.ofReal
      (spinConst H d (k+2) * W^(k*(k+1)) * (U*P)^(k+1) * (V*Q)^(k+2)) := by
  let c := V/W
  let g := U/W
  have hc : 0 < c := div_pos hv hw
  have hg : 0 < g := div_pos hu hw
  let R : Fin (k+2) → ℝ := Fin.snoc (radii k W (g*P)) (c*Q)
  have hr (l) : 0 < R l := by
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [R,mul_pos hc hq]
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [R,radii,hw,hg,hp]
  have h := volume_spinSet_le hh d (k+2) Space finrank_space R W (fun _ _ => 0) hr hw
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  simp only [R,radii,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,
    prod_const_radii,min_eq_left hk,min_eq_left (by omega : k+1 ≤ d)] at h
  rw [←sq,←pow_mul,twice_sumMin (by omega : k ≤ d),
    show c*Q*W = V*Q by unfold c; field_simp,
    show g*P*W = U*P by unfold g; field_simp,←mul_assoc,←mul_assoc] at h
  let t := fun l : Fin (k+2) => if l = b k then turn c 0 else
    if l = a k then turn g 0 else id
  have ht (l) : MeasurePreserving (t l) := by
    unfold t
    split_ifs
    · exact turn_preserving hc _
    · exact turn_preserving hg _
    · exact MeasurePreserving.id _
  rw [← (volume_preserving_pi ht).measure_preimage
    (isClosed_spinSet (Fin.snoc (Fin.snoc (fun _ : Fin k => W) (g*P)) (c*Q)) W H
      (fun _ _ => 0)).measurableSet.nullMeasurableSet] at h
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space (Fin (k+2))).measure_preimage_equiv]
  refine (measure_mono ?_).trans h
  rintro z ⟨hs,ho,h₁,h₂,h₃,h₄⟩
  refine ⟨fun i => ?_,fun u w hu' hw'' => ?_⟩
  · change ‖(t i (z i)).1‖ ≤ R i ∧ ‖(t i (z i)).2‖ ≤ W
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [R,Fin.snoc_last,t,b,ite_true,turn,zero_smul,sub_zero,norm_smul,
        Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hc]
      exact ⟨mul_le_mul_of_nonneg_left h₄ hc.le,(mul_le_mul_of_nonneg_left h₃
        (inv_nonneg.mpr hc.le)).trans_eq (by unfold c;field_simp)⟩
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [R,radii,Fin.snoc_castSucc,Fin.snoc_last,t,b,a,Fin.castSucc_ne_last,ite_false,
        ite_true,turn,zero_smul,sub_zero,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hg]
      exact ⟨mul_le_mul_of_nonneg_left h₂ hg.le,(mul_le_mul_of_nonneg_left h₁
        (inv_nonneg.mpr hg.le)).trans_eq (by unfold g;field_simp)⟩
    simp only [R,radii,Fin.snoc_castSucc,t,b,a,Fin.castSucc_ne_last,ite_false,
      Fin.castSucc_inj,id_eq]
    exact ho l
  · have he (i) : wedge (t i (z i)).1 (t i (z i)).2 u w =
        wedge (z i).1 (z i).2 u w := by
      unfold t
      split_ifs
      · exact turn_wedge hc _ _ _ _
      · exact turn_wedge hg _ _ _ _
      · rfl
    change |(∑ i, wedge (t i (z i)).1 (t i (z i)).2 u w) - 0| ≤ H
    simp only [he,sub_zero]
    exact hs u w hu' hw''

end SixSeven.Flight.Twin
