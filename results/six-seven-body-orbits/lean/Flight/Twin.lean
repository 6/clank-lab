import Common.SingleO

/-! # Two distinguished Jacobi columns

The last pair may have a small momentum as well as a short position.
Exchange their roles by a reciprocal dilation. This gives the full
last-column power for both of these restrictions. -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Edge
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

abbrev b (k : ℕ) := Fin.last (k+1)
abbrev a (k : ℕ) := (Fin.last k).castSucc
abbrev Phase (k : ℕ) := FullPhase (Fin (k+2))
def pair (z : Phase k) (i : Fin (k+2)) := (z.1 i,z.2 i)
def angular (z : Phase k) (H : ℝ) := ∀ u w : Space, ‖u‖ = 1 → ‖w‖ = 1 →
    |∑ i, wedge (z.1 i) (z.2 i) u w| ≤ H

def box (k : ℕ) (H W U V Q : ℝ) := {z : Phase k | angular z H ∧ ‖z‖ ≤ W ∧
  ‖z.1 (a k)‖ ≤ U ∧ ‖z.1 (b k)‖ ≤ V ∧ ‖z.2 (b k)‖ ≤ Q}

theorem volume_box (hk : k+2 ≤ d) {H W U V Q : ℝ}
    (hh : 0 ≤ H) (hw : 0 < W) (hu : 0 < U) (hv : 0 < V) (hq : 0 < Q) :
    volume (box k H W U V Q) ≤ ENNReal.ofReal
      (spinConst H d (k+2) * W^(k*(k+1)) * (U*W)^(k+1) * (V*Q)^(k+2)) := by
  let c := V/W
  have hc : 0 < c := div_pos hv hw
  let R : Fin (k+2) → ℝ := Fin.snoc (radii k W U) (c*Q)
  have hr (l) : 0 < R l := by
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [R,mul_pos hc hq]
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [R,radii,hw,hu]
  have h := volume_spinSet_le hh d (k+2) Space finrank_space R W (fun _ _ => 0) hr hw
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  simp only [R,radii,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,
    prod_const_radii,min_eq_left hk,min_eq_left (by omega : k+1 ≤ d)] at h
  rw [←sq,←pow_mul,twice_sumMin (by omega : k ≤ d),
    show c*Q*W = V*Q by unfold c; field_simp,←mul_assoc,←mul_assoc] at h
  have hp (l) : MeasurePreserving (rotate (k+1) c 0 l) := by
    unfold rotate
    split
    · exact turn_preserving hc _
    · exact MeasurePreserving.id _
  rw [← (volume_preserving_pi hp).measure_preimage
    (isClosed_spinSet (Fin.snoc (Fin.snoc (fun _ : Fin k => W) U) (c*Q)) W H
      (fun _ _ => 0)).measurableSet.nullMeasurableSet] at h
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space (Fin (k+2))).measure_preimage_equiv]
  refine (measure_mono ?_).trans h
  rintro z ⟨hs,hw',ha,hb,hp'⟩
  change ‖((fun i => (z i).1),fun i => (z i).2)‖ ≤ W at hw'
  rw [Prod.norm_def,max_le_iff] at hw'
  have hx (i) : ‖(z i).1‖ ≤ W := (norm_le_pi_norm _ i).trans hw'.1
  have hy (i) : ‖(z i).2‖ ≤ W := (norm_le_pi_norm _ i).trans hw'.2
  refine ⟨fun i => ?_,fun u w hu' hw'' => ?_⟩
  · change ‖(rotate (k+1) c 0 i (z i)).1‖ ≤ R i ∧ ‖(rotate (k+1) c 0 i (z i)).2‖ ≤ W
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [R,Fin.snoc_last,rotate,ite_true,turn,zero_smul,sub_zero,norm_smul,
        Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hc]
      exact ⟨mul_le_mul_of_nonneg_left hp' hc.le,(mul_le_mul_of_nonneg_left hb
        (inv_nonneg.mpr hc.le)).trans_eq (by unfold c;field_simp)⟩
    simp only [rotate,Fin.castSucc_ne_last,ite_false,id_eq,R,Fin.snoc_castSucc]
    refine ⟨?_,hy _⟩
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp only [radii,Fin.snoc_last,Fin.snoc_castSucc]
    · exact ha
    · exact hx _
  · have he (i) : wedge (rotate (k+1) c 0 i (z i)).1 (rotate (k+1) c 0 i (z i)).2 u w =
        wedge (z i).1 (z i).2 u w := by
      unfold rotate
      split
      · exact turn_wedge hc _ _ _ _
      · rfl
    change |(∑ i, wedge (rotate (k+1) c 0 i (z i)).1 (rotate (k+1) c 0 i (z i)).2 u w) - 0| ≤ H
    simp only [he,sub_zero]
    exact hs u w hu' hw''

end SixSeven.Flight.Twin
