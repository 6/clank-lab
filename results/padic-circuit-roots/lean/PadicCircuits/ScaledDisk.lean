import PadicCircuits.PhaseDisk
import PadicCircuits.AffineGauss

/-! The rational disk inequality in the original parameter coordinate. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Polynomial Gauss

variable {p : ℕ} [Fact p.Prime]

/-- Count all roots over the algebraic closure in a disk around a rational point. -/
def diskRootCountAt (H : ℚ_[p][X]) (b : ℚ_[p]) (r : ℝ) : ℕ :=
  ((closureRoots H).filter fun z => ‖z - (b : PadicAlgCl p)‖ ≤ r).card

theorem closedDiskRootCount_rescale (H : ℚ_[p][X]) (b h : ℚ_[p]) (hh : h ≠ 0) (r : ℝ) :
    closedDiskRootCount (H.comp (C h * X + C b)) r = diskRootCountAt H b (‖h‖ * r) := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  have hfh : f h ≠ 0 := by simpa using f.injective.ne hh
  have hnorm : ‖f h‖ = ‖h‖ := PadicAlgCl.norm_extends p h
  have hroots := roots_comp_C_mul_X_add_C (H.map f) (f h) (f b) (isUnit_iff_ne_zero.mpr hfh)
  unfold closedDiskRootCount diskRootCountAt closureRoots
  change (((H.comp (C h * X + C b)).map f).roots.filter _).card = _
  rw [map_comp, Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_C, hroots,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro z _
  change ‖Ring.inverse (f h) * (z - f b)‖ ≤ r ↔ ‖z - f b‖ ≤ ‖h‖ * r
  rw [Ring.inverse_eq_inv, norm_mul, norm_inv, hnorm, ← div_eq_inv_mul,
    div_le_iff₀ (norm_pos_iff.mpr hh), mul_comm r]

private theorem comp_affine_ne_zero (H : ℚ_[p][X]) (b h : ℚ_[p]) (hh : h ≠ 0) (hH : H ≠ 0) :
    H.comp (C h * X + C b) ≠ 0 := by
  intro hz
  obtain hzero | ⟨_, hc⟩ := comp_eq_zero_iff.mp hz
  · exact hH hzero
  · have he := congrArg (fun T : ℚ_[p][X] => T.coeff 1) hc
    exact hh (by simpa using he)

/-- A rational function has at most sixteen roots plus twice its critical multiplicity
in the enlarged disk, after any invertible affine change of variable. -/
theorem diskRootCountAt_le_of_wronskian (P Q : ℚ_[p][X]) (b h : ℚ_[p]) (hh : h ≠ 0)
    (hW : P.derivative * Q - P * Q.derivative ≠ 0)
    (hfree : ∀ z : PadicAlgCl p, ‖z - (b : PadicAlgCl p)‖ ≤ ‖h‖ * Real.sqrt (p : ℝ) →
      (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).eval z ≠ 0) :
    diskRootCountAt (P - Q) b ‖h‖ ≤
      16 + 2 * diskRootCountAt (P.derivative * Q - P * Q.derivative) b (‖h‖ * Real.sqrt (p : ℝ)) := by
  let T : ℚ_[p][X] := C h * X + C b
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  have hT : T.derivative = C h := by simp [T]
  have hwr : (P.comp T).derivative * Q.comp T - P.comp T * (Q.comp T).derivative =
      C h * ((P.derivative * Q - P * Q.derivative).comp T) := by
    rw [derivative_comp, derivative_comp, hT, sub_comp, mul_comp, mul_comp]
    ring
  have hW' : (P.comp T).derivative * Q.comp T - P.comp T * (Q.comp T).derivative ≠ 0 := by
    rw [hwr]
    exact mul_ne_zero (C_ne_zero.mpr hh) (comp_affine_ne_zero _ b h hh hW)
  have hfree' (z : PadicAlgCl p) (hz : ‖z‖ ≤ Real.sqrt (p : ℝ)) :
      ((Q.comp T).map f).eval z ≠ 0 := by
    have hl : ‖(f h * z + f b) - f b‖ ≤ ‖h‖ * Real.sqrt (p : ℝ) := by
      rw [add_sub_cancel_right, norm_mul, show ‖f h‖ = ‖h‖ from PadicAlgCl.norm_extends p h]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    simp only [T, map_comp, Polynomial.map_mul, Polynomial.map_add, map_X, map_C,
      eval_comp, eval_add, eval_mul, eval_X, eval_C]
    exact hfree (f h * z + f b) hl
  have hb := roots_closedDisk_le_of_wronskian (P.comp T) (Q.comp T) hW' hfree'
  rw [← sub_comp, hwr] at hb
  have hscalar (H : ℚ_[p][X]) (r : ℝ) : closedDiskRootCount (C h * H) r = closedDiskRootCount H r := by
    unfold closedDiskRootCount
    rw [Polynomial.map_mul, map_C, roots_C_mul _ (by simpa using f.injective.ne hh)]
  rw [hscalar, closedDiskRootCount_rescale _ b h hh, closedDiskRootCount_rescale _ b h hh, mul_one] at hb
  exact hb

/-- Each distinct rational root contributes at least one occurrence to the algebraic count. -/
theorem card_le_diskRootCountAt (S : Finset ℚ_[p]) (H : ℚ_[p][X]) (hH : H ≠ 0)
    (b : ℚ_[p]) (r : ℝ) (hroot : ∀ x ∈ S, H.eval x = 0)
    (hdisk : ∀ x ∈ S, ‖x - b‖ ≤ r) : S.card ≤ diskRootCountAt H b r := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let Z := (closureRoots H).filter fun z => ‖z - f b‖ ≤ r
  have hsub : S.image f ⊆ Z.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_filter.mpr
    refine ⟨(mem_roots ((Polynomial.map_ne_zero_iff f.injective).mpr hH)).mpr ?_, ?_⟩
    · simp only [IsRoot, eval_map_apply, hroot x hx, map_zero]
    · rw [← map_sub, show ‖f (x - b)‖ = ‖x - b‖ from PadicAlgCl.norm_extends p _]
      exact hdisk x hx
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ Z.toFinset.card := Finset.card_le_card hsub
    _ ≤ Z.card := Multiset.toFinset_card_le Z

end LocalFewnomial
