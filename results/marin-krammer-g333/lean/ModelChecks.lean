import RowsK
import Edges

namespace Marin.Explicit
open Matrix
noncomputable section

def src (b : Bool) (p : Row) := if b then row p else readM base (pick 0)
def ray (x : Factor) (p : Row) := cls (src x.1 p * readM base (E x))

theorem live (x : Factor) (p : Row) (h : get .X p ≠ fun _ => 0) :
    ray x p ≠ cls 0 := by
  apply cls_ne
  intro hz
  have hi : readM base (E x) * readM base (P x) =
      readM base (if x.1 then diag4 else pick 0) := by
    rw [← read_prod]; exact checked base (leftInverse x)
  have H := congrArg (fun a => a * readM base (P x)) hz
  dsimp only at H
  rw [mul_assoc, hi, zero_mul] at H
  cases hx : x.1
  · simp only [hx, src, Bool.false_eq_true, if_false, pick_idem] at H
    have hh := congrArg (fun a : Mat K => a 0 0) H
    simp [read_pick, stdBasisMatrix] at hh
  · simp only [hx, src, if_true, row_diag] at H
    apply ser_ne h
    have hh := congrArg (fun a : Mat K => a 0 0) H
    simpa [row, stdBasisMatrix, get] using hh

theorem along {x y : Factor} {e : Edge} (ok : edgeCheck x y e = true) (p : Row) :
    act y (ray x p) = cls (src x.1 p * readM base (shape x y e) * readM base (E y)) := by
  have h := checked base ok
  rw [read_prod, read_scale, read_prod, base.u0, mul_one] at h
  change cls (src x.1 p * readM base (E x) * readM base (D y)) = _
  rw [mul_assoc, h, Matrix.mul_smul, ← mul_assoc]
  apply Quot.sound
  refine ⟨_, ?_, rfl⟩
  apply mul_ne_zero
  · cases e.minus <;> simp [sign]
  · exact zpow_ne_zero _ q_ne

theorem reset {x y : Factor} {e : Edge} (ok : edgeCheck x y e = true)
    (hx : x.1 = false) (p : Row) : act y (ray x p) = ray y seed := by
  rw [along ok]
  cases hy : y.1 <;> simp [shape, src, hx, hy, pick_idem, entry, ray]

theorem diagrams : Diagrams permitted act (cls 0) ray where
  initial x := ⟨ray (false,incoming x) seed, reset (initialOK x) rfl seed⟩
  injectiveChart := live
  directOrEntry x y h := reset (legalOK x y h)
  exit x y h hx hy := by
    refine ⟨(edge x y).slot, fun p hp => ?_⟩
    rw [along (legalOK x y h)]
    simp only [shape, ray, src, hx, hy, if_true, Bool.false_eq_true, if_false,
      row_pick, Matrix.smul_mul]
    exact Quot.sound ⟨_,ser_ne hp,rfl⟩
  internal x y h hx hy := by
    let e := edge x y
    refine ⟨e.before,e.core,e.afterRot,e.before.isLt,e.afterRot.isLt,fun p => ?_⟩
    rw [along (legalOK x y h)]
    simp [shape, ray, src, hx, hy, row_move, e]

theorem checks : rep.Checks act ray where
  weight := simple_weight generic univ
  center := delta_weight generic univ
  forward := reduce_delta _ (.inl rfl)
  backward := reduce_delta _ (.inr rfl)
  integral := reduce_simple
  diagrams := diagrams

theorem model_faithful (w : Word) (h : eval generic w = 1) : braid.eval w = braid.one := by
  apply Marin.faithful rep checks
  apply determined generic univ
  rw [braid_eval]
  exact h

#print axioms checks
#print axioms model_faithful
end
end Marin.Explicit
