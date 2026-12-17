import Spectral
import BlocksFrom

namespace Width.GenericModel
open Polynomial
variable {n : ℕ}

theorem trace_point (p : Poly ℂ) (x : Var n → ℂ) :
    MvPolynomial.eval x (value n p).val.trace = tr (eval (unpt x) p) := by
  rw [AddMonoidHom.map_trace,tr,sum_eq_finset]
  have e : (value n p).val.map (MvPolynomial.eval x) = Matrix.of (eval (unpt x) p) := by
    apply Matrix.ext; intro i j
    exact spec_complex_apply (unpt x) p i j
  rw [e]
  rfl

theorem trace_span {p : Poly ℂ} (h : (value n p).val.trace = 0)
    (T : Mat ℂ n) (ht : Span p T) : tr T = 0 := by
  obtain ⟨r,A,c,ha,he⟩ := ht
  have hA (t : Fin r) : ∑ i, A t i i = 0 := by
    obtain ⟨x,hx⟩ := ha t
    have e := trace_point p (pt x)
    rw [h,map_zero, tr, sum_eq_finset] at e
    rw [← hx]
    exact e.symm
  simp only [tr, he, sum_eq_finset]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hA,mul_zero]

theorem generic (A : AmitsurInputs) (I : Moments.Spenko.Inputs n) (hn : 2 ≤ n) :
    Generic ℂ n := by
  classical
  intro p nc
  obtain ⟨r,d,hm,hk,hd,he,hb,hs,ha,hc⟩ := spectral A I hn p nc
  let t := (value n p).val.trace
  let f := if t = 0 then 1 else t
  have hf : f ≠ 0 := by
    unfold f
    split
    · exact one_ne_zero
    · assumption
  obtain ⟨x,hx,mon,deg,sep,ann,ch⟩ := MatrixWidth.Specialise.specialise
    (value n p).val r hm rfl hs ha hc f hf
  have e : (MvPolynomial.eval x).mapMatrix (value n p).val =
      Matrix.of (eval (unpt x) p) := by
    apply Matrix.ext; intro i j
    exact spec_complex_apply (unpt x) p i j
  rw [e] at ann ch
  refine ⟨eval (unpt x) p,r.natDegree,⟨_,rfl⟩,hk,?_,?_,hb,?_⟩
  · exact (Nat.le_mul_of_pos_right _ hd).trans_eq he.symm
  · exact blocks_from _ _ mon sep deg hd he ann ch
  · intro T hT ht
    apply trace_span _ T hT
    by_contra hz
    apply hx
    rw [show f = t from ite_eq_right hz]
    exact (trace_point p x).trans ht

/-- info: 'Width.GenericModel.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generic
end Width.GenericModel
