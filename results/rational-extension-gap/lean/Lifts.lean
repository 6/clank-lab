import Cone
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace FieldGap

variable {F R D K E I : Type} [Fintype D] [Fintype K] [Fintype E] [Fintype I]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def SystemRows (g : K → D → F) (e : E → D → F) : K ⊕ (E × Bool) → D → F
  | .inl k => g k
  | .inr (a,true) => e a
  | .inr (a,false) => fun i => -e a i

theorem system_iff (φ : F →+* R) (g : K → D → F) (e : E → D → F) (x : D → R) :
    (∀ t, 0 ≤ evalOver φ (SystemRows g e t) x) ↔
      (∀ k, 0 ≤ evalOver φ (g k) x) ∧ ∀ a, evalOver φ (e a) x = 0 := by
  constructor
  · intro h
    refine ⟨fun k => h (.inl k), fun a => ?_⟩
    have lo := h (.inr (a,true))
    have hi := h (.inr (a,false))
    simp only [SystemRows, eval_neg] at lo hi
    exact le_antisymm (neg_nonneg.mp hi) lo
  · rintro ⟨hg,he⟩ (k|⟨a, _ | _⟩)
    · exact hg k
    · simp [SystemRows,eval_neg,he]
    · simp [SystemRows,he]

theorem eval_difference (φ : F →+* R) (a d : D → F) (v : F) (x : D → R) :
    evalOver φ (fun h => a h - v*d h) x = evalOver φ a x - φ v * evalOver φ d x := by
  simp [evalOver,dot,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem eval_mapped (φ : F →+* R) (a x : D → F) :
    evalOver φ a (fun h => φ (x h)) = φ (dot a x) := by simp [evalOver,dot]

/-- Pin all target coordinates (or facet slacks) while descending the lift
from the solution field R to the coefficient field F. -/
theorem lift_values (φ : F →+* R) (mono : StrictMono φ) (d : D → F)
    (g : K → D → F) (e : E → D → F) (b : I → D → F) (v : I → F) (x : D → R)
    (norm : evalOver φ d x = 1) (hg : ∀ k, 0 ≤ evalOver φ (g k) x)
    (he : ∀ a, evalOver φ (e a) x = 0) (hb : ∀ i, evalOver φ (b i) x = φ (v i)) :
    ∃ y : D → F, dot d y = 1 ∧ (∀ k, 0 ≤ dot (g k) y) ∧
      (∀ a, dot (e a) y = 0) ∧ ∀ i, dot (b i) y = v i := by
  classical
  let eqs : E ⊕ I → D → F := Sum.elim e (fun i h => b i h - v i * d h)
  have h : ∀ t, 0 ≤ evalOver φ (SystemRows g eqs t) x := (system_iff ..).mpr
    ⟨hg, by rintro (a|i); exact he a; simp [eqs,eval_difference,hb,norm]⟩
  obtain ⟨y,hy,ha⟩ := feasible_descent φ mono _ _ x norm h
  have ⟨pg,pe⟩ := (system_iff (RingHom.id F) g eqs y).mp ha
  refine ⟨y,hy,pg,fun a => pe (.inl a),fun i => ?_⟩
  have val := pe (.inr i)
  simpa [eqs,eval_difference,eval_identity,hy,sub_eq_zero] using val

end FieldGap
