import Minimal
import Special

/-! A path in the full power after deletion of positions on which the
minimal lift is constant. The spliced solution need not belong to the lift. -/
namespace Triad.Affine

variable {V M : Type} {D : Domain V M} {n : Nat} {E : V → V → Prop}
  {W : Marks D n} {S : MapN V n → Prop}

def Varies (S : MapN V n → Prop) (v : Fin n → V) :=
  ∃ s t, S s ∧ S t ∧ s v ≠ t v

def Edge (E : V → V → Prop) (v w : Fin n → V) := ∀ i, E (v i) (w i)

inductive Path (E : V → V → Prop) (S : MapN V n → Prop) (x : Fin n → V) : (Fin n → V) → Prop
  | start : Varies S x → Path E S x x
  | next {v w} : Path E S x v → (Edge E v w ∨ Edge E w v) → Varies S w → Path E S x w

namespace Marks.Lifted

variable (L : W.Lifted E S)
include L

theorem splice (x : Fin n → V) {s t : MapN V n} (hs : S s) (ht : S t) :
    ∃ u, Solution E u ∧ (∀ v, Path E S x v → u v = s v) ∧
      ∀ v, ¬Path E S x v → u v = t v := by
  classical
  let u := fun v => if Path E S x v then s v else t v
  refine ⟨u,⟨?_,?_⟩,fun _ h => ite_eq_left h,fun _ h => ite_eq_right h⟩
  · intro a
    simp only [u,(L.solution s hs).1,(L.solution t ht).1,ite_self]
  · intro v w e
    have a := (L.solution s hs).2 v w e
    have b := (L.solution t ht).2 v w e
    unfold u
    split <;> split
    · exact a
    · rename_i hv hw
      have eq : s w = t w := Classical.byContradiction fun ne =>
        hw (.next hv (.inl e) ⟨s,t,hs,ht,ne⟩)
      exact eq ▸ a
    · rename_i hv hw
      have eq : s v = t v := Classical.byContradiction fun ne =>
        hv (.next hw (.inr e) ⟨s,t,hs,ht,ne⟩)
      exact eq ▸ a
    · exact b

theorem connected (d : D.Divisor (Poly E)) : Path E S W.X W.Y := by
  obtain ⟨r,ne⟩ := d.nontrivial
  obtain ⟨s,hs,h⟩ := L.onto (D.g.zero,D.g.zero)
  obtain ⟨t,ht,k⟩ := L.onto (r,r)
  have sx : D.q (s W.X) = D.g.zero := congrArg Prod.fst h
  have sy : D.q (s W.Y) = D.g.zero := congrArg Prod.snd h
  have tx : D.q (t W.X) = r := congrArg Prod.fst k
  have ty : D.q (t W.Y) = r := congrArg Prod.snd k
  have start : Path E S W.X W.X := .start ⟨s,t,hs,ht,fun eq =>
    ne (tx.symm.trans ((congrArg D.q eq.symm).trans sx))⟩
  apply Classical.byContradiction
  intro stop
  obtain ⟨u,hu,left,right⟩ := L.splice W.X hs ht
  have sum := (W.sum d u hu).2.2.2
  change D.g.add (D.q (u W.X)) (D.q (u W.Y)) = D.q (u W.Z) at sum
  rw [left _ start,right _ stop,sx,ty,D.g.comm,D.g.right] at sum
  by_cases z : Path E S W.X W.Z
  · have e := (W.sum d s (L.solution s hs)).2.2.2
    rw [h] at e
    change D.g.add D.g.zero D.g.zero = _ at e
    rw [D.g.right] at e
    rw [left _ z,← e] at sum
    exact ne sum
  · have e := (W.sum d t (L.solution t ht)).2.2.2
    rw [k] at e
    change D.g.add r r = _ at e
    rw [right _ z,← e] at sum
    exact ne (D.g.cancel r D.g.zero r
      (sum.symm.trans ((D.g.right r).symm.trans (D.g.comm _ _))))

#print axioms connected
end Marks.Lifted
end Triad.Affine
