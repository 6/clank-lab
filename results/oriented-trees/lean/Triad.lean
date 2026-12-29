import Window
import QuotientTree

/-! The tree implication, conditional on the two stated algebraic inputs. -/
namespace Triad.Affine
open Tree
variable {V : Type}

def undirected (E : V → V → Prop) (x y : V) := E x y ∨ E y x

theorem levels (E : V → V → Prop) (direction : ∀ x y, E x y → ¬ E y x)
    (tree : Rooted (undirected E)) :
    ∃ z : V → Int, ∀ ⦃x y⦄, E x y → z y = z x + 1 := by
  classical
  by_cases empty : ¬Nonempty V
  · exact ⟨fun _ => 0,fun x => (empty ⟨x⟩).elim⟩
  obtain ⟨r⟩ := Classical.byContradiction empty
  obtain ⟨T⟩ := tree r
  let cost := fun y => if ∃ x, T.Child x y ∧ E x y then 2 else 0
  obtain ⟨w,_,_,step⟩ := T.weighted cost (fun _ => by unfold cost; split <;> decide)
  refine ⟨fun x => (w x : Int) - T.depth x,?_⟩
  intro x y e
  dsimp only
  rcases T.direction (.inl e) with f|f
  · have k : cost y = 2 := ite_eq_left ⟨x,f,e⟩
    have := step f
    have := f.2
    omega
  · have k : cost x = 0 := by
      apply ite_eq_right
      rintro ⟨z,l,g⟩
      exact direction x y e (l.parent f ▸ g)
    have := step f
    have := f.2
    omega

theorem bandContacts (G : Graph V) (tree : Rooted G.Adj) (three : Three G.Adj)
    {o} (ho : Poly G.arc o) (w : Special o) : ContactBound G.arc := by
  intro M D n W S x y d L ends
  obtain ⟨a,h,K,u,v,p,q,all⟩ := Marks.Lifted.window (G := G) L ends
  have bounds := Marks.Lifted.bounds K ho w L d (K.modeled tree three) all
  exact bounds.elim (fun b => ⟨v,u,q,contactsOfBounds b⟩)
    (fun b => ⟨u,v,p,contactsOfBounds b⟩)

/-- External existence of a special weak near-unanimity operation
in the positive-arity idempotent polymorphism clone of a finite digraph. -/
def SpecialWNUTheorem (V : Type) :=
  Listed V → ∀ E : V → V → Prop, (∃ o, Poly E o ∧ Taylor o) →
    ∃ o, Poly E o ∧ Nonempty (Special o)

/-- For every finite tree on at most three leaves, with each edge
oriented in just one direction, Taylor implies congruence meet
semidistributivity for the idempotent polymorphism algebra. -/
theorem triad (divisor : FiniteDivisorTheorem V) (wnu : SpecialWNUTheorem V)
    (finite : Listed V) (E : V → V → Prop) (direction : ∀ x y, E x y → ¬ E y x)
    (tree : Rooted (undirected E)) (three : Three (undirected E))
    (tay : ∃ o, Poly E o ∧ Taylor o) : MeetSD (Poly E) := by
  obtain ⟨z,rise⟩ := levels E direction tree
  obtain ⟨o,ho,⟨w⟩⟩ := wnu finite E tay
  exact meetSD_of_contacts divisor finite E tay (bandContacts ⟨E,z,fun e => rise e⟩ tree three ho w)

#check triad
#print axioms triad
end Triad.Affine
