import LiftBand
import Contacts
import Depth
import Geometry

/-! Connect the minimal lift, synchronized band, absorption and contact count. -/
namespace Triad.Affine
variable {V M H : Type} {n : Nat} {D : Domain V M} {G : Graph V}
  {W : Marks D n} {S : MapN V n → Prop} {x y : Fin n → V}

namespace Marks.Lifted
variable (L : W.Lifted G.arc S)

def op {k} (o : G.Poly k) : Op V := ⟨k,o.positive,o.f,o.idem⟩

def applyOp {k} (o : G.Poly k) (a : Fin k → Subtype S) : Subtype S :=
  ⟨_,L.closed (op o) o.map (fun i => (a i).val) (fun i => (a i).property)⟩

noncomputable def concrete (L : W.Lifted G.arc S) : Lift (Subtype S) (M × M) where
  sym := G.Poly
  op := L.applyOp
  label s := W.label s.val
  onto p := by
    obtain ⟨s,hs,e⟩ := L.onto p
    exact ⟨⟨s,hs⟩,e⟩
  minimal U sub full s := by
    let T := fun t => ∃ ht : S t, U ⟨t,ht⟩
    have closure : Sub G.arc T := by
      intro o ho a ha
      let w : G.Poly o.n := ⟨o.pos,o.f,o.idem,ho⟩
      let u := fun i => (⟨a i,Classical.choose (ha i)⟩ : Subtype S)
      exact ⟨L.closed o ho a (fun i => (u i).property),
        sub w u (fun i => Classical.choose_spec (ha i))⟩
    have surj : W.Full T := by
      intro p
      obtain ⟨t,h,e⟩ := full p
      exact ⟨t.val,⟨t.property,h⟩,e⟩
    exact (L.minimal T closure surj (fun _ h => h.choose) s.val s.property).choose_spec

include L

theorem sharedBand {h : Int} {c : Trace h} (ends : W.Ends S G.arc x y)
    (A : Track G c (Subtype S)) (position : Nat → Fin n → V)
    (first : position 0 = x) (last : position c.n = y)
    (ev : ∀ s i, A.v s i = s.val (position i))
    (pos : 0 < h) (lo hi : Nat) (l : lo ≤ c.n) (u : hi ≤ c.n)
    (bottom : c.z lo = 0) (top : c.z hi = h) (seed : ∃ s, A.offset s = 0) :
    ∃ K : G.Band h, ∀ s, A.offset s = 0 ∧ ∀ i, i ≤ c.n → K.mem (A.v s i) := by
  refine A.commonBand L.concrete pos lo hi l u bottom top seed ?_ _ _
    (span ends.vertical ends.wide) ?_ ?_
  · intro k f
    refine ⟨f,fun a => ?_⟩
    simp only [ev]
    rfl
  · intro s j r
    obtain ⟨t,ht,e,f⟩ := move r s.property rfl
    exact ⟨⟨t,ht⟩,by rw [ev,ev,first]; exact e,f⟩
  · intro s j r
    obtain ⟨t,ht,e,f⟩ := move r s.property rfl
    exact ⟨⟨t,ht⟩,by rw [ev,ev,last]; exact e,f⟩

theorem saturated {F : H → H → Prop} {h : H → H → H} (d : D.Divisor (Poly G.arc))
    {o : Op V} (ho : Poly G.arc o) (w : Special o)
    (X : Subtype S → H)
    (compatible : ∀ {k} (f : G.Poly k), ∃ g : (Fin k → H) → H,
      (∀ a, g (fun _ => a) = a) ∧
      (∀ a b, (∀ i, F (a i) (b i)) → F (g a) (g b)) ∧
      ∀ a, X (L.applyOp f a) = g (fun i => X (a i)))
    (trace : ∀ s t : Subtype S, X ⟨_,(L.exceptional d ho w s.property t.property).1⟩ = h (X s) (X t)) :
    Tree.Saturated F h X := by
  intro B closed s all
  apply L.concrete.minimal (fun t => B (X t))
  · intro k f a ha
    obtain ⟨g,idem,poly,eq⟩ := compatible f
    change B (X (L.applyOp f a))
    rw [eq]
    exact closed k g idem poly _ ha
  · intro p
    obtain ⟨t,ht,e⟩ := L.onto p
    obtain ⟨u,eq⟩ := L.exceptional d ho w s.property ht
    exact ⟨⟨_,u⟩,by rw [trace s ⟨t,ht⟩]; exact all _,eq.trans e⟩

#print axioms sharedBand
#print axioms saturated
end Marks.Lifted
end Triad.Affine

namespace Triad.Affine
variable {V M : Type} {n : Nat} {D : Domain V M} {E : V → V → Prop}
  {W : Marks D n} {S : MapN V n → Prop} {x y u v : Fin n → V}

theorem contactsOfBounds (h : Tree.Bounds (fun s : Subtype S => s.val v)
    (fun s => s.val u)) : Contacts S u v where
  leaves a b c d ha hb hc hd := h.1 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  branch a b c d ha hb hc hd := h.2 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩

theorem count (L : W.Lifted E S) (d : D.Divisor (Poly E)) (seg : W.Ends S E x y)
    (p : W.Pair S x y u v) (q : W.Pair S x y v u)
    (h : Tree.Bounds (fun s : Subtype S => s.val u) (fun s => s.val v) ∨
         Tree.Bounds (fun s : Subtype S => s.val v) (fun s => s.val u)) : False :=
  h.elim (fun z => L.noContacts d seg q (contactsOfBounds z))
    (fun z => L.noContacts d seg p (contactsOfBounds z))

#print axioms count
end Triad.Affine
