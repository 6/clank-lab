import Bridge

/-!
Simultaneous satisfiability check. The two rows stand for the
standard contact lists and those with a curl at position 0. This
tiny model tests the logical premises and includes an actual
contraction and all twelve standard exchanges. It is NOT the
interpretation by all diagrams required for the application.
-/
namespace Knot.Instance
open Swaps Curl

def sample : Model Bool where
  std := false
  crossings d := if d then 18 else 17
  reduced d := d = false
  cpx _ := 4
  flype d e := d = e
  view d e := d = e
  alex := original
  move _ w := w ∈ choices

def pair : Gauss where
  size := 2
  mate i := 1-i
  positive := by decide
  bound := by intros; omega
  twice := by intros; omega
  distinct := by intros; omega
  planar := by intros; omega

def leaf : Leaf where
  v := 17
  x := [[17,0,1,5,6,10,11,12]]
  y := [[0,1,5,6,10,11,12]]
  tail := circles.drop 1
  before z := match z with
    | _ :: b :: t => lookup (b.filter (· != 17) :: t)
    | _ => []
  after := lookup
  edit := .inside _
  order := rfl
  erase := fun _ _ => rfl

theorem charts : chart sample true leaf.old ∧ chart sample false leaf.new := by
  have eval : ∀ w, leaf.new.move w ↔ w ∈ choices := outputs consistent
  have same : leaf.new.cpx = leaf.old.cpx := rfl
  refine ⟨⟨rfl,fun w => ?_⟩,⟨rfl,fun w => (eval w).symm⟩⟩
  constructor
  · intro h
    obtain ⟨z,act,eq⟩ := (eval w).mpr h
    change Act (leaf.y :: leaf.tail) z at act
    cases act with
    | here ex =>
      have bad : 4 ≤ leaf.y.length := ex.1
      exact (by decide : ¬ 4 ≤ leaf.y.length) bad |>.elim
    | there ex =>
      exact ⟨_,.there (.there ex),eq⟩
  · exact fun h => (eval w).mp ((descent leaf).2 same w h)

theorem model : Geometry sample where
  standard _ := ⟨lookup,charts.2,consistent⟩
  burau _ := by rw [computed,base.2.2]; rfl
  flyping _ _ _ d h := by
    change d = false at h
    subst d
    exact .base
  refl := rfl
  collar _ := by
    refine ⟨fun e _ => e = false,fun _ _ h _ => h.symm,?_⟩
    intro d e h step
    exact .inl (Eq.trans h step)
  viewed _ _ := ⟨rfl,fun _ h => h⟩
  lobe d h := by
    change ¬ d = false at h
    have eq : d = true := by cases d <;> simp_all
    subst d
    exact ⟨pair,fun _ _ => ⟨false,leaf,by decide,charts⟩⟩

theorem verified :
    (∃ m : Model Bool, Geometry m ∧ (∃ d, ¬ m.reduced d) ∧
      ∀ w, m.move m.std w ↔ w ∈ choices) ∧
    ∀ {D : Type} (m : Model D), Geometry m →
      (∀ d, 4 ≤ m.cpx d) ∧ m.cpx m.std = 4 ∧
        (∀ w, m.move m.std w ↔ w ∈ choices) ∧ Claim m :=
  ⟨⟨sample,model,⟨true,by change ¬ true = false; decide⟩,(allMoves model).2⟩,fun _ h =>
    ⟨(obstruction h).1,(obstruction h).2.1,(allMoves h).2,(obstruction h).2.2⟩⟩

end Knot.Instance
