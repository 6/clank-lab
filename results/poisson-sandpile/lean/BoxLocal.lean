import RepairBox

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Packing
variable {D N R : Nat} {A M : Region d}

namespace PassData
variable (p : PassData)

theorem nearby {x : Site d} {a : p.Idx M} (h : Inside (p.boxes M a) x) :
    ∃ y, Near (T p.N p.R) x y ∧ Hull a.val y := by
  obtain ⟨y,u,hb⟩ := near_hull h
  refine ⟨y,?_,(hull a.property.1.1).mp u⟩
  intro i; have := hb i; have := p.radius; have := p.large; omega

theorem has_mark {x : Site d} (h : (p.family M).has x) :
    ∃ z ∈ box (2*T p.N p.R) x, M z := by
  obtain ⟨a,h⟩ := h
  change p.Idx M at a
  obtain ⟨y,xy,hy⟩ := p.nearby h
  obtain ⟨l,nl,e,ml⟩ := a.property.1.1.support
  cases l with
  | nil => contradiction
  | cons z l =>
    have hz := (e z).mpr (List.mem_cons_self ..)
    exact ⟨z,mem_box.mpr ((xy.add (pass_diameter p.scale a.property.1.1 hy
      (inHull hz))).mono (by omega)),ml _ (List.mem_cons_self ..)⟩

theorem transport {M' : Region d} {x : Site d}
    (agree : AgreeOnBall (10*T p.N p.R) x M M') (h : (p.family M).has x) :
    (p.family M').has x := by
  obtain ⟨a,h⟩ := h
  change p.Idx M at a
  obtain ⟨y,xy,hy⟩ := p.nearby h
  have ha := (pass_isolated_local p.scale agree (xy.mono (by omega)) hy).mp a.property
  exact ⟨(⟨a.val,ha⟩ : p.Idx M'),h⟩

theorem locality {M' : Region d} {x : Site d}
    (agree : AgreeOnBall (10*T p.N p.R) x M M') :
    ((p.family M).has x ↔ (p.family M').has x) ∧
    (Carried M (10*p.D) p.R p.N x ↔ Carried M' (10*p.D) p.R p.N x) :=
  ⟨⟨p.transport agree,p.transport agree.symm⟩,pass_carried_local p.scale agree⟩

#print axioms locality
#print axioms has_mark
end PassData
end
end Sandpile.Lattice
