import Clipping

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

namespace Stage

structure Sizes (g : Stage d) : Prop where
  shortS : (g.S.D:Int)+1 < g.L
  shortB : (g.B.D:Int)+1 < g.L
  gap : Separated g.B.B ((g.S.D:Int)+2)

variable (g : Stage d) (size : g.Sizes)
include size

theorem transverse (x z : Site d) {Q : Fin d → Prop} {m : Nat} (C : Chart Q m)
    (dim : 6 ≤ m) :
    Detour.Slice g.L.toNat g.S.D g.B.D 2 (g.S.D+2)
      (C.projections g x z g.S) (C.projections g x z g.B) := by
  have := size.shortS
  have := size.shortB
  refine ⟨dim,C.bounded g x z g.S,C.bounded g x z g.B,by omega,by omega,
    C.separated g x z g.S _ (by omega) g.S.sep,C.separated g x z g.B _ (by omega) ?_,
    by omega,by omega⟩
  rw [show ((g.S.D+2:Nat):Int) = (g.S.D:Int)+2 by omega]; exact size.gap

theorem connectivity (x : Site d) (Q : Fin d → Prop) (dim : weight Q + 6 ≤ d)
    (z : Site d) (hz : g.par z = x) : g.Connected x Q z := by
  obtain ⟨m,hm,⟨C⟩⟩ := chart Q
  have slab := g.transverse size x z C (by omega)
  rintro U ⟨y,hy,u⟩ expand w hw
  have stepU (v : Detour.Point m) (path : Detour.Walk (C.safe g x z) (C.read g x y) v) :
      U (C.lift g x z v) := by
    induction path with
    | start => rwa [C.eq_lift g x z hy.1 hy.2.1]
    | step _ e h ih =>
      obtain ⟨i,hi,st⟩ := C.edge g x z e.reverse
      apply expand _ (C.strong g x z hz h) i hi
      obtain ⟨s,eq⟩ := ofStep st
      rw [eq] at ih
      exact serves ih
  have h := stepU _ (slab.connected (C.safe_read g x z hy) (C.safe_read g x z hw))
  rwa [C.eq_lift g x z hw.1 hw.2.1] at h

theorem density (x : Site d) (Q : Fin d → Prop) (dim : weight Q + 6 ≤ d)
    (z : Site d) (hz : g.par z = x) :
    ∃ m : Nat, (m:Int) + weight Q = d ∧
      ∃ l : List (Site d), l.Nodup ∧ (∀ y ∈ l, g.Strong x Q z y) ∧
        g.L.toNat ^ m ≤ l.length * (2 * (g.S.D + g.B.D + 2) + 1) ^ m := by
  obtain ⟨m,hm,⟨C⟩⟩ := chart Q
  have slab := g.transverse size x z C (by omega)
  let l := Detour.complementPoints g.L.toNat (C.projections g x z g.S) (C.projections g x z g.B)
  refine ⟨m,hm,l.map (C.lift g x z),?_,?_,?_⟩
  · have nd : l.Nodup := Detour.nodup_complementPoints _ _ _
    exact nd.map _ (fun _ _ ne e => ne (C.inject g x z e))
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact C.strong g x z hz (Detour.mem_complementPoints.mp hv)
  · rw [List.length_map]; exact slab.volume_bound

#print axioms connectivity
#print axioms density
end Stage
end
end Sandpile.Lattice
