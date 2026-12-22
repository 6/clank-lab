import Chart

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

namespace Chart
variable {Q : Fin d → Prop} {m : Nat} (C : Chart Q m)
variable (g : Stage d) (x z : Site d)

def clip (B : Box (Fin d)) : Detour.Box m where
  lo k := ((B (C.axis k)).lo - (g.I x (C.axis k)).lo).toNat
  hi k := min ((B (C.axis k)).hi - (g.I x (C.axis k)).lo).toNat (g.L.toNat-1)

def visible (B : Box (Fin d)) :=
  ∃ v, Detour.Grid g.L.toNat v ∧ castBox Q B (C.lift g x z v)

variable {hit : Int → Prop} (A : Family d hit)

def projections : Detour.Family m :=
  fun b => ∃ a, C.visible g x z (A.B a) ∧ b = C.clip g x (A.B a)

theorem clipped {B : Box (Fin d)} {v : Detour.Point m} (hv : Detour.Grid g.L.toNat v)
    (h : castBox Q B (C.lift g x z v)) : Detour.Inside (C.clip g x B) v := by
  intro k
  have hc := castBox.inside Q h _ (C.off k)
  rw [coord] at hc
  unfold Interval.Contains at hc; unfold clip; dsimp only
  specialize hv k; omega

theorem original {B : Box (Fin d)} (vis : C.visible g x z B) {v : Detour.Point m}
    (inside : Detour.Inside (C.clip g x B) v) : castBox Q B (C.lift g x z v) := by
  obtain ⟨u,_,hu⟩ := vis
  apply castBox.change Q hu
  · intro i hi
    rw [C.stay _ _ _ _ i hi,C.stay _ _ _ _ i hi]
  · intro i hi
    obtain ⟨k,rfl⟩ := C.all i hi
    have hc := castBox.inside Q hu _ (C.off k)
    rw [coord] at hc ⊢
    specialize inside k
    simp only [clip] at inside
    unfold Interval.Contains at hc ⊢; omega

theorem bounded : Detour.Bounded g.L.toNat A.D (C.projections g x z A) := by
  rintro _ ⟨a,⟨u,gu,cu⟩,rfl⟩ k
  have hc := C.clipped g x z gu cu k
  have hd := A.bound a (C.axis k)
  have := g.pos
  simp only [clip] at hc ⊢
  omega

theorem separated (r : Nat) (hr : 2 ≤ r) (sep : Separated A.B r) :
    Detour.Separated r (C.projections g x z A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ u v hu hv h
  by_cases e : a = b
  · rw [e]
  obtain ⟨w,ow,hw⟩ := C.original g x z ha hu
  obtain ⟨t,ot,ht⟩ := C.original g x z hb hv
  obtain ⟨i,far⟩ := sep e hw ht
  by_cases hi : Q i
  · have a1 := offset.bound Q ow i
    have a2 := offset.bound Q ot i
    rw [C.stay _ _ _ _ i hi] at a1 a2
    omega
  · obtain ⟨k,rfl⟩ := C.all i hi
    rw [offset.keep Q ow hi,offset.keep Q ot hi,coord,coord] at far
    specialize h k; omega

theorem unshaded {v : Detour.Point m} (hv : Detour.Grid g.L.toNat v) :
    Detour.Free (C.projections g x z A) v ↔ ¬ A.shade Q (C.lift g x z v) := by
  constructor
  · rintro h ⟨a,ha⟩
    exact h _ ⟨a,⟨v,hv,ha⟩,rfl⟩ (C.clipped g x z hv ha)
  · rintro h _ ⟨a,ha,rfl⟩ hv'
    exact h ⟨a,C.original g x z ha hv'⟩

def safe := Detour.Safe g.L.toNat (Detour.Free (C.projections g x z g.B))
    (C.projections g x z g.S)

theorem strong (hz : g.par z = x) {v : Detour.Point m} (hv : C.safe g x z v) :
    g.Strong x Q z (C.lift g x z v) :=
  ⟨C.lift_par g x z hz hv.1,C.stay g x z v,
    (C.unshaded g x z g.B hv.1).mp hv.2.1,(C.unshaded g x z g.S hv.1).mp hv.2.2⟩

theorem safe_read {y : Site d} (hy : g.Strong x Q z y) :
    C.safe g x z (C.read g x y) := by
  have h := C.read_grid g x hy.1
  refine ⟨h,(C.unshaded g x z g.B h).mpr ?_,(C.unshaded g x z g.S h).mpr ?_⟩ <;>
    rw [C.eq_lift g x z hy.1 hy.2.1]
  · exact hy.2.2.1
  · exact hy.2.2.2
end Chart
end
end Sandpile.Lattice
