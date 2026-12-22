import TentBridge

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Packing
variable {D N R : Nat} {A M : Region d}

namespace PassData
variable (p : PassData)

def carry (M : Region d) := Carried M (10*p.D) p.R p.N
def repaired (M : Region d) (z : Site d) := ∃ a : p.Idx M, a.val z

theorem dichotomy {z : Site d} (hz : M z) : p.repaired M z ∨ p.carry M z := by
  by_cases r : ∃ A, Isolated M (10*p.D) p.R p.N A ∧ A z
  · obtain ⟨A,hA,h⟩ := r
    exact .inl ⟨(⟨A,hA⟩ : p.Idx M),h⟩
  exact .inr ⟨hz,r⟩

theorem member {a : p.Idx M} {z : Site d} (h : a.val z) : Inside (p.boxes M a) z := by
  apply expand_contains_pad
  intro i
  have ⟨_,_⟩ := (extrema a.property.1.1 i).1 z h
  unfold Interval.Contains Interval.pad
  dsimp only; omega

theorem single {a b : p.Idx M} {z : Site d}
    (ha : Inside (p.boxes M a) z) (hb : Inside (p.boxes M b) z) : a = b := by
  apply byContradiction; intro ne
  obtain ⟨_,h⟩ := p.sep M ne ha hb
  omega

variable {p : PassData} {Q : Int} (t : ∀ a : p.Idx M, p.Tent M a Q)
def delay (x : Site d) :=
  if e : ∃ a, Inside (p.boxes M a) (p.ix x) then (t e.choose).delay x else 0

theorem delay_on {x y : Site d} {a : p.Idx M} (h : Inside (p.boxes M a) (p.ix x))
    (near : Near 1 y x) : delay t y = (t a).delay y := by
  unfold delay; split
  · rename_i e
    by_cases same : e.choose = a
    · rw [same]
    have left : (t e.choose).delay y = 0 := by
      apply byContradiction; intro nz
      exact same (p.single ((t _).touch nz near) h)
    have right : (t a).delay y = 0 := by
      apply byContradiction; intro nz
      exact same (p.single e.choose_spec ((t a).touch nz (by intro i; omega)))
    exact left.trans right.symm
  · rename_i no
    symm; apply byContradiction; intro nz
    exact no ⟨a,(t a).touch nz (by intro i; omega)⟩

theorem delay_off {x y : Site d} (h : ¬(p.family M).has (p.ix x))
    (near : Near 1 y x) : delay t y = 0 := by
  unfold delay; split
  · rename_i e; apply byContradiction; intro nz
    exact h ⟨e.choose,(t e.choose).touch nz near⟩
  · rfl

theorem lap_local {x : Site d} {f g : Site d → Nat}
    (h : ∀ y, Near 1 y x → f y = g y) : lap adj f x = lap adj g x := by
  unfold lap total
  rw [h x (by intro; omega)]
  congr 1
  apply List.map_congr_left
  intro y hy
  obtain ⟨i,e⟩ := mem_adj.mp hy
  rw [h y (by intro k; have := e.bounds k; omega)]

theorem lap_zero (x : Site d) : lap adj (fun _ => 0) x = 0 := by
  unfold lap total
  induction adj x <;> simp_all

theorem lap_on {x : Site d} {a : p.Idx M} (h : Inside (p.boxes M a) (p.ix x)) :
    lap adj (delay t) x = lap adj (t a).delay x :=
  lap_local fun _ => delay_on t h

theorem pass_bound (x : Site d) :
    lap adj (delay t) x ≤ 1 ∧
    (0 < lap adj (delay t) x → (p.family M).has (p.ix x) ∧
      ∃ i, Endpoints.colour Q (x i)) := by
  by_cases h : (p.family M).has (p.ix x)
  · obtain ⟨a,e⟩ := h
    rw [lap_on t e]
    have u := (t a).upper x
    exact ⟨u.1,fun z => ⟨⟨a,e⟩,u.2 z⟩⟩
  · rw [lap_local (g := fun _ => 0) (fun _ => delay_off t h),lap_zero]
    omega

theorem pass_gain {x : Site d} (h : p.repaired M (p.ix x)) :
    lap adj (delay t) x ≤ -(10*(d:Int)) := by
  obtain ⟨a,e⟩ := h
  rw [lap_on t (p.member e)]
  exact (t a).repair e

#print axioms pass_bound
#print axioms pass_gain
end PassData
end
end Sandpile.Lattice
