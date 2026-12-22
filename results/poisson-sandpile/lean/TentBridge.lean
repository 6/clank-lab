import Projection
import BoxLocal

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Packing
variable {D N R : Nat} {A M : Region d}

open Sandpile.Tents Sandpile.Endpoints

theorem lap_bridge (f : Site d → Int) (pos : ∀ y, 0 ≤ f y) (x : Site d) :
    lap adj (fun y => (f y).toNat) x = laplacian f x := by
  suffices ∀ l : List (Fin d),
      total (fun y => ((f y).toNat:Int) - (f x).toNat) (l.flatMap (sides x)) =
      (l.map (axisDiff f x)).sum from this (axes d)
  intro l
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have em : move x i false = shift x i (-1) := by funext k; simp [move,shift,Int.sub_eq_add_neg]
    have ep : move x i true = shift x i 1 := by funext k; simp [move,shift]
    simp only [List.flatMap_cons,sides,List.cons_append,List.nil_append,total,
      List.map_cons,List.sum_cons,em,ep,axisDiff,Int.toNat_of_nonneg (pos _)] at ih ⊢
    omega

namespace PassData
variable (p : PassData)
def ix (x : Site d) : Site d := fun i => x i / p.n

structure Tent (M : Region d) (a : p.Idx M) (Q : Int) where
  hd : 0 < d
  paths : Tents.Family d
  plans : ∀ i, ∃ P, (∀ u, u ∈ P ↔ Project a.val p.n i u) ∧
    Spec P (10*d) (budget d p.D p.N p.n) Q (paths i)
  pad : reach (budget d p.D p.N p.n) Q ≤ (↑(p.R/5):Int)*p.n

theorem request (hd : 0 < d) (Q : Int) (hq : 0 < Q)
    (pad : reach (budget d p.D p.N p.n) Q ≤ (↑(p.R/5):Int)*p.n)
    (a : p.Idx M) : Nonempty (p.Tent M a Q) := by
  have mk (i : Fin d) : ∃ rs, ∃ P, (∀ u, u ∈ P ↔ Project a.val p.n i u) ∧
      Spec P (10*d) (budget d p.D p.N p.n) Q rs := by
    obtain ⟨P,h,e⟩ := projection p.unit a.property.1.1 i
    obtain ⟨rs,ok⟩ := exists_requests_of_length P _ _ _ _ Q hd hq h
    exact ⟨rs,P,e,ok⟩
  exact ⟨hd,fun i => (mk i).choose,fun i => (mk i).choose_spec,pad⟩

namespace Tent
variable {p : PassData} {a : p.Idx M} {Q : Int} (t : p.Tent M a Q)
def delay (x : Site d) := (hC t.hd t.paths x).toNat

theorem touch {x y : Site d} (nonzero : t.delay y ≠ 0)
    (near : Near 1 y x) : Inside (p.boxes M a) (p.ix x) := by
  apply expand_contains_pad
  intro i
  obtain ⟨P,e,s⟩ := t.plans i
  have nz : g (t.paths i) (y i) ≠ 0 := by
    have := hC_le t.hd t.paths y i
    unfold delay at nonzero; omega
  obtain ⟨z,hz,l,u⟩ := s.near_support_blocks nz
    (show y i - 1 ≤ x i ∧ x i ≤ y i + 1 by have := near i; omega)
    (by have := p.unit; omega) t.pad
  obtain ⟨b,hb,eq⟩ := (e z).mp hz
  have ⟨_,_⟩ := (extrema a.property.1.1 i).1 b hb
  unfold Interval.Contains Interval.pad ix
  dsimp only; omega

theorem value (x : Site d) :
    lap adj t.delay x = laplacian (hC t.hd t.paths) x :=
  lap_bridge _ (hC_nonneg t.hd t.paths) x

theorem upper (x : Site d) :
    lap adj t.delay x ≤ 1 ∧ (0 < lap adj t.delay x → ∃ i, colour Q (x i)) := by
  rw [t.value]
  refine ⟨laplacian_hC_le_one _ _ _ ?_,colour_of_laplacian_pos _ _ _ (fun _ => colour Q) ?_⟩
  · intro i; obtain ⟨_,_,s⟩ := t.plans i; exact s.distinct
  · intro i; obtain ⟨_,_,s⟩ := t.plans i; exact s.coloured

theorem repair {x : Site d} (h : a.val (p.ix x)) :
    lap adj t.delay x ≤ -(10*(d:Int)) := by
  rw [t.value]
  refine laplacian_hC_on_blocks _ _ _ (Project a.val p.n)
    (fun i => ⟨_,h,rfl⟩) ?_ ?_
  · intro i u hu; obtain ⟨_,e,s⟩ := t.plans i; exact s.avoids u ((e u).mpr hu)
  · intro i u hu; obtain ⟨_,e,s⟩ := t.plans i
    exact Nat.le_of_eq (s.multiplicity u ((e u).mpr hu)).symm

#print axioms repair
#print axioms upper
#print axioms touch
end Tent
end PassData
end
end Sandpile.Lattice

