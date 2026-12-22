import Window
import BitProduct
import PoissonField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

open Classical Sandpile.Packing

open Sandpile.Boxes Sandpile.Hierarchy
variable {μ : Measure (Bits d)} [IsProbabilityMeasure μ]

namespace Schedule
variable {u : Schedule d} {s r j : ℕ} {x y : Site d} {a b : Bits d}

def Past (u : Schedule d) (j : ℕ) (x : Site d) (a b : Bits d) :=
  ∀ i ∈ u.window (j+1) 2 x, i.1 ≤ j → a i = b i

def Local (u : Schedule d) (s r j : ℕ) :=
  ∀ i, Reads {a | u.X s r j a i} (u.window j 2 i)

theorem Local.carry (h : u.Local s r j) (y : Site d) :
    Reads {a | u.input (u.X s r j a) (j,true) y} (u.window j (2+u.rad j false) y) := by
  intro a b eq
  apply ((u.data (j,false)).locality _).2
  intro z hz
  apply h z a b
  intro i hi
  obtain ⟨l,n⟩ := u.mem_window.mp hi
  exact eq i (u.mem_window.mpr ⟨l,(hz.add n).mono (by unfold rad data; dsimp; omega)⟩)

theorem Past.child (p : u.Past j x a b) (hy : addr (u.L j) y = x) {k : ℕ}
    (hk : k ≤ u.L j) {i : Key d} (hi : i ∈ u.window j k y) : a i = b i := by
  obtain ⟨e,h⟩ := u.mem_window.mp hi
  have t := addr_near (show 0 < u.L j by have := u.pos j; omega) hk h
  rw [u.next_addr,hy] at t
  exact p i (u.mem_window.mpr ⟨by omega,t.mono (by decide)⟩) e

theorem Past.both (p : u.Past j x a b) (pad : u.Padding) (h : u.Local s r j)
    (hy : addr (u.L j) y = x) {z : Site d} (hz : Near 1 y z) :
    ((u.small j (u.X s r j a)).has z ↔ (u.small j (u.X s r j b)).has z) ∧
    ((u.big j (u.X s r j a)).has z ↔ (u.big j (u.X s r j b)).has z) ∧
    (u.out j (u.X s r j a) z ↔ u.out j (u.X s r j b) z) := by
  have w := pad.wide j
  constructor
  · apply ((u.data (j,false)).locality _).1
    intro t ht
    apply h t a b
    intro i hi
    obtain ⟨e,n⟩ := u.mem_window.mp hi
    apply p.child hy w
    exact u.mem_window.mpr ⟨e,((hz.add ht).add n).mono (by unfold rad data; dsimp; omega)⟩
  · apply (u.data (j,true)).locality
    intro t ht
    apply h.carry t a b
    intro i hi
    obtain ⟨e,n⟩ := u.mem_window.mp hi
    apply p.child hy w
    exact u.mem_window.mpr ⟨e,((hz.add ht).add n).mono (by unfold rad data; dsimp; omega)⟩

theorem shade_eq {P : ℤ → Prop} {F G : Family d P} (Q : Fin d → Prop)
    (h : ∀ z, Near 1 y z → (F.has z ↔ G.has z)) :
    F.shade Q y ↔ G.shade Q y := by
  have aux (A : Family d P) : A.shade Q y ↔ ∃ z, offset Q y z ∧ A.has z := by
    constructor
    · rintro ⟨i,z,e,hz⟩; exact ⟨z,e,i,hz⟩
    · rintro ⟨z,e,i,hz⟩; exact ⟨i,z,e,hz⟩
  rw [aux,aux]
  apply exists_congr; intro z
  exact and_congr_right fun e => h z fun i => by have := offset.bound Q e i; omega

theorem Past.strong (p : u.Past j x a b) (pad : u.Padding) (h : u.Local s r j)
    (Q : Fin d → Prop) (z y : Site d) :
    (u.slice j (u.X s r j a)).Strong x Q z y ↔
      (u.slice j (u.X s r j b)).Strong x Q z y := by
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro _
  exact and_congr (not_congr (shade_eq Q fun _ n => (p.both pad h hy n).2.1))
    (not_congr (shade_eq Q fun _ n => (p.both pad h hy n).1))

theorem Past.defect (p : u.Past 0 x a b) :
    u.defect (readField a) s x ↔ u.defect (readField b) s x := by
  apply exists_congr
  intro y; apply and_congr_right; intro e
  have eq : badCount (readField a).P y = badCount (readField b).P y := by
    apply congrArg List.length
    apply List.filter_congr
    intro z hz
    have h : Near 1 y z := by
      obtain ⟨i,t⟩ := mem_adj.mp hz
      exact fun k => by have := offset.bound (fun _ => True) (.inr ⟨i,trivial,t⟩) k; omega
    have hn := addr_near (u.unit 1) (u.unit 1) h
    change Near 1 (u.origin 1 y) (u.origin 1 z) at hn
    rw [e] at hn
    have bit := p (0,z) (u.mem_window.mpr ⟨Nat.zero_le _,hn.mono (by decide)⟩) le_rfl
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,decide_eq_true_eq]; exact iff_of_eq (congrArg (fun v => v = true) bit)
  rw [eq]

theorem local_marks (pad : u.Padding) (s r j : ℕ) : u.Local s r j := by
  induction j with
  | zero => intro i a b _; simp [X,marks]
  | succ j h =>
    intro x a b eq
    have p : u.Past j x a b := fun i hi _ => eq i hi
    simp only [Set.mem_ofPred_eq,X,marks]
    apply or_congr
    · apply and_congr_right; rintro rfl; exact p.defect
    apply or_congr
    · apply exists_congr
      intro y; apply and_congr_right; intro hy
      exact (p.both pad h hy (show Near 1 y y by intro i; omega)).2.2
    apply and_congr_right; intro _
    apply not_congr
    apply forall_congr'; intro Q
    apply forall_congr'; intro _
    apply forall_congr'; intro z
    apply forall_congr'; intro _
    apply exists_congr; intro y
    rw [show (u.slice j (u.marks (readField a) s r j)).Strong x Q z y ↔
              (u.slice j (u.marks (readField b) s r j)).Strong x Q z y from p.strong pad h Q z y]
    apply and_congr_right; intro st
    apply forall_congr'; intro t
    apply forall_congr'; intro ht
    have hy : addr (u.L j) y = x := st.1
    have ht' := u.next_addr j t
    rw [ht,hy] at ht'
    have bit := eq (j+1,t) (u.mem_window.mpr ⟨le_rfl,by
      change Near 2 x (u.origin (j+1) t); rw [← ht']; intro i; omega⟩)
    simp [readField,bit]

#print axioms local_marks

end Schedule
end
end Sandpile.Lattice
