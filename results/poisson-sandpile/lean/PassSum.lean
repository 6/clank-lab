import Assembly
import OnePass

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing

def through : Nat → List Pass
  | 0 => []
  | j+1 => (j+1,false)::(j+1,true)::through j

theorem mem_through (a : Pass) (j : Nat) : a ∈ through j ↔ 0 < a.1 ∧ a.1 ≤ j := by
  obtain ⟨k,b⟩ := a
  induction j with
  | zero => simp [through]; omega
  | succ j ih =>
    rw [through,List.mem_cons,List.mem_cons,ih]
    cases b <;> simp <;> omega

theorem nodup_through (j : Nat) : (through j).Nodup := by
  induction j with
  | zero => exact .nil
  | succ j ih => simp [through,mem_through,ih]

def accumulating (base : Site d → Nat) (f : Pass → Site d → Nat) :
    List Pass → Site d → Nat
  | [], x => base x
  | a::l,x => f a x + accumulating base f l x

theorem lap_add (f g : Site d → Nat) (x : Site d) :
    lap adj (fun y => f y + g y) x = lap adj f x + lap adj g x := by
  unfold lap total
  induction adj x with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
    omega

theorem lap_acc (base : Site d → Nat) (f : Pass → Site d → Nat) (l : List Pass) (x : Site d) :
    lap adj (accumulating base f l) x =
      lap adj base x + total (fun a => lap adj (f a) x) l := by
  induction l with
  | nil => simp [accumulating,total]
  | cons a l ih =>
    rw [show accumulating base f (a::l) = fun y => f a y + accumulating base f l y
      from rfl,lap_add,ih]
    simp only [total,List.map_cons,List.sum_cons]
    omega

structure Account (g : Scales d) where
  Q : Pass → Int
  pos : ∀ a, 0 < Q a / 2
  chain : ∀ a b, a ≠ b → (Q a ∣ Q b ∧ Q a ∣ Q b / 2) ∨
      (Q b ∣ Q a ∧ Q b ∣ Q a / 2)
  f : Pass → Site d → Nat
  ends : ∀ x, ∃ k, ∀ j, k ≤ j → ¬g.E j (g.addr j x)
  off : ∀ a : Pass, 0 < a.1 → ∀ x y, Near 1 y x →
    ¬g.E a.1 (g.addr a.1 x) → f a y = 0
  bound : ∀ a : Pass, 0 < a.1 → ∀ x, lap adj (f a) x ≤ 1
  paid : ∀ a : Pass, 0 < a.1 → ∀ x, 0 < lap adj (f a) x →
    ∃ i, Endpoints.colour (Q a) (x i) ∧
      ∀ p, p ≤ a.1 → g.G.incident 0 p x i

namespace Account
variable {g : Scales d} (b : Account g) (base : Site d → Nat)
def sum (x : Site d) : Nat := accumulating base b.f (through (b.ends x).choose) x

theorem flat {x y : Site d} (ne : Near 1 y x) (k l : Nat)
    (hk : ∀ j, k < j → ¬g.E j (g.addr j x)) (hl : k ≤ l) :
    accumulating base b.f (through l) y = accumulating base b.f (through k) y := by
  induction l with
  | zero => have : k = 0 := by omega
            rw [this]
  | succ l ih =>
    by_cases e : k = l+1
    · rw [e]
    have h := hk (l+1) (by omega)
    rw [through,accumulating,accumulating,b.off _ (by simp) _ _ ne h,
      b.off _ (by simp) _ _ ne h,ih (by omega),Nat.zero_add,Nat.zero_add]

theorem local_sum {x y : Site d} (ne : Near 1 y x) (k : Nat) (hk : (b.ends x).choose ≤ k) :
    b.sum base y = accumulating base b.f (through k) y := by
  let t := max k (b.ends y).choose
  have one := b.flat base ne k t (fun j hj => (b.ends x).choose_spec j (by omega))
    (Nat.le_max_left _ _)
  have two := b.flat base (x := y) (y := y) (by intro; omega)
    (b.ends y).choose t (fun j hj => (b.ends y).choose_spec j (by omega))
    (Nat.le_max_right _ _)
  exact two.symm.trans one

theorem value (x : Site d) (k : Nat) (hk : (b.ends x).choose ≤ k) :
    lap adj (b.sum base) x = lap adj base x +
      total (fun a => lap adj (b.f a) x) (through k) :=
  (PassData.lap_local (fun _ ne => b.local_sum base ne k hk)).trans (lap_acc _ _ _ _)

#print axioms value
end Account
end
end Sandpile.Lattice
