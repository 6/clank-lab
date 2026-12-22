import Boxes
import Hierarchy

/-! Explicit nearest-neighbour lattice and physical parallel update. -/
namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Hierarchy Sandpile.Boxes Classical

abbrev Site (d : Nat) := Fin d → Int
variable {d : Nat}

def move (x : Site d) (i : Fin d) (s : Bool) : Site d :=
  fun k => if k = i then if s then x k + 1 else x k - 1 else x k

theorem step (x : Site d) (i : Fin d) (s : Bool) : StepOn x (move x i s) i := by
  constructor
  · cases s <;> simp [move]
  · intro j hj; simp [move,hj]

theorem ofStep {x y : Site d} {i : Fin d} (h : StepOn x y i) :
    ∃ s, y = move x i s := by
  rcases h.1 with a|a
  · refine ⟨false, ?_⟩
    funext k; by_cases e : k = i
    · subst k; simp [move,a]
    · simp [move,e,h.2 k e]
  · refine ⟨true, ?_⟩
    funext k; by_cases e : k = i
    · subst k; simp [move,a]
    · simp [move,e,h.2 k e]

def axes (d : Nat) := List.finRange d

def sides (x : Site d) (i : Fin d) := [move x i false, move x i true]

def adj (x : Site d) := (axes d).flatMap (sides x)

theorem mem_adj {x y : Site d} : y ∈ adj x ↔ Neighbour x y := by
  rw [adj,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,h⟩
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;> exact ⟨_,step _ _ _⟩
  · rintro ⟨i,h⟩
    obtain ⟨s,rfl⟩ := ofStep h
    exact ⟨i,List.mem_finRange i,by cases s <;> simp [sides]⟩

theorem adj_nodup (x : Site d) : (adj x).Nodup := by
  suffices ∀ l : List (Fin d), l.Nodup → (l.flatMap (sides x)).Nodup from
    this _ (List.nodup_finRange _)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro nd
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have miss (s : Bool) : move x i s ∉ l.flatMap (sides x) := by
      intro h
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
      have hj' : StepOn x (move x i s) j := by
        simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with eq|eq <;> rw [eq] <;> exact step _ _ _
      exact out ((step x i s).unique_axis hj' ▸ hj)
    have ne : move x i false ≠ move x i true := by
      intro h
      have := congrFun h i
      simp [move] at this
      omega
    simp [sides, List.nodup_cons, ne, show move x i false ∉ _ from miss false,
      show move x i true ∉ _ from miss true, ih rest] at *

@[simp] theorem degree (x : Site d) : (adj x).length = 2*d := by
  have aux (l : List (Fin d)) : (l.flatMap (sides x)).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [sides]; omega
  simp [adj,aux,axes]

def grid (L n : Nat → Int) (E : Nat → Site d → Prop) (H : Nat → Int → Prop) :
    Grid (Site d) (Fin d) where
  axes := axes d
  nbr := move
  parent j x i := x i / L j
  deferBlock := E
  incident j p x i := Hits (n j) (H p) (x i)

theorem parent_coord {b k a : Int} (pos : 0 < b) :
    a / b = k ↔ InBlock b k a := by
  have left := Int.le_ediv_iff_mul_le (a := k) (b := a) pos
  have right := Int.ediv_lt_iff_lt_mul (a := a) (b := k+1) pos
  rw [Int.mul_comm k] at left
  rw [Int.mul_comm (k+1)] at right
  unfold InBlock; omega

theorem lap_eq (h : Site d → Nat) (x : Site d) :
    lap adj h x = total (fun y => (h y : Int)) (adj x) - (2*(d : Int))*h x := by
  have aux (l : List (Site d)) :
      total (fun y => (h y : Int) - h x) l =
      total (fun y => (h y : Int)) l - l.length * (h x : Int) := by
    induction l with
    | nil => simp [total]
    | cons y l ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,
        Int.natCast_add,Int.natCast_one, Int.add_mul,Int.one_mul] at ih ⊢
      omega
  rw [lap,aux,degree]; simp

def fire (A : Site d → Nat) (t : Nat) (x : Site d) : Int :=
  if 2 * (d : Int) ≤ height adj A (count adj A t) x then 1 else 0

theorem count_step (A : Site d → Nat) (t : Nat) (x : Site d) :
    (count adj A (t+1) x : Int) = count adj A t x + fire A t x := by
  rw [count]; simp [fire,degree]; split <;> simp_all

theorem parallel (A : Site d → Nat) (t : Nat) (x : Site d) :
    height adj A (count adj A (t+1)) x =
      height adj A (count adj A t) x + total (fire A t) (adj x) -
      (2*(d : Int))*fire A t x := by
  have aux (l : List (Site d)) :
      total (fun y => (count adj A (t+1) y : Int)) l =
      total (fun y => (count adj A t y : Int)) l + total (fire A t) l := by
    induction l with
    | nil => simp [total]
    | cons y l ih =>
      simp only [total,List.map_cons,List.sum_cons,count_step] at ih ⊢
      omega
  change (A x : Int) + lap adj (count adj A (t+1)) x =
    (A x : Int) + lap adj (count adj A t) x + _ - _
  rw [lap_eq,lap_eq,aux,count_step,Int.mul_add]
  omega

def Sustained (A : Site d → Nat) := ∀ x k, ∃ t, k ≤ count adj A t x

structure Inputs (A : Site d → Nat) where
  L : Nat → Int
  n : Nat → Int
  E : Nat → Site d → Prop
  H : Nat → Int → Prop
  h : Site d → Nat
  r : Nat
  cert : Witness (grid L n E H) (fun x => (A x : Int) - lap adj h x) r

theorem main_of_inputs {A : Site d → Nat} (w : Inputs A) : Sustained A :=
  sustained (grid w.L w.n w.E w.H) A w.h w.r w.cert

#print axioms adj_nodup
#print axioms parallel
#print axioms main_of_inputs
end Sandpile.Lattice
