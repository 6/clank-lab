import Lattice

/-! A deterministic lower bound via one reserved grain per used edge. -/
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : Nat} (A : Site d → Nat)

def mark : Nat → Site d → Site d → Int
  | 0, _, _ => 0
  | t+1, x, y => if fire A t y = 1 then 1 else if fire A t x = 1 then 0 else mark t x y

def flow (t : Nat) (x y : Site d) : Int :=
  mark A t x y + (count adj A t x : Int) - count adj A t y

theorem fire_bit (t : Nat) (x : Site d) : fire A t x = 0 ∨ fire A t x = 1 := by
  unfold fire; split <;> simp

theorem mark_bit (t : Nat) (x y : Site d) : mark A t x y = 0 ∨ mark A t x y = 1 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih => rw [mark]; repeat' first | omega | split

theorem used (t : Nat) (x y : Site d) :
    (if 0 < count adj A t x then (1:Int) else 0) ≤ flow A t x y + flow A t y x := by
  induction t with
  | zero => simp [flow,mark,count]
  | succ t ih =>
    unfold flow at *
    rw [mark,mark]
    have := count_step A t x
    have := mark_bit A t x y
    have := mark_bit A t y x
    have := fire_bit A t x
    split at ih <;> repeat' first | omega | split

theorem flow_bound (t : Nat) (x : Site d) :
    total (flow A t x) (adj x) ≤ A x := by
  induction t with
  | zero =>
    suffices ∀ l, total (flow A 0 x) l = 0 by rw [this]; omega
    intro l
    induction l <;> simp_all [total,flow,mark,count]
  | succ t ih =>
    have recalc (l : List (Site d)) :
        total (flow A (t+1) x) l ≤
          if fire A t x = 1 then (l.length : Int) -
            total (fun y => (count adj A t y : Int) - count adj A t x) l
          else total (flow A t x) l := by
      induction l with
      | nil => simp [total]
      | cons y l hl =>
        have hm := mark_bit A t x y
        have fx := fire_bit A t x
        have fy := fire_bit A t y
        simp only [total,List.map_cons,List.sum_cons,List.length_cons,
          Int.natCast_add,Int.natCast_one] at hl ⊢
        unfold flow at hl ⊢
        rw [mark]
        have := count_step A t x
        have := count_step A t y
        split at hl <;> repeat' first | omega | split
    specialize recalc (adj x)
    split at recalc
    · rename_i fired
      unfold fire at fired
      split at fired
      · rename_i legal; unfold height at legal; simp only [degree,Int.natCast_mul] at recalc; omega
      · omega
    · omega

theorem cancel (x : Site d) (i : Fin d) (s : Bool) : move (move x i s) i (!s) = x := by
  funext k; by_cases e : k = i <;> cases s <;> simp [move,e]

theorem commute (x : Site d) (i j : Fin d) (s b : Bool) :
    move (move x j b) i s = move (move x i s) j b := by
  funext k
  by_cases e : k = i <;> by_cases f : k = j <;> cases s <;> cases b <;>
    simp [move,e,f] <;> omega

def shift (i : Fin d) (s : Bool) (x : Site d) := move x i s

theorem shifted_adj (x : Site d) (i : Fin d) (s : Bool) :
    adj (move x i s) = (adj x).map (shift i s) := by
  simp only [adj,List.map_flatMap]
  apply congrArg (fun f => (axes d).flatMap f)
  funext j
  simp [sides,shift,commute x i j]

theorem shifted_count (t : Nat) (i : Fin d) (s : Bool) (x : Site d) :
    count adj (A ∘ shift i s) t x = count adj A t (move x i s) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [count,height,total,shifted_adj,List.map_map,ih,List.length_map]
    rfl

theorem shifted_fire (t : Nat) (i : Fin d) (s : Bool) (x : Site d) :
    fire (A ∘ shift i s) t x = fire A t (move x i s) := by
  simp only [fire,height,total,shifted_adj,List.map_map,shifted_count]
  rfl

theorem shifted_flow (t : Nat) (i : Fin d) (s : Bool) (x y : Site d) :
    flow (A ∘ shift i s) t x y = flow A t (move x i s) (move y i s) := by
  have h : mark (A ∘ shift i s) t x y = mark A t (move x i s) (move y i s) := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [mark,shifted_fire,ih]
  simp only [flow,h,shifted_count]

theorem count_le (t : Nat) (x : Site d) : count adj A t x ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => have := count_step A t x; have := fire_bit A t x; omega

#print axioms flow_bound
#print axioms used
#print axioms shifted_flow
end Sandpile.Lattice
