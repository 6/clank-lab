import Contacts
import Curl

/-!
Connect the existential decompositions of Curl.Exchange to the
explicit list of moves on the four circles. No choice of a
rotation of a circle is excluded, even at the cut.
-/
namespace Curl

def attempt (x : Runs) (i : Nat) : Option Block :=
  match x.drop i ++ x.take i with
  | a::b::t => some (b::a::t).flatten
  | _ => none

def listMoves (x : Runs) :=
  if 4 ≤ x.length then (List.range (x.length+1)).filterMap (attempt x) else []

theorem lists (x : Runs) (b : Block) : b ∈ listMoves x ↔ Exchange x b := by
  unfold listMoves
  split
  next large =>
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i,_,ok⟩
      unfold attempt at ok
      split at ok
      next a c t h =>
        exact ⟨large,x.take i,x.drop i,a,c,t,(List.take_append_drop _ _).symm,h,
          (Option.some.inj ok).symm⟩
      next => contradiction
    · rintro ⟨_,l,r,a,c,t,rfl,h,rfl⟩
      refine ⟨l.length,by simp; omega,?_⟩
      simp [attempt,h]
  next small =>
    simp [Exchange,small]

def enumerate : Circles → List Marks
  | [] => []
  | x::t => (listMoves x).map (· :: read t) ++ (enumerate t).map (x.flatten :: ·)

theorem complete (t : Circles) (z : Marks) : z ∈ enumerate t ↔ Act t z := by
  induction t generalizing z with
  | nil => constructor <;> intro h <;> cases h
  | cons x t ih =>
    simp only [enumerate,List.mem_append,List.mem_map,lists,ih]
    constructor
    · rintro (⟨_,e,rfl⟩|⟨_,e,rfl⟩)
      · exact .here e
      · exact .there e
    · intro a
      cases a with
      | here e => exact .inl ⟨_,e,rfl⟩
      | there e => exact .inr ⟨_,e,rfl⟩
end Curl

namespace Knot
open Swaps Curl
def circles := pos.map blocks
def marks (p : Pos) (j : Nat) := pos.map (swapCircuit p j)

def indices := pos.flatMap fun p =>
  if 4 ≤ (blocks p).length then (List.range (blocks p).length).map fun j => (p,j)
  else []

def covered (z : Marks) :=
  indices.any fun (p,j) => decide (4 ≤ (blocks p).length) &&
    decide (j < (blocks p).length) && z == marks p j

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem requests : weight circles = complexity ∧
    (enumerate circles).all covered = true ∧
    (enumerate circles).eraseDups.length = 12 ∧
    indices.length = 12 ∧
    indices.all (fun (p,j) => (enumerate circles).contains (marks p j)) = true := by
  decide +kernel

theorem every {z : Marks} (h : Act circles z) :
    ∃ p j, active p j ∧ z = marks p j := by
  have cov := List.all_eq_true.mp requests.2.1 z ((complete _ _).mpr h)
  obtain ⟨⟨p,j⟩,_,ok⟩ := List.any_eq_true.mp cov
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨p,j,ok⟩

end Knot

namespace Knot
open Swaps Curl
abbrev Evaluator := Marks → Coeffs

def Reads (V : Evaluator) :=
  ∀ p j, active p j → realizes p j = true →
    regular (changed (select p j)) = true →
    V (marks p j) = computed (changed (select p j))

theorem image {V : Evaluator} (h : Reads V) {w : Coeffs}
    (hw : (View.mk circles V).move w) : w ∈ choices := by
  obtain ⟨z,hz,rfl⟩ := hw
  obtain ⟨p,j,act,rfl⟩ := every hz
  change V (marks p j) ∈ choices
  rw [h _ _ act (covers act) (products _).1]
  exact Knot.images _

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem occurs {p j} (a : active p j) : Act circles (marks p j) := by
  have h : (p,j) ∈ indices := by
    apply List.mem_flatMap.mpr
    have all : ∀ q : Pos, q ∈ pos := by decide
    refine ⟨p,all p,?_⟩
    rw [ite_eq_left a.1]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr a.2,rfl⟩
  exact (complete _ _).mp (List.contains_iff_mem.mp (List.all_eq_true.mp requests.2.2.2.2 _ h))

theorem outputs {V : Evaluator} (h : Reads V) (w : Coeffs) :
    (View.mk circles V).move w ↔ w ∈ choices := by
  refine ⟨image h, ?_⟩
  have found : ∀ b ∈ choices, ∃ p : Pos, ∃ j : Fin 6, active p j ∧ prediction (select p j) = b := by
    intro b hb
    simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl <;> unfold active <;> decide +kernel
  intro hw
  obtain ⟨p,j,a,rfl⟩ := found w hw
  refine ⟨_,occurs a,?_⟩
  rw [show (View.mk circles V).value = V by rfl,h _ _ a (covers a) (products _).1,
    computed,(products _).2]
  rfl

def lookup (z : Marks) : Coeffs :=
  ((indices.find? fun (p,j) => marks p j == z).map fun (p,j) =>
    prediction (select p j)).getD original

theorem consistent : Reads lookup := by
  have check : ∀ p : Pos, ∀ j : Fin 6,
      decide (4 ≤ (blocks p).length) = true →
      lookup (marks p j) = prediction (select p j) := by decide +kernel
  have bound : ∀ q : Pos, (blocks q).length ≤ 6 := by decide +kernel
  intro p j a _ _
  rw [computed,(products _).2]
  exact check p ⟨j, Nat.lt_of_lt_of_le a.2 (bound p)⟩ (decide_eq_true a.1)

end Knot
