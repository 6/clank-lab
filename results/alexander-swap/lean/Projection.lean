import Masks

/-! The projection of the 17-crossing knot. 17 denotes no deletion. -/
namespace Knot
open Maps
def braid : List Int := [1,1,3,3,-2,1,1,3,3,-2,1,1,1,3,3,3,-2]

def position (p : Nat) := (List.range braid.length).filter fun j =>
  let x := (braid[j]?.getD 0).natAbs
  x == p || x == p + 1

def circuit (vs : List Nat) := vs.zip (vs.drop 1 ++ vs.take 1)
def edges := (List.range 4).flatMap fun p => circuit (position p)
def vertices (v : Nat) := (List.range 17).erase v
def residual (v : Nat) := edges.filter fun e => e.1 != v && e.2 != v

/-- All possible little sides, in order starting next to v. [] means
a constant coloring. The negative crossings have no nonempty choices. -/
def little : Nat → Cases
  | 0 => [[1]]
  | 1 => [[0]]
  | 2 => [[3]]
  | 3 => [[2]]
  | 5 => [[6]]
  | 6 => [[5]]
  | 7 => [[8]]
  | 8 => [[7]]
  | 10 => [[11],[11,12]]
  | 11 => [[10],[12]]
  | 12 => [[11],[11,10]]
  | 13 => [[14],[14,15]]
  | 14 => [[13],[15]]
  | 15 => [[14],[14,13]]
  | _ => []

def allowed (v : Nat) : Cases := [] :: little v
def good (v : Nat) := passes 17 (vertices v) (residual v) (allowed v)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem passes_all : ∀ v : Fin 18, good v.val = true := by decide +kernel

theorem cuts (v : Fin 18) (f : Nat → Bool) (h : cut f (residual v.val) ≤ 2) :
    Admits (vertices v.val) (allowed v.val) f :=
  from_pass (passes_all v) f h

end Knot

namespace Knot
open Maps

def Constant (vs : List Nat) (f : Nat → Bool) := ∃ b, ∀ u ∈ vs, f u = b

theorem primeCut (f : Nat → Bool) (h : cut f edges ≤ 2) :
    Constant (List.range 17) f := by
  have eq : residual 17 = edges := by decide +kernel
  rw [← eq] at h
  obtain ⟨xs,hxs,p,hp⟩ := cuts ⟨17, by decide⟩ f h
  change xs ∈ [[]] at hxs
  simp only [List.mem_singleton] at hxs
  subst xs
  refine ⟨p, fun u hu => ?_⟩
  have hv : u ∈ vertices 17 := by
    simpa [vertices, List.erase_of_not_mem (show 17 ∉ List.range 17 by decide)] using hu
  simpa using hp u hv

/-- The sequence v::xs runs along consecutive equal letters of the
braid in one direction, linked by a full bigon at each step. -/
def along (forward : Bool) (i j : Nat) : Bool :=
  let a := if forward then i else j
  let b := if forward then j else i
  a+1 == b && braid[a]? == braid[b]? && edges.count (a,b) == 2

def Twist (v : Nat) (xs : List Nat) : Bool :=
  let chain := (v::xs).zip xs
  (xs.length == 1 || xs.length == 2) &&
    (chain.all (fun e => along true e.1 e.2) ||
     chain.all (fun e => along false e.1 e.2))

theorem little_twists : ∀ v : Fin 17, (little v).all (Twist v) = true := by decide +kernel

theorem twistCut (v : Fin 17) (f : Nat → Bool) (small : cut f (residual v) ≤ 2)
    (both : ¬ Constant (vertices v) f) :
    ∃ xs, Twist v xs = true ∧ ∃ p : Bool,
      ∀ u ∈ vertices v, f u = (xs.contains u ^^ p) := by
  obtain ⟨xs,hxs,p,hp⟩ := cuts ⟨v.val,by omega⟩ f small
  change xs ∈ [] :: little v at hxs
  rcases List.mem_cons.mp hxs with h | h
  · subst xs
    exact (both ⟨p, fun u hu => by simpa using hp u hu⟩).elim
  · exact ⟨xs, List.all_eq_true.mp (little_twists v) xs h, p, hp⟩

end Knot
