import Schedule

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing
open Sandpile.Endpoints

namespace Schedule
variable (u : Schedule d) (w : Field d) (s r : Nat)

def finite (X : Nat → Region d) :=
  ∀ x, ∃ k, ∀ j, k ≤ j → ¬(u.slice j (X j)).blocked (u.origin j x)
def stops (X : Nat → Region d) :=
  ∀ x, ∃ k, ∀ j, k ≤ j → ¬X j (u.origin j x)

variable (hd : 0 < d)

def plans (a : Pass) (ha : 0 < a.1) (M : Region d)
    (i : (u.data a).Idx M) : (u.data a).Tent M i (u.Q a) :=
  Classical.choice ((u.data a).request hd (u.Q a) (by have := u.qpos a; omega)
    (u.pad a ha) i)

def delay (X : Nat → Region d) (a : Pass) : Site d → Nat :=
  if h : 0 < a.1 then PassData.delay (u.plans hd a h (u.input (X a.1) a)) else fun _ => 0

theorem inside {a : Pass} {M : Region d} (x : Site d) :
    ((u.data a).family (u.input M a)).has ((u.data a).ix x) →
    (u.slice a.1 M).blocked (u.origin a.1 x) := by
  obtain ⟨j,t⟩ := a
  cases t
  · exact Or.inl
  · exact Or.inr

variable (fin : u.finite (u.marks w s r))

def account : Account (u.build w s r) where
  Q := u.Q
  pos := u.qpos
  chain := u.chain
  f := u.delay hd (u.marks w s r)
  ends := by
    intro x; obtain ⟨k,f⟩ := fin x
    exact ⟨k,fun j hj => by rw [u.address]; exact f j hj⟩
  off := by
    intro a ha x y near outside
    rw [u.address] at outside
    unfold delay; split
    · exact PassData.delay_off _ (fun h => outside (u.inside x h)) near
    · contradiction
  bound := by
    intro a ha x
    unfold delay; split
    · exact (PassData.pass_bound _ _).1
    · contradiction
  paid := by
    intro a ha x bill
    unfold delay at bill; split at bill
    · rename_i e
      obtain ⟨_,i,c⟩ := (PassData.pass_bound (u.plans hd a e
        (u.input (u.marks w s r a.1) a)) x).2 bill
      refine ⟨i,c,fun j hj => ⟨x i,u.mono j a.1 hj _ (u.planes _ ha _ c),?_⟩⟩
      change InBlock (u.n 0) (x i) (x i)
      simp [u.start,InBlock]; omega
    · contradiction

theorem gain (a : Pass) (ha : 0 < a.1) (x : Site d)
    (e : (u.data a).repaired (u.input (u.marks w s r a.1) a) (u.origin a.1 x)) :
    (u.account w s r hd fin).Gain x := by
  refine ⟨a,ha,?_⟩
  change lap adj (u.delay hd (u.marks w s r) a) x ≤ _
  unfold delay; split
  · exact PassData.pass_gain _ e
  · contradiction

theorem advance (x : Site d) (no : ¬(u.account w s r hd fin).Gain x)
    (j : Nat) (hj : 0 < j) (h : u.marks w s r j (u.origin j x)) :
    u.marks w s r (j+1) (u.origin (j+1) x) := by
  rcases (u.data (j,false)).dichotomy h with a|left
  · exact (no (u.gain w s r hd fin (j,false) hj x a)).elim
  rcases (u.data (j,true)).dichotomy left with b|right
  · exact (no (u.gain w s r hd fin (j,true) hj x b)).elim
  rw [marks]
  refine .inr (.inl ⟨u.origin j x,?_,right⟩)
  have e := u.address w s r (j+1) x
  rw [Scales.addr,u.address] at e
  exact e

theorem ready (endmark : u.stops (u.marks w s r)) :
    Ready (u.build w s r) (u.account w s r hd fin) w s r (u.marks w s r) := by
  constructor
  · intro x e; rw [marks,u.address]
    exact .inl ⟨rfl,x,rfl,e⟩
  · intro j hj x hx
    rw [u.address] at hx
    apply byContradiction; intro no
    obtain ⟨k,last⟩ := endmark x
    have all (l : Nat) : u.marks w s r (j+l) (u.origin (j+l) x) := by
      induction l with
      | zero => exact hx
      | succ l ih => exact u.advance w s r hd fin x no (j+l) (by omega) ih
    exact last (j+k) (by omega) (all k)
  · intro j hj x no
    have f : (u.slice j (u.marks w s r j)).Seeded x (u.full w j) ((r-(j+1):Nat):Int) := by
      apply byContradiction; intro neg
      apply no; rw [marks]; exact .inr (.inr ⟨hj,neg⟩)
    have eq : flagged (u.build w s r) w j = u.full w j := by
      funext y; simp only [flagged,full,u.address]
    rw [eq]; exact f

theorem realize {A : Site d → Nat} (dom : Dominates w A s r) (sum : s+r = d)
    (hr : 0 < r) (room : 9 ≤ s) (last : u.stops (u.marks w s r))
    (eventual : u.finite (u.marks w s r)) : Nonempty (Inputs A) :=
  (u.ready w s r (by omega) eventual last).activate dom sum hr room

#print axioms realize
end Schedule
end
end Sandpile.Lattice
