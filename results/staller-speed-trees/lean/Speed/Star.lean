import Speed.Game
open T

namespace Star

-- The list stores half the even lengths minus one.
def path : Nat → T
  | 0 => tip
  | n+1 => add tip (path n)

def spider : List Nat → T
  | [] => tip
  | n::ns => add (spider ns) (path n)

theorem reverseSplit {k m x y} (s : Split k m x y) : Split k m y x := by
  induction s with
  | nil => exact .nil
  | skip _ i => exact .skip i
  | left _ i => exact .right i
  | right _ i => exact .left i

theorem pathFits (n k m : Nat) : Fits k (path n) m ↔ n ≤ m ∧ m < 2^k := by
  induction n generalizing m with
  | zero => exact ⟨fun h => ⟨Nat.zero_le _,h.bound⟩,fun h => leafMask h.2⟩
  | succ n ih =>
    rw [path,branchOK]
    constructor
    · rintro ⟨x,y,z,s,_,f,l⟩
      have := (ih z).mp f
      have := s.bounds
      omega
    · rintro ⟨l,h⟩
      exact ⟨0,m,n,reverseSplit (zeroSplit h),leafMask (positive k),
        (ih n).mpr (by omega),l⟩

theorem spiderFits (ns : List Nat) (k m : Nat) :
    Fits k (spider ns) m ↔ Pack k m (ns.map Nat.succ) := by
  induction ns generalizing m with
  | nil => exact ⟨fun h => .nil h.bound,fun h => leafMask h.bound⟩
  | cons n ns ih =>
    rw [spider,branchOK,List.map_cons]
    constructor
    · rintro ⟨x,y,z,s,g,f,r⟩
      have := (pathFits n k z).mp f
      exact .cons s ((ih x).mp g) (by omega)
    · intro w
      cases w with
      | cons s p e =>
        have := s.bounds
        exact ⟨_,_,n,s,(ih _).mpr p,(pathFits n k n).mpr (by omega),e⟩

theorem exactValue (bdk : BDK35) (ns : List Nat) (k : Nat) :
    byMove (sd (spider ns)) (k+1) ↔ greedy k (ns.map Nat.succ) = true := by
  rw [subdivisionGame bdk,roundsOK,completeGreedy]
  simp only [spiderFits]

theorem finite (bdk : BDK35) (ns : List Nat) :
    byMove (sd (spider ns)) ((ns.map Nat.succ).sum+1) := by
  have pathSize (n : Nat) : edges (path n) = n := by
    induction n <;> simp_all [path,edges]
  have e : edges (spider ns) = (ns.map Nat.succ).sum := by
    induction ns <;> simp_all [spider,edges] <;> omega
  rw [subdivisionGame bdk,←e]
  exact enough _

end Star
