import PassCost

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing

namespace Account
variable {g : Scales d} (b : Account g)

def Gain (x : Site d) := ∃ a : Pass, 0 < a.1 ∧ lap adj (b.f a) x ≤ -(10*(d:Int))

variable (A base : Site d → Nat)
def init (x : Site d) : Int := A x - lap adj base x
def shifted (x : Site d) : Int := A x - lap adj (b.sum base) x

theorem credit (x : Site d) :
    ∃ k, init A base x ≤ b.shifted A base x + (b.bills x k).length ∧
      (b.Gain x → init A base x + 10*d ≤ b.shifted A base x + (b.bills x k).length) := by
  by_cases h : b.Gain x
  · obtain ⟨a,ha,neg⟩ := h
    let k := max (b.ends x).choose a.1
    have ha' := (mem_through a k).mpr ⟨ha,Nat.le_max_right _ _⟩
    have ⟨u,w⟩ := b.costs x k
    have := w a ha' neg
    refine ⟨k,?_⟩
    unfold init shifted
    rw [b.value base x k (Nat.le_max_left _ _)]
    omega
  · let k := (b.ends x).choose
    have := (b.costs x k).1
    refine ⟨k,?_,fun e => (h e).elim⟩
    unfold init shifted
    rw [b.value base x k (Nat.le_refl _)]
    omega

theorem seed_at (hd : 0 < d) {x : Site d}
    (safe : -(4*(d:Int)) ≤ init A base x)
    (ok : b.Gain x ∨ 3*(d:Int) ≤ init A base x) : seed g.G (b.shifted A base) x := by
  obtain ⟨k,bd,cr⟩ := b.credit A base x
  have := b.cap hd x k
  change (↑(adj x).length:Int) ≤ _
  rw [degree]
  rcases ok with h|h
  · specialize cr h; omega
  · omega

theorem retained_height (hd : 0 < d) (r : Nat) (j : Nat) (x : Site d)
    (safe : -(4*(d:Int)) ≤ init A base x)
    (ok : b.Gain x ∨ 2*(d:Int) ≤ init A base x + r)
    (avoid : ∀ k, k < j → ¬g.E k (g.addr k x)) :
    Hierarchy.lower g.G (b.shifted A base) r j 0 x ∧
    Hierarchy.lower g.G (b.shifted A base) r (j+1) 2 x := by
  obtain ⟨k,bd,cr⟩ := b.credit A base x
  obtain ⟨axis,h,pay⟩ := b.assigned hd x k
  apply retained_bound _ _ _ _ _ x b.Q b.pos b.chain axis (b.bills x k)
    ((nodup_through k).filter _) h _ pay
  · change (↑(adj x).length:Int) ≤ _
    rw [degree]
    rcases ok with a|a
    · specialize cr a; omega
    · omega
  · intro a ha
    exact Nat.le_of_not_gt fun lt => avoid _ lt (b.mem_bill ha).2.2

#print axioms seed_at
#print axioms retained_height
end Account
end
end Sandpile.Lattice
