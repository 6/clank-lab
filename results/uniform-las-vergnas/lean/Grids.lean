import Product
import Obstruction
namespace LV
-- Row masks. Bit j of entry i is set precisely for weight -1.
def w1 : Weight := fun i j =>
  [0, 2730, 0, 2730, 2730, 2730, 2730, 2730, 2730, 2730, 2730, 2730, 2730][i]?.getD 0
    |>.testBit j

def w2 : Weight := fun i j =>
  [0, 11206650, 32767, 11190277, 27970218, 11194362, 27970901, 11193349,
   27970730, 11193594, 27970773, 11193541, 27970762, 11193546, 30749493,
   9777973, 30067914, 10144970, 30225205, 10040117, 30198986, 10079434,
   30192437, 10089269, 30190794][i]?.getD 0 |>.testBit j

abbrev cell (w : Weight) (m : Nat) (p q : Bound) (i j : Nat) (d : Bool) :=
    p i (ll w i j ^^ d) → p j (rr w i j ^^ d) →
    (0 < i → j < m → lr w i j = d) →
    (0 < j → i < m → rl w i j = d) → q (i+j) d

theorem byCells (w : Weight) (m : Nat) (p q : Bound)
    (ok : ∀ a b : Fin (m+1), ∀ d, cell w m p q a b d) :
    Step w m p q := by
  intro i j d hi hj
  exact ok ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ d

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem grid1 : Step w1 12 seedBound middle := by
  apply byCells
  decide +kernel

set_option synthInstance.maxSize 4096
theorem grid2 : Step w2 24 middle upper := by
  apply byCells
  decide +kernel

theorem boundary : EndTest w2 := by
  have cert : ∀ a b : Fin 6, a.val+b.val = 5 →
    middle a (ll w2 a b ^^ lr w2 a b) → middle b (rr w2 a b ^^ rl w2 a b) → False := by
    decide +kernel
  intro i j eq
  exact cert ⟨i, by omega⟩ ⟨j, by omega⟩ eq

theorem construction (A : Board 12) (h : Flag A) (gap : Covers A seedBound) :
    Claim A w1 w2 :=
  main_of_inputs ⟨h, gap, products,
    fun f c => coverStep w1 f c grid1,
    fun _ f c => coverStep w2 f c grid2,
    fun _ f c => endStep w2 boundary f c, obstruction⟩

#print axioms construction
end LV
