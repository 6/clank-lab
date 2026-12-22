import BitEvents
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

def addr (n : ℕ) (y : Site d) : Site d := fun i => y i / n
def tile (n : ℕ) (x : Site d) := (Sandpile.Detour.gridPoints n d).map
  (fun z i => (n:ℤ)*x i + z i)

theorem tile_len (n : ℕ) (x : Site d) : (tile n x).length = n^d := by
  rw [tile,List.length_map,Sandpile.Detour.length_gridPoints]

theorem in_tile {n : ℕ} (hn : 0 < n) {x y : Site d} :
    y ∈ tile n x ↔ addr n y = x := by
  have p : (0:ℤ) < n := by omega
  rw [tile,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    funext i
    have := Sandpile.Detour.mem_gridPoints.mp hz i
    apply (parent_coord p).mpr
    unfold InBlock; dsimp only; rw [mul_add,mul_one]; omega
  · intro e
    have hh (i : Fin d) := (parent_coord p).mp (show y i / (n:ℤ) = x i from congrFun e i)
    refine ⟨fun i => (y i - (n:ℤ)*x i).toNat,Sandpile.Detour.mem_gridPoints.mpr ?_,?_⟩
    · intro i; dsimp only; have h := hh i; unfold InBlock at h; rw [mul_add,mul_one] at h; omega
    · funext i; have := (hh i).1; dsimp; omega

theorem addr_near {n k : ℕ} (pos : 0 < n) (le : k ≤ n)
    {x y : Site d} (h : Near k x y) : Near 1 (addr n x) (addr n y) := by
  have step {a b : ℤ} (hab : a ≤ b+k) : a / n ≤ b / n + 1 := by
    have := Int.ediv_le_ediv (show (0:ℤ) < n by omega) (show a ≤ b+n by omega)
    rw [Int.add_ediv_of_dvd_right (dvd_refl _) , Int.ediv_self (by omega)] at this
    exact this
  exact fun i => ⟨by simpa [addr] using step (h i).1,by simpa [addr] using step (h i).2⟩

namespace Schedule
variable (u : Schedule d)
def window (j k : ℕ) (x : Site d) : Finset (Key d) :=
  (Finset.range (j+1)) ×ˢ ((box k x).toFinset.biUnion fun z => (tile (u.n j) z).toFinset)

theorem mem_window {j k : ℕ} {x : Site d} {i : Key d} :
    i ∈ u.window j k x ↔ i.1 ≤ j ∧ Near k x (u.origin j i.2) := by
  simp only [window,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff,Finset.mem_biUnion,
    List.mem_toFinset,mem_box,in_tile (u.unit j),exists_eq_right']
  rfl

theorem disjoint {x y : Site d} {k l j : ℕ} (h : ¬Near l x y) (le : k+k ≤ l) :
    Disjoint (u.window j k x) (u.window j k y) := by
  apply Finset.disjoint_left.mpr
  intro i hx hy
  exact h ((((u.mem_window.mp hx).2).add (u.mem_window.mp hy).2.symm).mono le)

theorem next_addr (j : ℕ) (x : Site d) :
    addr (u.L j) (u.origin j x) = u.origin (j+1) x := by
  funext i; unfold addr origin
  rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),u.next,Int.natCast_mul]

def X (s r j : ℕ) (a : Bits d) := u.marks (readField a) s r j
def rad (j : ℕ) (t : Bool) := 10*T (u.N (j,t)) (u.R (j,t))

structure Padding : Prop where
  first : ∀ j, 4 ≤ 10*u.D (j,false)
  second : ∀ j, 2*(2+u.rad j false) ≤ 10*u.D (j,true)
  wide : ∀ j, 3+u.rad j false+u.rad j true ≤ u.L j
end Schedule
end
end Sandpile.Lattice
