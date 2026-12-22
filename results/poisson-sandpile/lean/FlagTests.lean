import Adaptive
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

namespace Schedule
variable {u : Schedule d} {s r j : ℕ} {x y : Site d} {a b : Bits d}

variable {p f : ℝ}

def sites (u : Schedule d) (j : ℕ) (x : Site d) := (tile (u.n j) x).toFinset
def keys (u : Schedule d) (j : ℕ) (x : Site d) :=
  (u.sites j x).biUnion (keySet (j+1))
def allFlags (u : Schedule d) (j : ℕ) (x : Site d) : Event d :=
  {a | u.full (readField a) j x}

theorem full_many : u.allFlags j x = many (bit (j+1)) (u.sites j x).toList := by
  ext a; simp [allFlags,full,many,sites,in_tile (u.unit j),bit,readField]; rfl

theorem full_reads (u : Schedule d) (j : ℕ) (x : Site d) :
    Reads (u.allFlags j x) (u.keys j x) := by
  rw [full_many,keys]
  simpa using reads_many (u.sites j x).toList (bit_reads (d := d) (j+1))

theorem keys_mem {i : Key d} : i ∈ u.keys j x ↔ i.1 = j+1 ∧ u.origin j i.2 = x := by
  obtain ⟨k,z⟩ := i
  simp [keys,keySet,sites,in_tile (u.unit j),and_comm]; intro _; rfl

theorem full_prob (u : Schedule d) (h : Rates μ r p f) (lt : j < r) (x : Site d) :
    f^(u.n j ^ d) ≤ μ.real (u.allFlags j x) := by
  rw [full_many,bit_eq h.toIndependent (h.fbit j lt) (Finset.nodup_toList _),Finset.length_toList]
  apply pow_le_pow_of_le_one h.fp h.fl
  exact (List.toFinset_card_le _).trans_eq (tile_len _ _)

def pastKeys (u : Schedule d) (j : ℕ) (x : Site d) :=
  (u.window (j+1) 2 x).filter (fun i => i.1 ≤ j)

def loss (u : Schedule d) (j : ℕ) :=
  2*(2*T (u.N (j,false)) (u.R (j,false))+2*T (u.N (j,true)) (u.R (j,true))+2)+1

def Failed (u : Schedule d) (s r j : ℕ) (x : Site d) (Q : Fin d → Prop) (z : Site d) :
    Event d := {a | ¬ ∃ y, (u.slice j (u.X s r j a)).Strong x Q z y ∧ u.full (readField a) j y}

theorem fail_bound (pad : u.Padding) (h : Rates μ r p f) (lt : j < r)
    (sum : s+r=d) (room : 9 ≤ s) (Q : Fin d → Prop) (wt : weight Q = (↑(r-(j+1):ℕ):ℤ))
    (z : Site d) (hz : addr (u.L j) z = x) {b : ℝ}
    (rate : ∀ m k : ℕ, s ≤ m → u.L j ^ m ≤ k * u.loss j ^ m →
      b ≤ k * f^(u.n j ^ d)) :
    μ.real (u.Failed s r j x Q z) ≤ Real.exp (-b) := by
  apply adaptive h.toIndependent (u.pastKeys j x)
  intro a
  obtain ⟨m,dm,l,nd,st,count⟩ := (u.slice j (u.X s r j a)).density (u.sizes j _) x Q
    (by omega) z hz
  let g := fun i => (u.allFlags j i)ᶜ
  have rd : ∀ i, Reads (g i) (u.keys j i) := fun i => (u.full_reads j i).compl
  refine ⟨_,_,reads_many l rd,?_,?_,?_⟩
  · rw [Finset.disjoint_biUnion_right]
    intro y _
    exact Finset.disjoint_left.mpr fun i hi hy => by
      have := (Finset.mem_filter.mp hi).2; have := (keys_mem.mp hy).1; omega
  · have dis : ∀ i k : Site d, i ≠ k → Disjoint (u.keys j i) (u.keys j k) := by
      intro i k ne
      exact Finset.disjoint_left.mpr fun t e w =>
        ne ((keys_mem.mp e).2.symm.trans (keys_mem.mp w).2)
    have bd (i : Site d) : μ.real (g i) ≤ Real.exp (-(f^(u.n j ^ d))) := by
      unfold g
      rw [measureReal_compl (u.full_reads j i).meas,probReal_univ]
      have le := u.full_prob h lt i
      apply le_trans _ (Real.add_one_le_exp _); linarith
    refine (bd_many h.toIndependent l rd nd dis bd).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,neg_le_neg_iff]
    apply rate m _ (by omega)
    change (↑(u.L j):ℤ).toNat ^ m ≤ l.length * u.loss j ^ m at count
    simpa using count
  · intro c e bad y hy flag
    have past : u.Past j x a c := fun i hi li => e i (Finset.mem_filter.mpr ⟨hi,li⟩)
    exact bad ⟨y,(past.strong pad (local_marks pad s r j) Q z y).mp (st y hy),flag⟩
#print axioms fail_bound

end Schedule
end
end Sandpile.Lattice
