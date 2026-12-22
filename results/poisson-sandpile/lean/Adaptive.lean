import Past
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

def bit (j : ℕ) (x : Site d) : Event d := {a | a (j,x) = true}
def keySet (j : ℕ) (x : Site d) : Finset (Key d) := {(j,x)}
theorem bit_reads (j : ℕ) (x : Site d) : Reads (bit j x) (keySet j x) := by
  intro a b e
  exact iff_of_eq (congrArg (fun v => v = true) (e (j,x) (Finset.mem_singleton_self _)))

structure Rates (μ : Measure (Bits d)) (r : ℕ) (p f : ℝ) : Prop extends Independent μ where
  pbit : ∀ i, μ.real (bit 0 i) = p
  fbit : ∀ j, j < r → ∀ i, μ.real (bit (j+1) i) = f
  fp : 0 ≤ f
  fl : f ≤ 1
  pp : 0 ≤ p

theorem bit_eq (ind : Independent μ) {j : ℕ} {q : ℝ}
    (m : ∀ i, μ.real (bit j i) = q) {l : List (Site d)} (nd : l.Nodup) :
    μ.real (many (bit j) l) = q^l.length := by
  rw [prod_many ind l (bit_reads j) nd (by intro i k ne; simp [keySet,ne])]
  simp only [m,List.map_const',List.prod_replicate]

def cell (U : Finset (Key d)) (t : U → Bool) : Event d := {a | U.restrict a = t}

theorem cell_reads (U : Finset (Key d)) (t : U → Bool) : Reads (cell U t) U := by
  intro a b e
  have h : U.restrict a = U.restrict b := funext fun i => e i i.property
  simp only [cell,Set.mem_ofPred_eq,h]

theorem adaptive {E : Event d} {p : ℝ} (ind : Independent μ) (U : Finset (Key d))
    (test : ∀ a : Bits d, ∃ V F, Reads F V ∧ Disjoint U V ∧ μ.real F ≤ p ∧
      ∀ b : Bits d, (∀ i ∈ U, a i = b i) → b ∈ E → b ∈ F) : μ.real E ≤ p := by
  have sum : ∑ t, μ.real (cell U t) = 1 := by
    have h : (⋃ t, cell U t) = Set.univ := by ext a; simp [cell]
    have dis : Pairwise (Function.onFun Disjoint (cell U)) := by
      intro t s ne; exact Set.disjoint_left.mpr fun _ a b => ne (a.symm.trans b)
    rw [← measureReal_iUnion_fintype dis (fun t => (cell_reads U t).meas)
      (fun t => measure_ne_top _ _),h,probReal_univ]
  have sub : E ⊆ ⋃ t, cell U t ∩ E := fun b h => Set.mem_iUnion.mpr ⟨U.restrict b,rfl,h⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ t, μ.real (cell U t) * p := by
      apply Finset.sum_le_sum; intro t _
      let a : Bits d := fun i => if h : i ∈ U then t ⟨i,h⟩ else false
      obtain ⟨V,F,rd,dis,bound,inc⟩ := test a
      have le : cell U t ∩ E ⊆ cell U t ∩ F := by
        rintro b ⟨hb,he⟩
        refine ⟨hb,inc b (fun i hi => ?_) he⟩
        exact (dite_eq_left hi).trans (congrFun (show U.restrict b = t from hb) ⟨i,hi⟩).symm
      apply (measureReal_mono le).trans
      rw [(cell_reads U t).mul rd dis ind]
      exact mul_le_mul_of_nonneg_left bound measureReal_nonneg
    _ = p := by rw [← Finset.sum_mul,sum,one_mul]

#print axioms adaptive

end
end Sandpile.Lattice
