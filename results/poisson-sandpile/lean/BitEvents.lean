import Realize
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

abbrev Key (d : ℕ) := ℕ × Site d
abbrev Bits (d : ℕ) := Key d → Bool
abbrev Event (d : ℕ) := Set (Bits d)
def readField (a : Bits d) : Field d :=
  ⟨fun y => a (0,y) = true,fun j y => a (j+1,y) = true⟩

def Reads (E : Event d) (U : Finset (Key d)) :=
  ∀ a b : Bits d, (∀ i ∈ U, a i = b i) → (a ∈ E ↔ b ∈ E)

structure Independent (μ : Measure (Bits d)) : Prop where
  bits : iIndepFun (fun (i : Key d) (a : Bits d) => a i) μ

variable {μ : Measure (Bits d)} [IsProbabilityMeasure μ]
  {E F : Event d} {U V : Finset (Key d)}

theorem Reads.rep (h : Reads E U) :
    ∃ A : Set (U → Bool), E = U.restrict ⁻¹' A := by
  refine ⟨U.restrict '' E,?_⟩
  ext x
  constructor
  · exact fun e => ⟨x,e,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact (h y x fun i hi => congrFun eq ⟨i,hi⟩).mp hy

theorem Reads.meas (h : Reads E U) : MeasurableSet E := by
  obtain ⟨A,rfl⟩ := h.rep
  exact (U.measurable_restrict (X := fun _ => Bool)) (Set.to_countable A).measurableSet

omit [IsProbabilityMeasure μ] in
theorem Reads.mul (h : Reads E U) (k : Reads F V) (dis : Disjoint U V)
    (ind : Independent μ) : μ.real (E ∩ F) = μ.real E * μ.real F := by
  obtain ⟨A,rfl⟩ := h.rep
  obtain ⟨B,rfl⟩ := k.rep
  have hi := ind.bits.indepFun_finset U V dis (fun i => measurable_pi_apply i)
  exact (congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul A B
    (Set.to_countable A).measurableSet (Set.to_countable B).measurableSet)).trans
    ENNReal.toReal_mul

theorem Reads.compl (h : Reads E U) : Reads Eᶜ U :=
  fun a b t => not_congr (h a b t)

theorem Reads.inter (h : Reads E U) (k : Reads F V) : Reads (E ∩ F) (U ∪ V) :=
  fun a b t => and_congr (h a b (fun i e => t i (Finset.mem_union_left _ e)))
    (k a b (fun i e => t i (Finset.mem_union_right _ e)))

theorem list_bound {α : Type} (l : List α) (f : α → Event d) {p : ℝ} (hp : 0 ≤ p)
    (sub : ∀ a ∈ E, ∃ i ∈ l, a ∈ f i) (bd : ∀ i ∈ l, μ.real (f i) ≤ p) :
    μ.real E ≤ l.length*p := by
  apply le_trans (measureReal_mono (μ := μ) (s₂ := ⋃ i ∈ l.toFinset, f i) ?_ (measure_ne_top _ _))
  · apply le_trans (measureReal_biUnion_finset_le _ _)
    apply le_trans (Finset.sum_le_sum (g := fun _ => p) fun i hi => bd i (by simpa using hi))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le l) hp
  · intro a ha; obtain ⟨i,hi,e⟩ := sub a ha; simp; exact ⟨i,hi,e⟩

#print axioms Reads.mul
end
end Sandpile.Lattice
