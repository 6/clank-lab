import Recursion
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

theorem rarely (E : ℕ → Event d)
    (bd : ∀ j, 0 < j → μ.real (E j) ≤
      Real.exp (-↑j) + (Real.exp (-↑j) + Real.exp (-↑j))) :
    ∀ᵐ a ∂μ, ∃ k, ∀ j, k ≤ j → a ∉ E j := by
  have sm : Summable (fun j => μ.real (E j)) := by
    rw [← summable_nat_add_iff 1]
    have se := Real.summable_exp_neg_nat
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => bd (i+1) (by omega))
      ((summable_nat_add_iff 1).mpr (se.add (se.add se)))
  have en := ENNReal.tsum_coe_ne_top_iff_summable.mpr
    ((NNReal.summable_coe (f := fun j => (μ (E j)).toNNReal)).mp sm)
  simp only [ENNReal.coe_toNNReal (measure_ne_top _ _)] at en
  exact (ae_eventually_notMem (s := E) en).mono fun _ e => eventually_atTop.1 e

theorem Estimates.joint (e : u.Estimates s p f) (h : Rates μ r p f)
    (sum : s+r=d) (room : 9 ≤ s) :
    ∀ᵐ a ∂μ, u.stops (u.marks (readField a) s r) ∧ u.finite (u.marks (readField a) s r) := by
  have all : ∀ᵐ a ∂μ, ∀ x, ∃ k, ∀ j, k ≤ j →
      a ∉ ({c | u.X s r j c (u.origin j x)} ∪
        {c | (u.slice j (u.X s r j c)).blocked (u.origin j x)} : Event d) := by
    apply ae_all_iff.mpr
    intro x
    apply rarely
    intro j pos
    exact (measureReal_union_le _ _).trans
      (add_le_add ((e.marks_bound h sum room j _).trans (e.qsmall j pos))
        (e.coverage h sum room _ pos))
  filter_upwards [all] with a ha
  constructor
  · intro x; obtain ⟨k,hk⟩ := ha x
    exact ⟨k,fun j hj t => hk j hj (.inl t)⟩
  · intro x; obtain ⟨k,hk⟩ := ha x
    exact ⟨k,fun j hj t => hk j hj (.inr t)⟩

theorem Estimates.inputs (e : u.Estimates s p f) (h : Rates μ r p f)
    (sum : s+r=d) (room : 9 ≤ s) (hr : 0 < r) :
    ∀ᵐ a ∂μ, ∀ A, Dominates (readField a) A s r → Nonempty (Inputs A) := by
  filter_upwards [e.joint h sum room] with a ha A dom
  exact u.realize _ _ _ dom sum hr room ha.1 ha.2

#print axioms Estimates.inputs

end Schedule
end
end Sandpile.Lattice
