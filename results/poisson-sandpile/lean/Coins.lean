import Tilt
import Join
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
open Sandpile.Endpoints Sandpile.Charges
namespace Scale


def coin (m : ℕ) : Measure Bool :=
  ENNReal.ofReal (prob m) • Measure.dirac true +
    ENNReal.ofReal (1-prob m) • Measure.dirac false

instance (m : ℕ) : IsProbabilityMeasure (coin m) where
  measure_univ := by
    simp [coin,← ENNReal.ofReal_add (pp m).le (sub_nonneg.mpr (pl m))]

theorem tossed {ι : Type} (m : ι → ℕ) (i : ι) :
    (Measure.infinitePi fun j => coin (m j)).real {a | a i = true} = prob (m i) := by
  have eq := congrArg (fun μ : Measure Bool => μ.real {true})
    (Measure.infinitePi_map_eval (fun j => coin (m j)) i)
  simp only [measureReal_def,Measure.map_apply (measurable_pi_apply i)
    (measurableSet_singleton _)] at eq
  refine eq.trans ?_
  simp [coin,ENNReal.toReal_ofReal (pp _).le]

abbrev Row := ℕ → Bool
def trial (d P j : ℕ) := if j = 0 then P else 16*d
abbrev rowLaw (d P : ℕ) := Measure.infinitePi (fun j => coin (trial d P j))
def flagged (r : ℕ) : Set Row := ⋃ i ∈ Finset.range r, {a | a (i+1) = true}

theorem flags {r : ℕ} (P : ℕ) (hd : 0 < d) (hr : r ≤ d) :
    (rowLaw d P).real (flagged r) ≤ prob (12*d) := by
  apply le_trans (measureReal_biUnion_finset_le (μ := rowLaw d P)
    (Finset.range r) fun i => {a | a (i+1) = true})
  simp only [rowLaw,tossed]
  simpa [trial] using (flag_budget hd hr).1

theorem cap {ε : ℝ≥0} (g : Setup ε d) (lt : ε < 1/4) : g.P+1 ≤ 12*d := by
  have h : (ε:ℝ) < 1/4 := by exact_mod_cast lt
  have e : ((ε:ℝ)/8)^2 ≤ 12 := by nlinarith [NNReal.coe_nonneg ε]
  have k := g.tail.trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg d))
  exact_mod_cast k

def safe (d s r : ℕ) (z : Row × ℕ) :=
  (z.1 0 ≠ true → d+2*s ≤ z.2) ∧ (∀ j, j < r → z.1 (j+1) = true → 4*d ≤ z.2)

theorem single {ε : ℝ≥0} (g : Setup ε d) (lt : ε < 1/4) :
    ∃ ρ : Measure (Row × ℕ), ρ.map Prod.fst = rowLaw d g.P ∧
      ρ.map Prod.snd = poissonMeasure (rate ε d) ∧ ∀ᵐ z ∂ρ, safe d g.s (d-g.s) z := by
  let H := flagged (d-g.s)
  let U : Set Row := {a | a 0 = true}
  let A : Set ℕ := {n | n < d+2*g.s}
  let μ := rowLaw d g.P
  let ν := poissonMeasure (rate ε d)
  have mH : MeasurableSet H := by
    apply MeasurableSet.biUnion (Finset.range _).countable_toSet
    intro i _
    exact (measurable_pi_apply (i+1) : Measurable (fun x : Row => x (i+1))) (measurableSet_singleton true)
  have mU : MeasurableSet U := (measurable_pi_apply 0 : Measurable (fun x : Row => x 0)) (measurableSet_singleton true)
  have hd := g.small
  have hH : μ.real H ≤ prob (12*d) := flags _ (by omega) (Nat.sub_le ..)
  have lo : ν A ≤ μ (U \ H) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ν.real A ≤ μ.real (U \ H)
    have hU : μ.real U = prob g.P := tossed (trial d g.P) 0
    have h := (measureReal_mono (μ := μ) (show U ⊆ (U \ H) ∪ H by
      intro x hx; by_cases he : x ∈ H
      · exact .inr he
      · exact .inl ⟨hx,he⟩)).trans (measureReal_union_le _ _)
    have hm : μ.real H ≤ prob g.P / 2 := by rw [half]; exact hH.trans (anti (cap g lt))
    exact (low_mass g lt).trans (by linarith)
  have hi : μ H ≤ ν {4*d} := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have h : (ε:ℝ) < 1/4 := by exact_mod_cast lt
    apply hH.trans (upper_mass (by omega) _ _)
    · simp only [rate,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
      nlinarith [NNReal.coe_nonneg ε]
    · simp only [rate,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have dis : Disjoint A {4*d} := by simp [A]; omega
  obtain ⟨ρ,fst,snd,h⟩ := Coupling.couple μ ν (mU.diff mH) mH (Set.to_countable A).measurableSet
    (measurableSet_singleton _) Set.disjoint_sdiff_left dis lo hi
  refine ⟨ρ,fst,snd,?_⟩
  filter_upwards [h] with z hz
  have fl : ∀ j, j < d-g.s → z.1 (j+1) = true → z.1 ∈ H :=
    fun j hj h => Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,h⟩
  rcases hz with h|h|h
  · exact ⟨fun n => (n h.1).elim,fun j hj v => (h.2 (fl j hj v)).elim⟩
  · change z.2 = 4*d at h
    exact ⟨fun _ => by omega,fun _ _ _ => h.ge⟩
  · exact ⟨fun _ => le_of_not_gt h.2,fun j hj v => (h.1 (fl j hj v)).elim⟩

#print axioms single

end Scale
end
end Sandpile.Lattice
