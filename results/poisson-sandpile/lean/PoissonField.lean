import EdgeFlow
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section
abbrev Config (d : ℕ) := Site d → ℕ
abbrev law (d : ℕ) (r : ℝ≥0) : Measure (Config d) :=
  Measure.infinitePi (fun _ => poissonMeasure r)

theorem poisson_first (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) ∧
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  have h : HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ)^n / n.factorial * (n : ℝ)) (r : ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    convert (hasSum_one_poissonMeasure r).mul_right (r : ℝ) using 1
    · funext n
      rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
      have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
      rw [mul_comm (((n+1:ℕ):ℝ)), ← div_div, div_mul_cancel₀ _ hn,← mul_assoc, div_mul_eq_mul_div]
    · simp
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa using h.summable
  · rw [integral_poissonMeasure]
    simpa [smul_eq_mul] using h.tsum_eq

theorem site_mean (r : ℝ≥0) (x : Site d) :
    Integrable (fun A => (A x : ℝ)) (law d r) ∧
    (∫ A, (A x : ℝ) ∂law d r) = r := by
  have he := measurePreserving_eval_infinitePi (fun _ : Site d => poissonMeasure r) x
  have hm : Measurable (fun n : ℕ => (n : ℝ)) := .of_discrete
  refine ⟨(he.integrable_comp hm.aestronglyMeasurable).mpr (poisson_first r).1,?_⟩
  rw [← (poisson_first r).2, ← he.map_eq,integral_map he.measurable.aemeasurable
    hm.aestronglyMeasurable]

def translation (i : Fin d) (s : Bool) : Site d ≃ Site d where
  toFun := shift i s
  invFun := shift i (!s)
  left_inv x := cancel x i s
  right_inv x := by simpa [shift] using cancel x i (!s)

theorem exchange (r : ℝ≥0) (i : Fin d) (s : Bool) (f : Config d → ℝ) :
    (∫ A, f (A ∘ shift i s) ∂law d r) = ∫ A, f A ∂law d r := by
  let e := (translation i s).symm
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℕ) e
  have hp : MeasurePreserving T (law d r) (law d r) :=
    ⟨T.measurable,Measure.infinitePi_map_piCongrLeft (fun _ => poissonMeasure r) e⟩
  have eq (A : Config d) : T A = A ∘ shift i s := by
    funext x
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℕ) e A (e.symm x)
    rw [e.apply_symm_apply] at he
    exact he
  simpa only [eq] using hp.integral_comp T.measurableEmbedding f

theorem measurable_total {V : Type} (l : List V) (f : Config d → V → ℤ)
    (hm : ∀ y, Measurable (fun A => f A y)) :
    Measurable (fun A => total (f A) l) := by
  induction l with
  | nil => exact measurable_const
  | cons y l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; exact (hm y).add ih

private theorem natInt {f : Config d → ℕ} (h : Measurable f) : Measurable (fun a => (f a : ℤ)) :=
  (Measurable.of_discrete (f := fun n : ℕ => (n : ℤ))).comp h

theorem measurable_count (t : ℕ) (x : Site d) :
    Measurable (fun A : Config d => count adj A t x) := by
  induction t generalizing x with
  | zero => exact measurable_const
  | succ t ih =>
    have hm : Measurable (fun A : Config d => height adj A (count adj A t) x) :=
      (natInt (measurable_pi_apply x)).add
        (measurable_total _ _ (fun y => (natInt (ih y)).sub (natInt (ih x))))
    simp only [count]
    exact (ih x).add (Measurable.ite (measurableSet_le measurable_const hm)
      measurable_const measurable_const)

theorem measurable_fire (t : ℕ) (x : Site d) :
    Measurable (fun A : Config d => fire A t x) := by
  have hm : Measurable (fun A : Config d => height adj A (count adj A t) x) :=
    (natInt (measurable_pi_apply x)).add
      (measurable_total _ _ (fun y => (natInt (measurable_count t y)).sub
        (natInt (measurable_count t x))))
  exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const

theorem measurable_flow (t : ℕ) (x y : Site d) :
    Measurable (fun A : Config d => flow A t x y) := by
  have hm : Measurable (fun A : Config d => mark A t x y) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      simp only [mark]
      exact Measurable.ite (measurableSet_eq_fun (measurable_fire t y) measurable_const)
        measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_fire t x)
        measurable_const) measurable_const ih)
  exact (hm.add (natInt (measurable_count t x))).sub (natInt (measurable_count t y))

theorem measurable_sustained : MeasurableSet {A : Config d | Sustained A} := by
  simp only [Sustained,Set.ofPred_forall,Set.ofPred_exists]
  exact .iInter fun x => .iInter fun k => .iUnion fun t =>
    measurableSet_le measurable_const (measurable_count t x)

#print axioms site_mean
#print axioms exchange
#print axioms measurable_sustained
end
end Sandpile.Lattice
