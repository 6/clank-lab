import PoissonField

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

def hit (x : Site d) (t : ℕ) (A : Config d) : ℝ :=
  if 0 < count adj A t x then 1 else 0

variable (r : ℝ≥0) (t : ℕ) (x y : Site d)

theorem hit_meas : Measurable (hit x t) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_count t x))
    measurable_const measurable_const

theorem hit_bound (A : Config d) : ‖hit x t A‖ ≤ 1 := by
  unfold hit; split <;> simp

theorem hit_limit (h : ∀ᵐ A ∂law d r, Sustained A) :
    Tendsto (fun n => ∫ A, hit x n A ∂law d r) atTop (𝓝 1) := by
  have hh : ∀ᵐ A ∂law d r, Tendsto (fun n => hit x n A) atTop (𝓝 1) := by
    filter_upwards [h] with A ha
    obtain ⟨n,hn⟩ := ha x 1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have := count_mono adj A hm x
    simp [hit,show 0 < count adj A m x by omega]
  simpa using tendsto_integral_of_dominated_convergence (μ := law d r)
    (F := fun n A => hit x n A) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun n => (hit_meas n x).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hit_bound n x)) hh

def flux (t : ℕ) (x y : Site d) (A : Config d) : ℝ := flow A t x y

theorem flux_integrable : Integrable (flux t x y) (law d r) := by
  have hm : Measurable (flux t x y) :=
    (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (measurable_flow t x y)
  apply Integrable.of_bound hm.aestronglyMeasurable ((t:ℝ)+1)
  apply ae_of_all; intro A
  rw [Real.norm_eq_abs,abs_le]
  unfold flux
  have := mark_bit A t x y
  have := count_le A t x
  have := count_le A t y
  have hb : -((t:ℤ)+1) ≤ flow A t x y ∧ flow A t x y ≤ (t:ℤ)+1 := by unfold flow; omega
  exact_mod_cast hb

theorem two_sides (i : Fin d) :
    (∫ A, hit x t A ∂law d r) ≤ (∫ A, flux t x (move x i false) A ∂law d r)
      + ∫ A, flux t x (move x i true) A ∂law d r := by
  rw [← exchange r i true (flux t x (move x i false))]
  have he (A : Config d) :
      flux t x (move x i false) (A ∘ shift i true) = flux t (move x i true) x A := by
    have h := cancel x i false
    simp only [Bool.not_false] at h
    simp only [flux, shifted_flow,h]
  simp_rw [he]
  rw [← integral_add (flux_integrable _ _ _ _) (flux_integrable _ _ _ _)]
  apply integral_mono (Integrable.of_bound (hit_meas t x).aestronglyMeasurable 1
    (ae_of_all _ (hit_bound t x))) ((flux_integrable _ _ _ _).add (flux_integrable _ _ _ _))
  intro A
  have h := used A t x (move x i true)
  rw [add_comm] at h
  simp only [hit,flux,Pi.add_apply]
  split at h <;> simp_all only [↓reduceIte] <;> exact_mod_cast h

theorem across (is : List (Fin d)) :
    Integrable (fun A => (total (flow A t x) (is.flatMap (sides x)) : ℝ)) (law d r) ∧
    (is.length:ℝ) * (∫ A, hit x t A ∂law d r) ≤
      ∫ A, (total (flow A t x) (is.flatMap (sides x)) : ℝ) ∂law d r := by
  induction is with
  | nil => simp [total]
  | cons i is ih =>
    have he (A : Config d) :
        (total (flow A t x) ((i::is).flatMap (sides x)) : ℝ) =
          (flux t x (move x i false) A + flux t x (move x i true) A) +
          (total (flow A t x) (is.flatMap (sides x)) : ℝ) := by
      simp [total,sides,flux,add_assoc]
    simp_rw [he]
    have hl := flux_integrable r t x (move x i false)
    have hr := flux_integrable r t x (move x i true)
    refine ⟨(hl.add hr).add ih.1,?_⟩
    have both : Integrable (fun A => flux t x (move x i false) A + flux t x (move x i true) A) (law d r) := hl.add hr
    rw [integral_add both ih.1,integral_add hl hr,List.length_cons,Nat.cast_add,
      Nat.cast_one, add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (two_sides r t x i) ih.2

theorem lower (h : ∀ᵐ A ∂law d r, Sustained A) : (d:ℝ) ≤ r := by
  let z : Site d := 0
  have ht := (hit_limit r z h).const_mul (d:ℝ)
  rw [mul_one] at ht
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  obtain ⟨hi,hl⟩ := across r n z (axes d)
  rw [show (axes d).length = d by simp [axes]] at hl
  apply hl.trans
  rw [← (site_mean r z).2]
  apply integral_mono hi (site_mean r z).1
  intro A
  change (total (flow A n z) (adj z) : ℝ) ≤ (A z : ℝ)
  exact_mod_cast flow_bound A n z

#print axioms lower
end
end Sandpile.Lattice
