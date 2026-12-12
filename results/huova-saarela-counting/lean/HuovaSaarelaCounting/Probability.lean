import HuovaSaarelaCounting.Mixing

namespace HuovaSaarela

open Filter
open scoped BigOperators Matrix Topology

variable {S α : Type} [Fintype S] [Fintype α] [DecidableEq S]

noncomputable def transition (step : S → α → S) : Matrix S S ℝ := fun i j =>
  (∑ a : α, if step i a = j then 1 else 0) / Fintype.card α

theorem transition_doublyStochastic [Nonempty α] (step : S → α → S)
    (route : S × α ≃ S × α) (hroute : ∀ i a, (route (i, a)).1 = step i a) :
    DoublyStochastic (transition step) := by
  classical
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun i j => div_nonneg (Finset.sum_nonneg fun a _ => by split <;> positivity)
    (by positivity), ?_, ?_⟩
  · intro i
    unfold transition
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [eq_comm, hc]
  · intro j
    unfold transition
    rw [← Finset.sum_div]
    let g (z : S × α) : ℝ := if z.1 = j then 1 else 0
    have hsum : (∑ z : S × α, g (route z)) = ∑ z : S × α, g z := route.sum_comp g
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
    have hleft (i : S) (a : α) : g (route (i, a)) = if step i a = j then 1 else 0 := by
      simp [g, hroute]
    simp only [hleft] at hsum
    rw [hsum]
    have hrow (x : S) : (∑ y : α, g (x, y)) =
        if x = j then (Fintype.card α : ℝ) else 0 := by
      by_cases h : x = j <;> simp [g, h]
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_self hc]

/-- A fixed-length run is the average over all independent uniform letter choices. -/
theorem run_average [Nonempty α] (step : S → α → S) (f : S → ℝ) (n : ℕ) (i : S) :
    (((transition step) ^ n) *ᵥ f) i =
      (∑ w : Fin n → α, f (run step i (List.ofFn w))) / (Fintype.card α : ℝ) ^ n := by
  classical
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction n generalizing i with
  | zero => simp [run, Finset.univ_unique]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hsum (u : S → ℝ) :
        (transition step *ᵥ u) i = (∑ a : α, u (step i a)) / Fintype.card α := by
      simp only [Matrix.mulVec, dotProduct, transition, div_mul_eq_mul_div,
        ← Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul, eq_comm]
    rw [hsum]
    simp_rw [ih, ← Finset.sum_div, div_div]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, pow_succ]
    rfl

theorem transition_entry_lower_bound [Nonempty α] (step : S → α → S)
    {N : ℕ} (hwalk : ∀ i j, ∃ w : List α, w.length = N ∧ run step i w = j) :
    ∀ i j, (1 : ℝ) / (Fintype.card α : ℝ) ^ N ≤ ((transition step) ^ N) i j := by
  classical
  intro i j
  let f : S → ℝ := fun k => if k = j then 1 else 0
  have hmul (M : Matrix S S ℝ) : (M *ᵥ f) i = M i j := by
    simp [Matrix.mulVec, dotProduct, f, mul_ite]
  rw [← hmul (transition step ^ N), run_average]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨w, hlen, hrun⟩ := hwalk i j
  let v : Fin N → α := fun k => w.get (Fin.cast hlen.symm k)
  have hv : List.ofFn v = w := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro k hk hk'
      rw [List.getElem_ofFn]; rfl
  have heq : f (run step i (List.ofFn v)) = 1 := by simp [hv, hrun, f]
  rw [← heq]
  exact Finset.single_le_sum (f := fun w => f (run step i (List.ofFn w)))
    (fun k _ => by unfold f; split <;> positivity) (Finset.mem_univ v)

theorem run_average_tendsto [Nonempty α] [Nonempty S] (step : S → α → S)
    (route : S × α ≃ S × α) (hroute : ∀ i a, (route (i, a)).1 = step i a)
    {N : ℕ} (hN : 0 < N) (hwalk : ∀ i j, ∃ w : List α, w.length = N ∧ run step i w = j)
    (f : S → ℝ) (i : S) :
    Tendsto (fun n : ℕ => (∑ w : Fin n → α, f (run step i (List.ofFn w))) /
      (Fintype.card α : ℝ) ^ n) atTop (𝓝 ((∑ j, f j) / Fintype.card S)) := by
  simp only [← run_average]
  exact uniform_mixing (transition_doublyStochastic step route hroute) hN
    (by positivity) (transition_entry_lower_bound step hwalk) f i

end HuovaSaarela
