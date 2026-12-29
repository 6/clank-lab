import Scottish115.Setup

/-! Completeness for the maximum of the two uniform distances, with quantitative tails. -/

open Filter Topology
namespace Scottish115

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Taking uniform limits in both coordinates preserves the inverse identities. -/
theorem pair_limit (f : ℕ → X ≃ₜ X) (hc : CauchySeq fun n => pair (f n)) :
    ∃ g : X ≃ₜ X, Tendsto (fun n => pair (f n)) atTop (𝓝 (pair g)) := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have h₁ : Tendsto (fun n => (pair (f n)).1) atTop (𝓝 w.1) := hw.fst_nhds
  have h₂ : Tendsto (fun n => (pair (f n)).2) atTop (𝓝 w.2) := hw.snd_nhds
  have left (x : X) : w.2 (w.1 x) = x := by
    apply tendsto_nhds_unique (h₂.eval (h₁.eval (tendsto_const_nhds (x := x))))
    change Tendsto (fun n => (f n).symm (f n x)) atTop (𝓝 x)
    simpa only [Homeomorph.symm_apply_apply] using
      (tendsto_const_nhds (f := atTop (α := ℕ)) (x := x))
  have right (x : X) : w.1 (w.2 x) = x := by
    apply tendsto_nhds_unique (h₁.eval (h₂.eval (tendsto_const_nhds (x := x))))
    change Tendsto (fun n => f n ((f n).symm x)) atTop (𝓝 x)
    simpa only [Homeomorph.apply_symm_apply] using
      (tendsto_const_nhds (f := atTop (α := ℕ)) (x := x))
  exact ⟨{ toFun := w.1, invFun := w.2, left_inv := left, right_inv := right
           continuous_toFun := w.1.continuous, continuous_invFun := w.2.continuous }, hw⟩

/-- Telescoping the budget avoids a strictness issue at the infinite tail. -/
theorem controlled_limit (f : ℕ → X ≃ₜ X) (r : ℕ → ℝ)
    (pos : ∀ n, 0 < r n) (small : ∀ ε : ℝ, 0 < ε → ∃ n, r n < ε)
    (shrink : ∀ n, r (n+1) < r n / 2) (step : ∀ n, D (f (n+1)) (f n) < 6 * r n) :
    ∃ g : X ≃ₜ X, ∀ n, D g (f n) ≤ 12 * r n := by
  have tail (n m : ℕ) (h : n ≤ m) :
      dist (pair (f m)) (pair (f n)) ≤ 12 * r n - 12 * r m := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hstep := step m
      unfold D at hstep
      linarith [dist_triangle (pair (f (m+1))) (pair (f m)) (pair (f n)), shrink m]
  have hc : CauchySeq fun n => pair (f n) := by
    refine Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)
    obtain ⟨n, hn⟩ := small (ε/12) (by linarith)
    exact ⟨n, fun m hm => (tail n m hm).trans_lt (by linarith [pos m])⟩
  obtain ⟨g, hg⟩ := pair_limit f hc
  refine ⟨g, fun n => ?_⟩
  apply le_of_tendsto (hg.dist (tendsto_const_nhds (x := pair (f n))))
  exact (eventually_ge_atTop n).mono fun m hm =>
    (tail n m hm).trans (sub_le_self _ (by linarith [pos m]))

end Scottish115
