import Mathlib

/-! # Compactness tools for the blow-up (Step 1)

`exists_subseq_lipschitz` is the Arzelà–Ascoli theorem in the form used here: equi-Lipschitz real
functions on a separable space, bounded at one point, have a subsequence that converges pointwise
to a Lipschitz function. `hasFDerivAt_of_tendsto` is the limit of first derivatives under a uniform
Hölder bound on them; used twice it gives the `C²` limit. -/

open Set Filter Topology

namespace WedgeShock

theorem exists_subseq_lipschitz {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    {K : NNReal} {g : ℕ → X → ℝ} (hg : ∀ n, LipschitzWith K (g n)) (x₀ : X) {M : ℝ}
    (hM : ∀ n, |g n x₀| ≤ M) :
    ∃ (k : ℕ → ℕ) (G : X → ℝ), StrictMono k ∧ LipschitzWith K G ∧
      ∀ x, Tendsto (fun n => g (k n) x) atTop (𝓝 (G x)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  let B : D → Set ℝ := fun d => Icc (-(M + K * dist (d : X) x₀)) (M + K * dist (d : X) x₀)
  have hB : IsCompact (Set.pi univ B) := isCompact_univ_pi fun d => isCompact_Icc
  have hmem : ∀ n, (fun d : D => g n d) ∈ Set.pi univ B := by
    intro n d _
    have h1 := (hg n).dist_le_mul d x₀
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (g n d) (g n x₀)
    exact abs_le.1 (by linarith [hM n])
  obtain ⟨a, -, k, hk, hka⟩ := hB.tendsto_subseq hmem
  have hpt : ∀ d : D, Tendsto (fun n => g (k n) d) atTop (𝓝 (a d)) := fun d =>
    (tendsto_pi_nhds.1 hka) d
  have hc : ∀ x, ∃ l, Tendsto (fun n => g (k n) x) atTop (𝓝 l) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hK : (0 : ℝ) < K + 1 := by positivity
    obtain ⟨d, hdD, hd⟩ := hDd.exists_dist_lt x (show 0 < ε / (4 * (K + 1)) by positivity)
    have hKd : K * dist x d ≤ ε / 4 := by
      calc K * dist x d ≤ (K + 1) * (ε / (4 * (K + 1))) := by
            gcongr; linarith
        _ = ε / 4 := by field_simp
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hpt ⟨d, hdD⟩).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hg (k n)).dist_le_mul x d
    have h2 := (hg (k N)).dist_le_mul d x
    rw [dist_comm d x] at h2
    calc dist (g (k n) x) (g (k N) x) ≤ dist (g (k n) x) (g (k n) d) + dist (g (k n) d) (g (k N) d)
          + dist (g (k N) d) (g (k N) x) := dist_triangle4 _ _ _ _
      _ < ε := by have := hN n hn; simp only at this; linarith
  choose G hG using hc
  refine ⟨k, G, hk, LipschitzWith.of_dist_le_mul fun x y => ?_, hG⟩
  exact le_of_tendsto ((hG x).dist (hG y)) (Eventually.of_forall fun n => (hg (k n)).dist_le_mul x y)

/-- Pointwise convergence of equi-Lipschitz functions is continuous convergence. -/
theorem tendsto_comp_lipschitz {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι} {K : NNReal}
    {g : ι → X → ℝ} {G : X → ℝ} (hg : ∀ n, LipschitzWith K (g n)) {x : X} {z : ι → X}
    (h : Tendsto (fun n => g n x) l (𝓝 (G x))) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun n => g n (z n)) l (𝓝 (G x)) := by
  have h0 : Tendsto (fun n => K * dist (z n) x) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hz).const_mul (K : ℝ)
  refine (tendsto_iff_of_dist ?_).1 h
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact (hg n).dist_le_mul _ _) h0

/-- If `gₙ → g` pointwise on a ball and the derivatives `gₙ'` are bounded and equi-Hölder there,
then `g` is differentiable and `gₙ' → g'` pointwise. No subsequence is needed. -/
theorem hasFDerivAt_of_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {x₀ : E} {r C α : ℝ} (hα : 0 < α)
    {g : ℕ → E → F} {g' : ℕ → E → E →L[ℝ] F} {G : E → F}
    (hd : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (g n) (g' n x) x)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball x₀ r, ‖g' n x‖ ≤ C)
    (hh : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖g' n x - g' n y‖ ≤ C * ‖x - y‖ ^ α)
    (hG : ∀ x ∈ Metric.ball x₀ r, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    {x : E} (hx : x ∈ Metric.ball x₀ r) :
    ∃ T, HasFDerivAt G T x ∧ Tendsto (fun n => g' n x) atTop (𝓝 T) := by
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hb.exists
    exact (norm_nonneg _).trans (hn x hx)
  -- uniform first order expansion
  have hT : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball x₀ r,
      ‖g n y - g n x - g' n x (y - x)‖ ≤ C * ‖y - x‖ ^ α * ‖y - x‖ := by
    filter_upwards [hd, hh] with n h1 h2 y hy
    have hseg : segment ℝ x y ⊆ Metric.ball x₀ r := (convex_ball x₀ r).segment_subset hx hy
    refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := g n) (f' := g' n) (fun z hz => (h1 z (hseg hz)).hasFDerivWithinAt) (fun z hz => ?_)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    refine (h2 z (hseg hz) x hx).trans ?_
    gcongr
    exact norm_sub_le_of_mem_segment (by rwa [segment_symm] at hz) |>.trans_eq (by rfl)
  -- every limit point of the derivatives is the derivative of the limit
  have key : ∀ (k : ℕ → ℕ) (T : E →L[ℝ] F), Tendsto k atTop atTop →
      Tendsto (fun n => g' (k n) x) atTop (𝓝 T) → HasFDerivAt G T x := by
    intro k T hk hkT
    have hexp : ∀ y ∈ Metric.ball x₀ r, ‖G y - G x - T (y - x)‖ ≤ C * ‖y - x‖ ^ α * ‖y - x‖ := by
      intro y hy
      have h1 : Tendsto (fun n => g (k n) y - g (k n) x - g' (k n) x (y - x)) atTop
          (𝓝 (G y - G x - T (y - x))) :=
        (((hG y hy).comp hk).sub ((hG x hx).comp hk)).sub
          (((ContinuousLinearMap.apply ℝ F (y - x)).continuous.tendsto T).comp hkT)
      exact le_of_tendsto h1.norm ((hk.eventually hT).mono fun n hn => hn y hy)
    rw [hasFDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h0 : Tendsto (fun y => C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
      have h1 : Tendsto (fun y : E => ‖y - x‖) (𝓝 x) (𝓝 0) := by
        have : Continuous fun y : E => ‖y - x‖ := by fun_prop
        simpa using this.tendsto x
      have := (h1.rpow_const (Or.inr hα.le)).const_mul C
      simpa [Real.zero_rpow hα.ne'] using this
    filter_upwards [Metric.isOpen_ball.mem_nhds hx, h0.eventually (gt_mem_nhds hε)] with y hy h1
    exact (hexp y hy).trans (by gcongr)
  -- compactness of the bounded set of derivatives
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hcpt := isCompact_closedBall (0 : E →L[ℝ] F) C
  obtain ⟨T, -, k, hk, hkT⟩ := hcpt.tendsto_subseq (x := fun n => g' (n + N) x)
    (fun n => by simpa using hN _ (Nat.le_add_left _ _) x hx)
  have hT1 := key (fun n => k n + N) T
    ((tendsto_add_atTop_nat N).comp hk.tendsto_atTop) hkT
  refine ⟨T, hT1, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hns.eventually hb)
  obtain ⟨T', -, k', hk', hkT'⟩ := hcpt.tendsto_subseq (x := fun n => g' (ns (n + N')) x)
    (fun n => by simpa using hN' _ (Nat.le_add_left _ _) x hx)
  have hT2 := key (fun n => ns (k' n + N')) T'
    (hns.comp ((tendsto_add_atTop_nat N').comp hk'.tendsto_atTop)) hkT'
  refine ⟨fun n => k' n + N', ?_⟩
  rw [hT1.unique hT2]
  exact hkT'

end WedgeShock
