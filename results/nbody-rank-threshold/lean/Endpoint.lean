import RankThreshold
import Interfaces
import Cited

open Filter Set
open scoped Topology

noncomputable section
namespace RankThreshold

namespace Endpoint

variable {E : Type} [NormedAddCommGroup E]
  {s : Set ℝ} {T : ℝ} {f f' : ℝ → E}

/-- Uniform continuity on any neighbourhood within the path gives a limit. -/
private theorem limit_of_uniform [CompleteSpace E] [NeBot (𝓝[s] T)]
    {a : Set ℝ} (ha : a ∈ 𝓝[s] T) (hf : UniformContinuousOn f a) :
    ∃ p, Tendsto f (𝓝[s] T) (𝓝 p) := by
  apply CompleteSpace.complete
  exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hf (le_principal_iff.mpr ha)

variable [NormedSpace ℝ E]

private theorem limit_of_deriv [CompleteSpace E] [NeBot (𝓝[s] T)]
    (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f (f' t) t)
    {w : E} (h : Tendsto f' (𝓝[s] T) (𝓝 w)) :
    ∃ p, Tendsto f (𝓝[s] T) (𝓝 p) := by
  have hbound := h.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  have hc := (convex_ball T r).inter hs
  apply limit_of_uniform (a := Metric.ball T r ∩ s)
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T hr)) self_mem_nhdsWithin)
  apply LipschitzOnWith.uniformContinuousOn
  exact hc.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C := ⟨‖w‖ + 1, by positivity⟩)
    (fun t ht => (hf t ht.2).hasDerivWithinAt) (fun _ ht => (hsub ht).le)

/-- Subtract the limiting tangent, then pass to the limit in the mean value estimate. -/
private theorem tangent_bound [NeBot (𝓝[s] T)] (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivAt f (f' t) t)
    {p v : E} (hp : Tendsto f (𝓝[s] T) (𝓝 p)) (hv : Tendsto f' (𝓝[s] T) (𝓝 v))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[s] T, ‖f t - p - (t - T) • v‖ ≤ ε * ‖t - T‖ := by
  have hb := hv.eventually (Metric.ball_mem_nhds v he)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hb
  let a := Metric.ball T r ∩ s
  have ha : a ∈ 𝓝[s] T :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T hr)) self_mem_nhdsWithin
  have hc : Convex ℝ a := (convex_ball T r).inter hs
  let g := fun t => f t - (t - T) • v
  have hg (t) (ht : t ∈ a) : HasDerivAt g (f' t - v) t := by
    simpa [g] using! (hf t ht.2).sub (((hasDerivAt_id' t).sub_const T).smul_const v)
  have hgb (t) (ht : t ∈ a) : ‖f' t - v‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (hsub ht)).le
  have htend : Tendsto (fun t : ℝ => t) (𝓝[s] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hgp : Tendsto g (𝓝[s] T) (𝓝 p) := by
    simpa [g] using hp.sub ((htend.sub_const T).smul (tendsto_const_nhds (x := v)))
  filter_upwards [ha] with t ht
  rw [sub_right_comm]
  exact le_of_tendsto_of_tendsto (hgp.const_sub (g t)).norm
    ((htend.const_sub t).norm.const_mul ε) (by
      filter_upwards [ha] with u hu
      exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (hg y hy).hasDerivWithinAt) hgb hu ht)

/-- Use an open half-line to leave all old derivatives, including the one at zero,
unchanged. Only the derivative at the new endpoint has to match. -/
private theorem extend [NeBot (𝓝[s] T)] (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivAt f (f' t) t)
    {p v : E} (hp : Tendsto f (𝓝[s] T) (𝓝 p)) (hv : Tendsto f' (𝓝[s] T) (𝓝 v))
    {a : Set ℝ} (ha : IsOpen a) (hsa : s ⊆ a) (ht : T ∉ a) (heq : 𝓝[a] T = 𝓝[s] T) :
    ∃ y : ℝ → E, y T = p ∧ HasDerivAt y v T ∧ ∀ t ∈ s, y =ᶠ[𝓝 t] f := by
  classical
  let y := a.piecewise f (fun t => p + (t - T) • v)
  have hy : y T = p := by simp [y, ht]
  refine ⟨y, hy, ?_, ?_⟩
  · rw [hasDerivAt_iff_isLittleO, hy]
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have h := tangent_bound hs hf hp hv hε
    rw [← heq, eventually_nhdsWithin_iff] at h
    filter_upwards [h] with t h
    by_cases hta : t ∈ a
    · simpa only [y, piecewise_eq_of_mem _ _ _ hta] using h hta
    · simp [y, hta]
      exact mul_nonneg hε.le (abs_nonneg _)
  · intro t h
    filter_upwards [ha.mem_nhds (hsa h)] with u hu
    exact piecewise_eq_of_mem _ _ _ hu

theorem side (hT : T ≠ 0) :
    let s := uIcc 0 T \ {T}
    Convex ℝ s ∧ NeBot (𝓝[s] T) ∧
      ∃ a : Set ℝ, IsOpen a ∧ s ⊆ a ∧ T ∉ a ∧ 𝓝[a] T = 𝓝[s] T := by
  dsimp only
  rcases hT.lt_or_gt with h | h
  · have he : uIcc 0 T \ {T} = Ioc T 0 := by
      ext t
      simp only [uIcc_of_ge h.le, Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
      grind
    rw [he, nhdsWithin_Ioc_eq_nhdsGT h]
    exact ⟨convex_Ioc _ _, inferInstance, Ioi T, isOpen_Ioi, Ioc_subset_Ioi_self,
      lt_irrefl T, rfl⟩
  · have he : uIcc 0 T \ {T} = Ico 0 T := by
      ext t
      simp only [uIcc_of_le h.le, Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ico]
      grind
    rw [he, nhdsWithin_Ico_eq_nhdsLT h]
    exact ⟨convex_Ico _ _, inferInstance, Iio T, isOpen_Iio, Ico_subset_Iio_self,
      lt_irrefl T, rfl⟩

variable {n d : ℕ} {m : Fin n → ℝ} {x : ℝ → State n d}

private theorem position_limit [NeBot (𝓝[uIcc 0 T \ {T}] T)] (hu : UniformDisplacement x T) :
    ∃ q, Tendsto (fun t => (x t).1) (𝓝[uIcc 0 T \ {T}] T) (𝓝 q) := by
  apply limit_of_uniform self_mem_nhdsWithin
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ, hd, hu'⟩ := hu ε he
  refine ⟨δ, hd, ?_⟩
  intro a ha b hb hab
  rw [Real.dist_eq] at hab
  rw [dist_pi_lt_iff he]
  intro i
  rw [dist_eq_norm]
  exact hu' a ha b hb hab i

private theorem velocity_limit [NeBot (𝓝[s] T)] (hs : Convex ℝ s)
    (hsol : ∀ t ∈ s, Solves m x t) {q : Points n d} (hq : Function.Injective q)
    (hp : Tendsto (fun t => (x t).1) (𝓝[s] T) (𝓝 q)) :
    ∃ v, Tendsto (fun t => (x t).2) (𝓝[s] T) (𝓝 v) := by
  have hc := (Cited.smooth (m := m) (z := (q, 0)) hq).continuousAt
  have hforce : Tendsto (fun t => force m (x t)) (𝓝[s] T) (𝓝 (force m (q, 0))) :=
    (hc.tendsto.comp (hp.prodMk_nhds (tendsto_const_nhds (x := 0)))).snd_nhds
  refine limit_of_deriv hs ?_ hforce
  intro t ht
  simpa using (hsol t ht).2.hasFDerivAt.snd.hasDerivAt

end Endpoint

open Endpoint in
/-- If all positions are uniformly continuous up to a finite maximal endpoint,
their limiting configuration must have a collision. -/
theorem collision_of_uniformDisplacement {n d : ℕ} {m : Fin n → ℝ} {z : State n d}
    {x : ℝ → State n d} {T : ℝ} (_hn : 3 ≤ n) (_hd : 2 ≤ d) (_hm : ∀ i, 0 < m i)
    (hend : FiniteEnd m z x T) (hu : UniformDisplacement x T) : Collision x T := by
  obtain ⟨hx, hT, hsol, hmax⟩ := hend
  obtain ⟨hs, hne, a, ha, hsa, ht, heq⟩ := side hT
  obtain ⟨q, hq⟩ := position_limit hu
  refine ⟨q, ?_, hq⟩
  intro hinj
  obtain ⟨v, hv⟩ := velocity_limit hs hsol hinj hq
  have hxlim : Tendsto x (𝓝[uIcc 0 T \ {T}] T) (𝓝 (q, v)) := hq.prodMk_nhds hv
  have hf := (Cited.smooth (m := m) (z := (q, v)) hinj).continuousAt.tendsto.comp hxlim
  obtain ⟨y, hy, hyd, hagree⟩ :=
    extend hs (fun t h => (hsol t h).2) hxlim hf ha hsa ht heq
  apply hmax
  refine ⟨y, (hagree 0 ⟨left_mem_uIcc, Ne.symm hT⟩).eq_of_nhds.trans hx, ?_⟩
  intro t h
  by_cases he : t = T
  · subst t
    unfold Solves
    rw [hy]
    exact ⟨hinj, hyd⟩
  · exact Cited.Solves_congr (hsol t ⟨h, he⟩) (hagree t ⟨h, he⟩)

#print axioms collision_of_uniformDisplacement

end RankThreshold
