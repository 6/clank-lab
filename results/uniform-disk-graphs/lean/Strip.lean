/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The flat strip along the guide: all curves that cross the guide run in straight fibers.
-/
import Step
import Band
import Drawn

open Set Topology

namespace DiskGraphs

section Near

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- Near a point of the middle line, a curve that contains the middle line has no other point
in the strip. -/
theorem axis_near (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {x₀ : ℝ} (h0 : (x₀, (0 : ℝ)) ∈ Φ.source)
    {g : Loop S} (hg : g.Simple) (h : ∀ᶠ x in 𝓝 x₀, Φ (x, 0) ∈ range g) :
    ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Φ q ∈ range g ↔ q.2 = 0 := by
  have cx : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
  have src : ∀ᶠ x in 𝓝 x₀, (x, (0 : ℝ)) ∈ Φ.source :=
    cx.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds h0)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (src.and h)
  have mem : ∀ x ∈ Icc (x₀ - r / 2) (x₀ + r / 2), (x, (0 : ℝ)) ∈ Φ.source ∧ Φ (x, 0) ∈ range g :=
    fun x hx => hr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have key := arc_local hg (y := fun x => Φ (x, 0)) (a := x₀ - r / 2) (b := x₀ + r / 2)
    (Φ.continuousOn.comp cx.continuousOn fun x hx => (mem x hx).1)
    (fun x hx x' hx' e => congrArg Prod.fst (Φ.injOn (mem x hx).1 (mem x' hx').1 e))
    (fun x hx => (mem x hx).2) (t₀ := x₀) ⟨by linarith, by linarith⟩
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 (x₀, (0 : ℝ)), dist q.1 x₀ < r :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show dist x₀ x₀ < r by simpa using r0)
  filter_upwards [(Φ.continuousAt h0).eventually key, Φ.open_source.mem_nhds h0, near]
    with q h1 h2 h3
  constructor
  · intro k
    obtain ⟨s, hs, e⟩ := h1 k
    have := Φ.injOn (mem s (Ioo_subset_Icc_self hs)).1 h2 e
    rw [← this]
  · intro k
    have e : q = (q.1, 0) := Prod.ext rfl k
    rw [e]; exact (hr h3).2

/-- The same for a fiber. -/
theorem fiber_near (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {x₀ : ℝ} (h0 : (x₀, (0 : ℝ)) ∈ Φ.source)
    {g : Loop S} (hg : g.Simple) (h : ∀ᶠ y in 𝓝 (0 : ℝ), Φ (x₀, y) ∈ range g) :
    ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Φ q ∈ range g ↔ q.1 = x₀ := by
  let F : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.2 + x₀, q.1)
      invFun := fun q => (q.2, q.1 - x₀)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have Fa : ∀ q, F q = (q.2 + x₀, q.1) := fun q => rfl
  let Ψ := F.toOpenPartialHomeomorph.trans Φ
  have Ψs : ∀ q, q ∈ Ψ.source ↔ F q ∈ Φ.source := fun q => by
    simp [Ψ, OpenPartialHomeomorph.trans_source]
  have := axis_near Ψ (x₀ := 0) ((Ψs _).2 (by rw [Fa, zero_add]; exact h0)) hg (by
    filter_upwards [h] with y hy
    change Φ (F (y, 0)) ∈ _
    rw [Fa, zero_add]; exact hy)
  have back : Filter.Tendsto F.symm (𝓝 (x₀, 0)) (𝓝 (0, 0)) := by
    have := F.symm.continuous.tendsto (x₀, 0)
    have e : F.symm (x₀, 0) = (0, 0) := by
      change ((0 : ℝ), x₀ - x₀) = _; rw [sub_self]
    rwa [e] at this
  filter_upwards [back.eventually this] with q hq
  have e1 : Ψ (F.symm q) = Φ q := by
    change Φ (F (F.symm q)) = _; rw [F.apply_symm_apply]
  have e2 : (F.symm q).2 = q.1 - x₀ := rfl
  rw [e1, e2, sub_eq_zero] at hq
  exact hq

variable {ι : Type*} [Finite ι]

/-- All crossing curves become vertical near the middle line. -/
theorem straighten (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {g : Loop S} (hg : g.Simple)
    (h : ι → Loop S) (hc : ∀ j, ∀ P, P ∈ range g → P ∈ range (h j) → CrossAt (range g) (range (h j)) P)
    (one : ∀ j j' P, P ∈ range g → P ∈ range (h j) → P ∈ range (h j') → j = j')
    (ax : ∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → Φ (x, 0) ∈ range g) (T : Finset ℝ)
    (hT : ∀ t ∈ T, (t, (0 : ℝ)) ∈ Φ.source) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) S,
      (∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → (x, (0 : ℝ)) ∈ Ψ.source ∧ Ψ (x, 0) = Φ (x, 0)) ∧
      ∀ t ∈ T, ∀ j, Φ (t, 0) ∈ range (h j) → ∀ᶠ y in 𝓝 (0 : ℝ), Ψ (t, y) ∈ range (h j) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Φ, fun x hx => ⟨hx, rfl⟩, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert t T nt ih =>
    obtain ⟨Ψ, h1, h2⟩ := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
    have mt := hT t (Finset.mem_insert_self _ _)
    by_cases k : ∃ j, Φ (t, 0) ∈ range (h j)
    · obtain ⟨j, hj⟩ := k
      have mt' := (h1 t mt).1
      -- the distance to the other crossings
      obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ s ∈ T, ε ≤ |s - t| := by
        have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ T, ε ≤ |s - t| := by
          rw [Filter.eventually_all_finset]
          intro s hs
          have : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 fun e => nt (e ▸ hs))
          filter_upwards [Ioc_mem_nhdsGT this] with x hx using hx.2
        obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
        exact ⟨ε, b, a⟩
      obtain ⟨Θ, a1, a2, a3⟩ := full_step Ψ mt' (K := range g) (K' := range (h j)) (by
        intro Θ hΘ
        refine axis_near Θ (hΘ t mt').1 hg ?_
        have cx : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
        have src : ∀ᶠ x in 𝓝 t, (x, (0 : ℝ)) ∈ Φ.source :=
          cx.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds mt)
        filter_upwards [src] with x hx
        rw [(hΘ x (h1 x hx).1).2, (h1 x hx).2]; exact ax x hx) (by
          rw [(h1 t mt).2]; exact hc j _ (ax t mt) hj) ε0
      refine ⟨Θ, fun x hx => ?_, fun s hs j' hj' => ?_⟩
      · obtain ⟨b1, b2⟩ := a1 x (h1 x hx).1
        exact ⟨b1, b2.trans (h1 x hx).2⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [one j' j _ (ax _ mt) hj' hj]; exact a2
        · have := a3 s (hε s hs) (h1 s (hT s (Finset.mem_insert_of_mem hs))).1
          have cy : Filter.Tendsto (fun y : ℝ => (s, y)) (𝓝 0) (𝓝 (s, 0)) := by
            have : Continuous fun y : ℝ => (s, y) := by fun_prop
            exact this.tendsto 0
          filter_upwards [cy.eventually this, h2 s hs j' hj'] with y b1 b2
          rw [b1]; exact b2
    · refine ⟨Ψ, h1, fun s hs j' hj' => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd ⟨j', hj'⟩ k
      · exact h2 s hs j' hj'

end Near

end DiskGraphs
