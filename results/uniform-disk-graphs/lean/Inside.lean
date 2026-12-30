/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A trivial curve bounds a disk on the surface. The disk is one of the two sides of the curve,
and it lifts to every covering space.
-/
import Cuts

open Set Topology

namespace DiskGraphs

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- The inside of a curve that bounds a disk on the surface. -/
structure Inside (f : Loop S) (U : Set S) : Prop where
  closed : IsClosed U
  sub : range f ⊆ U
  sides : Sides (id : S → S) (id : S → S) (range f) (range f) (· ∈ U)
  /-- a section of any covering space over the disk -/
  lift : ∀ (F : Type u) [TopologicalSpace F] (q : F → S), IsCoveringMap q →
    Function.Surjective q → ∃ σ : S → F, ContinuousOn σ U ∧ ∀ P ∈ U, q (σ P) = P

theorem inside_of {f : Loop S} (h : BoundsHere f) : ∃ U, Inside f U := by
  classical
  obtain ⟨e, ei, eo, e1, e2⟩ := h
  have ce : IsClosedEmbedding e := e.continuous.isClosedEmbedding ei
  have cU : IsClosed (range e) := ce.isClosed_range
  have sub : range f ⊆ range e := by rw [← e2]; exact cU.frontier_subset
  -- a connected set off the curve is inside or outside
  have conn : ∀ T : Set S, IsPreconnected T → Disjoint T (range f) →
      T ⊆ range e ∨ Disjoint T (range e) := by
    intro T hT dT
    have un : T ⊆ interior (range e) ∪ (range e)ᶜ := by
      intro P hP
      by_cases k : P ∈ range e
      · left
        by_contra n
        have fr : P ∈ frontier (range e) := ⟨subset_closure k, n⟩
        rw [e2] at fr
        exact disjoint_left.1 dT hP fr
      · exact Or.inr k
    by_cases w : (T ∩ interior (range e)).Nonempty
    · left
      exact (hT.subset_left_of_subset_union isOpen_interior cU.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) un w).trans interior_subset
    · right
      rw [disjoint_left]
      intro P hP k
      rcases un hP with a | a
      · exact w ⟨P, hP, a⟩
      · exact a k
  refine ⟨range e, cU, sub, ⟨?_, ?_⟩, ?_⟩
  · intro c a b ab hc h
    have cc : IsPreconnected (c '' Icc a b) := isPreconnected_Icc.image _ hc
    have d : Disjoint (c '' Icc a b) (range f) := by
      rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact (h t ht).2
    have ma : c a ∈ c '' Icc a b := ⟨a, left_mem_Icc.2 ab, rfl⟩
    have mb : c b ∈ c '' Icc a b := ⟨b, right_mem_Icc.2 ab, rfl⟩
    rcases conn _ cc d with k | k
    · exact iff_of_true (k ma) (k mb)
    · exact iff_of_false (disjoint_left.1 k ma) (disjoint_left.1 k mb)
  · intro P e₀ φ he hP hs h0 hl
    have hP : e₀ = P := hP
    subst hP
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 φ.open_target 0 (by rw [← h0]; exact φ.map_source hs)
    let N := φ.symm '' (Metric.ball 0 r)
    have oN : IsOpen N := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr
    have mN : e₀ ∈ N := ⟨0, Metric.mem_ball_self r0, by rw [← h0, φ.left_inv hs]⟩
    have facts : ∀ Q ∈ N, Q ∈ φ.source ∧ φ Q ∈ Metric.ball (0 : ℝ × ℝ) r ∧ φ.symm (φ Q) = Q := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨φ.map_target (hr hy), by rwa [φ.right_inv (hr hy)], by rw [φ.right_inv (hr hy)]⟩
    -- each half is inside or outside
    have half : ∀ T : Set (ℝ × ℝ), Convex ℝ T → T ⊆ Metric.ball 0 r → (∀ y ∈ T, y.2 ≠ 0) →
        φ.symm '' T ⊆ range e ∨ Disjoint (φ.symm '' T) (range e) := by
      intro T cT sT nT
      refine conn _ (cT.isPreconnected.image _ (φ.continuousOn_symm.mono (sT.trans hr))) ?_
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ k
      have := (hl _ (φ.map_target (hr (sT hy)))).1 k
      rw [φ.right_inv (hr (sT hy))] at this
      exact nT y hy this
    have up := half (Metric.ball 0 r ∩ {q | 0 < q.2})
      ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
      inter_subset_left (fun q hq => (show 0 < q.2 from hq.2).ne')
    have dn := half (Metric.ball 0 r ∩ {q | q.2 < 0})
      ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
      inter_subset_left (fun q hq => (show q.2 < 0 from hq.2).ne)
    refine ⟨N, oN.mem_nhds mN, N, oN.mem_nhds mN, ?_⟩
    intro y hy y' hy' b hb b' hb' eb eb' l l'
    have eb : b = y := eb
    have eb' : b' = y' := eb'
    subst eb; subst eb'
    obtain ⟨y1, y2, y3⟩ := facts b hy
    obtain ⟨y1', y2', y3'⟩ := facts b' hy'
    have m : b ∈ φ.symm '' (Metric.ball 0 r ∩ {q | q.2 < 0}) := ⟨_, ⟨y2, l⟩, y3⟩
    have m' : b' ∈ φ.symm '' (Metric.ball 0 r ∩ {q | 0 < q.2}) := ⟨_, ⟨y2', l'⟩, y3'⟩
    rcases up with up | up <;> rcases dn with dn | dn
    · -- the point would be an inner point of the disk
      exfalso
      have : N ⊆ range e := by
        intro Q hQ
        obtain ⟨q1, q2, q3⟩ := facts Q hQ
        rcases lt_trichotomy (φ Q).2 0 with k | k | k
        · exact dn ⟨_, ⟨q2, k⟩, q3⟩
        · exact sub ((hl Q q1).2 k)
        · exact up ⟨_, ⟨q2, k⟩, q3⟩
      have fr : e₀ ∈ frontier (range e) := by rw [e2]; exact he
      exact fr.2 (mem_interior.2 ⟨N, this, oN, mN⟩)
    · exact iff_of_false (disjoint_left.1 dn m) (not_not.2 (up m'))
    · exact iff_of_true (dn m) (disjoint_left.1 up m')
    · -- the disk would have no inner points near the point
      exfalso
      have he' : e₀ ∈ e '' {z | ‖(z : ℂ)‖ = 1} := by rw [e1]; exact he
      obtain ⟨z, hz, hz'⟩ := he'
      have hz : ‖(z : ℂ)‖ = 1 := hz
      let s : ℝ → Disk2 := fun t => ⟨((max 0 (min t 1) : ℝ) : ℂ) * z, by
        rw [mem_closedBall_zero_iff, norm_mul, hz, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_right _ _)⟩
      have cs : Continuous s := by
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
      have s1 : s 1 = z := by ext; simp [s]
      have ev : ∀ᶠ t in 𝓝 (1 : ℝ), e (s t) ∈ N :=
        (e.continuous.comp cs).continuousAt.preimage_mem_nhds (by
          change N ∈ 𝓝 (e (s 1)); rw [s1, hz']; exact oN.mem_nhds mN)
      obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
      let t : ℝ := max (1 / 2) (1 - δ / 2)
      have t1 : t < 1 := max_lt (by norm_num) (by linarith)
      have t0 : 1 / 2 ≤ t := le_max_left _ _
      have hN : e (s t) ∈ N := hδ (by
        rw [Real.dist_eq, abs_lt]
        have : 1 - δ / 2 ≤ t := le_max_right _ _
        constructor <;> linarith)
      have ns : ‖(s t : ℂ)‖ = t := by
        change ‖((max 0 (min t 1) : ℝ) : ℂ) * z‖ = t
        rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
          min_eq_left t1.le, max_eq_right (by linarith)]
      obtain ⟨q1, q2, q3⟩ := facts _ hN
      have on : e (s t) ∈ range f := by
        rcases lt_trichotomy (φ (e (s t))).2 0 with k | k | k
        · exact absurd ⟨_, rfl⟩ (disjoint_left.1 dn ⟨_, ⟨q2, k⟩, q3⟩)
        · exact (hl _ q1).2 k
        · exact absurd ⟨_, rfl⟩ (disjoint_left.1 up ⟨_, ⟨q2, k⟩, q3⟩)
      rw [← e1] at on
      obtain ⟨z', hz1, hz2⟩ := on
      have := ei hz2
      subst this
      have hz1 : ‖(s t : ℂ)‖ = 1 := hz1
      rw [ns] at hz1; linarith
  · intro F _ q hq sq
    haveI : ContractibleSpace Disk2 :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let o : Disk2 := ⟨0, by simp⟩
    obtain ⟨y, hy⟩ := sq (e o)
    obtain ⟨G, ⟨-, hG⟩, -⟩ := hq.existsUnique_continuousMap_lifts e o y hy
    let E := ce.isEmbedding.toHomeomorph
    let σ : S → F := fun P => if h : P ∈ range e then G (E.symm ⟨P, h⟩) else y
    have hσ : ∀ P (h : P ∈ range e), σ P = G (E.symm ⟨P, h⟩) := fun P h => dif_pos h
    refine ⟨σ, ?_, fun P hP => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      exact (G.continuous.comp E.symm.continuous).congr fun P => (hσ P P.2).symm
    · rw [hσ P hP]
      have a : q (G (E.symm ⟨P, hP⟩)) = e (E.symm ⟨P, hP⟩) := congrFun hG _
      rw [a]; exact congrArg Subtype.val (E.apply_symm_apply ⟨P, hP⟩)

end DiskGraphs
