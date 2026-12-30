/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The two sides of a curve that bounds a disk on the surface itself. A lift of the disk to the
universal cover is a disk over the surface, and its inside is one side of the lifted curve.
-/
import Sides

open Set Metric Topology

namespace DiskGraphs

universe u

/-- **A curve that bounds a disk on the surface has two sides in the universal cover.** -/
theorem trivial_sides {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
    [TopologicalSpace E] [T2Space E] {p : E → M} (hp : IsCoveringMap p) {i : C(S, M)}
    (hi : IsEmbedding i) {D : Loop S} (hD : BoundsHere D) {γ : ℝ → E} (hγ : Continuous γ)
    (l : ∀ t : ℝ, p (γ t) = i (D t)) : ∃ h, Sides p i (range D) (range γ) h := by
  obtain ⟨e, ei, eo, eb, ef⟩ := hD
  have ee : IsEmbedding e := (e.continuous.isClosedEmbedding ei).isEmbedding
  have cc : IsClosed (range e) := (isCompact_range e.continuous).isClosed
  set U : Set S := e '' {z | ‖(z : ℂ)‖ < 1} with hU
  have nle : ∀ z : Disk2, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have inU : ∀ z, e z ∈ U ↔ ‖(z : ℂ)‖ < 1 := fun z =>
    ⟨fun ⟨w, hw, k⟩ => ei k ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  have inK : ∀ z, e z ∈ range D ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [← eb]; exact ⟨fun ⟨w, hw, k⟩ => ei k ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  have split : ∀ y ∉ range D, y ∈ U ∨ y ∈ (range e)ᶜ := by
    intro y hy
    by_cases k : y ∈ range e
    · obtain ⟨z, rfl⟩ := k
      exact Or.inl ((inU z).2 (lt_of_le_of_ne (nle z) fun k => hy ((inK z).2 k)))
    · exact Or.inr k
  -- the lift of the disk
  have circ : ∀ t : ℝ, ∃ z, e z = D t ∧ ‖(z : ℂ)‖ = 1 := by
    intro t
    have : D t ∈ range D := ⟨_, rfl⟩
    rw [← eb] at this
    obtain ⟨z, hz, k⟩ := this
    exact ⟨z, k, hz⟩
  choose ζ ζ1 ζ2 using circ
  have cζ : Continuous ζ := by
    rw [ee.continuous_iff, show e ∘ ζ = fun t : ℝ => D t from funext ζ1]
    exact D.continuous.comp (AddCircle.continuous_mk' 1)
  obtain ⟨A, ⟨A0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts (i.comp e) (ζ 0) (γ 0)
    ((l 0).trans (congrArg i (ζ1 0).symm))
  have hA' : ∀ z, p (A z) = i (e z) := fun z => congrFun hA z
  have lift : γ = fun t => A (ζ t) := by
    refine hp.eq_of_comp_eq hγ (A.continuous.comp cζ) ?_ 0 A0.symm
    funext t; simp only [Function.comp]; rw [l, hA', ζ1]
  have onW : ∀ z : Disk2, ‖(z : ℂ)‖ = 1 → A z ∈ range γ := by
    intro z hz
    obtain ⟨θ, hθ⟩ := (inK z).2 hz
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨t, ?_⟩
    rw [lift]
    exact congrArg A (ei ((ζ1 t).trans hθ))
  -- near a point of the lifted disk, points over the disk are in the lifted disk
  have near : ∀ z₁ : Disk2, ∃ O ∈ 𝓝 (A z₁), ∀ x ∈ O, ∀ y, p x = i y → y ∈ range e →
      ∃ z, e z = y ∧ A z = x := by
    intro z₁
    obtain ⟨ψ, h1, h2⟩ := hp.isLocalHomeomorph (A z₁)
    have a1 : A ⁻¹' ψ.source ∈ 𝓝 z₁ := A.continuous.continuousAt (ψ.open_source.mem_nhds h1)
    rw [ee.nhds_eq_comap, Filter.mem_comap] at a1
    obtain ⟨N, hN, a2⟩ := a1
    rw [hi.nhds_eq_comap, Filter.mem_comap] at hN
    obtain ⟨N', hN', a3⟩ := hN
    rw [← hA'] at hN'
    refine ⟨ψ.source ∩ p ⁻¹' N', Filter.inter_mem (ψ.open_source.mem_nhds h1)
      (hp.continuous.continuousAt hN'), ?_⟩
    rintro x ⟨x1, x2⟩ y hy ⟨z, rfl⟩
    refine ⟨z, rfl, ψ.injOn (a2 (a3 ?_)) x1 ?_⟩
    · change i (e z) ∈ N'
      rw [← hy]; exact x2
    · rw [← h2, hA', hy]
  let T : Set E := A '' {z | ‖(z : ℂ)‖ < 1}
  have inT : ∀ x y, p x = i y → x ∈ T → y ∈ U := by
    rintro _ y hy ⟨z, hz, rfl⟩
    rw [hA'] at hy
    exact hi.injective hy ▸ (inU z).2 hz
  refine ⟨fun x => x ∈ T, ?_, ?_⟩
  · intro c a b ab hc av
    let V : Set E := interior {x | p x ∈ range i → x ∈ T}
    have TV : T ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨O, hO, k⟩ := near z
      have u : U ∈ 𝓝 (e z) := eo.mem_nhds ((inU z).2 hz)
      rw [hi.nhds_eq_comap, Filter.mem_comap] at u
      obtain ⟨N, hN, u⟩ := u
      rw [← hA'] at hN
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hO, hp.continuous.continuousAt hN] with x x1 x2
      rintro ⟨y, hy⟩
      have yU : y ∈ U := u (by change i y ∈ N; rw [hy]; exact x2)
      obtain ⟨w, hw, -⟩ := id yU
      obtain ⟨z', rfl, rfl⟩ := k x x1 y hy.symm (by
        obtain ⟨w, -, r⟩ := yU; exact ⟨w, r⟩)
      exact ⟨z', (inU z').1 yU, rfl⟩
    have VT : ∀ t ∈ Icc a b, c t ∈ V → c t ∈ T := fun t ht h => interior_subset h (av t ht).1
    have TA : T ⊆ range A := image_subset_range _ _
    have J := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Icc.image c hc) V
      (range A)ᶜ isOpen_interior (isCompact_range A.continuous).isClosed.isOpen_compl (by
        rintro _ ⟨t, ht, rfl⟩
        by_cases k : c t ∈ range A
        · obtain ⟨z, hz⟩ := k
          refine Or.inl (TV ⟨z, lt_of_le_of_ne (nle z) fun k => (av t ht).2 ?_, hz⟩)
          rw [← hz]; exact onW z k
        · exact Or.inr k) (by
        rw [eq_empty_iff_forall_notMem]
        rintro _ ⟨⟨t, ht, rfl⟩, h1, h2⟩
        exact h2 (TA (VT t ht h1)))
    have ma : a ∈ Icc a b := ⟨le_rfl, ab⟩
    have mb : b ∈ Icc a b := ⟨ab, le_rfl⟩
    rcases J with J | J
    · exact iff_of_true (VT a ma (J ⟨a, ma, rfl⟩)) (VT b mb (J ⟨b, mb, rfl⟩))
    · exact iff_of_false (fun k => J ⟨a, ma, rfl⟩ (TA k)) fun k => J ⟨b, mb, rfl⟩ (TA k)
  · rintro P e₀ φ ⟨t₁, rfl⟩ hP Pφ φP φK
    have P1 : e (ζ t₁) = P := by
      rw [ζ1]; exact hi.injective ((l t₁).symm.trans hP)
    obtain ⟨O, hO, k⟩ := near (ζ t₁)
    rw [show A (ζ t₁) = γ t₁ from (congrFun lift t₁).symm] at hO
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 φ.open_target 0 (φP ▸ φ.map_source Pφ)
    let N : Set S := φ.source ∩ φ ⁻¹' ball 0 r
    have hN : N ∈ 𝓝 P := (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨Pφ, by rw [mem_preimage, φP]; exact mem_ball_self r0⟩
    -- each half of the neighborhood is inside or outside
    have half : ∀ H : Set (ℝ × ℝ), Convex ℝ H → (∀ q ∈ H, q.2 ≠ 0) →
        (∀ y ∈ N, φ y ∈ H → y ∈ U) ∨ (∀ y ∈ N, φ y ∈ H → y ∈ (range e)ᶜ) := by
      intro H cH hH
      have pc : IsPreconnected (φ.symm '' (ball 0 r ∩ H)) :=
        ((convex_ball _ _).inter cH).isPreconnected.image _
          (φ.continuousOn_symm.mono fun q hq => hr hq.1)
      have m : ∀ y ∈ N, φ y ∈ H → y ∈ φ.symm '' (ball 0 r ∩ H) := fun y hy h =>
        ⟨φ y, ⟨hy.2, h⟩, φ.left_inv hy.1⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 pc U (range e)ᶜ eo cc.isOpen_compl (by
        rintro _ ⟨q, hq, rfl⟩
        refine split _ fun w => hH q hq.2 ?_
        rw [φK _ (φ.map_target (hr hq.1)), φ.right_inv (hr hq.1)] at w
        exact w) (by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨-, ⟨z, -, rfl⟩, h⟩
        exact h ⟨z, rfl⟩) with J | J
      · exact Or.inl fun y hy h => J (m y hy h)
      · exact Or.inr fun y hy h => J (m y hy h)
    have lo := half {q | q.2 < 0} (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
      fun q hq => ne_of_lt hq
    have hi' := half {q | 0 < q.2} (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
      fun q hq => ne_of_gt hq
    have h_iff : ∀ y ∈ N, ∀ x ∈ O, p x = i y → (x ∈ T ↔ y ∈ U) := by
      intro y _ x hx hy
      refine ⟨inT x y hy, fun yU => ?_⟩
      obtain ⟨z, rfl, rfl⟩ := k x hx y hy (by obtain ⟨w, -, r⟩ := yU; exact ⟨w, r⟩)
      exact ⟨z, (inU z).1 yU, rfl⟩
    have out : ∀ y ∈ (range e)ᶜ, y ∉ U := fun y h ⟨z, _, hz⟩ => h ⟨z, hz⟩
    refine ⟨N, hN, O, hO, fun y hy y' hy' x hx x' hx' px px' neg pos => ?_⟩
    rw [h_iff y hy x hx px, h_iff y' hy' x' hx' px']
    rcases lo with lo | lo <;> rcases hi' with hh | hh
    · -- both inside: then `P` is not on the frontier
      exfalso
      have : P ∈ interior (range e) := by
        rw [mem_interior_iff_mem_nhds]
        filter_upwards [hN] with w hw
        rcases lt_trichotomy (φ w).2 0 with s | s | s
        · obtain ⟨z, -, hz⟩ := lo w hw s; exact ⟨z, hz⟩
        · have := (φK w hw.1).2 s
          rw [← eb] at this
          obtain ⟨z, -, hz⟩ := this; exact ⟨z, hz⟩
        · obtain ⟨z, -, hz⟩ := hh w hw s; exact ⟨z, hz⟩
      have fr : P ∈ frontier (range e) := by
        rw [ef, ← P1, ζ1]; exact ⟨_, rfl⟩
      exact fr.2 this
    · exact iff_of_true (lo y hy neg) (out _ (hh y' hy' pos))
    · exact iff_of_false (out _ (lo y hy neg)) (not_not.2 (hh y' hy' pos))
    · -- both outside: then `P` is not in the closure of the inside
      exfalso
      let s : ℝ → Disk2 := fun a => ⟨(max 0 (min a 1)) • (ζ t₁ : ℂ), by
        rw [mem_closedBall_zero_iff, norm_smul, ζ2, mul_one, Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_right _ _)⟩
      have cs : Continuous s := Continuous.subtype_mk (by fun_prop) _
      have s1 : s 1 = ζ t₁ := Subtype.ext (by simp [s])
      have ev : ∀ᶠ a in 𝓝 (1 : ℝ), e (s a) ∈ N := by
        refine (e.continuous.comp cs).continuousAt.eventually_mem ?_
        change N ∈ 𝓝 (e (s 1))
        rw [s1, P1]; exact hN
      obtain ⟨a, ha, a1⟩ := (ev.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)).exists
      have sU : e (s a) ∈ U := by
        rw [inU]
        change ‖(max 0 (min a 1)) • (ζ t₁ : ℂ)‖ < 1
        rw [norm_smul, ζ2, mul_one, Real.norm_of_nonneg (le_max_left _ _)]
        exact max_lt zero_lt_one (lt_of_le_of_lt (min_le_left _ _) a1)
      rcases lt_trichotomy (φ (e (s a))).2 0 with q | q | q
      · exact out _ (lo _ ha q) sU
      · have := (inK (s a)).1 ((φK _ ha.1).2 q)
        exact absurd ((inU _).1 sU) (by rw [this]; exact lt_irrefl _)
      · exact out _ (hh _ ha q) sU

end DiskGraphs
