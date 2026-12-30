/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Parity. A curve on the boundary of a 3-manifold that bounds a disk has two sides in the
universal cover: a statement about points that is constant along paths which avoid one lift
of the curve, and that changes where a path crosses it.
-/
import Surface
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible

open Set Metric Topology

namespace DiskGraphs

universe u

/-- A continuous function on a connected space with integer values is constant. -/
theorem int_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {F : X → ℝ}
    (hF : Continuous F) (h : ∀ x, ∃ n : ℤ, F x = n) (x y : X) : F x = F y := by
  by_contra ne
  wlog lt : F x < F y generalizing x y
  · exact this y x (Ne.symm ne) (lt_of_le_of_ne (not_lt.1 lt) (Ne.symm ne))
  obtain ⟨n, hn⟩ := h x
  obtain ⟨m, hm⟩ := h y
  have nm : n + 1 ≤ m := by
    have : (n : ℝ) < m := by rw [← hn, ← hm]; exact lt
    exact_mod_cast this
  have nm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast nm
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge (c := (n : ℝ) + 1 / 2) hF
    ⟨x, by rw [hn]; linarith⟩ ⟨y, by rw [hm]; linarith⟩
  obtain ⟨k, hk⟩ := h w
  rw [hk] at hw
  have a : (n : ℝ) < k := by linarith
  have b : (k : ℝ) < n + 1 := by linarith
  have a' : n < k := by exact_mod_cast a
  have b' : k < n + 1 := by exact_mod_cast b
  omega

/-- The middle of the interval. -/
def mid : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- A wall `K` with a neighborhood `K × (-1, 1)` in a simply connected space has a height
function, which is an integer exactly on the wall, and which near the wall is the second
coordinate plus an integer. -/
theorem wall_height {E K : Type*} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [TopologicalSpace K] [CompactSpace K] [PreconnectedSpace K]
    [Nonempty K] (B : K × Ioo (-1 : ℝ) 1 → E) (hB : IsOpenEmbedding B) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ e, (∃ n : ℤ, g e = n) ↔ ∃ z, B (z, mid) = e) ∧
      ∃ n : ℤ, ∀ z (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| < 1 / 2 → g (B (z, t)) = n + (t : ℝ) := by
  classical
  let T : Set (K × Ioo (-1 : ℝ) 1) := {q | |(q.2 : ℝ)| ≤ 1 / 2}
  let T' : Set (K × Ioo (-1 : ℝ) 1) := {q | |(q.2 : ℝ)| < 1 / 2}
  let H : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  -- the distance from the wall, modulo one
  let r : E → AddCircle (1 : ℝ) := fun e =>
    if h : ∃ q, B q = e ∧ q ∈ T then ((h.choose.2 : ℝ) : AddCircle (1 : ℝ)) else H
  have r_in : ∀ q ∈ T, r (B q) = (((q.2 : ℝ)) : AddCircle (1 : ℝ)) := by
    intro q hq
    have ex : ∃ q', B q' = B q ∧ q' ∈ T := ⟨q, rfl, hq⟩
    have := hB.injective ex.choose_spec.1
    simp only [r]
    rw [dif_pos ex, this]
  have r_out : ∀ e, (∀ q ∈ T', B q ≠ e) → r e = H := by
    intro e he
    by_cases h : ∃ q, B q = e ∧ q ∈ T
    · obtain ⟨q, rfl, hq⟩ := h
      rw [r_in q hq]
      have n : ¬ |(q.2 : ℝ)| < 1 / 2 := fun w => he q w rfl
      have e2 : |(q.2 : ℝ)| = 1 / 2 := le_antisymm hq (not_lt.1 n)
      rcases abs_choice (q.2 : ℝ) with a | a <;> rw [a] at e2
      · rw [e2]
      · have : (q.2 : ℝ) = -(1 / 2) := by linarith
        rw [this]
        have := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))
        rw [← this]
        congr 1; norm_num
    · simp only [r]; rw [dif_neg h]
  have cT : IsCompact T := by
    have e : T = univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2} := by ext q; simp [T]
    rw [e]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    have : (Subtype.val '' {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}) = Icc (-(1 / 2)) (1 / 2) := by
      ext s
      simp only [mem_image, mem_setOf_eq, Subtype.exists, exists_and_left, exists_prop,
        exists_eq_right_right, abs_le, mem_Icc, mem_Ioo]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩
    rw [this]; exact isCompact_Icc
  have oT' : IsOpen T' := isOpen_lt (by fun_prop) continuous_const
  have r_cont : Continuous r := by
    rw [← continuousOn_univ]
    have c1 : ContinuousOn r (B '' T) := by
      rw [hB.isInducing.continuousOn_image_iff]
      refine ContinuousOn.congr
        (f := fun q : K × Ioo (-1 : ℝ) 1 => ((q.2 : ℝ) : AddCircle (1 : ℝ))) ?_
        (fun q hq => r_in q hq)
      exact (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp_continuousOn (by fun_prop)
    have c2 : ContinuousOn r (B '' T')ᶜ := by
      refine ContinuousOn.congr (f := fun _ => H) continuousOn_const fun e he => ?_
      exact r_out e fun q hq w => he ⟨q, hq, w⟩
    refine (c1.union_of_isClosed c2 (cT.image hB.continuous).isClosed
      (hB.isOpenMap _ oT').isClosed_compl).mono fun e _ => ?_
    by_cases h : e ∈ B '' T'
    · left; obtain ⟨q, hq, rfl⟩ := h; exact ⟨q, (le_of_lt hq : |(q.2 : ℝ)| ≤ 1 / 2), rfl⟩
    · exact Or.inr h
  obtain ⟨z0⟩ := ‹Nonempty K›
  have m0 : ∀ z : K, (z, mid) ∈ T := by intro z; simp [T, mid]
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨r, r_cont⟩ (B (z0, mid)) 0 (by
      change ((0 : ℝ) : AddCircle (1 : ℝ)) = r (B (z0, mid))
      rw [r_in _ (m0 z0)]; rfl)
  have hg' : ∀ e, ((g e : ℝ) : AddCircle (1 : ℝ)) = r e := fun e => congrFun hg e
  have int0 : ∀ x : ℝ, ((x : AddCircle (1 : ℝ)) = 0) ↔ ∃ n : ℤ, x = n := by
    intro x
    rw [AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one, eq_comm]
  have small : ∀ x : ℝ, |x| ≤ 1 / 2 → (∃ n : ℤ, x = n) → x = 0 := by
    rintro x hx ⟨n, rfl⟩
    have h := abs_le.1 hx
    have a : (-1 : ℝ) < n := by linarith [h.1]
    have b : (n : ℝ) < 1 := by linarith [h.2]
    have a' : -1 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    have : n = 0 := by omega
    rw [this]; simp
  refine ⟨g, g.continuous, fun e => ?_, ?_⟩
  · rw [← int0, hg']
    constructor
    · intro h
      by_cases k : ∃ q ∈ T, B q = e
      · obtain ⟨q, hq, rfl⟩ := k
        rw [r_in q hq, int0] at h
        have := small _ hq h
        exact ⟨q.1, by congr 1; ext <;> simp [mid, this]⟩
      · rw [r_out e fun q hq w => k ⟨q, (le_of_lt hq : |(q.2 : ℝ)| ≤ 1 / 2), w⟩, int0] at h
        have := small (1 / 2) (by norm_num [abs_of_pos]) h
        norm_num at this
    · rintro ⟨z, rfl⟩
      rw [r_in _ (m0 z)]; rfl
  · let J : K × Ioo (-(1 / 2) : ℝ) (1 / 2) → K × Ioo (-1 : ℝ) 1 := fun q =>
      (q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)
    have hJ : Continuous J := by fun_prop
    haveI : PreconnectedSpace (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
      Subtype.preconnectedSpace isPreconnected_Ioo
    let F : K × Ioo (-(1 / 2) : ℝ) (1 / 2) → ℝ := fun q => g (B (J q)) - (q.2 : ℝ)
    have hF : Continuous F := (g.continuous.comp (hB.continuous.comp hJ)).sub (by fun_prop)
    have iF : ∀ q, ∃ n : ℤ, F q = n := by
      intro q
      rw [← int0]
      have := hg' (B (J q))
      rw [r_in _ (abs_le.2 ⟨q.2.2.1.le, q.2.2.2.le⟩)] at this
      simp only [F, AddCircle.coe_sub, this]
      exact sub_self _
    let q0 : K × Ioo (-(1 / 2) : ℝ) (1 / 2) := (z0, ⟨0, by norm_num, by norm_num⟩)
    obtain ⟨n, hn⟩ := iF q0
    refine ⟨n, fun z t ht => ?_⟩
    have := int_const hF iF (z, ⟨t, abs_lt.1 ht⟩) q0
    rw [hn] at this
    simp only [F, J] at this
    linarith

/-- A path that avoids the wall stays on one side of it. -/
theorem floor_const {g : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, ¬ ∃ n : ℤ, g t = n) : ⌊g a⌋ = ⌊g b⌋ := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · have := intermediate_value_Icc ab hg
    obtain ⟨t, ht, e⟩ := this ⟨(Int.floor_lt.1 lt).le, Int.floor_le (g b)⟩
    exact h t ht ⟨_, e⟩
  · have := intermediate_value_Icc' ab hg
    obtain ⟨t, ht, e⟩ := this ⟨(Int.floor_lt.1 lt).le, Int.floor_le (g a)⟩
    exact h t ht ⟨_, e⟩

/-- A statement `h` about the points of `E` describes the two sides of the set `W`, which lies
over the curve `K` of the surface `S`. -/
structure Sides {S M E : Type*} [TopologicalSpace S] [TopologicalSpace E] (p : E → M) (i : S → M)
    (K : Set S) (W : Set E) (h : E → Prop) : Prop where
  /-- it is constant along paths over the surface that avoid `W` -/
  const : ∀ (c : ℝ → E) (a b : ℝ), a ≤ b → ContinuousOn c (Icc a b) →
    (∀ t ∈ Icc a b, p (c t) ∈ range i ∧ c t ∉ W) → (h (c a) ↔ h (c b))
  /-- it changes at `W` -/
  flip : ∀ (P : S) (e₀ : E) (φ : OpenPartialHomeomorph S (ℝ × ℝ)), e₀ ∈ W → p e₀ = i P →
    P ∈ φ.source → φ P = 0 → (∀ Q ∈ φ.source, Q ∈ K ↔ (φ Q).2 = 0) →
    ∃ N ∈ 𝓝 P, ∃ O ∈ 𝓝 e₀, ∀ y ∈ N, ∀ y' ∈ N, ∀ e ∈ O, ∀ e' ∈ O, p e = i y → p e' = i y' →
      (φ y).2 < 0 → 0 < (φ y').2 → (h e ↔ ¬ h e')

instance : LocallyPathConnectedSpace Disk2 := by
  let ρ : ℂ → Disk2 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
      (continuous_const.max continuous_norm) ?_)
      continuous_id) _
    intro z; positivity
  have r : ∀ z : Disk2, ρ z = z := by
    intro z
    ext1
    have : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    simp [ρ, max_eq_left this]
  exact (IsQuotientMap.of_inverse continuous_subtype_val hρ r).locallyPathConnectedSpace

instance : ContractibleSpace Disk2 := (convex_closedBall (0 : ℂ) 1).contractibleSpace
  ⟨0, by simp⟩

instance : ContractibleSpace (Ioo (-1 : ℝ) 1) := (convex_Ioo (-1 : ℝ) 1).contractibleSpace
  ⟨0, by norm_num⟩

instance : LocallyPathConnectedSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace

instance : CompactSpace Disk2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

/-- **A curve that bounds a disk has two sides in the universal cover.** -/
theorem exists_sides {S M E : Type u} [TopologicalSpace S] [TopologicalSpace M]
    [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} (hp : IsCoveringMap p) {i : C(S, M)} (hi : IsEmbedding i) {D : Loop S}
    (hD : Bounds i D) {γ : ℝ → E} (hγ : Continuous γ) (l : ∀ t : ℝ, p (γ t) = i (D t)) :
    ∃ h, Sides p i (range D) (range γ) h := by
  obtain ⟨B, hB, b1, b2⟩ := hD
  obtain ⟨z0, z0n, hz0⟩ : i (D (0 : ℝ)) ∈
      (fun z => B (z, mid)) '' {z | ‖(z : ℂ)‖ = 1} := by
    change _ ∈ (fun z => B (z, ⟨0, _⟩)) '' _
    rw [b2]; exact ⟨_, rfl⟩
  obtain ⟨A, ⟨A0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨B, hB.continuous⟩ (z0, mid) (γ 0)
    ((l 0).trans hz0.symm)
  have hA' : ∀ q, p (A q) = B q := fun q => congrFun hA q
  have oA : IsOpenEmbedding A := by
    refine hp.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ A.continuous
    rw [show p ∘ A = B from hA]; exact hB
  obtain ⟨g, cg, g1, n, g2⟩ := wall_height A oA
  -- the given lift of the curve is the boundary circle of the lifted disk
  have circ : ∀ t : ℝ, ∃ z, B (z, mid) = i (D t) ∧ ‖(z : ℂ)‖ = 1 := by
    intro t
    have : i (D t) ∈ range (i.comp D) := ⟨_, rfl⟩
    rw [← b2] at this
    obtain ⟨z, hz, e⟩ := this
    exact ⟨z, e, hz⟩
  choose ζ ζ1 ζ2 using circ
  have cζ : Continuous fun t => (ζ t, mid) := by
    rw [hB.isEmbedding.continuous_iff]
    have : B ∘ (fun t => (ζ t, mid)) = fun t : ℝ => i (D t) := funext ζ1
    rw [this]
    exact i.continuous.comp (D.continuous.comp (AddCircle.continuous_mk' 1))
  have e0 : ζ 0 = z0 := by
    have := hB.injective ((ζ1 0).trans hz0.symm)
    exact congrArg Prod.fst this
  have lift : γ = fun t => A (ζ t, mid) := by
    refine hp.eq_of_comp_eq hγ (A.continuous.comp cζ) ?_ 0 ?_
    · funext t; simp only [Function.comp]; rw [l, hA', ζ1]
    · rw [e0, A0]
  have onW : ∀ z : Disk2, ‖(z : ℂ)‖ = 1 → A (z, mid) ∈ range γ := by
    intro z hz
    have : B (z, mid) ∈ range (i.comp D) := by rw [← b2]; exact ⟨z, hz, rfl⟩
    obtain ⟨θ, hθ⟩ := this
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨t, ?_⟩
    have : ζ t = z := congrArg Prod.fst (hB.injective ((ζ1 t).trans hθ))
    rw [lift]; simp only; rw [this]
  refine ⟨fun e => Even ⌊g e⌋, ?_, ?_⟩
  · intro c a b ab hc hW
    have : ⌊g (c a)⌋ = ⌊g (c b)⌋ := by
      refine floor_const ab (cg.comp_continuousOn hc) fun t ht w => ?_
      obtain ⟨z, hz⟩ := (g1 _).1 w
      refine (hW t ht).2 ?_
      rw [← hz]
      refine onW z ((b1 z mid).1 ?_)
      rw [← hA', hz]; exact (hW t ht).1
    simp only [this]
  · rintro P e₀ φ ⟨t0, rfl⟩ hP hs hφ hK
    have sP : i P = i (D t0) := hP.symm.trans (l t0)
    -- the height, seen on the surface near `P`
    let q := hp.isLocalHomeomorph.localInverseAt (γ t0)
    have q0 : q (i P) = γ t0 := by rw [← hP]; exact hp.isLocalHomeomorph.localInverseAt_apply_self
    have qs : i P ∈ q.source := by
      rw [← hP]; exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have eA : γ t0 = A (ζ t0, mid) := congrFun lift t0
    let near : Set E := A '' {x | |(x.2 : ℝ)| < 1 / 2}
    have on : IsOpen near := oA.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    have inear : γ t0 ∈ near := ⟨_, by simp [mid], eA.symm⟩
    let T : S → ℝ := fun y => g (q (i y)) - n
    have T_eq : ∀ x : Disk2 × Ioo (-1 : ℝ) 1, |(x.2 : ℝ)| < 1 / 2 → g (A x) = n + (x.2 : ℝ) :=
      fun x hx => g2 x.1 x.2 hx
    let N0 : Set S := {y | i y ∈ q.source ∧ q (i y) ∈ near}
    have cq : ContinuousAt (fun y => q (i y)) P :=
      (q.continuousAt qs).comp i.continuous.continuousAt
    have hN0 : IsOpen N0 := by
      have : N0 = i ⁻¹' (q.source ∩ q ⁻¹' near) := rfl
      rw [this]; exact (q.isOpen_inter_preimage on).preimage i.continuous
    have PN0 : P ∈ N0 := ⟨qs, by rw [q0]; exact inear⟩
    have pq : ∀ y ∈ N0, p (q (i y)) = i y := fun y hy =>
      hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy.1
    have T0 : ∀ y ∈ N0, T y = 0 ↔ y ∈ range D := by
      intro y hy
      obtain ⟨x, hx, ex⟩ := hy.2
      have pe := pq y hy
      rw [← ex, hA'] at pe
      have : T y = (x.2 : ℝ) := by simp only [T]; rw [← ex, T_eq x hx]; ring
      rw [this]
      constructor
      · intro h0
        have xm : x = (x.1, mid) := by ext <;> simp [mid, h0]
        have : i y ∈ range (i.comp D) := by
          rw [← b2]
          refine ⟨x.1, (b1 x.1 mid).1 ?_, ?_⟩
          · rw [← xm, pe]; exact ⟨y, rfl⟩
          · change B (x.1, mid) = i y
            rw [← xm, pe]
        obtain ⟨θ, hθ⟩ := this
        exact ⟨θ, hi.injective hθ⟩
      · rintro ⟨θ, rfl⟩
        have : i (D θ) ∈ range (i.comp D) := ⟨θ, rfl⟩
        rw [← b2] at this
        obtain ⟨z, -, hz⟩ := this
        have := hB.injective (pe.trans hz.symm)
        rw [this]
    have cT : ContinuousOn T N0 := by
      refine (cg.comp_continuousOn ?_).sub continuousOn_const
      exact q.continuousOn.comp i.continuous.continuousOn fun y hy => hy.1
    -- a box around `P`
    obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ball (0 : ℝ × ℝ) ε ⊆ φ.target ∩ φ.symm ⁻¹' N0 := by
      have o := φ.symm.isOpen_inter_preimage hN0
      refine Metric.isOpen_iff.1 o 0 ⟨?_, ?_⟩
      · rw [← hφ]; exact φ.map_source hs
      · rw [mem_preimage, ← hφ, φ.left_inv hs]; exact PN0
    let F : ℝ × ℝ → ℝ := fun x => T (φ.symm x)
    have cF : ContinuousOn F (ball 0 ε) :=
      cT.comp (φ.symm.continuousOn.mono fun x hx => (hε hx).1) fun x hx => (hε hx).2
    have F0 : ∀ x ∈ ball (0 : ℝ × ℝ) ε, F x = 0 ↔ x.2 = 0 := by
      intro x hx
      have := hK (φ.symm x) (φ.map_target (hε hx).1)
      rw [φ.right_inv (hε hx).1] at this
      rw [← this]; exact T0 _ (hε hx).2
    have half : ∀ σ : ℝ, (∀ x ∈ ball (0 : ℝ × ℝ) ε, 0 < σ * x.2 → 0 < F x) ∨
        (∀ x ∈ ball (0 : ℝ × ℝ) ε, 0 < σ * x.2 → F x < 0) := by
      intro σ
      have cv : Convex ℝ (ball (0 : ℝ × ℝ) ε ∩ {x | 0 < σ * x.2}) := by
        refine (convex_ball _ _).inter ?_
        intro x hx y hy a b ha hb hab
        simp only [mem_setOf_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have : b = 1 := by linarith
          subst this; linarith
        · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
      by_contra h
      push Not at h
      obtain ⟨⟨x, hx, hx1, hx2⟩, ⟨y, hy, hy1, hy2⟩⟩ := h
      have := cv.isPreconnected.intermediate_value ⟨hx, hx1⟩ ⟨hy, hy1⟩ (cF.mono inter_subset_left)
      obtain ⟨w, ⟨w1, w2⟩, w3⟩ := this ⟨hx2, hy2⟩
      rw [F0 w w1] at w3
      simp only [mem_setOf_eq, w3, mul_zero, lt_self_iff_false] at w2
    -- both signs of the height occur near `P`
    have both : ∀ σ : ℝ, |σ| = 1 → ∃ x ∈ ball (0 : ℝ × ℝ) ε, 0 < σ * F x := by
      intro σ hσ
      have im : ∀ t : Ioo (-1 : ℝ) 1, ∃ y, i y = B (ζ t0, t) := fun t => (b1 _ t).2 (ζ2 t0)
      choose y hy using im
      have cy : Continuous y := by
        rw [hi.continuous_iff]
        have : i ∘ y = fun t => B (ζ t0, t) := funext hy
        rw [this]; exact hB.continuous.comp (by fun_prop)
      have y0 : y mid = P := hi.injective (by rw [hy, sP, ζ1])
      let G : Set S := N0 ∩ (φ.source ∩ φ ⁻¹' ball 0 ε)
      have oG : IsOpen G := hN0.inter (φ.isOpen_inter_preimage isOpen_ball)
      have hG : y ⁻¹' G ∩ {t | ∃ x, |(t : ℝ)| < 1 / 2 ∧ q (i (y t)) = A (ζ t0, x) ∧ x = t} ∈
          𝓝 mid := by
        refine Filter.inter_mem ((oG.preimage cy).mem_nhds ?_) ?_
        · change y mid ∈ G
          rw [y0]
          exact ⟨PN0, hs, by rw [mem_preimage, hφ]; exact mem_ball_self ε0⟩
        · have o2 : IsOpen {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < 1 / 2 ∧ A (ζ t0, t) ∈ q.target} := by
            refine (isOpen_lt (continuous_abs.comp continuous_subtype_val) continuous_const).inter
              (q.open_target.preimage (A.continuous.comp (continuous_const.prodMk continuous_id)))
          refine Filter.mem_of_superset (o2.mem_nhds ⟨by simp [mid], ?_⟩) ?_
          · rw [← eA]; exact hp.isLocalHomeomorph.self_mem_localInverseAt_target
          · rintro t ⟨h1, h2⟩
            refine ⟨t, h1, ?_, rfl⟩
            rw [hy, ← hA']
            have := q.right_inv h2
            rw [hp.isLocalHomeomorph.localInverseAt_symm] at this
            exact this
      obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hG
      let s : Ioo (-1 : ℝ) 1 := ⟨σ * min (δ / 2) (1 / 2), by
        have m1 : 0 < min (δ / 2) (1 / 2) := by positivity
        have m2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        rcases abs_choice σ with a | a <;> rw [a] at hσ
        · rw [hσ]; constructor <;> linarith
        · have : σ = -1 := by linarith
          rw [this]; constructor <;> linarith⟩
      have sb : s ∈ ball mid δ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
        simp only [s, mid, sub_zero, abs_mul, hσ, one_mul]
        rw [abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨⟨k1, k2, k3⟩, x, k4, k5, rfl⟩ := hδ sb
      refine ⟨φ (y s), k3, ?_⟩
      have : F (φ (y s)) = (s : ℝ) := by
        simp only [F]; rw [φ.left_inv k2]
        simp only [T]; rw [k5, T_eq _ k4]; ring
      rw [this]
      have m1 : 0 < min (δ / 2) (1 / 2) := by positivity
      have : σ * σ = 1 := by
        rcases abs_choice σ with a | a <;> rw [a] at hσ
        · rw [hσ]; norm_num
        · have : σ = -1 := by linarith
          rw [this]; norm_num
      simp only [s]
      rw [← mul_assoc, this]; linarith
    -- so the height changes its sign with the second coordinate
    let N : Set S := N0 ∩ (φ.source ∩ φ ⁻¹' ball 0 ε)
    have hN : N ∈ 𝓝 P := (hN0.inter (φ.isOpen_inter_preimage isOpen_ball)).mem_nhds
      ⟨PN0, hs, by rw [mem_preimage, hφ]; exact mem_ball_self ε0⟩
    refine ⟨N, hN, q.target, q.open_target.mem_nhds
      hp.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
    intro y hy y' hy' e he e' he' pe pe' ys ys'
    have val : ∀ y ∈ N, ∀ e ∈ q.target, p e = i y → g e = n + F (φ y) ∧ |F (φ y)| < 1 / 2 := by
      intro y hy e he pe
      have : q (i y) = e := by
        rw [← pe]
        have := q.right_inv he
        rwa [hp.isLocalHomeomorph.localInverseAt_symm] at this
      obtain ⟨x, hx, ex⟩ := hy.1.2
      have fx : F (φ y) = (x.2 : ℝ) := by
        simp only [F]; rw [φ.left_inv hy.2.1]
        simp only [T]; rw [← ex, T_eq x hx]; ring
      rw [fx]
      exact ⟨by rw [← this, ← ex, T_eq x hx], hx⟩
    obtain ⟨v1, v2⟩ := val y hy e he pe
    obtain ⟨v1', v2'⟩ := val y' hy' e' he' pe'
    have fl : ∀ x : ℝ, |x| < 1 / 2 → (0 < x → ⌊(n : ℝ) + x⌋ = n) ∧
        (x < 0 → ⌊(n : ℝ) + x⌋ = n - 1) := by
      intro x hx
      have := abs_lt.1 hx
      constructor <;> intro h <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith
    have opp : (F (φ y) < 0 ∧ 0 < F (φ y')) ∨ (0 < F (φ y) ∧ F (φ y') < 0) := by
      obtain ⟨x1, hx1, s1⟩ := both 1 (by norm_num)
      obtain ⟨x2, hx2, s2⟩ := both (-1) (by norm_num)
      have b1 := hy.2.2
      have b2 := hy'.2.2
      have nz : ∀ x ∈ ball (0 : ℝ × ℝ) ε, F x ≠ 0 → x.2 < 0 ∨ 0 < x.2 := fun x hx h =>
        lt_or_gt_of_ne fun w => h ((F0 x hx).2 w)
      have n1 := nz x1 hx1 (by intro w; rw [w] at s1; linarith)
      have n2 := nz x2 hx2 (by intro w; rw [w] at s2; linarith)
      rcases half 1 with u | u <;> rcases half (-1) with u' | u'
      · exfalso
        rcases n2 with w | w
        · linarith [u' x2 hx2 (by linarith)]
        · linarith [u x2 hx2 (by linarith)]
      · exact Or.inl ⟨u' _ b1 (by linarith), u _ b2 (by linarith)⟩
      · exact Or.inr ⟨u' _ b1 (by linarith), u _ b2 (by linarith)⟩
      · exfalso
        rcases n1 with w | w
        · linarith [u' x1 hx1 (by linarith)]
        · linarith [u x1 hx1 (by linarith)]
    simp only [v1, v1']
    rcases opp with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · rw [(fl _ v2).2 o1, (fl _ v2').1 o2, Int.even_sub_one]
    · rw [(fl _ v2).1 o1, (fl _ v2').2 o2, Int.even_sub_one, not_not]

end DiskGraphs
