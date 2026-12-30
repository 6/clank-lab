/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The guide with its flat strip and its hits.
-/
import Strip

open Set Topology

namespace DiskGraphs

universe u

/-- The strip of height three, in which there is room around the strip of height two. -/
def Wide : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-3) 3

theorem strip_wide : Strip ⊆ Wide := fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- A guide with a strip and with numbered hits. -/
structure Guided {S : Type*} [TopologicalSpace S] {ι : Type*} (g : Loop S) (h : ι → Loop S)
    (F : Set S) (y : ℝ → S) (ℓ : ℝ) (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) (N : ℕ) (ξ : ℕ → ℝ)
    (own : ℕ → Option ι) : Prop where
  len : 1 ≤ ℓ
  cont : Continuous y
  period : ∀ t, y (t + ℓ) = y t
  inj : InjOn y (Ico 0 ℓ)
  range_eq : range y = range g
  source : Φ.source = Wide
  coord : ∀ u < N, ξ u ∈ Ioo (0 : ℝ) 1
  coord_lt : ∀ u u', u < u' → u' < N → ξ u < ξ u'
  axis : ∀ r ∈ Ioo (0 : ℝ) 1, Φ (r, 0) = y r
  axis_only : ∀ q ∈ Wide, Φ q ∈ range g → q.2 = 0
  owned : ∀ u < N, ∃ j, own u = some j
  fiber : ∀ q ∈ Wide, ∀ j, Φ q ∈ range (h j) ↔ ∃ u < N, own u = some j ∧ q.1 = ξ u
  hits : ∀ t ∈ Icc 0 ℓ, ∀ j, y t ∈ range (h j) → ∃ u < N, own u = some j ∧ t = ξ u
  avoid : ∀ q ∈ Wide, Φ q ∉ F

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}
  {ι : Type*} [Finite ι]

theorem exists_guided (hi : IsEmbedding i) {g : Loop S} (hg : g.Simple) (bg : Bounds i g)
    (h : ι → Loop S) (hh : ∀ j, (h j).Simple) (tr : ∀ j, Transverse g (h j))
    (one : ∀ j j' P, P ∈ range g → P ∈ range (h j) → P ∈ range (h j') → j = j')
    {F : Set S} (hF : F.Finite) (Fg : ∀ P ∈ F, P ∉ range g) :
    ∃ y ℓ Φ N ξ own, Guided g h F y ℓ Φ N ξ own := by
  classical
  obtain ⟨y₀, s₀, r₀, band⟩ := band_strip hi bg
  -- the parameters of the crossings
  have fin : ∀ a : ℝ, {r ∈ Ico a (a + 1) | ∃ j, y₀ (r : UnitAddCircle) ∈ range (h j)}.Finite := by
    intro a
    have f1 : (⋃ j, range g ∩ range (h j)).Finite := by
      refine finite_iUnion fun j => ?_
      refine ((tr j).1.image fun p => g p.1).subset ?_
      rintro P ⟨⟨s, rfl⟩, t, ht⟩
      exact ⟨(s, t), ht.symm, rfl⟩
    refine Finite.of_finite_image (f := fun r : ℝ => y₀ (r : UnitAddCircle)) (f1.subset ?_) ?_
    · rintro P ⟨r, ⟨-, j, hj⟩, rfl⟩
      exact mem_iUnion.2 ⟨j, r₀ ▸ ⟨_, rfl⟩, hj⟩
    · intro r hr s hs e
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a) hr.1 hs.1).1 (s₀ e)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ j, y₀ (a : UnitAddCircle) ∉ range (h j) := by
    by_contra w
    push Not at w
    refine (Ico_infinite (show (0 : ℝ) < 0 + 1 by norm_num)) ((fin 0).subset fun r hr => ⟨hr, w r⟩)
  set R := {r ∈ Ico a (a + 1) | ∃ j, y₀ (r : UnitAddCircle) ∈ range (h j)} with hR
  have aR : ∀ r ∈ R, r ∈ Ioo a (a + 1) := by
    rintro r ⟨hr, j, hj⟩
    refine ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩
    rintro rfl; exact ha j hj
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ > 0, δ < 1 / 4 ∧ ∀ r ∈ R, a + δ < r ∧ r < a + 1 - δ := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ R, a + δ < r ∧ r < a + 1 - δ := by
      rw [Filter.eventually_all_finite (fin a)]
      intro r hr
      have m := aR r hr
      have : 0 < min (r - a) (a + 1 - r) := lt_min (by linarith [m.1]) (by linarith [m.2])
      filter_upwards [Ioo_mem_nhdsGT this] with x hx
      have a1 := hx.2.trans_le (min_le_left _ _)
      have a2 := hx.2.trans_le (min_le_right _ _)
      constructor <;> linarith
    obtain ⟨δ, b1, b2⟩ := (this.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    exact ⟨δ, b2.1, b2.2, b1⟩
  obtain ⟨Φ₀, src₀, val₀⟩ := band a δ δ0 δ1
  set κ := 1 - 2 * δ with hκ
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have κ1 : κ < 1 := by rw [hκ]; linarith
  -- the guide
  let y : ℝ → S := fun t => y₀ ((a + δ + κ * t : ℝ) : UnitAddCircle)
  have cy : Continuous y := y₀.continuous.comp ((AddCircle.continuous_mk' 1).comp (by fun_prop))
  have yr : ∀ t, y t ∈ range g := fun t => r₀ ▸ ⟨_, rfl⟩
  have injy : ∀ t s, |κ * t - κ * s| < 1 → y t = y s → t = s := by
    intro t s l e
    have e := s₀ e
    have : ((κ * t - κ * s : ℝ) : UnitAddCircle) = 0 := by
      rw [show κ * t - κ * s = (a + δ + κ * t) - (a + δ + κ * s) by ring, AddCircle.coe_sub, e,
        sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
    have hn : (n : ℝ) = κ * t - κ * s := by rw [← hn]; simp
    rw [← hn] at l
    have : |n| < 1 := by exact_mod_cast l
    have : n = 0 := by rwa [Int.abs_lt_one_iff] at this
    rw [this, Int.cast_zero] at hn
    exact mul_left_cancel₀ κ0.ne' (by linarith)
  have κl : κ * (1 / κ) = 1 := mul_one_div_cancel κ0.ne'
  have hity : ∀ t ∈ Icc 0 (1 / κ), ∀ j, y t ∈ range (h j) → t ∈ Ioo (0 : ℝ) 1 ∧
      a + δ + κ * t ∈ R := by
    intro t ht j hj
    have b1 : 0 ≤ κ * t := mul_nonneg κ0.le ht.1
    have b2 : κ * t ≤ 1 := by rw [← κl]; exact mul_le_mul_of_nonneg_left ht.2 κ0.le
    have inR : a + δ + κ * t ∈ R := by
      by_contra w
      -- the parameter is beyond the end; go back by one period
      have b3 : a + 1 ≤ a + δ + κ * t := by
        by_contra q
        exact w ⟨⟨by linarith, not_le.1 q⟩, j, hj⟩
      have e : (((a + δ + κ * t - 1 : ℝ)) : UnitAddCircle) = ((a + δ + κ * t : ℝ)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have := hδ (a + δ + κ * t - 1) ⟨⟨by linarith, by linarith⟩, j, by rw [e]; exact hj⟩
      linarith [this.1]
    have := hδ _ inR
    refine ⟨⟨?_, ?_⟩, inR⟩
    · by_contra q
      have : κ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos κ0.le (not_lt.1 q)
      linarith
    · by_contra q
      have : κ * 1 ≤ κ * t := mul_le_mul_of_nonneg_left (not_lt.1 q) κ0.le
      linarith
  -- the coordinates of the crossings
  let T := (fin a).toFinset.image fun r => (r - a - δ) / κ
  have mT : ∀ t, t ∈ T ↔ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ j, y t ∈ range (h j) := by
    intro t
    simp only [T, Finset.mem_image, Finite.mem_toFinset]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have e : a + δ + κ * ((r - a - δ) / κ) = r := by
        rw [mul_div_cancel₀ _ κ0.ne']; ring
      have := hδ r hr
      refine ⟨⟨div_pos (by linarith) κ0, (div_lt_one κ0).2 (by linarith)⟩, ?_⟩
      obtain ⟨-, j, hj⟩ := hr
      exact ⟨j, by simp only [y]; rw [e]; exact hj⟩
    · rintro ⟨ht, j, hj⟩
      refine ⟨a + δ + κ * t, (hity t ⟨ht.1.le, ht.2.le.trans ?_⟩ j hj).2, ?_⟩
      · rw [le_div_iff₀ κ0]; linarith
      · rw [show a + δ + κ * t - a - δ = κ * t by ring, mul_div_cancel_left₀ _ κ0.ne']
  obtain ⟨Φ₁, a1, a2⟩ := straighten Φ₀ hg h (fun j => (tr j).2) one
    (fun x hx => by rw [val₀ x hx]; exact yr x) T
    (fun t ht => src₀ t (Ioo_subset_Icc_self ((mT t).1 ht).1))
  have ax₁ : ∀ x ∈ Icc (0 : ℝ) 1, (x, (0 : ℝ)) ∈ Φ₁.source ∧ Φ₁ (x, 0) = y x := by
    intro x hx
    obtain ⟨b1, b2⟩ := a1 x (src₀ x hx)
    exact ⟨b1, b2.trans (val₀ x (src₀ x hx))⟩
  -- everything is as it should be near the middle line
  have loc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (x, (0 : ℝ)), q ∈ Φ₁.source ∧
      (Φ₁ q ∈ range g ↔ q.2 = 0) ∧ (∀ j, Φ₁ q ∈ range (h j) ↔ q.1 ∈ T ∧ y q.1 ∈ range (h j)) ∧
      Φ₁ q ∉ F := by
    intro x hx
    obtain ⟨m, v⟩ := ax₁ x hx
    have b1 : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), q ∈ Φ₁.source := Φ₁.open_source.mem_nhds m
    have b2 := axis_near Φ₁ m hg (by
      have cx : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
      have src : ∀ᶠ x in 𝓝 x, (x, (0 : ℝ)) ∈ Φ₀.source :=
        cx.continuousAt.preimage_mem_nhds (Φ₀.open_source.mem_nhds (src₀ x hx))
      filter_upwards [src] with x' hx'
      rw [(a1 x' hx').2, val₀ x' hx']; exact yr x')
    have b3 : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), Φ₁ q ∉ F := by
      refine (Φ₁.continuousAt m).preimage_mem_nhds (hF.isClosed.isOpen_compl.mem_nhds ?_)
      rw [v]; exact fun w => Fg _ w (yr x)
    have b4 : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), ∀ j,
        Φ₁ q ∈ range (h j) ↔ q.1 ∈ T ∧ y q.1 ∈ range (h j) := by
      rw [Filter.eventually_all]
      intro j
      -- near `x` there is no other crossing
      have iso : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, (0 : ℝ)), q.1 ∈ T → q.1 = x := by
        have : ∀ᶠ r in 𝓝 x, r ∉ T.erase x :=
          (T.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        have := (continuous_fst (X := ℝ) (Y := ℝ)).continuousAt (x := (x, (0 : ℝ)))
          |>.eventually this
        filter_upwards [this] with q hq hT
        by_contra n; exact hq (Finset.mem_erase.2 ⟨n, hT⟩)
      by_cases k : y x ∈ range (h j)
      · have xT : x ∈ T := (mT x).2 ⟨(hity x ⟨hx.1, hx.2.trans (by
          rw [le_div_iff₀ κ0]; linarith)⟩ j k).1, j, k⟩
        have := fiber_near Φ₁ m (hh j) (a2 x xT j (by rw [val₀ x (src₀ x hx)]; exact k))
        filter_upwards [this, iso] with q h1 h2
        rw [h1]
        exact ⟨fun e => by rw [e]; exact ⟨xT, k⟩, fun w => h2 w.1⟩
      · have : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), Φ₁ q ∉ range (h j) :=
          (Φ₁.continuousAt m).preimage_mem_nhds
            ((loop_embedding (hh j)).isClosed_range.isOpen_compl.mem_nhds (by rw [v]; exact k))
        filter_upwards [this, iso] with q h1 h2
        refine ⟨fun w => absurd w h1, fun ⟨w1, w2⟩ => ?_⟩
        rw [h2 w1] at w2; exact absurd w2 k
    filter_upwards [b1, b2, b3, b4] with q c1 c2 c3 c4 using ⟨c1, c2, c4, c3⟩
  -- a strip of uniform height
  have tube := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := Icc (0 : ℝ) 1) (P := fun s x => (x, s) ∈ Φ₁.source ∧
      (Φ₁ (x, s) ∈ range g ↔ s = 0) ∧ (∀ j, Φ₁ (x, s) ∈ range (h j) ↔ x ∈ T ∧ y x ∈ range (h j)) ∧
      Φ₁ (x, s) ∉ F) (fun x hx => by
        have : Filter.Tendsto Prod.swap (𝓝 ((0 : ℝ), x)) (𝓝 (x, (0 : ℝ))) :=
          continuous_swap.tendsto _
        exact this.eventually (loc x hx))
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 tube
  have θ0 : 0 < η / 3 := by linarith
  let D : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.1, η / 3 * q.2)
      invFun := fun q => (q.1, q.2 / (η / 3))
      left_inv := fun q => by ext <;> simp [θ0.ne', η0.ne']
      right_inv := fun q => by ext <;> simp [mul_div_cancel₀ _ θ0.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have Da : ∀ q, D q = (q.1, η / 3 * q.2) := fun q => rfl
  have oW : IsOpen Wide := isOpen_Ioo.prod isOpen_Ioo
  let Φ := (D.toOpenPartialHomeomorph.trans Φ₁).restrOpen Wide oW
  have Φa : ∀ q, Φ q = Φ₁ (q.1, η / 3 * q.2) := fun q => rfl
  have good : ∀ q ∈ Wide, (q.1, η / 3 * q.2) ∈ Φ₁.source ∧
      (Φ₁ (q.1, η / 3 * q.2) ∈ range g ↔ η / 3 * q.2 = 0) ∧
      (∀ j, Φ₁ (q.1, η / 3 * q.2) ∈ range (h j) ↔ q.1 ∈ T ∧ y q.1 ∈ range (h j)) ∧
      Φ₁ (q.1, η / 3 * q.2) ∉ F := by
    intro q hq
    refine hη (y := η / 3 * q.2) ?_ q.1 (Ioo_subset_Icc_self hq.1)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos θ0]
    have : |q.2| < 3 := abs_lt.2 hq.2
    calc η / 3 * |q.2| < η / 3 * 3 := by gcongr
      _ = η := by ring
  have Φs : Φ.source = Wide := by
    refine inter_eq_right.2 fun q hq => ?_
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, (good q hq).1⟩
  -- number the crossings
  let e := T.orderIsoOfFin rfl
  let ξ : ℕ → ℝ := fun u => if hu : u < T.card then e ⟨u, hu⟩ else 0
  have ξe : ∀ u (hu : u < T.card), ξ u = e ⟨u, hu⟩ := fun u hu => dif_pos hu
  have ξT : ∀ u < T.card, ξ u ∈ T := fun u hu => by rw [ξe u hu]; exact (e _).2
  have ex : ∀ t ∈ T, ∃ u < T.card, ξ u = t := by
    intro t ht
    obtain ⟨u, hu⟩ := e.surjective ⟨t, ht⟩
    exact ⟨u, u.2, by rw [ξe u u.2]; exact congrArg Subtype.val hu⟩
  have ow : ∀ u, ∃ o : Option ι, u < T.card → ∃ j, o = some j ∧ y (ξ u) ∈ range (h j) := by
    intro u
    by_cases hu : u < T.card
    · obtain ⟨-, j, hj⟩ := (mT _).1 (ξT u hu); exact ⟨some j, fun _ => ⟨j, rfl, hj⟩⟩
    · exact ⟨none, fun w => absurd w hu⟩
  choose own hown' using ow
  have hown : ∀ u < T.card, ∀ j, y (ξ u) ∈ range (h j) → own u = some j := by
    intro u hu j hj
    obtain ⟨j', e, hj'⟩ := hown' u hu
    rw [e, one j' j _ (yr _) hj' hj]
  refine ⟨y, 1 / κ, Φ, T.card, ξ, own, ?_⟩
  exact
    { len := by rw [le_div_iff₀ κ0]; linarith
      cont := cy
      period := fun t => by
        simp only [y]
        rw [mul_add, κl, ← add_assoc, AddCircle.coe_add_period]
      inj := fun t ht s hs e => by
        refine injy t s ?_ e
        have b1 : 0 ≤ κ * t := mul_nonneg κ0.le ht.1
        have b2 : κ * t < 1 := by rw [← κl]; exact mul_lt_mul_of_pos_left ht.2 κ0
        have b3 : 0 ≤ κ * s := mul_nonneg κ0.le hs.1
        have b4 : κ * s < 1 := by rw [← κl]; exact mul_lt_mul_of_pos_left hs.2 κ0
        rw [abs_lt]; constructor <;> linarith
      range_eq := by
        rw [← r₀]
        ext P
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨c, rfl⟩
          obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
          refine ⟨(r - a - δ) / κ, ?_⟩
          simp only [y]
          rw [mul_div_cancel₀ _ κ0.ne', show a + δ + (r - a - δ) = r by ring]
      source := Φs
      coord := fun u hu => ((mT _).1 (ξT u hu)).1
      coord_lt := fun u u' l hu' => by
        rw [ξe u (l.trans hu'), ξe u' hu']
        exact e.strictMono (show (⟨u, l.trans hu'⟩ : Fin T.card) < ⟨u', hu'⟩ from l)
      axis := fun r hr => by
        rw [Φa]; simp only; rw [mul_zero]; exact (ax₁ r (Ioo_subset_Icc_self hr)).2
      axis_only := fun q hq w => by
        have := (good q hq).2.1.1 w
        exact (mul_eq_zero.1 this).resolve_left θ0.ne'
      owned := fun u hu => by
        obtain ⟨j, e, -⟩ := hown' u hu; exact ⟨j, e⟩
      fiber := fun q hq j => by
        rw [Φa, (good q hq).2.2.1 j]
        constructor
        · rintro ⟨w1, w2⟩
          obtain ⟨u, hu, e⟩ := ex _ w1
          exact ⟨u, hu, hown u hu j (by rw [e]; exact w2), e.symm⟩
        · rintro ⟨u, hu, o, e⟩
          obtain ⟨j', e', hj'⟩ := hown' u hu
          rw [e'] at o
          rw [e, ← Option.some_injective _ o]; exact ⟨ξT u hu, hj'⟩
      hits := fun t ht j hj => by
        obtain ⟨u, hu, e⟩ := ex t ((mT t).2 ⟨(hity t ht j hj).1, j, hj⟩)
        exact ⟨u, hu, hown u hu j (by rw [e]; exact hj), e.symm⟩
      avoid := fun q hq => (good q hq).2.2.2 }

end DiskGraphs
