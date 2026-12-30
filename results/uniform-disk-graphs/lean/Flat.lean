/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The curve of a region is locally a straight line, also where a cap meets a fiber.
-/
import Where

open Set Topology

namespace DiskGraphs

section Line

variable {S : Type*} [TopologicalSpace S] [T2Space S] {g : ℝ → S} {L : ℝ}

/-- If a simple closed curve runs in a straight line of a chart near one time, then near that
point it is that line. -/
theorem flat_line (hg : ContinuousOn g (Icc 0 L)) (gi : InjOn g (Ico 0 L)) (gc : g 0 = g L)
    {t : ℝ} (ht : t ∈ Ioo 0 L) (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (hs : g t ∈ φ.source)
    (h0 : φ (g t) = 0) (hl : ∃ ε > 0, ∀ s, |s - t| < ε → (φ (g s)).2 = 0) :
    ∃ N : Set S, IsOpen N ∧ g t ∈ N ∧ N ⊆ φ.source ∧ ∀ Q ∈ N, Q ∈ g '' Ico 0 L ↔ (φ Q).2 = 0 := by
  obtain ⟨ε, ε0, hl⟩ := hl
  have gt : ContinuousAt g t := hg.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨ε', ε'0, hε'⟩ := Metric.mem_nhds_iff.1 (gt.preimage_mem_nhds (φ.open_source.mem_nhds hs))
  obtain ⟨r, r0, hr⟩ := exists_between (lt_min (lt_min ε0 ε'0) (lt_min ht.1 (sub_pos.2 ht.2)))
  obtain ⟨r1, r2⟩ := lt_min_iff.1 hr
  obtain ⟨r1, r3⟩ := lt_min_iff.1 r1
  obtain ⟨r4, r5⟩ := lt_min_iff.1 r2
  let I := Icc (t - r) (t + r)
  have Is : ∀ s ∈ I, |s - t| ≤ r := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have Isrc : ∀ s ∈ I, g s ∈ φ.source := fun s hs =>
    hε' (by rw [Metric.mem_ball, Real.dist_eq]; exact (Is s hs).trans_lt r3)
  have Il : ∀ s ∈ I, (φ (g s)).2 = 0 := fun s hs => hl s ((Is s hs).trans_lt r1)
  have IL : I ⊆ Ico 0 L := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let f : ℝ → ℝ := fun s => (φ (g s)).1
  have cf : ContinuousOn f I := continuous_fst.comp_continuousOn
    (φ.continuousOn.comp (hg.mono (IL.trans Ico_subset_Icc_self)) Isrc)
  have fi : InjOn f I := fun s hs s' hs' e => gi (IL hs) (IL hs')
    (φ.injOn (Isrc s hs) (Isrc s' hs') (Prod.ext e ((Il s hs).trans (Il s' hs').symm)))
  have ft : f t = 0 := by simp only [f, h0]; rfl
  have ab : t - r ≤ t + r := by linarith
  have ma : t - r ∈ I := ⟨le_rfl, ab⟩
  have mb : t + r ∈ I := ⟨ab, le_rfl⟩
  have mt : t ∈ I := ⟨by linarith, by linarith⟩
  -- the line is covered near the point
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ x, |x| < m → ∃ s ∈ I, f s = x := by
    have iv := intermediate_value_uIcc (f := f) (a := t - r) (b := t + r) (by
      rw [uIcc_of_le ab]; exact cf)
    rw [uIcc_of_le ab] at iv
    rcases cf.strictMonoOn_of_injOn_Icc' ab fi with k | k
    · have k1 := k ma mt (by linarith)
      have k2 := k mt mb (by linarith)
      rw [ft] at k1 k2
      refine ⟨min (-f (t - r)) (f (t + r)), lt_min (by linarith) k2, fun x hx => ?_⟩
      obtain ⟨w1, w2⟩ := lt_min_iff.1 hx
      exact iv ⟨min_le_iff.2 (.inl (by linarith [(abs_lt.1 w1).1])),
        le_max_iff.2 (.inr (by linarith [(abs_lt.1 w2).2]))⟩
    · have k1 := k ma mt (by linarith)
      have k2 := k mt mb (by linarith)
      rw [ft] at k1 k2
      refine ⟨min (f (t - r)) (-f (t + r)), lt_min k1 (by linarith), fun x hx => ?_⟩
      obtain ⟨w1, w2⟩ := lt_min_iff.1 hx
      exact iv ⟨min_le_iff.2 (.inr (by linarith [(abs_lt.1 w2).1])),
        le_max_iff.2 (.inl (by linarith [(abs_lt.1 w1).2]))⟩
  -- the rest of the curve stays away
  let J : Set ℝ := Icc 0 (t - r) ∪ Icc (t + r) L
  have cJ : IsCompact (g '' J) := (isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hg.mono (union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))))
  have nJ : g t ∉ g '' J := by
    rintro ⟨s, hs, e⟩
    have tI : t ∈ Ico 0 L := ⟨ht.1.le, ht.2⟩
    rcases hs with hs | hs
    · have := gi ⟨hs.1, by linarith [hs.2]⟩ tI e
      linarith [hs.2]
    · rcases eq_or_lt_of_le hs.2 with rfl | w
      · rw [← gc] at e
        have := gi ⟨le_rfl, by linarith⟩ tI e
        linarith [ht.1]
      · have := gi ⟨by linarith [hs.1], w⟩ tI e
        linarith [hs.1]
  refine ⟨(φ.source ∩ φ ⁻¹' {q | |q.1| < m}) ∩ (g '' J)ᶜ,
    (φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).inter
      cJ.isClosed.isOpen_compl, ⟨⟨hs, ?_⟩, nJ⟩, fun Q hQ => hQ.1.1, ?_⟩
  · rw [mem_preimage, h0]; simpa using m0
  · rintro Q ⟨⟨hQ, hQm⟩, hQJ⟩
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine Il s ?_
      by_contra n
      refine hQJ ⟨s, ?_, rfl⟩
      by_cases w : s ≤ t - r
      · exact Or.inl ⟨hs.1, w⟩
      · refine Or.inr ⟨?_, hs.2.le⟩
        by_contra w'
        exact n ⟨by linarith, by linarith⟩
    · intro h2
      obtain ⟨s, hs, e⟩ := hm _ hQm
      exact ⟨s, IL hs, φ.injOn (Isrc s hs) hQ (Prod.ext e ((Il s hs).trans h2.symm))⟩

end Line

/-- The plane, straightened along the graph of a function. -/
def shear (f : ℝ → ℝ) (hf : Continuous f) (x₀ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1 - x₀, q.2 - f q.1)
  invFun q := (q.1 + x₀, q.2 + f (q.1 + x₀))
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart of the strip, followed by a homeomorphism of the plane. -/
noncomputable def chartBy {S : Type*} [TopologicalSpace S] (Φ : OpenPartialHomeomorph (ℝ × ℝ) S)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) : OpenPartialHomeomorph S (ℝ × ℝ) :=
  Φ.symm.trans H.toOpenPartialHomeomorph

theorem chartBy_source {S : Type*} [TopologicalSpace S] (Φ : OpenPartialHomeomorph (ℝ × ℝ) S)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) : (chartBy Φ H).source = Φ.target := by
  simp [chartBy]

theorem chartBy_apply {S : Type*} [TopologicalSpace S] (Φ : OpenPartialHomeomorph (ℝ × ℝ) S)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) {q : ℝ × ℝ} (hq : q ∈ Φ.source) : chartBy Φ H (Φ q) = H q := by
  simp [chartBy, Φ.left_inv hq]

variable {V Λ S : Type*} [TopologicalSpace S] [T2Space S] {d : Drawing V Λ}
  {C : Finset (ℕ × ℕ)} {v : V} {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {ξ : ℕ → ℝ} {γ : ℝ → S}
  {L : ℝ} {z : ℕ}

/-- The curve runs in a straight line of a chart near the time `t`. -/
def Straight (g : ℝ → S) (t : ℝ) : Prop :=
  ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), g t ∈ φ.source ∧ φ (g t) = 0 ∧
    ∃ ε > 0, ∀ s, |s - t| < ε → (φ (g s)).2 = 0

omit [T2Space S] in
theorem straight_of {g : ℝ → S} {t : ℝ} (φ : OpenPartialHomeomorph S (ℝ × ℝ))
    (h1 : g t ∈ φ.source) (h2 : φ (g t) = 0) (h3 : ∀ᶠ s in 𝓝 t, (φ (g s)).2 = 0) :
    Straight g t := by
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 h3
  exact ⟨φ, h1, h2, ε, ε0, fun s hs => h (by rwa [Real.dist_eq])⟩

omit [T2Space S] in
theorem caps_finite (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) :
    {c | d.Cap C v z c}.Finite :=
  C.finite_toSet.subset fun _ hc => hc.1

omit [T2Space S] in
/-- Near a time outside all caps but perhaps one, only that one matters. -/
theorem others_off (c : Option (ℕ × ℕ)) {t : ℝ}
    (h : ∀ e, d.Cap C v z e → some e ≠ c → t ∉ CutC d z e) :
    ∀ᶠ s in 𝓝 t, ∀ e, d.Cap C v z e → some e ≠ c → s ∉ CutC d z e := by
  have : ∀ e ∈ {c | d.Cap C v z c}, ∀ᶠ s in 𝓝 t, some e ≠ c → s ∉ CutC d z e := by
    intro e he
    by_cases n : some e = c
    · exact Filter.Eventually.of_forall fun s w => absurd n w
    · filter_upwards [(cutC_closed (d := d) (z := z) e).isOpen_compl.mem_nhds (h e he n)] with s hs _
      exact hs
  exact (Filter.eventually_all_finite (caps_finite d C v z)).2 this

omit [T2Space S] in
/-- **The curve of a region is locally straight.** -/
theorem drawn_straight (P : Places d v) (Q : Position d v Φ ξ γ L) (hΦ : Φ.source = Strip)
    (h : d.Ok C v) (hs : ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2))
    (flat : ∀ t, FlatAt (range γ) (γ t)) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    Straight (drawn d (fun _ => Φ) ξ γ L C v z) t := by
  have tL : t ∈ Icc 0 L := Ioo_subset_Icc_self ht
  have near : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 L := Icc_mem_nhds ht.1 ht.2
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  swap
  · -- away from the caps it is the original curve
    push Not at k
    obtain ⟨φ, h1, h2, h3⟩ := flat t
    refine straight_of φ (by rwa [drawn_off k]) (by rwa [drawn_off k]) ?_
    filter_upwards [others_off none (fun e he _ => k e he),
      Q.cont.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds h1)] with s hs1 hs2
    rw [drawn_off fun e he => hs1 e he (by simp)]
    exact (h3 _ hs2).1 ⟨s, rfl⟩
  obtain ⟨c, hc, mt⟩ := k
  have oc : On d C v c := ⟨hc.1, hc.2.1⟩
  obtain ⟨hlo, hhi, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h oc
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  have pq := Q.coord_lt _ _ l l'
  let X := capX d ξ L z c
  let σ := sg (d.Above c z)
  let f : ℝ → ℝ := fun x => σ * (1 - dep (ξ c.1) (ξ c.2) x)
  have cf : Continuous f := by
    have := dep_cont (ξ c.1) (ξ c.2); fun_prop
  have mem : ∀ s ∈ CutC d z c, s ∈ Icc 0 L → (X s, f (X s)) ∈ Φ.source := by
    intro s hs hL
    obtain ⟨a, b⟩ := capX_mem P Q.toTrack h oc hs hL
    obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
    rw [hΦ]
    exact strip_mem _ y0 y1 (by linarith) (by linarith)
  have val : ∀ s ∈ CutC d z c, drawn d (fun _ => Φ) ξ γ L C v z s = Φ (X s, f (X s)) := by
    intro s hs
    rw [drawn_cap P h hc hs, capPath_eq P Q.toTrack h oc]
  by_cases mt' : t ∈ Cut d z c
  · -- inside a cap it is a graph over the guide
    refine straight_of (chartBy Φ (shear f cf (X t))) ?_ ?_ ?_
    · rw [chartBy_source, val t mt]; exact Φ.map_source (mem t mt tL)
    · rw [val t mt, chartBy_apply _ _ (mem t mt tL)]
      simp [shear]
    · filter_upwards [(cut_open (d := d) (z := z) c).mem_nhds mt', near] with s hs hL
      have hs' := cut_subset _ _ hs
      rw [val s hs', chartBy_apply _ _ (mem s hs' hL)]
      simp [shear]
  -- at a corner it is a graph over the fiber
  obtain ⟨u, η, hu, hη, tu, uc, side⟩ : ∃ u, ∃ η : ℝ, d.Hit v u ∧ (η = 1 ∨ η = -1) ∧
      t = d.pl u + η ∧ (u = c.1 ∨ u = c.2) ∧
      ∀ᶠ s in 𝓝 t, s ∉ CutC d z c → 1 < η * (s - d.pl u) := by
    have eL : d.eLo c = c.1 ∨ d.eLo c = c.2 := by
      rcases e_cases (d := d) c with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a]
    have eH : d.eHi c = c.1 ∨ d.eHi c = c.2 := by
      rcases e_cases (d := d) c with ⟨-, a⟩ | ⟨-, a⟩ <;> simp [a]
    obtain ⟨-, -, -, gp, -⟩ := chord_facts P Q.toTrack h oc
    rcases mt with ⟨i, mt⟩ | ⟨i, k1, k2⟩
    · have : t = d.lo c + 1 ∨ t = d.hi c - 1 := by
        by_contra n
        push Not at n
        exact mt' (Or.inl ⟨i, mt.imp (fun q => lt_of_le_of_ne q n.1)
          (fun q => lt_of_le_of_ne q n.2.symm)⟩)
      rcases this with e | e
      · refine ⟨_, 1, hlo, .inl rfl, by rw [pl_eLo, e], eL, ?_⟩
        refine Filter.Eventually.of_forall fun s hs => ?_
        rw [pl_eLo]
        by_contra w
        exact hs (Or.inl ⟨i, Or.inl (by linarith)⟩)
      · refine ⟨_, -1, hhi, .inr rfl, by rw [pl_eHi, e]; ring, eH, ?_⟩
        refine Filter.Eventually.of_forall fun s hs => ?_
        rw [pl_eHi]
        by_contra w
        exact hs (Or.inl ⟨i, Or.inr (by linarith)⟩)
    · have : t = d.lo c - 1 ∨ t = d.hi c + 1 := by
        by_contra n
        push Not at n
        exact mt' (Or.inr ⟨i, lt_of_le_of_ne k1 n.1.symm, lt_of_le_of_ne k2 n.2⟩)
      rcases this with e | e
      · refine ⟨_, -1, hlo, .inr rfl, by rw [pl_eLo, e]; ring, eL, ?_⟩
        filter_upwards [Iio_mem_nhds (show t < d.hi c by linarith)] with s hs1 hs
        rw [pl_eLo]
        by_contra w
        have : s < d.hi c := hs1
        exact hs (Or.inr ⟨i, by linarith, by linarith⟩)
      · refine ⟨_, 1, hhi, .inl rfl, by rw [pl_eHi, e], eH, ?_⟩
        filter_upwards [Ioi_mem_nhds (show (d.lo c : ℝ) < t by linarith)] with s hs1 hs
        rw [pl_eHi]
        by_contra w
        have : (d.lo c : ℝ) < s := hs1
        exact hs (Or.inr ⟨i, by linarith, by linarith⟩)
  let τ := sg (d.up u)
  have στ : ∀ p : Prop, sg p * sg p = 1 := fun p => by
    rcases sg_cases p with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> norm_num
  have ηη : η * η = 1 := by rcases hη with r | r <;> rw [r] <;> norm_num
  have fib : ∀ s : ℝ, |s - d.pl u| < 2 → γ s = Φ (ξ u, τ * (s - d.pl u)) ∧
      (ξ u, τ * (s - d.pl u)) ∈ Φ.source := by
    intro s hs
    have s' := abs_lt.1 hs
    have := Q.fiber u hu (s - d.pl u) s'
    rw [add_sub_cancel] at this
    refine ⟨this, ?_⟩
    rw [hΦ]
    refine ⟨Q.coord _ hu.1, ?_⟩
    rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> simp only [τ, r] <;> constructor <;>
      linarith [s'.1, s'.2]
  have tη : t - d.pl u = η := by rw [tu]; ring
  have small : |t - d.pl u| < 2 := by
    rw [tη]; rcases hη with r | r <;> rw [r] <;> norm_num
  -- the cap ends on the fiber
  have glue : (X t, f (X t)) = (ξ u, τ * η) := by
    refine Φ.injOn (mem t mt tL) (by have := (fib t small).2; rwa [tη] at this) ?_
    rw [← val t mt, drawn_cap P h hc mt, capPath_end P Q.toTrack h (fun _ _ => rfl) hs oc mt mt',
      (fib t small).1, tη]
  have Xt : X t = ξ u := congrArg Prod.fst glue
  have dep0 : dep (ξ c.1) (ξ c.2) (ξ u) = 0 := by
    unfold dep
    rcases uc with r | r <;> rw [r]
    · rw [sub_self]; exact min_eq_left (by linarith)
    · rw [sub_self]; exact min_eq_right (by linarith)
  have sv : σ = τ * η := by
    have := congrArg Prod.snd glue
    simp only [f, Xt, dep0, sub_zero, mul_one] at this
    exact this
  -- the direction of the cap from the corner
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, ∀ᶠ x in 𝓝 (ξ u), ξ c.1 ≤ x → x ≤ ξ c.2 →
      x - ξ u = δ * dep (ξ c.1) (ξ c.2) x := by
    rcases uc with r | r
    · refine ⟨1, ?_⟩
      rw [r]
      filter_upwards [Iio_mem_nhds (show ξ c.1 < (ξ c.1 + ξ c.2) / 2 by linarith)] with x hx _ _
      have : x < (ξ c.1 + ξ c.2) / 2 := hx
      unfold dep; rw [min_eq_left (by linarith)]; ring
    · refine ⟨-1, ?_⟩
      rw [r]
      filter_upwards [Ioi_mem_nhds (show (ξ c.1 + ξ c.2) / 2 < ξ c.2 by linarith)] with x hx _ _
      have : (ξ c.1 + ξ c.2) / 2 < x := hx
      unfold dep; rw [min_eq_right (by linarith)]; ring
  let g : ℝ → ℝ := fun y => ξ u + δ * max 0 (1 - σ * y)
  have cg : Continuous g := by fun_prop
  let H := (Homeomorph.prodComm ℝ ℝ).trans (shear g cg (τ * η))
  have Happ : ∀ q, H q = (q.2 - τ * η, q.1 - g q.2) := fun q => rfl
  have σσ : σ * σ = 1 := στ _
  have ma := mem t mt tL
  rw [glue] at ma
  refine straight_of (chartBy Φ H) ?_ ?_ ?_
  · rw [chartBy_source, val t mt, glue]; exact Φ.map_source ma
  · rw [val t mt, glue, chartBy_apply _ _ ma, Happ]
    simp only [g, ← sv, σσ, sub_self, max_self, mul_zero, add_zero]
    rfl
  · -- continuity of the coordinate of the cap at the corner
    have cX : ∀ᶠ s in 𝓝 t, s ∈ CutC d z c → X s - ξ u = δ * dep (ξ c.1) (ξ c.2) (X s) := by
      have cw : ContinuousWithinAt X (CutC d z c) t := by
        have fc := frac_cont (z := z) P Q.toTrack h oc t mt
        show ContinuousWithinAt (capX d ξ L z c) _ t
        unfold capX
        by_cases i : d.Ins c z
        · simp only [if_pos i]
          exact continuousWithinAt_const.add (continuousWithinAt_const.mul fc)
        · simp only [if_neg i]
          exact continuousWithinAt_const.add (continuousWithinAt_const.mul fc)
      have := cw.tendsto
      rw [Xt] at this
      have := eventually_nhdsWithin_iff.1 (this.eventually hδ)
      filter_upwards [this, near] with s hs hL m
      obtain ⟨a, b⟩ := capX_mem P Q.toTrack h oc m hL
      exact hs m a b
    filter_upwards [cX, near, side, others_off (some c) (fun e he n => cutC_disjoint P h hc he
      (fun w => n (by rw [w])) mt), Metric.ball_mem_nhds t (show (0 : ℝ) < 1 by norm_num)]
      with s s1 s2 s3 s4 s5
    by_cases m : s ∈ CutC d z c
    · rw [val s m, chartBy_apply _ _ (mem s m s2), Happ]
      obtain ⟨a, b⟩ := capX_mem P Q.toTrack h oc m s2
      obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
      have k := s1 m
      simp only [g, f]
      rw [← mul_assoc, σσ, one_mul, sub_sub_cancel, max_eq_right y0]
      linarith
    · have off : ∀ e, d.Cap C v z e → s ∉ CutC d z e := by
        intro e he
        by_cases w : some e = some c
        · rw [Option.some.inj w]; exact m
        · exact s4 e he w
      have sm : |s - d.pl u| < 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at s5
        have := abs_lt.1 s5
        rw [abs_lt]
        rcases hη with r | r <;> rw [r] at tu <;> constructor <;> linarith [this.1, this.2]
      rw [drawn_off off, (fib s sm).1, chartBy_apply _ _ (fib s sm).2, Happ]
      have k := s3 m
      have e : σ * (τ * (s - d.pl u)) = η * (s - d.pl u) := by
        rw [sv]
        calc τ * η * (τ * (s - d.pl u)) = (τ * τ) * (η * (s - d.pl u)) := by ring
          _ = _ := by rw [στ, one_mul]
      simp only [g]
      rw [e, max_eq_left (by linarith)]
      ring

end DiskGraphs
