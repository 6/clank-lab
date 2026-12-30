/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A curve that bounds a disk can be pushed off itself, to the side on which a given arc with both
ends on the curve does not leave it.
-/
import Cuts

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)}

/-- The band along a curve, with its lift. -/
theorem band_lift (hp : IsCoveringMap p) (hi : IsEmbedding i) {g : Loop S} (hg : Bounds i g)
    {ω : ℝ → E} (cω : Continuous ω) (lω : ∀ t : ℝ, p (ω t) = i (g t)) :
    ∃ (G : UnitAddCircle × Ioo (-1 : ℝ) 1 → S) (G' : UnitAddCircle × Ioo (-1 : ℝ) 1 → E),
      IsOpenEmbedding G ∧ range (fun θ => G (θ, mid)) = range g ∧ Continuous G' ∧
      (∀ q, p (G' q) = i (G q)) ∧ ∀ (t : ℝ) θ, g t = G (θ, mid) → ω t = G' (θ, mid) := by
  obtain ⟨G, hG, hr⟩ := exists_band hi hg
  obtain ⟨B, hB, h1, h2⟩ := hg
  have inS : ∀ q : UnitAddCircle × Ioo (-1 : ℝ) 1, ∃ s, i s = B (rim q.1, q.2) := fun q =>
    (h1 _ _).2 (rim_norm _)
  clear hr hG G
  choose G hG using inS
  have e : (i : S → M) ∘ G = B ∘ Prod.map rim id := funext hG
  have em : IsEmbedding ((i : S → M) ∘ G) := by
    rw [e]; exact hB.isEmbedding.comp (rim_embedding.isEmbedding.prodMap IsEmbedding.id)
  have cG : Continuous G := hi.continuous_iff.2 em.continuous
  have oG : IsOpenEmbedding G := by
    refine ⟨em.of_comp cG i.continuous, ?_⟩
    have : range G = i ⁻¹' range B := by
      ext s
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨_, (hG q).symm⟩
      · rintro ⟨⟨z, t⟩, hz⟩
        obtain ⟨θ, rfl⟩ := rim_surj ((h1 z t).1 ⟨s, hz.symm⟩)
        exact ⟨(θ, t), hi.injective ((hG _).trans hz)⟩
    rw [this]; exact hB.isOpen_range.preimage i.continuous
  have hr : range (fun θ => G (θ, mid)) = range g := by
    ext s
    constructor
    · rintro ⟨θ, rfl⟩
      have : B (rim θ, mid) ∈ range (i.comp g) := by
        rw [← h2]; exact ⟨rim θ, rim_norm θ, rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hi.injective (hc.trans (hG (θ, mid)).symm)⟩
    · rintro ⟨c, rfl⟩
      have : i (g c) ∈ range (i.comp g) := ⟨c, rfl⟩
      rw [← h2] at this
      obtain ⟨z, hz, e⟩ := this
      obtain ⟨θ, rfl⟩ := rim_surj hz
      exact ⟨θ, hi.injective ((hG _).trans e)⟩
  have on : ∀ t : ℝ, ∃ θ, G (θ, mid) = g t := fun t => by
    have : g t ∈ range (fun θ => G (θ, mid)) := by rw [hr]; exact ⟨_, rfl⟩
    exact this
  choose ζ hζ using on
  have cζ : Continuous fun t => (ζ t, mid) := by
    rw [oG.isEmbedding.continuous_iff]
    have : G ∘ (fun t => (ζ t, mid)) = fun t : ℝ => g t := funext hζ
    rw [this]; exact g.continuous.comp (AddCircle.continuous_mk' 1)
  obtain ⟨A, ⟨A0, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨B, hB.continuous⟩
    (rim (ζ 0), mid) (ω 0) (by rw [lω]; change _ = B _; rw [← hG (ζ 0, mid), hζ])
  have hA' : ∀ q, p (A q) = B q := fun q => congrFun hA q
  have cG' : Continuous fun q : UnitAddCircle × Ioo (-1 : ℝ) 1 => A (rim q.1, q.2) :=
    A.continuous.comp ((rim_embedding.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨G, fun q => A (rim q.1, q.2), oG, hr, cG', fun q => by rw [hA', hG], ?_⟩
  have lift : ω = fun t => A (rim (ζ t), mid) := by
    refine hp.eq_of_comp_eq cω (cG'.comp cζ) ?_ 0 A0.symm
    funext t; simp only [Function.comp]; rw [lω, hA', ← hG (ζ t, mid), hζ]
  intro t θ h
  have : ζ t = θ := congrArg Prod.fst (oG.injective ((hζ t).trans h))
  rw [lift, ← this]

/-- Charts from a band. -/
theorem band_chart {G : UnitAddCircle × Ioo (-1 : ℝ) 1 → S} (hG : IsOpenEmbedding G)
    (θ : UnitAddCircle) : ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), G (θ, mid) ∈ φ.source ∧
      φ (G (θ, mid)) = 0 ∧ ∀ Q ∈ φ.source, ∃ q, G q = Q ∧ (φ Q).2 = q.2 := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  haveI : Nonempty (Ioo (-1 : ℝ) 1) := ⟨mid⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let hI := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
  let I := hI.toOpenPartialHomeomorph (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)
  let D := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).symm.prod I
  let A : ℝ × ℝ ≃ₜ ℝ × ℝ := affine (-a) 1 one_ne_zero
  let φ := ((hG.toOpenPartialHomeomorph G).symm.trans D).trans A.toOpenPartialHomeomorph
  have m : a ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).source := by
    change a ∈ Ioo (a - 1 / 2) (a - 1 / 2 + 1); constructor <;> linarith
  have inv : ∀ q, (hG.toOpenPartialHomeomorph G).symm (G q) = q := fun q =>
    hG.toOpenPartialHomeomorph_left_inv
  have tg : (hG.toOpenPartialHomeomorph G).symm.source = range G := by
    change (hG.toOpenPartialHomeomorph G).target = _
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have src : ∀ Q, Q ∈ φ.source ↔ Q ∈ range G ∧
      (hG.toOpenPartialHomeomorph G).symm Q ∈ D.source := fun Q => by
    simp only [φ, OpenPartialHomeomorph.trans_source, tg]
    simp
  refine ⟨φ, (src _).2 ⟨⟨_, rfl⟩, ?_⟩, ?_, ?_⟩
  · rw [inv]
    exact ⟨(AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).map_source m, trivial⟩
  · change A (D ((hG.toOpenPartialHomeomorph G).symm _)) = 0
    rw [inv]
    have : (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).symm (a : UnitAddCircle) = a :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).left_inv m
    change (-a + 1 * (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)).symm
      (a : UnitAddCircle), (0 : ℝ)) = 0
    rw [this]; ext <;> simp
  · intro Q hQ
    obtain ⟨⟨q, rfl⟩, -⟩ := (src Q).1 hQ
    refine ⟨q, rfl, ?_⟩
    change (A (D ((hG.toOpenPartialHomeomorph G).symm (G q)))).2 = _
    rw [inv]; rfl

theorem push_off (hp : IsCoveringMap p) (hi : IsEmbedding i) {g : Loop S} (hs : g.Simple)
    (hg : Bounds i g) {ω : ℝ → E} (cω : Continuous ω) (lω : ∀ t : ℝ, p (ω t) = i (g t))
    {J : ℝ → E} {y : ℝ → S} {a b : ℝ} (ab : a < b) (cJ : ContinuousOn J (Icc a b))
    (cy : ContinuousOn y (Icc a b)) (lJ : ∀ t ∈ Icc a b, p (J t) = i (y t))
    (Ja : J a ∈ range ω) (Jb : J b ∈ range ω) (off : ∀ t ∈ Ioo a b, y t ∉ range g) :
    ∃ g' : Loop S, g'.Simple ∧ g'.Same g ∧ Disjoint (range g') (range g) ∧
      Disjoint (range g') (y '' Icc a b) := by
  obtain ⟨h, H⟩ := exists_sides hp hi hg cω lω
  obtain ⟨G, G', oG, hr, cG', lG, wG⟩ := band_lift hp hi hg cω lω
  have offW : ∀ e P, p e = i P → P ∉ range g → e ∉ range ω := by
    rintro _ P e hP ⟨t, rfl⟩
    exact hP ⟨_, hi.injective ((lω t).symm.trans e)⟩
  have offG : ∀ θ (t : Ioo (-1 : ℝ) 1), t ≠ mid → G (θ, t) ∉ range g := by
    intro θ t ht
    rw [← hr]
    rintro ⟨θ', e⟩
    exact ht (congrArg Prod.snd (oG.injective e)).symm
  -- each side of the band has its own value
  have side : ∀ σ : ℝ, ∀ q q' : UnitAddCircle × Ioo (-1 : ℝ) 1, 0 < σ * q.2 → 0 < σ * q'.2 →
      (h (G' q) ↔ h (G' q')) := by
    rintro σ ⟨θ, t⟩ ⟨θ', t'⟩ hq hq'
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨r', rfl⟩ := QuotientAddGroup.mk_surjective θ'
    let m : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨(1 - max 0 (min s 1)) * t + max 0 (min s 1) * t', by
      have k0 : 0 ≤ max 0 (min s 1) := le_max_left _ _
      have k1 : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      exact convex_Ioo (-1 : ℝ) 1 t.2 t'.2 (by linarith) k0 (by ring)⟩
    have cm : Continuous m := Continuous.subtype_mk (by fun_prop) _
    have pos : ∀ s, 0 < σ * m s := by
      intro s
      have k0 : 0 ≤ max 0 (min s 1) := le_max_left _ _
      have k1 : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      change 0 < σ * ((1 - max 0 (min s 1)) * t + max 0 (min s 1) * t')
      have : σ * ((1 - max 0 (min s 1)) * t + max 0 (min s 1) * t') =
        (1 - max 0 (min s 1)) * (σ * t) + max 0 (min s 1) * (σ * t') := by ring
      rw [this]
      rcases k0.eq_or_lt with k | k
      · rw [← k]; simpa using hq
      · have := mul_pos k hq'
        have := mul_nonneg (sub_nonneg.2 k1) hq.le
        linarith
    let c : ℝ → E := fun s => G' (((r + s * (r' - r) : ℝ) : UnitAddCircle), m s)
    have cc : Continuous c := cG'.comp (((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk cm)
    have := H.const c 0 1 zero_le_one cc.continuousOn fun s _ => by
      have ne : m s ≠ mid := by
        intro e; have := pos s; rw [e] at this; simp [mid] at this
      exact ⟨⟨_, (lG _).symm⟩, offW _ _ (lG _) (offG _ _ ne)⟩
    have c0 : c 0 = G' ((r : UnitAddCircle), t) := by
      have : m 0 = t := Subtype.ext (by simp [m])
      simp only [c, this]; simp
    have c1 : c 1 = G' ((r' : UnitAddCircle), t') := by
      have : m 1 = t' := Subtype.ext (by simp [m])
      simp only [c, this]; simp
    rwa [c0, c1] at this
  let hf : Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let hf' : Ioo (-1 : ℝ) 1 := ⟨-(1 / 2), by norm_num, by norm_num⟩
  have opp : h (G' (0, hf')) ↔ ¬ h (G' (0, hf)) := by
    obtain ⟨φ, f1, f2, f3⟩ := band_chart oG 0
    have mW : G' (0, mid) ∈ range ω := by
      have : G (0, mid) ∈ range g := by rw [← hr]; exact ⟨0, rfl⟩
      obtain ⟨θ, hθ⟩ := this
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨t, wG t 0 hθ⟩
    obtain ⟨N, hN, O, hO, k⟩ := H.flip (G (0, mid)) (G' (0, mid)) φ mW (lG _) f1 f2 (by
      intro Q hQ
      obtain ⟨⟨θ, t⟩, rfl, e⟩ := f3 Q hQ
      rw [e]
      constructor
      · intro w
        by_contra n
        exact offG θ t (fun e => n (by rw [e]; rfl)) w
      · intro w
        have : t = mid := Subtype.ext w
        rw [this, ← hr]; exact ⟨θ, rfl⟩)
    have ev : ∀ᶠ t in 𝓝 mid, G (0, t) ∈ N ∩ φ.source ∧ G' (0, t) ∈ O := by
      have c1 : Continuous fun t : Ioo (-1 : ℝ) 1 => G (0, t) := oG.continuous.comp (by fun_prop)
      have c2 : Continuous fun t : Ioo (-1 : ℝ) 1 => G' (0, t) := cG'.comp (by fun_prop)
      exact Filter.Eventually.and
        (c1.continuousAt.preimage_mem_nhds (Filter.inter_mem hN (φ.open_source.mem_nhds f1)))
        (c2.continuousAt.preimage_mem_nhds hO)
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    let s : ℝ := min (δ / 2) (1 / 2)
    have s0 : 0 < s := by positivity
    have s1 : s ≤ 1 / 2 := min_le_right _ _
    have s2 : s ≤ δ / 2 := min_le_left _ _
    have g1 := hδ (y := ⟨-s, by linarith, by linarith⟩) (by
      rw [Subtype.dist_eq, Real.dist_eq]; simp only [mid]
      rw [sub_zero, abs_neg, abs_of_pos s0]; linarith)
    have g2 := hδ (y := ⟨s, by linarith, by linarith⟩) (by
      rw [Subtype.dist_eq, Real.dist_eq]; simp only [mid]
      rw [sub_zero, abs_of_pos s0]; linarith)
    have val : ∀ t, G (0, t) ∈ φ.source → (φ (G (0, t))).2 = t := by
      intro t ht
      obtain ⟨q, e, e'⟩ := f3 _ ht
      rw [e', oG.injective e]
    have := k _ g1.1.1 _ g2.1.1 _ g1.2 _ g2.2 (lG _) (lG _) (by rw [val _ g1.1.2]; simpa using s0)
      (by rw [val _ g2.1.2]; exact s0)
    rw [side (-1) (0, hf') (0, ⟨-s, by linarith, by linarith⟩) (by simp [hf']) (by simpa using s0),
      side 1 (0, hf) (0, ⟨s, by linarith, by linarith⟩) (by simp [hf]) (by simpa using s0)]
    exact this
  -- the arc stays on one side
  let m := (a + b) / 2
  have mI : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have arc : ∀ s ∈ Ioo a b, (h (J s) ↔ h (J m)) := by
    have : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, s ≤ s' → (h (J s) ↔ h (J s')) := by
      intro s hs s' hs' ss
      refine H.const J s s' ss (cJ.mono (Icc_subset_Icc hs.1.le hs'.2.le)) fun t ht => ?_
      have tI : t ∈ Ioo a b := ⟨hs.1.trans_le ht.1, ht.2.trans_lt hs'.2⟩
      have l := lJ t (Ioo_subset_Icc_self tI)
      exact ⟨⟨_, l.symm⟩, offW _ _ l (off t tI)⟩
    intro s hs
    rcases le_total s m with q | q
    · exact this s hs m mI q
    · exact (this m mI s hs q).symm
  obtain ⟨σ, hσ, ne⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ q : UnitAddCircle × Ioo (-1 : ℝ) 1, 0 < σ * q.2 →
      ¬ (h (G' q) ↔ h (J m)) := by
    by_cases k : h (G' (0, hf)) ↔ h (J m)
    · refine ⟨-1, by norm_num, fun q hq => ?_⟩
      rw [side (-1) q (0, hf') hq (by simp [hf']), opp, k]; tauto
    · exact ⟨1, by norm_num, fun q hq => by rwa [side 1 q (0, hf) hq (by simp [hf])]⟩
  -- a parallel curve near by misses the arc
  have near : ∀ᶠ t : Ioo (-1 : ℝ) 1 in 𝓝 mid, ∀ k ∈ Icc a b ×ˢ (univ : Set UnitAddCircle), k.1 ∈ Ioo a b →
      0 < σ * (t : ℝ) → y k.1 ≠ G (k.2, t) := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, θ⟩ ⟨hs, -⟩
    have hs : s ∈ Icc a b := hs
    have t1 : Filter.Tendsto (fun z : Ioo (-1 : ℝ) 1 × (ℝ × UnitAddCircle) => z.2.1)
        (𝓝 (mid, (s, θ))) (𝓝 s) := (continuous_fst.comp continuous_snd).tendsto _
    have t2 : Filter.Tendsto (fun z : Ioo (-1 : ℝ) 1 × (ℝ × UnitAddCircle) => (z.2.2, z.1))
        (𝓝 (mid, (s, θ))) (𝓝 (θ, mid)) :=
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst).tendsto _
    by_cases e : y s = G (θ, mid)
    · have on : y s ∈ range g := by rw [e, ← hr]; exact ⟨θ, rfl⟩
      have jw : J s ∈ range ω := by
        by_cases sI : s ∈ Ioo a b
        · exact absurd on (off s sI)
        · rcases eq_or_lt_of_le hs.1 with r | r
          · rw [← r]; exact Ja
          · rcases eq_or_lt_of_le hs.2 with r' | r'
            · rw [r']; exact Jb
            · exact absurd ⟨r, r'⟩ sI
      have je : J s = G' (θ, mid) := by
        obtain ⟨t, ht⟩ := jw
        rw [← ht]; refine wG t θ ?_
        rw [← e]; exact hi.injective ((lω t).symm.trans (by rw [ht, lJ s hs]))
      obtain ⟨O, hO, hO2, inj⟩ := hp.isLocalHomeomorph.isLocallyInjective (J s)
      have a1 : ∀ᶠ s' in 𝓝 s, s' ∈ Icc a b → J s' ∈ O :=
        eventually_nhdsWithin_iff.1 ((cJ s hs).preimage_mem_nhdsWithin (hO.mem_nhds hO2))
      have a2 : ∀ᶠ q in 𝓝 (θ, mid), G' q ∈ O :=
        cG'.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [← je]; exact hO2))
      filter_upwards [t1.eventually a1, t2.eventually a2] with z z1 z2 sI pos k
      have zI := Ioo_subset_Icc_self sI
      have : J z.2.1 = G' (z.2.2, z.1) := inj (z1 zI) z2 (by rw [lJ _ zI, lG, k])
      refine ne (z.2.2, z.1) pos ?_
      rw [← this]; exact arc _ sI
    · obtain ⟨U, V, oU, oV, hU, hV, d⟩ := t2_separation e
      have a1 : ∀ᶠ s' in 𝓝 s, s' ∈ Icc a b → y s' ∈ U :=
        eventually_nhdsWithin_iff.1 ((cy s hs).preimage_mem_nhdsWithin (oU.mem_nhds hU))
      have a2 : ∀ᶠ q in 𝓝 (θ, mid), G q ∈ V :=
        oG.continuous.continuousAt.preimage_mem_nhds (oV.mem_nhds hV)
      filter_upwards [t1.eventually a1, t2.eventually a2] with z z1 z2 sI pos k
      exact disjoint_left.1 d (z1 (Ioo_subset_Icc_self sI)) (by rw [k]; exact z2)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 near
  let s : ℝ := min (δ / 2) (1 / 2)
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 / 2 := min_le_right _ _
  have s2 : s ≤ δ / 2 := min_le_left _ _
  have as : |σ * s| = s := by rw [abs_mul, hσ, one_mul, abs_of_pos s0]
  let τ : Ioo (-1 : ℝ) 1 := ⟨σ * s, abs_lt.1 (by rw [as]; linarith)⟩
  have τ0 : 0 < σ * (τ : ℝ) := by
    have : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    change 0 < σ * (σ * s)
    rw [← mul_assoc, this, one_mul]; exact s0
  have τn : τ ≠ mid := by intro e; rw [e] at τ0; simp [mid] at τ0
  have ht := hδ (y := τ) (by
    rw [Subtype.dist_eq]; change |σ * s - 0| < δ
    rw [sub_zero, as]; linarith)
  have cont : ∀ t, Continuous fun θ : UnitAddCircle => G (θ, t) := fun t =>
    oG.continuous.comp (by fun_prop)
  let g₀ : Loop S := ⟨fun θ => G (θ, mid), cont mid⟩
  let g₁ : Loop S := ⟨fun θ => G (θ, τ), cont τ⟩
  have simp0 : g₀.Simple := fun x x' e => congrArg Prod.fst (oG.injective e)
  have simp1 : g₁.Simple := fun x x' e => congrArg Prod.fst (oG.injective e)
  have hom : ContinuousMap.Homotopic g₁ g₀ := by
    let m : unitInterval → Ioo (-1 : ℝ) 1 := fun s => ⟨(1 - (s : ℝ)) * τ + s * 0,
      convex_Ioo (-1 : ℝ) 1 τ.2 mid.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
    have cm : Continuous m := Continuous.subtype_mk (by fun_prop) _
    refine ⟨⟨⟨fun q => G (q.2, m q.1), oG.continuous.comp (by fun_prop)⟩, fun x => ?_, fun x => ?_⟩⟩
    · change G (x, m 0) = G (x, τ)
      have : m 0 = τ := Subtype.ext (by simp [m])
      rw [this]
    · change G (x, m 1) = G (x, mid)
      have : m 1 = mid := Subtype.ext (by simp [m, mid])
      rw [this]
  refine ⟨g₁, simp1, Loop.Same.trans (Or.inl hom) (same_of_range simp0 hs hr), ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨θ, rfl⟩; exact offG θ τ τn
  · rw [disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨r, hr', e⟩
    by_cases rI : r ∈ Ioo a b
    · exact ht (r, θ) ⟨hr', mem_univ _⟩ rI τ0 e
    · have jw : J r ∈ range ω := by
        rcases eq_or_lt_of_le hr'.1 with k | k
        · rw [← k]; exact Ja
        · rcases eq_or_lt_of_le hr'.2 with k' | k'
          · rw [k']; exact Jb
          · exact absurd ⟨k, k'⟩ rI
      obtain ⟨t, w⟩ := jw
      refine offG θ τ τn ⟨t, ?_⟩
      have e : y r = G (θ, τ) := e
      rw [← e]; exact hi.injective (by rw [← lω, w, lJ r hr'])

end DiskGraphs
