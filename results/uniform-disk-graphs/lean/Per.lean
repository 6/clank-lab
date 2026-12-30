/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Closed curves as periodic paths, and parity for closed curves.
-/
import Scene

open Set Topology

namespace DiskGraphs

section Per

variable {X : Type*} {g : ℝ → X} {L : ℝ}

/-- The periodic path that runs through `g` on `[0, L]` again and again. -/
noncomputable def per (g : ℝ → X) (L t : ℝ) : X := wrap g L ((t / L : ℝ) : UnitAddCircle)

theorem per_eq (hL : 0 < L) (h : g 0 = g L) {t : ℝ} (ht : t ∈ Icc 0 L) : per g L t = g t :=
  wrap_at hL h ht

theorem per_add (hL : 0 < L) (t : ℝ) : per g L (t + L) = per g L t := by
  unfold per
  rw [add_div, div_self hL.ne', AddCircle.coe_add_period]

theorem per_cont [TopologicalSpace X] (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    (h : g 0 = g L) : Continuous (per g L) :=
  (wrap_cont hL hg h).comp ((AddCircle.continuous_mk' 1).comp (by fun_prop))

/-- Every time has a representative in the first period. -/
theorem per_base (hL : 0 < L) (t : ℝ) : ∃ (n : ℤ) (s : ℝ), s ∈ Ico 0 L ∧ t = s + n * L := by
  refine ⟨⌊t / L⌋, t - ⌊t / L⌋ * L, ⟨?_, ?_⟩, by ring⟩
  · have := Int.floor_le (t / L)
    rw [le_div_iff₀ hL] at this; linarith
  · have := Int.lt_floor_add_one (t / L)
    rw [div_lt_iff₀ hL] at this; linarith

theorem per_int (hL : 0 < L) (t : ℝ) (n : ℤ) : per g L (t + n * L) = per g L t := by
  unfold per
  congr 1
  rw [add_div, mul_div_assoc, div_self hL.ne', mul_one]
  have : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [AddCircle.coe_add, this, add_zero]

theorem per_inj (hL : 0 < L) (h : g 0 = g L) (hg : InjOn g (Ico 0 L)) (a : ℝ) :
    InjOn (per g L) (Ico a (a + L)) := by
  intro t ht s hs e
  obtain ⟨n, t', ht', rfl⟩ := per_base hL t
  obtain ⟨m, s', hs', rfl⟩ := per_base hL s
  rw [per_int hL, per_int hL, per_eq hL h (Ico_subset_Icc_self ht'),
    per_eq hL h (Ico_subset_Icc_self hs')] at e
  have := hg ht' hs' e
  subst this
  have a1 : ((n : ℝ) - m) * L < 1 * L := by linarith [ht.1, ht.2, hs.1, hs.2]
  have a2 : (-1 : ℝ) * L < ((n : ℝ) - m) * L := by linarith [ht.1, ht.2, hs.1, hs.2]
  have b1 := lt_of_mul_lt_mul_right a1 hL.le
  have b2 := lt_of_mul_lt_mul_right a2 hL.le
  have c1 : n - m < 1 := by exact_mod_cast b1
  have c2 : -1 < n - m := by exact_mod_cast b2
  have : n = m := by omega
  rw [this]

theorem per_image (hL : 0 < L) (h : g 0 = g L) (a : ℝ) :
    per g L '' Ico a (a + L) = g '' Ico 0 L := by
  ext x
  constructor
  · rintro ⟨t, -, rfl⟩
    obtain ⟨n, s, hs, rfl⟩ := per_base hL t
    exact ⟨s, hs, by rw [per_int hL, per_eq hL h (Ico_subset_Icc_self hs)]⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨n, r, hr, e⟩ := per_base hL (s - a)
    refine ⟨a + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    have : a + r = s + (-n : ℤ) * L := by push_cast; linarith
    rw [this, per_int hL, per_eq hL h (Ico_subset_Icc_self hs)]

theorem per_range (hL : 0 < L) (h : g 0 = g L) : range (per g L) = g '' Ico 0 L := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨n, s, hs, rfl⟩ := per_base hL t
    exact ⟨s, hs, by rw [per_int hL, per_eq hL h (Ico_subset_Icc_self hs)]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, per_eq hL h (Ico_subset_Icc_self hs)⟩

theorem per_map {Y : Type*} (hL : 0 < L) (f : X → Y) (t : ℝ) :
    f (per g L t) = per (fun s => f (g s)) L t := wrap_map f hL _

/-- `flat_line` at any time of the periodic path. -/
theorem flat_per [TopologicalSpace X] [T2Space X] (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    (gi : InjOn g (Ico 0 L)) (gc : g 0 = g L) {t : ℝ} (φ : OpenPartialHomeomorph X (ℝ × ℝ))
    (hs : per g L t ∈ φ.source) (h0 : φ (per g L t) = 0)
    (hl : ∀ᶠ s in 𝓝 t, (φ (per g L s)).2 = 0) :
    ∃ N : Set X, IsOpen N ∧ per g L t ∈ N ∧ N ⊆ φ.source ∧
      ∀ Q ∈ N, Q ∈ g '' Ico 0 L ↔ (φ Q).2 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = t - L / 2 := ⟨_, rfl⟩
  have ta : a + L / 2 = t := by rw [ha]; ring
  let f : ℝ → X := fun s => per g L (a + s)
  have fL : f 0 = f L := by simp only [f]; rw [add_zero, per_add hL]
  have im : f '' Ico 0 L = g '' Ico 0 L := by
    rw [← per_image hL gc a]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨a + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s - a, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp only [f]; congr 1; ring⟩
  have cf : Continuous f := (per_cont hL hg gc).comp (by fun_prop)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 hl
  have := flat_line (g := f) (L := L) cf.continuousOn
    (fun s hs s' hs' e => by
      have := per_inj hL gc gi a (x₁ := a + s) (x₂ := a + s')
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ e
      linarith) fL (t := L / 2) ⟨by linarith, by linarith⟩ φ
    (by simp only [f]; rw [ta]; exact hs) (by simp only [f]; rw [ta]; exact h0)
    ⟨ε, ε0, fun s hs => by
      simp only [f]
      refine hε ?_
      rw [Real.dist_eq, show a + s - t = s - L / 2 by rw [ha]; ring]; exact hs⟩
  rw [im] at this
  simp only [f] at this
  rw [ta] at this
  exact this

end Per

/-- An injective continuous function changes its sign at a zero. -/
theorem sign_change {f : ℝ → ℝ} {t : ℝ} (h : ∃ ε > 0, ContinuousOn f (Icc (t - ε) (t + ε)) ∧
    InjOn f (Icc (t - ε) (t + ε))) (f0 : f t = 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, ∀ s' ∈ Ioo t (t + ε), f s * f s' < 0 := by
  obtain ⟨ε, ε0, c, inj⟩ := h
  refine ⟨ε, ε0, fun s hs s' hs' => ?_⟩
  have mt : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have m1 : s ∈ Icc (t - ε) (t + ε) := ⟨hs.1.le, by linarith [hs.2]⟩
  have m2 : s' ∈ Icc (t - ε) (t + ε) := ⟨by linarith [hs'.1], hs'.2.le⟩
  rcases c.strictMonoOn_of_injOn_Icc' (by linarith) inj with k | k
  · have k1 := k m1 mt hs.2
    have k2 := k mt m2 hs'.1
    rw [f0] at k1 k2; exact mul_neg_of_neg_of_pos k1 k2
  · have k1 := k m1 mt hs.2
    have k2 := k mt m2 hs'.1
    rw [f0] at k1 k2; exact mul_neg_of_pos_of_neg k1 k2

/-- A path crosses a closed curve when in some chart the curve is a straight line and the
distance of the path from the line is injective. -/
theorem pass_of {S : Type*} [TopologicalSpace S] [T2Space S] {g : ℝ → S} {L : ℝ} (hL : 0 < L)
    (hg : ContinuousOn g (Icc 0 L)) (gi : InjOn g (Ico 0 L)) (gc : g 0 = g L) {s₀ : ℝ}
    (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (hs : per g L s₀ ∈ φ.source) (h0 : φ (per g L s₀) = 0)
    (hl : ∀ᶠ s in 𝓝 s₀, (φ (per g L s)).2 = 0) {y : ℝ → S} {t : ℝ} (hy : Continuous y)
    (e : y t = per g L s₀) (inj : ∃ ε > 0, InjOn (fun s => (φ (y s)).2) (Icc (t - ε) (t + ε))) :
    Pass (g '' Ico 0 L) y t := by
  obtain ⟨N, oN, N0, Ns, hN⟩ := flat_per hL hg gi gc φ hs h0 hl
  have src : (φ.restrOpen N oN).source = φ.source ∩ N := OpenPartialHomeomorph.restrOpen_source ..
  refine ⟨φ.restrOpen N oN, ?_, ?_, ?_, ?_⟩
  · rw [src, e]; exact ⟨hs, N0⟩
  · change φ (y t) = 0; rw [e, h0]
  · intro Q hQ
    rw [src] at hQ
    exact hN Q hQ.2
  · change ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, ∀ s' ∈ Ioo t (t + ε), (φ (y s)).2 * (φ (y s')).2 < 0
    refine sign_change (f := fun s => (φ (y s)).2) ?_ (by rw [e, h0]; rfl)
    obtain ⟨ε, ε0, inj⟩ := inj
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1
      (hy.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [e]; exact hs)))
    refine ⟨min ε (δ / 2), lt_min ε0 (by linarith), ?_, ?_⟩
    · refine continuous_snd.comp_continuousOn (φ.continuousOn.comp hy.continuousOn ?_)
      intro s hs
      refine hδ ?_
      have := min_le_right ε (δ / 2)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    · have := min_le_left ε (δ / 2)
      exact inj.mono (Icc_subset_Icc (by linarith) (by linarith))

/-- **Parity for closed curves.** -/
theorem Sides.even {S M E : Type*} [TopologicalSpace S] [TopologicalSpace E] {p : E → M}
    {i : S → M} {K : Set S} {W : Set E} {h : E → Prop} (H : Sides p i K W h) {y : ℝ → S}
    {c : ℝ → E} {L : ℝ} (hL : 0 < L) (hy : Continuous y) (hc : Continuous c)
    (py : ∀ t, y (t + L) = y t) (pc : ∀ t, c (t + L) = c t) (l : ∀ t, p (c t) = i (y t))
    (F : Finset ℝ) (hF : ∀ t ∈ Ico 0 L, c t ∈ W ↔ t ∈ F) (hF' : ∀ t ∈ F, t ∈ Ico 0 L)
    (hP : ∀ t ∈ F, Pass K y t) : Even F.card := by
  classical
  -- start at a time that is not a crossing
  obtain ⟨a, ha, aF⟩ : ∃ a ∈ Ioo 0 L, a ∉ F := by
    have : (Ioo 0 L \ (F : Set ℝ)).Nonempty := by
      by_contra w
      rw [not_nonempty_iff_eq_empty, diff_eq_empty] at w
      exact (Ioo_infinite hL) (F.finite_toSet.subset w)
    obtain ⟨a, h1, h2⟩ := this
    exact ⟨a, h1, h2⟩
  let σ : ℝ → ℝ := fun t => if t < a then t + L else t
  have σi : InjOn σ F := by
    intro t ht s hs e
    have := hF' t ht
    have := hF' s hs
    simp only [σ] at e
    split_ifs at e <;> linarith [(hF' t ht).1, (hF' t ht).2, (hF' s hs).1, (hF' s hs).2]
  have key := H.count hy hc l a (F.image σ) (a + L) (by linarith) (by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have m := hF' s hs
    have sa : s ≠ a := fun w => aF (w ▸ hs)
    simp only [σ]
    split_ifs with w
    · exact ⟨by linarith [m.1, ha.2], by linarith⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 w) sa.symm, by linarith [m.2, ha.1]⟩) (by
    intro t ht
    rw [Finset.mem_image]
    by_cases w : t < L
    · rw [hF t ⟨by linarith [ht.1, ha.1], w⟩]
      constructor
      · intro k
        exact ⟨t, k, by simp only [σ]; rw [if_neg (not_lt.2 ht.1)]⟩
      · rintro ⟨s, hs, e⟩
        simp only [σ] at e
        split_ifs at e with w'
        · linarith [(hF' s hs).1]
        · rwa [← e]
    · have e1 : c t = c (t - L) := by rw [← pc (t - L)]; congr 1; ring
      rw [e1, hF (t - L) ⟨by linarith, by linarith [ht.2, ha.2]⟩]
      constructor
      · intro k
        refine ⟨t - L, k, ?_⟩
        have : t - L ≠ a := fun w => aF (w ▸ k)
        have : t - L < a := lt_of_le_of_ne (by linarith [ht.2]) this
        simp only [σ]; rw [if_pos this]; ring
      · rintro ⟨s, hs, e⟩
        simp only [σ] at e
        split_ifs at e with w'
        · rw [← e]; simpa using hs
        · linarith [(hF' s hs).2]) (by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have P := hP s hs
    simp only [σ]
    split_ifs with w
    · obtain ⟨φ, h1, h2, h3, ε, ε0, h4⟩ := P
      refine ⟨φ, by rwa [py], by rwa [py], h3, ε, ε0, fun r hr r' hr' => ?_⟩
      have e1 : y r = y (r - L) := by rw [← py (r - L)]; congr 1; ring
      have e2 : y r' = y (r' - L) := by rw [← py (r' - L)]; congr 1; ring
      rw [e1, e2]
      exact h4 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩ _
        ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    · exact P)
  rw [Finset.card_image_of_injOn σi] at key
  exact key.1 (by rw [pc])

/-- An even set with one element has another one. -/
theorem other_mem {α : Type*} [DecidableEq α] {F : Finset α} (h : Even F.card) {a : α}
    (ha : a ∈ F) : ∃ b ∈ F, b ≠ a := by
  by_contra w
  push Not at w
  have : F = {a} := by
    ext b
    rw [Finset.mem_singleton]
    exact ⟨w b, fun e => e ▸ ha⟩
  rw [this] at h
  simp at h

end DiskGraphs
