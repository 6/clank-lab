/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Simple closed curves with the same points, and paths that run on a simple closed curve.
-/
import Cover
import Sides
import Mathlib.Topology.Covering.AddCircle

open Set Topology

namespace DiskGraphs

variable {S : Type*} [TopologicalSpace S] [T2Space S]

omit [TopologicalSpace S] [T2Space S] in
/-- A continuous function on a line with integer values is constant. -/
theorem int_const' {F : ℝ → ℝ} (hF : Continuous F) (h : ∀ x, ∃ n : ℤ, F x = n) (x y : ℝ) :
    F x = F y := int_const hF h x y

theorem loop_embedding {g : Loop S} (hg : g.Simple) : IsClosedEmbedding g :=
  g.continuous.isClosedEmbedding hg

/-- A path on a simple closed curve has a parameter. -/
theorem lift_loop {g : Loop S} (hg : g.Simple) {y : ℝ → S} (hy : Continuous y)
    (hr : ∀ t, y t ∈ range g) {t₀ r₀ : ℝ} (h0 : g r₀ = y t₀) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ t₀ = r₀ ∧ ∀ t, g (θ t) = y t := by
  let e := (loop_embedding hg).isEmbedding.toHomeomorph
  let c : C(ℝ, UnitAddCircle) := ⟨fun t => e.symm ⟨y t, hr t⟩, by fun_prop⟩
  have hc : ∀ t, g (c t) = y t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨y t, hr t⟩)
  have c0 : ((r₀ : ℝ) : UnitAddCircle) = c t₀ := hg (h0.trans (hc t₀).symm)
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    c t₀ r₀ c0
  refine ⟨F, F.continuous, F0, fun t => ?_⟩
  have : ((F t : ℝ) : UnitAddCircle) = c t := congrFun hF t
  rw [this, hc]

/-- A path that runs on a simple closed curve without returning covers a neighborhood of each
of its points in the curve. -/
theorem arc_local {g : Loop S} (hg : g.Simple) {y : ℝ → S} {a b : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hi : InjOn y (Icc a b)) (hr : ∀ t ∈ Icc a b, y t ∈ range g)
    {t₀ : ℝ} (ht : t₀ ∈ Ioo a b) :
    ∀ᶠ Q in 𝓝 (y t₀), Q ∈ range g → ∃ s ∈ Ioo a b, y s = Q := by
  have ab : a ≤ b := (ht.1.trans ht.2).le
  have t0 := Ioo_subset_Icc_self ht
  obtain ⟨r₁, hr₁⟩ := hr t₀ t0
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective r₁
  -- extend the path to the whole line
  have E : ∀ t ∈ Icc a b, IccExtend ab ((Icc a b).restrict y) t = y t := fun t h =>
    IccExtend_of_mem ab _ h
  obtain ⟨θ, cθ, -, hθ⟩ := lift_loop hg (y := IccExtend ab ((Icc a b).restrict y))
    (continuous_IccExtend_iff.2 (continuousOn_iff_continuous_restrict.1 hy))
    (fun t => hr _ (projIcc a b ab t).2) (t₀ := t₀) (r₀ := r₀) (by rw [E _ t0]; exact hr₁)
  have hθ' : ∀ t ∈ Icc a b, g (θ t) = y t := fun t h => (hθ t).trans (E t h)
  have iθ : InjOn θ (Icc a b) := fun t h s h' e => hi h h' (by rw [← hθ' t h, ← hθ' s h', e])
  -- the parameters covered by the path
  obtain ⟨J, oJ, inJ, sJ⟩ : ∃ J : Set ℝ, IsOpen J ∧ θ t₀ ∈ J ∧ J ⊆ θ '' Ioo a b := by
    have mm : θ '' Ioo a b ∈ 𝓝 (θ t₀) := by
      rcases cθ.continuousOn.strictMonoOn_of_injOn_Icc' ab iθ with k | k
      · refine Filter.mem_of_superset (Ioo_mem_nhds (k t0 (right_mem_Icc.2 ab) ht.2 |> fun h => ?_)
          (k t0 (right_mem_Icc.2 ab) ht.2)) (intermediate_value_Ioo ab cθ.continuousOn)
        exact k (left_mem_Icc.2 ab) t0 ht.1
      · exact Filter.mem_of_superset (Ioo_mem_nhds (k t0 (right_mem_Icc.2 ab) ht.2)
          (k (left_mem_Icc.2 ab) t0 ht.1)) (intermediate_value_Ioo' ab cθ.continuousOn)
    obtain ⟨J, h1, h2, h3⟩ := mem_nhds_iff.1 mm
    exact ⟨J, h2, h3, h1⟩
  have oJ' : IsOpen ((fun r : ℝ => (r : UnitAddCircle)) '' J) :=
    QuotientAddGroup.isOpenMap_coe J oJ
  have cl : IsClosed (g '' ((fun r : ℝ => (r : UnitAddCircle)) '' J)ᶜ) :=
    (loop_embedding hg).isClosedMap _ oJ'.isClosed_compl
  have out : y t₀ ∉ g '' ((fun r : ℝ => (r : UnitAddCircle)) '' J)ᶜ := by
    rintro ⟨c, hc, e⟩
    rw [← hθ' t₀ t0] at e
    exact hc ⟨θ t₀, inJ, (hg e).symm⟩
  filter_upwards [cl.isOpen_compl.mem_nhds out] with Q hQ hQr
  obtain ⟨c, rfl⟩ := hQr
  have : c ∈ (fun r : ℝ => (r : UnitAddCircle)) '' J := by
    by_contra w; exact hQ ⟨c, w, rfl⟩
  obtain ⟨r, hrJ, rfl⟩ := this
  obtain ⟨s, hs, rfl⟩ := sJ hrJ
  exact ⟨s, hs, (hθ' s (Ioo_subset_Icc_self hs)).symm⟩

/-- Turning a closed curve. -/
theorem homotopic_turn (g : Loop S) (r : ℝ) :
    ContinuousMap.Homotopic g (g.comp ⟨fun x => x + (r : UnitAddCircle), by fun_prop⟩) := by
  refine ⟨⟨⟨fun q => g (q.2 + (((q.1 : ℝ) * r : ℝ) : UnitAddCircle)), ?_⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · refine g.continuous.comp (continuous_snd.add ((AddCircle.continuous_mk' 1).comp ?_))
    fun_prop
  · change g (x + (((0 : unitInterval) : ℝ) * r : ℝ)) = g x
    simp
  · change g (x + (((1 : unitInterval) : ℝ) * r : ℝ)) = g (x + r)
    simp

/-- A closed curve that runs once around another one is homotopic to it. -/
theorem homotopic_once {f g : Loop S} {θ : ℝ → ℝ} (cθ : Continuous θ)
    (h : ∀ t : ℝ, g (θ t) = f t) (h1 : ∀ t, θ (t + 1) = θ t + 1) : f.Homotopic g := by
  let c : ℝ → UnitAddCircle := fun t => ((θ t - θ 0 : ℝ) : UnitAddCircle)
  have cc : Continuous c := (AddCircle.continuous_mk' 1).comp (by fun_prop)
  have cp : Function.Periodic c 1 := fun t => by
    simp only [c]
    rw [h1, show θ t + 1 - θ 0 = θ t - θ 0 + 1 by ring, AddCircle.coe_add_period]
  let k : Loop UnitAddCircle := ⟨cp.lift, continuous_quot_lift _ cc⟩
  have kc : ∀ t : ℝ, k t = c t := fun t => rfl
  have hk : k.Homotopic (ContinuousMap.id _) :=
    homotopic_of_ends (AddCircle.isCoveringMap_coe (1 : ℝ)) (a := fun t => θ t - θ 0)
      (b := fun t => t) (by fun_prop) continuous_id (fun t => rfl) (fun t => rfl) 0 (by simp)
      (by rw [h1]; ring)
  let R : C(UnitAddCircle, UnitAddCircle) := ⟨fun x => x + (θ 0 : UnitAddCircle), by fun_prop⟩
  have e : f = (g.comp R).comp k := by
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change f (t : UnitAddCircle) = g (k (t : UnitAddCircle) + (θ 0 : UnitAddCircle))
    rw [kc, ← h t]
    simp only [c]
    rw [← AddCircle.coe_add, sub_add_cancel]
  rw [e]
  have := (ContinuousMap.Homotopic.refl (g.comp R)).comp hk
  exact this.trans (homotopic_turn g (θ 0)).symm

/-- Simple closed curves with the same points are the same up to homotopy and direction. -/
theorem same_of_range {f g : Loop S} (hf : f.Simple) (hg : g.Simple) (h : range f = range g) :
    f.Same g := by
  obtain ⟨r₁, hr₁⟩ : f 0 ∈ range g := h ▸ ⟨0, rfl⟩
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective r₁
  obtain ⟨θ, cθ, θ0, hθ⟩ := lift_loop hg (y := fun t : ℝ => f t)
    (f.continuous.comp (AddCircle.continuous_mk' 1)) (fun t => h ▸ ⟨_, rfl⟩) (t₀ := 0) (r₀ := r₀)
    (by simpa using hr₁)
  -- how often the first curve runs around the second one
  have ex : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = n := by
    intro t
    have : ((θ (t + 1) : ℝ) : UnitAddCircle) = (θ t : ℝ) := hg (by
      rw [hθ, hθ, AddCircle.coe_add_period])
    have : ((θ (t + 1) - θ t : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, this, sub_self]
    obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 this
    exact ⟨n, by rw [← hn]; simp⟩
  obtain ⟨n, hn⟩ := ex 0
  have step : ∀ t, θ (t + 1) = θ t + n := by
    intro t
    have := int_const' (F := fun t => θ (t + 1) - θ t) (by fun_prop) ex t 0
    beta_reduce at this
    linarith
  have inj : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, g (θ t) = g (θ s) → t = s := by
    intro t ht s hs e
    rw [hθ, hθ] at e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using ht)
      (by simpa using hs)).1 (hf e)
  have s01 : θ 1 = θ 0 + n := by simpa using step 0
  have hit : ∀ m : ℤ, (min (θ 0) (θ 1) < θ 0 + m ∧ θ 0 + m < max (θ 0) (θ 1)) → False := by
    rintro m hm
    obtain ⟨t, ht, e⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, θ t = θ 0 + m := by
      rcases le_total (θ 0) (θ 1) with k | k
      · rw [min_eq_left k, max_eq_right k] at hm
        exact intermediate_value_Ioo zero_le_one cθ.continuousOn hm
      · rw [min_eq_right k, max_eq_left k] at hm
        exact intermediate_value_Ioo' zero_le_one cθ.continuousOn hm
    have := inj t (Ioo_subset_Ico_self ht) 0 ⟨le_rfl, one_pos⟩ (by
      rw [e, AddCircle.coe_add]
      congr 1
      have : ((m : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩
      rw [this, add_zero])
    linarith [ht.1]
  have cases : n = 1 ∨ n = -1 := by
    rcases lt_trichotomy n 0 with k | k | k
    · right
      by_contra w
      have : n ≤ -2 := by omega
      have : (n : ℝ) ≤ -2 := by exact_mod_cast this
      refine hit (-1) ?_
      rw [s01, min_eq_right (by linarith), max_eq_left (by linarith)]
      push_cast; constructor <;> linarith
    · exfalso
      -- the curve cannot return without running around
      rw [k, Int.cast_zero, add_zero] at s01
      have hne : θ (1 / 2) ≠ θ 0 := fun e => by
        have := inj (1 / 2) (by norm_num) 0 (by norm_num) (by rw [e]); norm_num at this
      have m1 : (θ 0 + θ (1 / 2)) / 2 ∈ uIcc (θ 0) (θ (1 / 2)) := by
        rw [mem_uIcc]; rcases le_total (θ 0) (θ (1 / 2)) with q | q
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      have m2 : (θ 0 + θ (1 / 2)) / 2 ∈ uIcc (θ (1 / 2)) (θ 1) := by rw [s01, uIcc_comm]; exact m1
      obtain ⟨t, ht, et⟩ := intermediate_value_uIcc (cθ.continuousOn (s := uIcc 0 (1 / 2))) m1
      obtain ⟨s, hs, es⟩ := intermediate_value_uIcc (cθ.continuousOn (s := uIcc (1 / 2) 1)) m2
      rw [uIcc_of_le (by norm_num)] at ht hs
      have s1 : s ≠ 1 := by rintro rfl; rw [s01] at es; exact hne (by linarith)
      have := inj t ⟨ht.1, by linarith [ht.2]⟩ s ⟨by linarith [hs.1], lt_of_le_of_ne hs.2 s1⟩
        (by rw [et, es])
      have : t = 1 / 2 := le_antisymm ht.2 (this ▸ hs.1)
      rw [this] at et; exact hne (by linarith)
    · left
      by_contra w
      have : 2 ≤ n := by omega
      have : (2 : ℝ) ≤ n := by exact_mod_cast this
      refine hit 1 ?_
      rw [s01, min_eq_left (by linarith), max_eq_right (by linarith)]
      push_cast; constructor <;> linarith
  rcases cases with rfl | rfl
  · exact Or.inl (homotopic_once cθ hθ fun t => by rw [step]; norm_num)
  · refine Or.inr (homotopic_once (θ := fun t => θ (-t)) (by fun_prop) (fun t => ?_) fun t => ?_)
    · rw [hθ]; rfl
    · have := step (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      push_cast at this; linarith

end DiskGraphs
