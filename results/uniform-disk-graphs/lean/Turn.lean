/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Periodic paths that run through a simple closed curve, and lifts of paths and strips.
-/
import Param
import Drawn

open Set Topology

namespace DiskGraphs

/-- The path `γ` runs through the closed curve `c` once in every period `L`. -/
structure Turn {S : Type*} [TopologicalSpace S] (γ : ℝ → S) (L : ℝ) (c : Loop S) : Prop where
  pos : 0 < L
  cont : Continuous γ
  period : ∀ t, γ (t + L) = γ t
  inj : InjOn γ (Ico 0 L)
  range_eq : range γ = range c

section Loops

variable {S : Type*} [TopologicalSpace S]

/-- A periodic path as a closed curve. -/
theorem exists_loop {γ : ℝ → S} {L : ℝ} (hL : 0 < L) (hγ : Continuous γ)
    (pγ : ∀ t, γ (t + L) = γ t) : ∃ g : Loop S, (∀ t : ℝ, g t = γ (L * t)) ∧
      range g = range γ := by
  have p1 : Function.Periodic (fun t => γ (L * t)) 1 := fun t => by
    simp only; rw [mul_add, mul_one, pγ]
  have hc : Continuous fun t => γ (L * t) := hγ.comp (by fun_prop)
  let g : Loop S := ⟨p1.lift, continuous_quot_lift _ hc⟩
  have hg : ∀ t : ℝ, g t = γ (L * t) := fun t => rfl
  refine ⟨g, hg, ?_⟩
  ext P
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨_, (hg t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨((t / L : ℝ) : UnitAddCircle), by rw [hg, mul_div_cancel₀ _ hL.ne']⟩

theorem simple_of {γ : ℝ → S} {L : ℝ} (hL : 0 < L) (iγ : InjOn γ (Ico 0 L)) {g : Loop S}
    (hg : ∀ t : ℝ, g t = γ (L * t)) : g.Simple := by
  intro a b e
  obtain ⟨t, ht, rfl⟩ := circle_rep 0 a
  obtain ⟨s, hs, rfl⟩ := circle_rep 0 b
  rw [zero_add] at ht hs
  rw [hg, hg] at e
  have m : ∀ t ∈ Ico (0 : ℝ) 1, L * t ∈ Ico 0 L := fun t ht =>
    ⟨mul_nonneg hL.le ht.1, by nlinarith [ht.2]⟩
  rw [mul_left_cancel₀ hL.ne' (iγ (m t ht) (m s hs) e)]

theorem Turn.loop [T2Space S] {γ : ℝ → S} {L : ℝ} {c : Loop S} (T : Turn γ L c)
    (hc : c.Simple) : ∃ g : Loop S, (∀ t : ℝ, g t = γ (L * t)) ∧ g.Simple ∧
      range g = range c ∧ g.Same c := by
  obtain ⟨g, h1, h2⟩ := exists_loop T.pos T.cont T.period
  have h3 := simple_of T.pos T.inj h1
  have h4 := h2.trans T.range_eq
  exact ⟨g, h1, h3, h4, same_of_range h3 hc h4⟩

theorem Loop.Homotopic.rev {f g : Loop S} (h : ContinuousMap.Homotopic f g) :
    ContinuousMap.Homotopic f.rev g.rev :=
  h.comp (ContinuousMap.Homotopic.refl ⟨fun t => -t, continuous_neg⟩)

theorem Loop.rev_rev (f : Loop S) : f.rev.rev = f := by
  ext t; change f (- -t) = f t; rw [neg_neg]

theorem Loop.Same.symm {f g : Loop S} (h : f.Same g) : g.Same f := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have := Loop.Homotopic.rev h.symm
    rwa [Loop.rev_rev] at this

theorem Loop.Same.null {X : Type*} [TopologicalSpace X] (i : C(S, X)) {f g : Loop S}
    (h : f.Same g) (n : (i.comp g).Nullhomotopic) : (i.comp f).Nullhomotopic := by
  have key : ∀ {f g : Loop S}, ContinuousMap.Homotopic f g → (i.comp g).Nullhomotopic →
      (i.comp f).Nullhomotopic := by
    rintro f g h ⟨x, hx⟩
    exact ⟨x, ((ContinuousMap.Homotopic.refl i).comp h).trans hx⟩
  rcases h with h | h
  · exact key h n
  · have r : (i.comp (Loop.rev f)).Nullhomotopic := key h n
    obtain ⟨x, hx⟩ := r
    refine ⟨x, ?_⟩
    have := Loop.Homotopic.rev hx
    have e : Loop.rev (i.comp (Loop.rev f)) = i.comp f := by
      ext t; change i (f (- -t)) = i (f t); rw [neg_neg]
    rw [e] at this; exact this

end Loops

section Lifts

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

theorem lift_line (hp : IsCoveringMap p) {f : ℝ → X} (hf : Continuous f) (t₀ : ℝ) {e₀ : E}
    (h : p e₀ = f t₀) : ∃ a : ℝ → E, Continuous a ∧ a t₀ = e₀ ∧ ∀ t, p (a t) = f t := by
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf⟩ t₀ e₀ h
  exact ⟨F, F.continuous, F0, fun t => congrFun hF t⟩

theorem strip_open : IsOpen Strip := isOpen_Ioo.prod isOpen_Ioo

theorem strip_convex : Convex ℝ Strip := (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem mid_strip {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : (r, (0 : ℝ)) ∈ Strip := ⟨hr, by norm_num⟩

theorem lift_strip (hp : IsCoveringMap p) {f : ℝ × ℝ → X} (hf : ContinuousOn f Strip)
    {q₀ : ℝ × ℝ} (hq : q₀ ∈ Strip) {e₀ : E} (h : p e₀ = f q₀) :
    ∃ a : ℝ × ℝ → E, ContinuousOn a Strip ∧ a q₀ = e₀ ∧ ∀ q ∈ Strip, p (a q) = f q := by
  classical
  haveI : ContractibleSpace Strip := strip_convex.contractibleSpace ⟨q₀, hq⟩
  haveI : LocallyPathConnectedSpace Strip := strip_open.locallyPathConnectedSpace
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨Strip.restrict f, continuousOn_iff_continuous_restrict.1 hf⟩ ⟨q₀, hq⟩ e₀ h
  let a : ℝ × ℝ → E := fun q => if hq : q ∈ Strip then F ⟨q, hq⟩ else e₀
  have ha : ∀ q (hq : q ∈ Strip), a q = F ⟨q, hq⟩ := fun q hq => dif_pos hq
  refine ⟨a, ?_, (ha _ hq).trans F0, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun q => (ha q q.2).symm
  · rw [ha q hq]; exact congrFun hF ⟨q, hq⟩

/-- A lift of a null-homotopic closed curve is periodic. -/
theorem lift_period {S : Type*} [TopologicalSpace S] [T2Space S] {i : C(S, X)}
    (hp : IsCoveringMap p) {γ : ℝ → S} {L : ℝ} {c : Loop S} (T : Turn γ L c) (hc : c.Simple)
    (n : (i.comp c).Nullhomotopic) {a : ℝ → E} (ca : Continuous a)
    (la : ∀ t, p (a t) = i (γ t)) (t : ℝ) : a (t + L) = a t := by
  obtain ⟨g, g1, -, -, g4⟩ := T.loop hc
  have ng := Loop.Same.null i g4 n
  have := closed_of_null hp (f := i.comp g) (a := fun t => a (L * t)) (by fun_prop)
    (fun t => by beta_reduce; rw [la]; change _ = i (g t); rw [g1]) ng (t / L)
  beta_reduce at this
  rwa [mul_add, mul_one, mul_div_cancel₀ _ T.pos.ne'] at this

end Lifts

end DiskGraphs
