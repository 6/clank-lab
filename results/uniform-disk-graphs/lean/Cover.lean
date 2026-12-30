/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Lifts of closed curves to a simply connected covering space.
-/
import Surface
import Mathlib.Topology.Covering.Deck

open Set Topology

namespace DiskGraphs

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- Two lifts of one map that agree at a point are equal. -/
theorem lift_unique (hp : IsCoveringMap p) {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → E} (hf : Continuous f) (hg : Continuous g) (h : ∀ a, p (f a) = p (g a)) (a : A)
    (e : f a = g a) : f = g :=
  hp.eq_of_comp_eq hf hg (funext h) a e

section Deck

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The covering group acts transitively on the points over one point. -/
theorem exists_deck (hp : IsCoveringMap p) {e e' : E} (h : p e = p e') :
    ∃ g : deck p, g • e = e' := by
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e e' h.symm
  obtain ⟨G, ⟨G0, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e' e h
  have hF' : ∀ x, p (F x) = p x := fun x => congrFun hF x
  have hG' : ∀ x, p (G x) = p x := fun x => congrFun hG x
  have FG : ∀ x, F (G x) = x := fun x => congrFun (lift_unique hp (F.continuous.comp G.continuous)
    continuous_id (fun a => (hF' _).trans (hG' a)) e' (by simp [G0, F0])) x
  have GF : ∀ x, G (F x) = x := fun x => congrFun (lift_unique hp (G.continuous.comp F.continuous)
    continuous_id (fun a => (hG' _).trans (hF' a)) e (by simp [G0, F0])) x
  exact ⟨⟨⟨⟨F, G, GF, FG⟩, F.continuous, G.continuous⟩, hF⟩, F0⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem deck_proj (g : deck p) (e : E) : p (g • e) = p e := deck.proj_smul g e

omit [LocallyPathConnectedSpace E] in
/-- A covering transformation with a fixed point is trivial. -/
theorem deck_free (hp : IsCoveringMap p) {g g' : deck p} {e : E} (h : g • e = g' • e) :
    g = g' := by
  have := lift_unique hp (continuous_const_smul g) (continuous_const_smul g')
    (fun a => (deck_proj g a).trans (deck_proj g' a).symm) e h
  ext x
  exact congrFun this x

end Deck

/-- Homotopies between loops from homotopies between paths. -/
theorem homotopic_of_ends [SimplyConnectedSpace E] (hp : IsCoveringMap p) {f g : Loop X}
    {a b : ℝ → E} (ha : Continuous a) (hb : Continuous b) (la : ∀ t : ℝ, p (a t) = f t)
    (lb : ∀ t : ℝ, p (b t) = g t) (t₀ : ℝ) (h0 : a t₀ = b t₀) (h1 : a (t₀ + 1) = b (t₀ + 1)) :
    f.Homotopic g := by
  let P : Path (a t₀) (a (t₀ + 1)) :=
    ⟨⟨fun s => a (t₀ + s), by fun_prop⟩, by simp, by simp⟩
  let Q : Path (a t₀) (a (t₀ + 1)) :=
    ⟨⟨fun s => b (t₀ + s), by fun_prop⟩, by simp [h0], by simp [h1]⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic P Q
  -- for every time, the path of the homotopy at that time
  let F : C(unitInterval, C(unitInterval, X)) :=
    ContinuousMap.curry ⟨fun q : unitInterval × unitInterval => p (H (q.2, q.1)),
      hp.continuous.comp (H.continuous.comp continuous_swap)⟩
  let G : ℝ → C(unitInterval, X) := fun t => F (projIcc 0 1 zero_le_one (t - t₀))
  have hG : Continuous G := F.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have G0 : G t₀ = G (t₀ + 1) := by
    ext s
    have e0 : projIcc (0 : ℝ) 1 zero_le_one (t₀ - t₀) = 0 := by simp
    have e1 : projIcc (0 : ℝ) 1 zero_le_one (t₀ + 1 - t₀) = 1 := by simp
    simp only [G, e0, e1]
    change p (H (s, 0)) = p (H (s, 1))
    rw [H.source, H.target, la, la]
    simp
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let K : C(UnitAddCircle, C(unitInterval, X)) :=
    ⟨AddCircle.liftIco 1 t₀ G, AddCircle.liftIco_continuous G0 hG.continuousOn⟩
  have hK : ∀ θ : UnitAddCircle, ∃ t : unitInterval, θ = ((t₀ + t : ℝ) : UnitAddCircle) ∧
      ∀ s, K θ s = p (H (s, t)) := by
    intro θ
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico t₀ (t₀ + 1), (t : UnitAddCircle) = θ := by
      have := (AddCircle.coe_image_Ico_eq (1 : ℝ) t₀).symm ▸ mem_univ θ
      exact this
    have m : t - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨⟨t - t₀, m⟩, by simp, fun s => ?_⟩
    change AddCircle.liftIco 1 t₀ G t s = _
    rw [AddCircle.liftIco_coe_apply ht]
    simp only [G]
    rw [projIcc_of_mem zero_le_one m]
    rfl
  refine ⟨⟨⟨fun q => K q.2 q.1, by fun_prop⟩, ?_, ?_⟩⟩
  · intro θ
    obtain ⟨t, rfl, h⟩ := hK θ
    change K _ 0 = _
    rw [h, H.apply_zero]
    exact la _
  · intro θ
    obtain ⟨t, rfl, h⟩ := hK θ
    change K _ 1 = _
    rw [h, H.apply_one]
    exact lb _

/-- A closed curve with a closed lift is null-homotopic. -/
theorem null_of_closed [SimplyConnectedSpace E] (hp : IsCoveringMap p) {f : Loop X} {a : ℝ → E}
    (ha : Continuous a) (la : ∀ t : ℝ, p (a t) = f t) (t₀ : ℝ) (h : a (t₀ + 1) = a t₀) :
    f.Nullhomotopic :=
  ⟨p (a t₀), homotopic_of_ends hp ha (b := fun _ => a t₀) continuous_const la (fun _ => rfl) t₀
    rfl h⟩

/-- All lifts of a null-homotopic closed curve are closed. -/
theorem closed_of_null (hp : IsCoveringMap p) {f : Loop X} {a : ℝ → E}
    (ha : Continuous a) (la : ∀ t : ℝ, p (a t) = f t) (h : f.Nullhomotopic) (t : ℝ) :
    a (t + 1) = a t := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨H⟩ := hx.symm
  have H0 : ∀ θ, H (0, θ) = x := fun θ => H.apply_zero θ
  have H1 : ∀ θ, H (1, θ) = f θ := fun θ => H.apply_one θ
  -- a point over `x`, reached by lifting the track of the base point backwards
  let r : C(unitInterval, X) := ⟨fun s => H (unitInterval.symm s, 0), by fun_prop⟩
  have r0 : r 0 = p (a 0) := by
    change H (unitInterval.symm 0, 0) = _
    rw [unitInterval.symm_zero, H1, la]; rfl
  let R := hp.liftPath r (a 0) r0
  have hR : ∀ s, p (R s) = r s := fun s => congrFun (hp.liftPath_lifts r (a 0) r0) s
  have eR : p (R 1) = x := by
    rw [hR]; change H (unitInterval.symm 1, 0) = x; rw [unitInterval.symm_one, H0]
  let G := hp.liftHomotopy (H : C(unitInterval × UnitAddCircle, X)) (.const _ (R 1))
    (fun θ => (H0 θ).trans eR.symm)
  have hG : ∀ q, p (G q) = H q := fun q => congrFun (hp.liftHomotopy_lifts _ _ _) q
  have G0 : ∀ θ, G (0, θ) = R 1 := fun θ => hp.liftHomotopy_zero _ _ _ θ
  have base : G (1, 0) = a 0 := by
    have := lift_unique hp (f := fun s : unitInterval => G (unitInterval.symm s, 0)) (g := R)
      (by fun_prop) R.continuous (fun s => (hG _).trans (hR s).symm) 1
      (by simp only [unitInterval.symm_one]; exact G0 0)
    have := congrFun this 0
    simp only [unitInterval.symm_zero] at this
    rw [this]; exact hp.liftPath_zero r (a 0) r0
  have key := lift_unique hp (f := a) (g := fun t : ℝ => G (1, (t : UnitAddCircle))) ha
    (G.continuous.comp (continuous_const.prodMk (AddCircle.continuous_mk' 1)))
    (fun t => (la t).trans ((hG _).trans (H1 _)).symm) 0 base.symm
  rw [key]
  simp only [AddCircle.coe_add_period]

end DiskGraphs
