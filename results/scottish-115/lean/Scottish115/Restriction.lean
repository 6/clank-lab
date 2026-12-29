import Scottish115.Statement

/-! Delete one or two fixed points and transfer the dynamics through an open chart. -/

open Topology

namespace Scottish115

private theorem delete_fixed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Y} (hi : IsOpenEmbedding i) {p : Y}
    (hr : ∀ y, (∃ x, i x = y) ↔ y ≠ p)
    (g : Y ≃ₜ Y) (hp : g p = p) :
    ∃ e : X ≃ₜ X, (∀ x, i (e x) = g (i x)) ∧
      ∀ x, Dense (fullOrbit g (i x)) → Dense (fullOrbit e x) := by
  have hix (x : X) := (hr (i x)).mp ⟨x, rfl⟩
  have hfw (x : X) : ∃ z, i z = g (i x) :=
    (hr _).mpr (fun h => hix x (g.injective (h.trans hp.symm)))
  have hbw (x : X) : ∃ z, i z = g.symm (i x) :=
    (hr _).mpr (fun h => hix x ((g.symm_apply_eq.mp h).trans hp))
  choose f hf using hfw
  choose b hb using hbw
  have cf : Continuous f := hi.isInducing.continuous_iff.mpr
    (show Continuous (i ∘ f) from (funext hf : i ∘ f = g ∘ i).symm ▸
      g.continuous.comp hi.continuous)
  have cb : Continuous b := hi.isInducing.continuous_iff.mpr
    (show Continuous (i ∘ b) from (funext hb : i ∘ b = g.symm ∘ i).symm ▸
      g.symm.continuous.comp hi.continuous)
  let e : X ≃ₜ X :=
    { toFun := f
      invFun := b
      left_inv := fun x => hi.injective (by rw [hb, hf, g.symm_apply_apply])
      right_inv := fun x => hi.injective (by rw [hf, hb, g.apply_symm_apply])
      continuous_toFun := cf
      continuous_invFun := cb }
  refine ⟨e, hf, fun x hd => dense_iff_inter_open.mpr ?_⟩
  intro U hU hu
  obtain ⟨_, ⟨z, hz, rfl⟩, n, hn⟩ :=
    dense_iff_inter_open.mp hd (i '' U)
      (hi.isOpenMap _ hU) (hu.image i)
  refine ⟨z, hz, n, ?_⟩
  rcases hn with hn | hn
  · exact Or.inl (hi.injective (((show Function.Semiconj i f g from hf).iterate_right n x).trans hn))
  · exact Or.inr (hi.injective
      (((show Function.Semiconj i b g.symm from hb).iterate_right n x).trans hn))

theorem ambient_of_sphere (h : SphereClaim) : HasMinimal E3 ∧ Extension := by
  let e : OnePoint E3 ≃ₜ S3 := onePointEquivSphereOfFinrankEq (by simp)
  let p := e OnePoint.infty
  let i : E3 → S3 := fun x => e (x : OnePoint E3)
  have hi : IsOpenEmbedding i := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hr (y : S3) : (∃ x, i x = y) ↔ y ≠ p := by
    obtain ⟨w, rfl⟩ := e.surjective y
    simp only [i, p, e.injective.eq_iff, ne_eq, OnePoint.ne_infty_iff_exists]
  have hi' (x) : i x ≠ p := (hr _).mp ⟨x, rfl⟩
  constructor
  · obtain ⟨g, hp, _, hd⟩ := h p p
    obtain ⟨f, _, dense⟩ := delete_fixed hi hr g hp
    exact ⟨f, fun x => dense x (hd _ (hi' x) (hi' x))⟩
  · obtain ⟨g, hp, hq, hd⟩ := h p (i 0)
    obtain ⟨f, hf, dense⟩ := delete_fixed hi hr g hp
    have hz : f 0 = 0 := hi.injective ((hf 0).trans hq)
    have all (x) (hx : x ≠ 0) : Dense (fullOrbit f x) :=
      dense x (hd _ (hi' x) (fun he => hx (hi.injective he)))
    have ho : IsOpen {x : E3 | x ≠ 0} := isClosed_singleton.isOpen_compl
    have range (y : E3) : (∃ x : {x : E3 // x ≠ 0}, x.val = y) ↔ y ≠ 0 := by
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · exact fun hy => ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨b, hb, db⟩ := delete_fixed ho.isOpenEmbedding_subtypeVal range f hz
    exact ⟨f, hz, all, b, hb, fun x => db x (all _ x.property)⟩

theorem claim_of_sphere (h : SphereClaim) : Claim := by
  obtain ⟨hm, _, _, _, f, _, hf⟩ := ambient_of_sphere h
  exact ⟨hm, f, hf⟩

end Scottish115
