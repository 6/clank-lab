import Mathlib

/-! # Counting supplements of a subspace -/

namespace Mann

open Module

theorem card_supplements {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (E : Submodule (ZMod p) V) {s : ℕ} (hs : s ≤ finrank (ZMod p) E) :
    p ^ (s * (finrank (ZMod p) V - s)) ≤
      Nat.card {X : Submodule (ZMod p) V // finrank (ZMod p) X + s = finrank (ZMod p) V ∧
        X ⊔ E = ⊤} := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  obtain ⟨E', hE', hE's⟩ : ∃ E' ≤ E, finrank (ZMod p) E' = s := by
    let b := finBasis (ZMod p) E
    let f : Fin s → V := fun i => (b (Fin.castLE hs i) : V)
    have hf : LinearIndependent (ZMod p) f :=
      (b.linearIndependent.map' E.subtype E.ker_subtype).comp _ (Fin.castLE_injective hs)
    refine ⟨Submodule.span _ (Set.range f), Submodule.span_le.2 ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact (b _).2
    · rw [finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Q, hQ⟩ := E'.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hQ
  have hQs : finrank (ZMod p) Q = finrank (ZMod p) V - s := by omega
  let g : (Q →ₗ[ZMod p] E') → (Q →ₗ[ZMod p] V) := fun φ => Q.subtype + E'.subtype.comp φ
  have hzero : ∀ q ∈ Q, ∀ e ∈ E', q + e = 0 → q = 0 ∧ e = 0 := by
    intro q hq e he h
    have h1 : q = -e := eq_neg_of_add_eq_zero_left h
    have h2 : q ∈ E' ⊓ Q := ⟨by rw [h1]; exact neg_mem he, hq⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at h2
    exact ⟨h2, by simpa [h2] using h⟩
  have hsep : ∀ φ χ : Q →ₗ[ZMod p] E', ∀ q q', g φ q = g χ q' → q = q' ∧ φ q = χ q' := by
    intro φ χ q q' h
    have h1 : ((q : V) - q') + ((φ q : V) - χ q') = 0 := by
      have : (q : V) + φ q = q' + χ q' := h
      rw [sub_add_sub_comm, this, sub_self]
    obtain ⟨h2, h3⟩ := hzero _ (sub_mem q.2 q'.2) _ (sub_mem (φ q).2 (χ q').2) h1
    exact ⟨Subtype.ext (sub_eq_zero.1 h2), Subtype.ext (sub_eq_zero.1 h3)⟩
  have hinj : ∀ φ, Function.Injective (g φ) := fun φ q q' h => (hsep φ φ q q' h).1
  have hsup : ∀ φ, LinearMap.range (g φ) ⊔ E = ⊤ := by
    intro φ
    rw [eq_top_iff, ← hQ.sup_eq_top]
    refine sup_le (hE'.trans le_sup_right) fun q hq => ?_
    have : q = g φ ⟨q, hq⟩ + -(φ ⟨q, hq⟩ : V) := by simp [g]
    rw [this]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (neg_mem (hE' (φ _).2)))
  let Φ : (Q →ₗ[ZMod p] E') → {X : Submodule (ZMod p) V //
      finrank (ZMod p) X + s = finrank (ZMod p) V ∧ X ⊔ E = ⊤} := fun φ =>
    ⟨LinearMap.range (g φ), by rw [LinearMap.finrank_range_of_inj (hinj φ)]; omega, hsup φ⟩
  have hΦ : Function.Injective Φ := by
    intro φ χ h
    have h1 : LinearMap.range (g φ) = LinearMap.range (g χ) := congrArg Subtype.val h
    ext q
    obtain ⟨q', hq'⟩ : g φ q ∈ LinearMap.range (g χ) := h1 ▸ ⟨q, rfl⟩
    obtain ⟨h2, h3⟩ := hsep χ φ q' q hq'
    rw [← h3, h2]
  have : Finite (Submodule (ZMod p) V) := Finite.of_injective _ SetLike.coe_injective
  refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective Φ hΦ)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Module.finrank_linearMap, hE's, hQs,
    Nat.card_zmod, mul_comm]

/-- The same count for subgroups of an elementary abelian group. -/
theorem card_supplements_group {p : ℕ} (hp : p.Prime) {A : Type*} [CommGroup A] [Finite A]
    (hA : ∀ a : A, a ^ p = 1) {r s : ℕ} (hr : Nat.card A = p ^ r) (E : Subgroup A)
    (hs : p ^ s ≤ Nat.card E) :
    p ^ (s * (r - s)) ≤ Nat.card {X : Subgroup A // X.index = p ^ s ∧ X ⊔ E = ⊤} := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) fun q => hA q
  let e : Subgroup A ≃o Submodule (ZMod p) (Additive A) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)
  have hcard : ∀ X : Subgroup A, Nat.card X = p ^ finrank (ZMod p) (e X) := by
    intro X
    have : Nat.card (e X) = p ^ finrank (ZMod p) (e X) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [← this]; rfl
  have hV : finrank (ZMod p) (Additive A) = r := by
    have h1 : Nat.card (Additive A) = p ^ finrank (ZMod p) (Additive A) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact Nat.pow_right_injective hp.two_le (h1.symm.trans hr)
  have hE : s ≤ finrank (ZMod p) (e E) := by
    rw [hcard] at hs; exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hs
  have h := card_supplements (e E) hE
  rw [hV] at h
  refine h.trans ?_
  have : Finite (Subgroup A) := Finite.of_injective _ SetLike.coe_injective
  refine Nat.card_le_card_of_injective (fun X => ⟨e.symm X.1, ?_, ?_⟩) ?_
  · have h1 := (e.symm X.1).card_mul_index
    have h2 : p ^ r = p ^ finrank (ZMod p) X.1 * p ^ s := by rw [← pow_add, X.2.1]
    rw [hcard, OrderIso.apply_symm_apply, hr, h2] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1
  · apply e.injective
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply, X.2.2, OrderIso.map_top]
  · intro X Y h
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))

end Mann
