import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Analysis.Complex.Polynomial.Basic
import LewisFitting.Published

/-! # The conditions of the four published theorems can be met

Each of the four hypotheses used in `Challenge.lean` is a published theorem: Itô's
theorem, two lemmas of Casolo, Dolfi, Pacifici and Sanus, and the theorem of Bang and
Zsigmondy. True statements hold together, so assuming all four at once is consistent.
The examples below only show that the conditions of each can be met, so that none of
them holds for lack of cases. They do not prove any of the four theorems. -/

namespace Conditions
open scoped SemidirectProduct Pointwise

/-- The field with four elements. -/
abbrev F := GaloisField 2 2
abbrev Gal := F ≃ₐ[ZMod 2] F

noncomputable def onUnits : Gal →* MulAut Fˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- All maps `x ↦ c * σ x` on the field with four elements. -/
abbrev Γ := Fˣ ⋊[onUnits] Gal

instance : Finite Γ := Finite.of_equiv _ SemidirectProduct.equivProd.symm

noncomputable instance : DistribMulAction Γ F where
  smul g x := g.left * g.right x
  one_smul x := by change ((1 : Fˣ) : F) * x = x; simp
  mul_smul g h x := by
    change ((g.left * onUnits g.right h.left : Fˣ) : F) * g.right (h.right x) =
      g.left * g.right (h.left * h.right x)
    rw [map_mul,Units.val_mul,mul_assoc]; rfl
  smul_zero g := by change (g.left : F) * g.right 0 = 0; simp
  smul_add g x y := by change (g.left : F) * g.right (x+y) = g.left * g.right x + g.left * g.right y
                       rw [map_add,mul_add]

theorem act (g : Γ) (x : F) : g • x = g.left * g.right x := rfl

instance : FaithfulSMul Γ F where
  eq_of_smul_eq_smul {g h} e := by
    have l : g.left = h.left := Units.ext (by simpa [act] using e 1)
    refine SemidirectProduct.ext l (AlgEquiv.ext fun x => ?_)
    have := e x
    rw [act,act,l] at this
    exact mul_left_cancel₀ h.left.ne_zero this

theorem cardF : Nat.card F = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
theorem cardU : Nat.card Fˣ = 3 := by rw [Nat.card_units,cardF]; decide
theorem cardGal : Nat.card Gal = 2 := by
  rw [IsGalois.card_aut_eq_finrank,GaloisField.finrank 2 two_ne_zero]
theorem cardΓ : Nat.card Γ = 3 * 2 := by rw [SemidirectProduct.card,cardU,cardGal]

instance : Group.IsSolvable Γ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic Gal := isCyclic_of_prime_card cardGal
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    (le_of_eq SemidirectProduct.range_inl_eq_ker_rightHom.symm)

theorem cardD : Nat.card (SemidirectProduct.inr : Gal →* Γ).range = 2 := by
  exact (Nat.card_congr
    (MonoidHom.ofInjective (SemidirectProduct.inr_injective (φ := onUnits))).toEquiv.symm).trans cardGal

/-- The Galois group as a Sylow `2`-subgroup. -/
noncomputable def D : Sylow 2 Γ :=
  (IsPGroup.of_card (n := 1) cardD).toSylow (by
    have h := (SemidirectProduct.inr : Gal →* Γ).range.index_mul_card
    rw [cardD,cardΓ] at h
    rw [Nat.eq_of_mul_eq_mul_right two_pos h]; decide)

theorem memD (g : Γ) : g ∈ D ↔ g.left = 1 := by
  change g ∈ (SemidirectProduct.inr : Gal →* Γ).range ↔ _
  constructor
  · rintro ⟨σ,rfl⟩; rfl
  · intro h
    exact ⟨g.right,SemidirectProduct.ext h.symm rfl⟩

theorem fixes_iff (u : Fˣ) (g : Γ) : g • (u : F) = u ↔
    (SemidirectProduct.inl u)⁻¹ * g * SemidirectProduct.inl u ∈ D := by
  rw [memD,act]
  have e : ((SemidirectProduct.inl u)⁻¹ * g * SemidirectProduct.inl u : Γ).left =
      u⁻¹ * (g.left * onUnits g.right u) := by
    simp [mul_assoc]
  rw [e,inv_mul_eq_one,Units.ext_iff]
  exact eq_comm

/-- Itô's theorem: the group of order two has no irreducible degree divisible by two. -/
example : ∃ (X : Type) (_ : Group X) (_ : Finite X) (_ : Group.IsSolvable X) (p : ℕ), p.Prime ∧
    p ∣ Nat.card X ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V := by
  refine ⟨Multiplicative (ZMod 2),inferInstance,inferInstance,inferInstance,2,Nat.prime_two,
    by simp,fun V _ _ _ ρ h => ?_⟩
  have := h
  rw [Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]
  decide

/-- Lemma 3.6 of Casolo, Dolfi, Pacifici and Sanus, with `s = 2` and all semilinear maps
on the field with four elements. -/
example : ∃ (X A : Type) (_ : Group X) (_ : Finite X) (_ : Group.IsSolvable X)
    (_ : AddCommGroup A) (_ : Finite A) (_ : DistribMulAction X A) (s : ℕ), s.Prime ∧
    s ∣ Nat.card (MulAction.toPermHom X A).range ∧ Nontrivial A ∧
    ∀ x : A, x ≠ 0 → ∃ S : Sylow s X, (S : Subgroup X) ≤ MulAction.stabilizer X x ∧
      ((S : Subgroup X).subgroupOf (MulAction.stabilizer X x)).Normal := by
  refine ⟨Γ,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,2,Nat.prime_two,?_,inferInstance,fun x hx => ?_⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective
      (MulAction.toPerm_injective (α := Γ) (β := F))).toEquiv,cardΓ]
    exact dvd_mul_left _ _
  · let g : Γ := SemidirectProduct.inl (Units.mk0 x hx)
    have eq : ((MulAut.conj g • D : Sylow 2 Γ) : Subgroup Γ) = MulAction.stabilizer Γ x := by
      ext k
      rw [MulAction.mem_stabilizer_iff]
      change k ∈ MulAut.conj g • (D : Subgroup Γ) ↔ _
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      refine Iff.trans ?_ (fixes_iff (Units.mk0 x hx) k).symm
      rw [← map_inv,MulAut.smul_def,MulAut.conj_apply,inv_inv]
      rfl
    refine ⟨MulAut.conj g • D,le_of_eq eq,?_⟩
    rw [eq,Subgroup.subgroupOf_self]
    infer_instance

/-- Lemma 3.5 of Casolo, Dolfi, Pacifici and Sanus, for the same action. -/
example : ∃ (K : Type) (_ : Field K) (_ : Finite K) (t n : ℕ), t.Prime ∧ Nat.card K = t ^ n ∧
    ∃ (J : Type) (_ : Group J) (_ : Finite J) (_ : DistribMulAction J K) (_ : FaithfulSMul J K),
    (∀ g : J, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : K, g • x = c * σ x) ∧
    ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card J ∧
    ¬ s ∣ {g : J | ∃ c : K, ∀ x : K, g • x = c * x}.ncard ∧
    ∃ D : Sylow s J, ∀ x : K, ∃ h : J, ∀ g ∈ D, (h * g * h⁻¹) • x = x := by
  refine ⟨F,inferInstance,inferInstance,2,2,Nat.prime_two,cardF,Γ,inferInstance,inferInstance,
    inferInstance,inferInstance,fun g => ⟨g.left,g.right.toRingEquiv,g.left.ne_zero,fun _ => rfl⟩,
    2,Nat.prime_two,by rw [cardΓ]; exact dvd_mul_left _ _,?_,D,fun x => ?_⟩
  · have e : {g : Γ | ∃ c : F, ∀ x : F, g • x = c * x} =
        (SemidirectProduct.inl : Fˣ →* Γ) '' Set.univ := by
      ext g
      constructor
      · rintro ⟨c,h⟩
        have l : (g.left : F) = c := by simpa [act] using h 1
        refine ⟨g.left,trivial,SemidirectProduct.ext rfl (AlgEquiv.ext fun x => ?_)⟩
        have := h x
        rw [act,l] at this
        exact (mul_left_cancel₀ (l ▸ g.left.ne_zero) this).symm
      · rintro ⟨u,_,rfl⟩
        exact ⟨u,fun x => rfl⟩
    rw [e,Set.ncard_image_of_injective _ SemidirectProduct.inl_injective,Set.ncard_univ,cardU]
    decide
  · by_cases hx : x = 0
    · exact ⟨1,fun g _ => by rw [hx,smul_zero]⟩
    refine ⟨SemidirectProduct.inl (Units.mk0 x hx),fun g hg => ?_⟩
    refine (fixes_iff (Units.mk0 x hx) _).mpr ?_
    simpa [mul_assoc] using hg

/-- Bang and Zsigmondy: base two and exponent three. -/
example : ∃ t n : ℕ, 1 < t ∧ 2 < n ∧ ¬ (t = 2 ∧ n = 6) := ⟨2,3,by decide,by decide,by decide⟩

end Conditions
