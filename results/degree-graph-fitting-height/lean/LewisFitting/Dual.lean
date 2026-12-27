import LewisFitting.Modules
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- Finite character duality. -/
namespace Lewis
variable {M H : Type} [AddCommGroup M] [Group H] {ρ : H →* AutA M}

abbrev StarGroup (M : Type) [AddCommGroup M] := Multiplicative M →* ℂˣ
abbrev StarAdd (M : Type) [AddCommGroup M] := Additive (StarGroup M)

noncomputable def transpose (ρ : H →* AutA M) : H →* AutA (StarAdd M) where
  toFun g := AddEquiv.toIntLinearEquiv {
    toFun := fun f => Additive.ofMul (f.toMul.comp (ρ g⁻¹).toAddEquiv.toMultiplicative.toMonoidHom)
    invFun := fun f => Additive.ofMul (f.toMul.comp (ρ g).toAddEquiv.toMultiplicative.toMonoidHom)
    left_inv := by
      intro f
      apply Additive.toMul.injective
      apply MonoidHom.ext
      intro x
      change f.toMul (Multiplicative.ofAdd (ρ g⁻¹ (ρ g x.toAdd))) = _
      simp
    right_inv := by
      intro f
      apply Additive.toMul.injective
      apply MonoidHom.ext
      intro x
      change f.toMul (Multiplicative.ofAdd (ρ g (ρ g⁻¹ x.toAdd))) = _
      simp
    map_add' := fun _ _ => Additive.toMul.injective (MonoidHom.ext fun _ => rfl)
  }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro x
    change f.toMul (Multiplicative.ofAdd (ρ (1 : H)⁻¹ x.toAdd)) = _
    simp
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro f
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro x
    change f.toMul (Multiplicative.ofAdd (ρ (g*h)⁻¹ x.toAdd)) =
      f.toMul (Multiplicative.ofAdd (ρ h⁻¹ (ρ g⁻¹ x.toAdd)))
    rw [mul_inv_rev,map_mul]; rfl

theorem cardStar [Finite M] : Nat.card (StarAdd M) = Nat.card M :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M) ℂ

theorem separate [Finite M] (x y : M)
    (e : ∀ f : StarGroup M, f (.ofAdd x) = f (.ofAdd y)) : x = y :=
  Multiplicative.ofAdd.injective ((CommGroup.forall_apply_eq_apply_iff _).mp e)

theorem transKer [Finite M] : (transpose ρ).ker = ρ.ker := by
  ext g
  constructor
  · intro hg
    apply LinearEquiv.ext
    intro x
    apply separate
    intro f
    have h := DFunLike.congr_fun (show transpose ρ g⁻¹ = 1 from
      (transpose ρ).ker.inv_mem hg) (Additive.ofMul f)
    have u := DFunLike.congr_fun (congrArg Additive.toMul h) (Multiplicative.ofAdd x)
    change f (Multiplicative.ofAdd (ρ (g⁻¹)⁻¹ x)) = f (Multiplicative.ofAdd x) at u
    rw [inv_inv] at u
    exact u
  intro hg
  apply LinearEquiv.ext
  intro f
  apply Additive.toMul.injective
  apply MonoidHom.ext
  intro x
  change f.toMul (Multiplicative.ofAdd (ρ g⁻¹ x.toAdd)) = _
  rw [show ρ g⁻¹ = 1 from ρ.ker.inv_mem hg]; rfl

theorem dualTop [Finite M] (B : Subgroup (StarGroup M))
    (h : ∀ x : M, (∀ f ∈ B, f (.ofAdd x) = 1) → x = 0) : B = ⊤ := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative M) ℂ
  have eq : e.symm (OrderDual.toDual B) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact Subgroup.mem_bot.mpr (show x = 1 from
      congrArg Multiplicative.ofAdd (h x.toAdd
        ((CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ B x).mp hx)))
  have z := congrArg e eq
  rw [e.apply_symm_apply,map_bot] at z
  exact z

theorem Atom.irreducible {L : AddSubgroup M} (s : Atom ρ L) (D : AddSubgroup L)
    (st : Stable s.2.1.act D) : D = ⊥ ∨ D = ⊤ := by
  have h : Stable ρ (D.map L.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,st g _ hx,rfl⟩
  rcases s.2.2 _ (by rintro _ ⟨x,_,rfl⟩; exact x.property) h with e|e
  · exact Or.inl ((AddSubgroup.map_eq_bot_iff_of_injective _ L.subtype_injective).mp e)
  right
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a,ha,eq⟩ := AddSubgroup.mem_map.mp
    (show x.val ∈ D.map L.subtype by rw [e]; exact x.property)
  exact (show a = x from Subtype.ext eq) ▸ ha

theorem Atom.dualSimple [Finite M] {L : AddSubgroup M} (s : Atom ρ L)
    (B : Subgroup (StarGroup L))
    (st : ∀ g : H, ∀ f ∈ B, (transpose s.2.1.act g (Additive.ofMul f)).toMul ∈ B) :
    B = ⊥ ∨ B = ⊤ := by
  let D : AddSubgroup L := {
    carrier := {x | ∀ f ∈ B, f (Multiplicative.ofAdd x) = 1}
    zero_mem' := fun f _ => map_one f
    add_mem' := by
      intro x y hx hy f hf
      change f (Multiplicative.ofAdd x * Multiplicative.ofAdd y) = 1
      rw [map_mul,hx f hf,hy f hf,one_mul]
    neg_mem' := by
      intro x hx f hf
      change f (Multiplicative.ofAdd x)⁻¹ = 1
      rw [map_inv,hx f hf,inv_one]
  }
  have h : Stable s.2.1.act D := by
    intro g x hx f hf
    have z := hx _ (st g⁻¹ f hf)
    change f (Multiplicative.ofAdd (s.2.1.act (g⁻¹)⁻¹ x)) = 1 at z
    rwa [inv_inv] at z
  rcases s.irreducible D h with e|e
  · exact Or.inr (dualTop B fun x hx => by have h : x ∈ D := hx; rw [e] at h; exact h)
  left
  apply eq_bot_iff.mpr
  intro f hf
  exact Subgroup.mem_bot.mpr (MonoidHom.ext fun x =>
    (show x.toAdd ∈ D by rw [e]; trivial) f hf)

theorem Atom.prime [Finite M] {L : AddSubgroup M} (s : Atom ρ L) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : L, p • x = 0 := by
  obtain ⟨p,pp,d⟩ := Nat.exists_prime_and_dvd (mt AddSubgroup.card_eq_one.mp s.1)
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,ord⟩ := exists_prime_addOrderOf_dvd_card' p d
  let D : AddSubgroup L := {
    carrier := {y | p • y = 0}
    zero_mem' := smul_zero _
    add_mem' := by intros a b ha hb; change p • (a+b) = 0; rw [smul_add,show p • a = 0 from ha,show p • b = 0 from hb,add_zero]
    neg_mem' := by intros a ha; change p • (-a) = 0; rw [smul_neg,show p • a = 0 from ha,neg_zero]
  }
  have h : Stable s.2.1.act D := by
    intro g y hy
    change p • _ = 0
    rw [← map_nsmul,show p • y = 0 from hy,map_zero]
  have ne : D ≠ ⊥ := by
    intro e
    have mem : x ∈ D := by change p • x = 0; rw [← ord,addOrderOf_nsmul_eq_zero]
    rw [e] at mem
    have z : x = 0 := mem
    rw [z,addOrderOf_zero] at ord
    exact pp.ne_one ord.symm
  have all := (s.irreducible D h).resolve_left ne
  exact ⟨p,pp,fun y => show y ∈ D by rw [all]; trivial⟩

end Lewis
