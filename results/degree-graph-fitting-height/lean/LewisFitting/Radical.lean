import LewisFitting.Central

/- A constituent over a fixed linear character
and the inverse image of the center modulo its kernel. -/
namespace Lewis
open Subgroup Representation Module
open scoped commutatorElement
noncomputable section

structure Simple (P : Type) [Group P] where
  V : Type
  [add : AddCommGroup V]
  [modu : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ P V
  [irr : ρ.IsIrreducible]

attribute [instance] Simple.add Simple.modu Simple.fin Simple.irr

variable {P : Type} [Group P] {N : Subgroup P} [N.Normal]
  (χ : N →* ℂˣ)

def Over (s : Simple P) : Prop := ∀ a : N, s.ρ a.val = (χ a : ℂ) • 1

theorem existsOver [Finite P] (inv : ∀ g : P, ∀ a, χ (MulAut.conjNormal g a) = χ a) :
    ∃ s : Simple P, Over χ s := by
  let σ := twistRep (Representation.trivial ℂ N ℂ) (MonoidHom.id N) χ
  have sc (a : N) (w : (P ⧸ N) → ℂ) : Induce.induced σ a.val w = (χ a : ℂ) • w := by
    funext i
    rw [Induce.scalar σ (le_refl N) χ (fun _ _ => rfl),inv]; rfl
  let := Fintype.ofFinite (P ⧸ N)
  obtain ⟨U,i⟩ := constituent (Induce.induced σ)
  refine ⟨{ V := U.toSubmodule, ρ := U.toRepresentation, irr := i },?_⟩
  intro a
  apply LinearMap.ext
  intro v
  exact Subtype.ext (sc a v.val)

namespace Radical

structure Data (χ : N →* ℂˣ) : Prop where
  comm : ∀ x y : P, ⁅x,y⁆ ∈ N
  inv : ∀ g : P, ∀ a, χ (MulAut.conjNormal g a) = χ a

variable {χ}
def K (χ : N →* ℂˣ) := χ.ker.map N.subtype
omit [N.Normal] in
theorem kill (a : N) : a.val ∈ K χ ↔ χ a = 1 := by
  constructor
  · rintro ⟨b,hb,e⟩
    rwa [← show b = a from Subtype.ext e]
  exact fun h => mem_map_of_mem N.subtype (show a ∈ χ.ker from h)

variable (d : Data χ)
include d in
theorem normal : (K χ).Normal := by
  constructor
  rintro _ ⟨a,ha,rfl⟩ g
  exact (kill (MulAut.conjNormal g a)).mpr ((d.inv g a).trans ha)

def B (d : Data χ) : Subgroup P :=
  let := normal d
  (center (P ⧸ K χ)).comap (QuotientGroup.mk' _)

instance : (B d).Normal := by
  let := normal d
  unfold B; infer_instance

theorem mem (x : P) : x ∈ B d ↔ ∀ y : P, ⁅y,x⁆ ∈ K χ := by
  let := normal d
  let q := QuotientGroup.mk' (K χ)
  change q x ∈ center _ ↔ _
  rw [mem_center_iff]
  constructor
  · intro h y
    exact (QuotientGroup.eq_one_iff _).mp (show q ⁅y,x⁆ = 1 by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]; exact h _)
  intro h z
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (K χ) z
  exact commutatorElement_eq_one_iff_mul_comm.mp (by
    change ⁅q y,q x⁆ = 1
    rw [← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).mpr (h y))

theorem leB : N ≤ B d := by
  intro x hx
  rw [mem]
  intro y
  let a : N := ⟨x,hx⟩
  exact (kill (MulAut.conjNormal y a * a⁻¹)).mpr
    (by rw [map_mul,d.inv,map_inv,mul_inv_cancel])

theorem existsExt [Finite P] :
    ∃ ψ : B d →* ℂˣ, ∀ a, ψ (inclusion (leB d) a) = χ a := by
  obtain ⟨s,h⟩ := existsOver χ d.inv
  have : Nontrivial s.V := nonzeroRep s.irr
  obtain ⟨v,hv⟩ := exists_ne (0 : s.V)
  have c (x : B d) (y : P) : s.ρ x.val * s.ρ y = s.ρ y * s.ρ x.val := by
    obtain ⟨a,ha,e⟩ := (mem d _).mp x.property y
    have eq : s.ρ (⁅y,x.val⁆) = 1 := by
      rw [← e]
      change s.ρ a.val = 1
      rw [h,MonoidHom.mem_ker.mp ha,Units.val_one,one_smul]
    rw [← map_mul,← map_mul,show y*x.val = ⁅y,x.val⁆ * (x.val*y) by
      simp [commutatorElement_def,mul_assoc],map_mul s.ρ ⁅y,x.val⁆,eq,one_mul]
  choose u eu using fun x : B d => schurScalar s.ρ _ (c x)
  have inj (a b : ℂ) (eq : a • (1 : End ℂ s.V) = b • 1) : a = b :=
    smul_left_injective ℂ hv (congrArg (fun f : End ℂ s.V => f v) eq)
  let f : B d →* ℂ := {
    toFun := u
    map_one' := inj _ _ (by rw [← eu,coe_one,map_one,one_smul])
    map_mul' := fun x y => inj _ _ (by
      rw [← eu,coe_mul,map_mul,eu,eu,smul_mul_assoc,mul_smul_comm,one_mul,mul_smul]) }
  refine ⟨f.toHomUnits,fun a => Units.ext ?_⟩
  change u _ = _
  exact inj _ _ ((eu _).symm.trans (h a))

theorem vanishes (s : Simple P) (h : Over χ s) (x : P) (hx : x ∉ B d) :
    s.ρ.character x = 0 := by
  rw [mem] at hx
  push Not at hx
  obtain ⟨y,hy⟩ := hx
  let a : N := ⟨⁅y,x⁆,d.comm _ _⟩
  have ne : (χ a : ℂ) ≠ 1 := fun e => hy ((kill a).mpr (Units.ext e))
  have eq := s.ρ.char_conj x y
  rw [show y*x*y⁻¹ = a.val * x by simp [a,commutatorElement_def,mul_assoc],
    Representation.character,map_mul,h,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] at eq
  by_contra nz
  exact ne ((mul_eq_right₀ nz).mp eq)

variable {C : Type} [Group C] (α : C →* MulAut P)
def Fixes (χ : N →* ℂˣ) : Prop :=
  ∀ c : C, ∀ x : N, ∃ y : N, α c x.val = y.val ∧ χ y = χ x

variable (fixed : Fixes α χ)
include fixed
omit [N.Normal] in
theorem fixK (c : C) (x : P) (hx : x ∈ K χ) : α c x ∈ K χ := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,e,k⟩ := fixed c a
  change α c a.val ∈ _
  rw [e]
  exact (kill b).mpr (k.trans ha)

theorem fixB (c : C) (x : P) (hx : x ∈ B d) : α c x ∈ B d := by
  rw [mem]
  intro y
  obtain ⟨z,rfl⟩ := (α c).surjective y
  rw [← map_commutatorElement]
  exact fixK α fixed _ _ ((mem d x).mp hx z)

omit [N.Normal] [Group C] fixed in
theorem powInverse {m n : ℕ} (cop : n.Coprime m) (hm : 1 < m) :
    ∃ t : ℕ, ∀ z : ℂˣ, z^m = 1 → z^(n*t) = z := by
  obtain ⟨t,_,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hm
  refine ⟨t,fun z hz => ?_⟩
  conv_lhs => arg 2; rw [← Nat.mod_add_div (n*t) m]
  rw [e,pow_add,pow_mul,hz,one_pow,pow_one,mul_one]

theorem invariant [Finite P] [Fintype C] {p : ℕ} (hp : p.Prime)
    (pow : ∀ a, χ a ^ p = 1) (nd : ¬ p ∣ Nat.card C) :
    ∃ ψ : B d →* ℂˣ, (∀ a, ψ (inclusion (leB d) a) = χ a) ∧ Fixes α ψ := by
  obtain ⟨f,h⟩ := existsExt d
  obtain ⟨t,ht⟩ := powInverse (hp.coprime_iff_not_dvd.mpr nd).symm hp.one_lt
  let act (c : C) : B d →* B d :=
    ((α c).toMonoidHom.comp (B d).subtype).codRestrict (B d) fun x => fixB d α fixed c _ x.property
  let ψ := (∏ c : C, f.comp (act c)) ^ t
  have eq (x : B d) : ψ x = (∏ c : C, f (act c x)) ^ t := by
    simp [ψ]
  refine ⟨ψ,?_,fun c x => ⟨act c x,rfl,?_⟩⟩
  · intro a
    rw [eq]
    have e (c : C) : f (act c (inclusion (leB d) a)) = χ a := by
      obtain ⟨b,k,l⟩ := fixed c a
      rw [show act c (inclusion (leB d) a) = inclusion (leB d) b from Subtype.ext k,h,l]
    simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card,← pow_mul]
    exact ht _ (pow a)
  rw [eq,eq]
  congr 1
  refine Fintype.prod_equiv (Equiv.mulRight c) _ _ (fun y => congrArg f (Subtype.ext ?_))
  change α y (α c x.val) = α (y*c) x.val
  rw [map_mul]; rfl

include d in
theorem invariantSimple [Finite P] [Finite C] {p : ℕ} (hp : p.Prime)
    (pow : ∀ a, χ a ^ p = 1) (nd : ¬ p ∣ Nat.card C) :
    ∃ s : Simple P, Over χ s ∧ ∀ c : C, ∀ x, s.ρ.character (α c x) = s.ρ.character x := by
  let := Fintype.ofFinite C
  obtain ⟨ψ,ext,fix⟩ := invariant d α fixed hp pow nd
  have inv (g : P) (b : B d) : ψ (MulAut.conjNormal g b) = ψ b := by
    let a : N := ⟨⁅g,b.val⁆,d.comm _ _⟩
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    change ψ (inclusion (leB d) a) = 1
    exact (ext a).trans ((kill a).mp ((mem d _).mp b.property g))
  obtain ⟨s,h⟩ := existsOver ψ inv
  have over : Over χ s := by
    intro a
    rw [← ext a]
    exact h (inclusion (leB d) a)
  refine ⟨s,over,fun c x => ?_⟩
  by_cases hx : x ∈ B d
  · let a : B d := ⟨x,hx⟩
    obtain ⟨b,e,v⟩ := fix c a
    change s.ρ.character (α c a.val) = s.ρ.character a.val
    rw [e,character,character,h,h,v]
  rw [vanishes d s over x hx,vanishes d s over]
  intro u
  have k := fixB d α fixed c⁻¹ _ u
  rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one] at k
  exact hx k

end Radical

theorem intertwiner [Finite P] (s : Simple P) (g : MulAut P)
    (eq : ∀ x, s.ρ.character (g x) = s.ρ.character x) :
    ∃ u : s.V ≃ₗ[ℂ] s.V, ∀ x, u.toLinearMap * s.ρ x = s.ρ (g x) * u.toLinearMap := by
  classical
  let σ : Representation ℂ P s.V := s.ρ.comp g.toMonoidHom
  have : Nontrivial s.V := nonzeroRep s.irr
  have : σ.IsIrreducible := by
    apply irreducible
    intro A ne
    let R : Subrepresentation s.ρ := ⟨A.toSubmodule,by
      intro x v hv
      obtain ⟨y,rfl⟩ := g.surjective x
      exact A.apply_mem_toSubmodule y hv⟩
    have : IsSimpleOrder (Subrepresentation s.ρ) := s.irr
    exact congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top R).resolve_left
      (fun e => ne (congrArg Subrepresentation.toSubmodule e)))
  let := Fintype.ofFinite P
  have nn : (Nat.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero nn
  have e := σ.char_orthonormal s.ρ
  have ec (x : P) : σ.character x = s.ρ.character x := eq x
  have hex : Nonempty (s.ρ.Equiv σ) := by
    by_contra he
    simp only [ec,selfSum,inv_mul_cancel₀ nn,he,↓reduceIte,one_ne_zero] at e
  obtain ⟨u⟩ := hex
  exact ⟨u.toLinearEquiv,fun x => LinearMap.ext (u.toIntertwiningMap.isIntertwining _ _ x)⟩
end
end Lewis
