import LewisFitting.Gaschutz

/- A faithful action on F/Φ. -/
namespace Lewis
open scoped commutatorElement

structure FitSection (X M : Type) [Group X] [AddCommGroup M] where
  π : fit X →* Multiplicative M
  onto : Function.Surjective π
  phi : ∀ a, π a = 1 ↔ a.val ∈ frattini X
  ρ : up X →* AutA M
  equiv : ∀ g : X, ∀ a : fit X, (π (MulAut.conjNormal g a)).toAdd = ρ (proj X g) (π a).toAdd

variable {X M : Type} [Group X] [AddCommGroup M] [Finite X] [Group.IsSolvable X]
  (s : FitSection X M)

abbrev Rad (X : Type) [Group X] := (frattini X).subgroupOf (fit X)
abbrev Fac (X : Type) [Group X] := fit X ⧸ Rad X

local instance facet : CommGroup (Fac X) where
  mul_comm a b := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Rad X) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Rad X) b
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_le.mp fitCommutator x.val x.property y.val y.property)

noncomputable def facAut (g : X) : MulAut (Fac X) :=
  QuotientGroup.congr (Rad X) (Rad X) (MulAut.conjNormal g) (by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (inferInstance : (frattini X).Normal).conj_mem x.val hx g
    intro a ha
    refine ⟨MulAut.conjNormal g⁻¹ a,(inferInstance : (frattini X).Normal).conj_mem a.val ha g⁻¹,?_⟩
    change MulAut.conjNormal g (MulAut.conjNormal g⁻¹ a) = a
    simp)

noncomputable def facAction (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    X →* AutA (Additive (Fac X)) where
  toFun g := (facAut g).toAdditive.toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro a
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (Rad X) a.toMul
    apply Additive.toMul.injective
    change facAut 1 a.toMul = a.toMul
    rw [← hx]
    change QuotientGroup.mk' _ (MulAut.conjNormal 1 x) = _
    simp
  map_mul' g h := by
    apply LinearEquiv.ext
    intro a
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (Rad X) a.toMul
    apply Additive.toMul.injective
    change facAut (g*h) a.toMul = facAut g (facAut h a.toMul)
    rw [← hx]
    change QuotientGroup.mk' _ (MulAut.conjNormal (g*h) x) =
      QuotientGroup.mk' _ (MulAut.conjNormal g (MulAut.conjNormal h x))
    rw [map_mul]; rfl

theorem makeSection (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M), Nonempty (FitSection X M) := by
  let f := QuotientGroup.mk' (Rad X)
  have k : fit X ≤ (facAction X).ker := by
    intro g hg
    apply LinearEquiv.ext
    intro a
    apply Additive.toMul.injective
    change facAut g a.toMul = a.toMul
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (Rad X) a.toMul
    rw [← hx]
    let y : fit X := ⟨g,hg⟩
    change f (y*x*y⁻¹) = f x
    rw [map_mul,map_inv,map_mul,mul_comm (f y),mul_assoc,mul_inv_cancel,mul_one]
  refine ⟨Additive (Fac X),_,inferInstance,⟨{
    π := {toFun := fun x => .ofAdd (.ofMul (f x))
          map_one' := congrArg (fun a => Multiplicative.ofAdd (Additive.ofMul a)) f.map_one
          map_mul' := fun a b => congrArg (fun x => Multiplicative.ofAdd (Additive.ofMul x))
            (map_mul f a b)}
    onto := fun a => by
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (Rad X) a.toAdd.toMul
      exact ⟨x,congrArg (fun z => Multiplicative.ofAdd (Additive.ofMul z)) hx⟩
    phi := fun _ => QuotientGroup.eq_one_iff _
    ρ := QuotientGroup.lift (fit X) (facAction X) k
    equiv := fun _ _ => rfl
  }⟩⟩

theorem FitSection.faith : s.ρ.ker = ⊥ := by
  let A := s.ρ.ker.comap (proj X)
  have h : ⁅fit X,A⁆ ≤ frattini X := by
    apply Subgroup.commutator_le.mpr
    intro x hx g hg
    let a : fit X := ⟨x,hx⟩
    have e := s.equiv g a
    rw [show s.ρ (proj X g) = 1 from hg] at e
    have u := Multiplicative.toAdd.injective e
    change s.π _ = s.π a at u
    have m := (s.phi (a * (MulAut.conjNormal g a)⁻¹)).mp
      (by rw [map_mul,map_inv,u,mul_inv_cancel])
    change x * (g * x * g⁻¹)⁻¹ ∈ frattini X at m
    simpa [commutatorElement_def,mul_assoc] using m
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (fit X) g
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (faithfulFit A h hg))

end Lewis
