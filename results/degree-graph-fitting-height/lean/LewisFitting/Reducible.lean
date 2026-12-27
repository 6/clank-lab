import LewisFitting.Section

/- Transport stable complements through duality. -/
namespace Lewis
open Subgroup
variable {X M : Type} [Group X] [AddCommGroup M] [Finite X] (s : FitSection X M)

def Invariant (B : Subgroup (Multiplicative M)) :=
  ∀ g : up X, ∀ a ∈ B, Multiplicative.ofAdd (s.ρ g a.toAdd) ∈ B

theorem FitSection.reducible (B : Subgroup (Multiplicative M)) (st : Invariant s B) :
    ∃ L, Invariant s L ∧ IsCompl L B := by
  let U := B.comap s.π
  let A := U.map (fit X).subtype
  have le : A ≤ fit X := map_subtype_le _
  have n : A.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    refine ⟨MulAut.conjNormal g x,?_,rfl⟩
    change s.π _ ∈ B
    change Multiplicative.ofAdd (s.π _).toAdd ∈ B
    rw [s.equiv]
    exact st _ _ hx
  obtain ⟨C,pc,nc,gen,bot⟩ := supplement A le
  let L := (C.subgroupOf (fit X)).map s.π
  have stable : Invariant s L := by
    intro g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (fit X) g
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨MulAut.conjNormal x a,(nc.conj_mem a.val ⟨a.property,ha⟩ x).2,?_⟩
    exact congrArg Multiplicative.ofAdd (s.equiv x a)
  refine ⟨L,stable,IsCompl.of_eq (disjoint_iff.mp (disjoint_def.mpr ?_)) (eq_top_iff.mpr ?_)⟩
  · rintro _ ⟨a,ha,rfl⟩ hb
    exact (s.phi _).mpr (bot ⟨⟨a,hb,rfl⟩,ha⟩)
  intro x _
  obtain ⟨a,rfl⟩ := s.onto x
  obtain ⟨u,⟨b,hb,rfl⟩,c,hc,eq⟩ := mem_sup_of_normal_left.mp
    (show a.val ∈ A ⊔ C by rw [gen]; trivial)
  let z : fit X := ⟨c,((fit X).mul_mem_cancel_left b.property).mp (eq.symm ▸ a.property)⟩
  rw [← show b*z = a from Subtype.ext eq,map_mul]
  exact (L ⊔ B).mul_mem ((le_sup_right : B ≤ L ⊔ B) (show s.π b ∈ B from hb))
    ((le_sup_left : L ≤ L ⊔ B) (show s.π z ∈ L from ⟨z,hc,rfl⟩))

theorem FitSection.dualReducible [Finite M] (B : AddSubgroup (StarAdd M))
    (st : Stable (transpose s.ρ) B) :
    ∃ A, Stable (transpose s.ρ) A ∧ Disjoint A B ∧ A ⊔ B = ⊤ := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative M) ℂ
  let V := AddSubgroup.toSubgroup' B
  let U := e.symm (OrderDual.toDual V)
  have h : Invariant s U := by
    intro g x hx
    apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ V _).mpr
    intro f hf
    have a := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ V _).mp hx
      (transpose s.ρ g⁻¹ (.ofMul f)).toMul (st g⁻¹ (.ofMul f) hf)
    change f (Multiplicative.ofAdd (s.ρ (g⁻¹)⁻¹ x.toAdd)) = 1 at a
    rwa [inv_inv] at a
  obtain ⟨L,sl,compl⟩ := s.reducible U h
  let A := Subgroup.toAddSubgroup (e L).ofDual
  have k := e.isCompl compl
  unfold U at k
  rw [e.apply_symm_apply] at k
  have c : IsCompl A B := Subgroup.toAddSubgroup.isCompl k.dual
  refine ⟨A,?_,c.disjoint,c.sup_eq_top⟩
  intro g f hf
  apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ L _).mpr
  intro x hx
  exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ L f.toMul).mp hf _ (sl g⁻¹ _ hx)

end Lewis
