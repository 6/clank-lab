import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Comparing the torsion of incidence cokernels

A homomorphism of abelian groups restricts to a homomorphism between specified
subgroups. Every element of the kernel on the quotient groups can be lifted,
sent across the original homomorphism, and read in the restricted cokernel.
When the source quotient is finite and the original cokernel is torsion-free,
this construction identifies the torsion in the restricted cokernel.
-/

namespace BoundaryComparison

open LinearMap Submodule

private theorem mkQ_eq_zero_iff {M : Type*} [AddCommGroup M]
    {P : Submodule ℤ M} {x : M} : P.mkQ x = 0 ↔ x ∈ P :=
  Submodule.Quotient.mk_eq_zero P

section Comparison

variable {E V : Type*} [AddCommGroup E] [AddCommGroup V]
variable (D : E →ₗ[ℤ] V) (A : Submodule ℤ E) (B : Submodule ℤ V)
variable (h : A ≤ B.comap D)

/-- The map from the source subgroup to the target subgroup. -/
abbrev restricted : A →ₗ[ℤ] B :=
  D.restrict fun _ hx => h hx

/-- The map on the quotients by the source and target subgroups. -/
abbrev quotientBoundary : (E ⧸ A) →ₗ[ℤ] (V ⧸ B) :=
  A.mapQ B D h

/-- The cokernel of the restricted map. -/
abbrev RestrictedCokernel :=
  B ⧸ range (restricted D A B h)

/-- The map from the restricted cokernel to the original cokernel. -/
def compareCokernels : RestrictedCokernel D A B h →ₗ[ℤ] (V ⧸ range D) :=
  (range (restricted D A B h)).liftQ ((range D).mkQ.comp B.subtype) <| by
    rintro _ ⟨a, rfl⟩
    exact mkQ_eq_zero_iff.mpr ⟨a, rfl⟩

/-- The image of the original kernel in the kernel on the quotients. -/
def originalKernelImage : Submodule ℤ (ker (quotientBoundary D A B h)) :=
  range <| (A.mkQ.comp (ker D).subtype).codRestrict _ fun x => by
    change (B.mkQ (D x)) = 0
    rw [LinearMap.mem_ker.mp x.property, map_zero]

private def liftProjection : (B.comap D) →ₗ[ℤ] ker (quotientBoundary D A B h) :=
  (A.mkQ.comp (B.comap D).subtype).codRestrict _ fun x =>
    mkQ_eq_zero_iff.mpr x.property

private theorem liftProjection_surjective : Function.Surjective (liftProjection D A B h) := by
  intro k
  obtain ⟨x, hx⟩ := A.mkQ_surjective k.val
  have hDx : D x ∈ B := mkQ_eq_zero_iff.mp (by
    change quotientBoundary D A B h (A.mkQ x) = 0
    rw [hx]
    exact LinearMap.mem_ker.mp k.property)
  exact ⟨⟨x, hDx⟩, Subtype.ext hx⟩

private def liftedBoundary : (B.comap D) →ₗ[ℤ] RestrictedCokernel D A B h :=
  (range (restricted D A B h)).mkQ.comp (D.restrict fun (_ : E) hx => hx)

private theorem ker_liftProjection_le : ker (liftProjection D A B h) ≤
    ker (liftedBoundary D A B h) := by
  intro x hx
  have hxA : x.val ∈ A := mkQ_eq_zero_iff.mp
    (congrArg Subtype.val (LinearMap.mem_ker.mp hx) : A.mkQ x.val = 0)
  exact LinearMap.mem_ker.mpr <| mkQ_eq_zero_iff.mpr ⟨⟨x, hxA⟩, rfl⟩

/-- The connecting homomorphism sends the quotient class of (x) to the
restricted cokernel class of (Dx). -/
noncomputable def connecting : ker (quotientBoundary D A B h) →ₗ[ℤ]
    RestrictedCokernel D A B h :=
  ((ker (liftProjection D A B h)).liftQ
    (liftedBoundary D A B h) (ker_liftProjection_le D A B h)).comp
      ((liftProjection D A B h).quotKerEquivOfSurjective
        (liftProjection_surjective D A B h)).symm.toLinearMap

theorem connecting_apply (x : E) (hx : D x ∈ B) :
    connecting D A B h
      ⟨A.mkQ x, mkQ_eq_zero_iff.mpr hx⟩ =
    (range (restricted D A B h)).mkQ ⟨D x, hx⟩ := by
  let w : B.comap D := ⟨x, hx⟩
  change ((ker (liftProjection D A B h)).liftQ
    (liftedBoundary D A B h) (ker_liftProjection_le D A B h))
      (((liftProjection D A B h).quotKerEquivOfSurjective
        (liftProjection_surjective D A B h)).symm (liftProjection D A B h w)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- Exactness at the kernel of the quotient map. -/
theorem connecting_ker : ker (connecting D A B h) = originalKernelImage D A B h := by
  ext k
  obtain ⟨x, rfl⟩ := liftProjection_surjective D A B h k
  change (connecting D A B h ⟨A.mkQ x.val, mkQ_eq_zero_iff.mpr x.property⟩ = 0) ↔
    liftProjection D A B h x ∈ originalKernelImage D A B h
  rw [connecting_apply D A B h x.val x.property, mkQ_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    have heq : D a.val = D x.val := congrArg Subtype.val ha
    have hk : x.val - a.val ∈ ker D := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    refine ⟨⟨x.val - a.val, hk⟩, Subtype.ext ?_⟩
    change A.mkQ (x.val - a.val) = A.mkQ x.val
    rw [map_sub, show A.mkQ a.val = 0 from mkQ_eq_zero_iff.mpr a.property,
      sub_zero]
  · rintro ⟨k, hk⟩
    have heq : A.mkQ k.val = A.mkQ x.val := congrArg Subtype.val hk
    have hm : x.val - k.val ∈ A := mkQ_eq_zero_iff.mp (by
      rw [map_sub, heq, sub_self])
    refine ⟨⟨x.val - k.val, hm⟩, Subtype.ext ?_⟩
    change D (x.val - k.val) = D x.val
    rw [map_sub, LinearMap.mem_ker.mp k.property, sub_zero]

/-- Exactness at the restricted cokernel, before imposing any torsion hypothesis. -/
theorem connecting_range : range (connecting D A B h) =
    ker (compareCokernels D A B h) := by
  ext y
  obtain ⟨b, rfl⟩ := (range (restricted D A B h)).mkQ_surjective y
  change _ ↔ (range D).mkQ b.val = 0
  rw [mkQ_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, rfl⟩ := liftProjection_surjective D A B h k
    change connecting D A B h ⟨A.mkQ x.val, mkQ_eq_zero_iff.mpr x.property⟩ = _ at hk
    rw [connecting_apply D A B h x.val x.property] at hk
    have heq := congrArg (compareCokernels D A B h) hk
    change (range D).mkQ (D x.val) = (range D).mkQ b.val at heq
    exact mkQ_eq_zero_iff.mp <|
      heq.symm.trans (mkQ_eq_zero_iff.mpr ⟨x, rfl⟩)
  · rintro ⟨x, hx⟩
    have hm : D x ∈ B := hx.symm ▸ b.property
    refine ⟨⟨A.mkQ x, mkQ_eq_zero_iff.mpr hm⟩, ?_⟩
    rw [connecting_apply D A B h x hm, show (⟨D x, hm⟩ : B) = b from Subtype.ext hx]


/-- The source quotient's cardinal annihilates the image of the connecting map. -/
theorem card_nsmul_connecting (k : ker (quotientBoundary D A B h)) :
    Nat.card (E ⧸ A) • connecting D A B h k = 0 := by
  rw [← map_nsmul, show Nat.card (E ⧸ A) • k = 0 from Subtype.ext card_nsmul_eq_zero',
    map_zero]

/-- For a finite source quotient and torsion-free original cokernel, a restricted
cokernel element is torsion exactly when it maps to zero in the original cokernel. -/
theorem compareCokernels_ker [Finite (E ⧸ A)]
    [Module.IsTorsionFree ℤ (V ⧸ range D)] :
    ker (compareCokernels D A B h) = torsion ℤ (RestrictedCokernel D A B h) := by
  ext y
  rw [Submodule.mem_torsion_iff]
  constructor
  · rw [← connecting_range]
    rintro ⟨k, rfl⟩
    have hn : ((Nat.card (E ⧸ A) : ℕ) : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr Nat.card_pos.ne'
    refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change ((Nat.card (E ⧸ A) : ℕ) : ℤ) • connecting D A B h k = 0
    simpa using card_nsmul_connecting D A B h k
  · rintro ⟨n, hn⟩
    change (n : ℤ) • y = 0 at hn
    apply LinearMap.mem_ker.mpr
    apply (smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero n)).mp
    rw [← map_smul, hn, map_zero]

/-- The quotient of the kernel on the quotient groups by the image of the original
kernel is naturally isomorphic to the torsion of the restricted cokernel. -/
noncomputable def quotientKernelEquivTorsion [Finite (E ⧸ A)]
    [Module.IsTorsionFree ℤ (V ⧸ range D)] :
    (ker (quotientBoundary D A B h) ⧸ originalKernelImage D A B h) ≃ₗ[ℤ]
      torsion ℤ (RestrictedCokernel D A B h) :=
  (Submodule.quotEquivOfEq _ _ (connecting_ker D A B h).symm).trans <|
    (connecting D A B h).quotKerEquivRange.trans <|
      LinearEquiv.ofEq _ _ ((connecting_range D A B h).trans (compareCokernels_ker D A B h))

/-- On a representative, the comparison isomorphism is induced by the original boundary map. -/
theorem quotientKernelEquivTorsion_apply [Finite (E ⧸ A)]
    [Module.IsTorsionFree ℤ (V ⧸ range D)] (x : E) (hx : D x ∈ B) :
    (quotientKernelEquivTorsion D A B h
      ((originalKernelImage D A B h).mkQ
        ⟨A.mkQ x, mkQ_eq_zero_iff.mpr hx⟩) :
      RestrictedCokernel D A B h) =
    (range (restricted D A B h)).mkQ ⟨D x, hx⟩ := by
  exact connecting_apply D A B h x hx

/-- Under the same hypotheses, the torsion subgroup of the restricted cokernel is finite. -/
theorem torsion_finite [Finite (E ⧸ A)] [Module.IsTorsionFree ℤ (V ⧸ range D)] :
    Finite (torsion ℤ (RestrictedCokernel D A B h)) := by
  let : Finite (ker (quotientBoundary D A B h) ⧸ originalKernelImage D A B h) :=
    Finite.of_surjective _ (originalKernelImage D A B h).mkQ_surjective
  exact Finite.of_surjective _ (quotientKernelEquivTorsion D A B h).surjective

end Comparison

end BoundaryComparison

#print axioms BoundaryComparison.quotientKernelEquivTorsion
#print axioms BoundaryComparison.quotientKernelEquivTorsion_apply
#print axioms BoundaryComparison.torsion_finite
