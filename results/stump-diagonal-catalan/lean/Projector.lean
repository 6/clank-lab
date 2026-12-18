import Reflection

noncomputable section
namespace Stump
variable {z : ℂ}

theorem det_unit (h : Root z) (g : G4 z) : IsUnit g.val.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (g4_isUnit z h _ g.property)

def leftTranslation (h : Root z) (g : G4 z) : G4 z ≃ G4 z where
  toFun a := g * a
  invFun a := ⟨g.val⁻¹, g4_inv_mem z h _ g.property⟩ * a
  left_inv a := by
    apply Subtype.ext
    change g.val⁻¹ * (g.val * a.val) = a.val
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ (det_unit h g), one_mul]
  right_inv a := by
    apply Subtype.ext
    change g.val * (g.val⁻¹ * a.val) = a.val
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (det_unit h g), one_mul]

theorem onDR_mul (h : Root z) (g a : G4 z) (x : DR z) :
    onDR h (g * a) x = onDR h g (onDR h a x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotientMap z (diagonal (g.val * a.val) p) = _
  rw [diagonal_mul]
  rfl

section
variable [Fintype (G4 z)]

/-- Stump's e_ε on DR^(1), with inverse determinant in the sum. -/
def eDet (h : Root z) : DR z →ₗ[ℂ] DR z :=
  (Fintype.card (G4 z) : ℂ)⁻¹ •
    ∑ g : G4 z, (g.val.det)⁻¹ • (onDR h g).toLinearMap

theorem eDet_apply (h : Root z) (x : DR z) :
    eDet h x = (Fintype.card (G4 z) : ℂ)⁻¹ •
      ∑ g : G4 z, (g.val.det)⁻¹ • onDR h g x := by
  simp [eDet, LinearMap.sum_apply]

theorem eDet_range (h : Root z) : LinearMap.range (eDet h) = detPart z := by
  ext x
  rw [LinearMap.mem_range, detPart_iff h]
  constructor
  · rintro ⟨y,rfl⟩ g
    rw [eDet_apply, map_smul, smul_comm g.val.det, map_sum]
    congr 1
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (leftTranslation h g)
    intro a
    change onDR h g (a.val.det⁻¹ • onDR h a y) =
      g.val.det • ((g.val * a.val).det⁻¹ • onDR h (g * a) y)
    rw [map_smul, ← onDR_mul, smul_smul, Matrix.det_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (det_unit h g).ne_zero, one_mul]
  · intro hx
    refine ⟨x, ?_⟩
    rw [eDet_apply]
    have eq (g : G4 z) : g.val.det⁻¹ • onDR h g x = x := by
      rw [hx, inv_smul_smul₀ (det_unit h g).ne_zero]
    simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      (groupFacts z h).2.1]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by norm_num)]

end
#print axioms eDet_range
end Stump
