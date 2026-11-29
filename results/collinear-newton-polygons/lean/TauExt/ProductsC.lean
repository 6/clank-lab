import TauExt.InputsC

namespace TauNewton

open AddMonoidAlgebra
open scoped Pointwise

variable {K : Type*} [Field K]

private def directionC (d : PointC) : ℤ →+ PointC where
  toFun n := n • d
  map_zero' := zero_zsmul d
  map_add' m n := add_zsmul d m n

private noncomputable def lineC (d : PointC) :
    AddMonoidAlgebra K ℤ →+* LaurentC K :=
  AddMonoidAlgebra.mapDomainRingHom K (directionC d)

private theorem direction_injectiveC {u v : PointC} (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (directionC u) ∧ Function.Injective (directionC v) := by
  constructor
  · intro m n h
    have he : gridC u v 0 (m, 0) = gridC u v 0 (n, 0) := by
      simpa [gridC, directionC] using h
    exact congrArg Prod.fst (gridC_injective huv 0 he)
  · intro m n h
    have he : gridC u v 0 (0, m) = gridC u v 0 (0, n) := by
      simpa [gridC, directionC] using h
    exact congrArg Prod.snd (gridC_injective huv 0 he)

private theorem factor_lineC {d : PointC} (hd : Function.Injective (directionC d))
    {f : LaurentC K} (hf : IsParallelTo f d) :
    ∃ (a : PointC) (G : AddMonoidAlgebra K ℤ), f = single a 1 * lineC d G := by
  obtain ⟨a, ha⟩ := hf
  let shift : LaurentC K := single (-a) 1 * f
  have hs : (↑shift.coeff.support : Set PointC) ⊆ Set.range (directionC d) := by
    intro p hp
    have hn : shift.coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hn' : f.coeff (a + p) ≠ 0 := by simpa [shift] using hn
    obtain ⟨n, he⟩ := ha (a + p) (Finsupp.mem_support_iff.mpr hn')
    exact ⟨n, (add_left_cancel he).symm⟩
  refine ⟨a, comapDomain (directionC d) hd shift, ?_⟩
  have hmap : lineC d (comapDomain (directionC d) hd shift) = shift :=
    mapDomain_comapDomain hs hd
  rw [hmap]
  simp [shift, ← mul_assoc, single_mul_single, ← one_def]

/-- A monomial times a product of two univariate factors is closed under multiplication. -/
private noncomputable def productFormsC (u v : PointC) : Submonoid (LaurentC K) where
  carrier := {P | ∃ (a : PointC) (G H : AddMonoidAlgebra K ℤ),
    P = single a 1 * lineC u G * lineC v H}
  one_mem' := ⟨0, 1, 1, by rw [map_one, map_one, mul_one, mul_one, ← one_def]⟩
  mul_mem' := by
    rintro P Q ⟨a, G, H, rfl⟩ ⟨b, G', H', rfl⟩
    refine ⟨a + b, G * G', H * H', ?_⟩
    rw [map_mul, map_mul]
    calc
      _ = (single a 1 * single b 1) * (lineC u G * lineC u G') *
            (lineC v H * lineC v H') := by ac_rfl
      _ = _ := by simp [single_mul_single]

private theorem coeff_lineC {d : PointC} (hd : Function.Injective (directionC d))
    (G : AddMonoidAlgebra K ℤ) (n : ℤ) : (lineC d G).coeff (n • d) = G.coeff n :=
  Finsupp.mapDomain_apply_of_injective hd _ _

private theorem support_lineC {d p : PointC} {G : AddMonoidAlgebra K ℤ}
    (hp : p ∈ (lineC d G).coeff.support) : ∃ n : ℤ, p = n • d := by
  obtain ⟨n, hn⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact ⟨n, hn.symm⟩

/-- Each product of factors along the two fixed directions has separable coefficients
in a lattice chart. -/
theorem productsC (u v : PointC) (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (m : ℕ) (f : Fin m → LaurentC K)
    (hf : ∀ j, IsParallelTo (f j) u ∨ IsParallelTo (f j) v) :
    Nonempty (GridFormC u v (∏ j, f j)) := by
  classical
  obtain ⟨hu, hv⟩ := direction_injectiveC huv
  have hm : ∀ j, f j ∈ productFormsC (K := K) u v := by
    intro j
    rcases hf j with hp | hp
    · obtain ⟨a, G, he⟩ := factor_lineC hu hp
      exact ⟨a, G, 1, by simpa using he⟩
    · obtain ⟨a, H, he⟩ := factor_lineC hv hp
      exact ⟨a, 1, H, by simpa using he⟩
  have hprod : (∏ j, f j) ∈ productFormsC u v :=
    (productFormsC u v).prod_mem (fun j _ => hm j)
  obtain ⟨a, G, H, hp⟩ := hprod
  refine ⟨⟨a, G.coeff, H.coeff, ?_, ?_⟩⟩
  · intro z
    rw [hp, mul_assoc]
    have hgrid : gridC u v a z = a + (z.1 • u + z.2 • v) := by simp [gridC, add_assoc]
    rw [hgrid, coeff_single_mul_add, one_mul]
    have huniq : UniqueAdd (lineC u G).coeff.support (lineC v H).coeff.support
        (z.1 • u) (z.2 • v) := by
      intro p q hp hq he
      obtain ⟨r, rfl⟩ := support_lineC hp
      obtain ⟨s, rfl⟩ := support_lineC hq
      have hgrid' : gridC u v 0 (r, s) = gridC u v 0 z := by simpa [gridC] using he
      have hz := gridC_injective huv 0 hgrid'
      exact ⟨by rw [← congrArg Prod.fst hz], by rw [← congrArg Prod.snd hz]⟩
    rw [coeff_mul_add_of_uniqueAdd huniq, coeff_lineC hu, coeff_lineC hv]
  · intro p hoff
    rw [hp, mul_assoc]
    by_contra hn
    have hmem := Finsupp.mem_support_iff.mpr hn
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp
      (support_coeff_single_mul_subset (lineC u G * lineC v H) 1 a hmem)
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset (lineC u G) (lineC v H) hq)
    obtain ⟨r, hr⟩ := support_lineC hb
    obtain ⟨s, hs⟩ := support_lineC hc
    apply hoff (r, s)
    rw [← he, ← hbc, hr, hs]
    simp [gridC, add_assoc]

end TauNewton
