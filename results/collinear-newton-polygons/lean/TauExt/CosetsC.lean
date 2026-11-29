import TauExt.InputsC

namespace TauNewton

private theorem gridC_zero (u v a : PointC) : gridC u v a 0 = a := by
  simp [gridC]

private theorem gridC_comp (u v a z t : PointC) :
    gridC u v (gridC u v a z) t = gridC u v a (z + t) := by
  simp only [gridC, Prod.fst_add, Prod.snd_add, add_zsmul]
  abel

/-- Partition summand indices by the cosets containing their base points. -/
private def baseSetoidC {ι : Type*} (u v : PointC) (base : ι → PointC) : Setoid ι where
  r i j := ∃ z, gridC u v (base i) z = base j
  iseqv := {
    refl := fun i => ⟨0, gridC_zero u v (base i)⟩
    symm := by
      rintro i j ⟨z, hz⟩
      refine ⟨-z, ?_⟩
      rw [← hz, gridC_comp, add_neg_cancel, gridC_zero]
    trans := by
      rintro i j l ⟨z, hz⟩ ⟨t, ht⟩
      exact ⟨z + t, by rw [← gridC_comp, hz, ht]⟩ }

variable {K : Type*} [Field K]

/-- In the chart of each occupied coset, only the summands in that coset contribute.
Their shifted column and row factors still separate. -/
theorem cosetsC (u v : PointC) (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (k : ℕ) (P : Fin k → LaurentC K) (forms : ∀ j, GridFormC u v (P j)) :
    Nonempty (CosetPiecesC u v (∑ j, P j) k) := by
  classical
  let F := ∑ j, P j
  let a (j : Fin k) := (forms j).base
  let R := baseSetoidC u v a
  let _ : Fintype (Quotient R) := Fintype.ofFinite _
  let count := Fintype.card (Quotient R)
  let e : Quotient R ≃ Fin count := Fintype.equivFin _
  let ind (j : Fin k) : Fin count := e (Quotient.mk R j)
  let rep (i : Fin count) : Fin k := (e.symm i).out
  let b (i : Fin count) := a (rep i)
  have hrep (i : Fin count) : ind (rep i) = i := by
    change e (Quotient.mk R (e.symm i).out) = i
    rw [Quotient.out_eq, e.apply_symm_apply]
  have hrel (i : Fin count) (j : Fin k) (he : ind j = i) :
      ∃ z, gridC u v (b i) z = a j :=
    Quotient.exact (e.injective ((hrep i).trans he.symm))
  have hind (i : Fin count) (j : Fin k) (z t : PointC)
      (he : gridC u v (a j) t = gridC u v (b i) z) : ind j = i := by
    have hR : R.r j (rep i) := by
      refine ⟨t + -z, ?_⟩
      change gridC u v (a j) (t + -z) = b i
      rw [← gridC_comp, he, gridC_comp, add_neg_cancel, gridC_zero]
    exact (congrArg e (Quotient.sound hR)).trans (hrep i)
  let Fiber (i : Fin count) := {j : Fin k // ind j = i}
  let size (i : Fin count) := Fintype.card (Fiber i)
  let enumerate (i : Fin count) : Fin (size i) ≃ Fiber i := (Fintype.equivFin _).symm
  let shift (i : Fin count) (j : Fiber i) : PointC :=
    Classical.choose (hrel i j.val j.property)
  have hshift (i : Fin count) (j : Fiber i) : gridC u v (b i) (shift i j) = a j.val :=
    Classical.choose_spec (hrel i j.val j.property)
  let g (i : Fin count) (j : Fin (size i)) (r : ℤ) :=
    (forms (enumerate i j).val).g (r - (shift i (enumerate i j)).1)
  let h (i : Fin count) (j : Fin (size i)) (s : ℤ) :=
    (forms (enumerate i j).val).h (s - (shift i (enumerate i j)).2)
  let piece (i : Fin count) := F.coeff.support.preimage (gridC u v (b i))
    (gridC_injective huv _).injOn
  have hpiece (i : Fin count) (z : PointC) :
      z ∈ piece i ↔ gridC u v (b i) z ∈ F.coeff.support := Finset.mem_preimage
  have sum_coeff (p : PointC) : F.coeff p = ∑ j, (P j).coeff p := by
    simp only [F, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine ⟨⟨count, size, b, piece, g, h, ?_, ?_, ?_, ?_⟩⟩
  · intro i z
    rw [hpiece, Finsupp.mem_support_iff, sum_coeff]
    let p := gridC u v (b i) z
    have hcoeff : (∑ j, (P j).coeff p) = ∑ j, g i j z.1 * h i j z.2 := by
      calc
        (∑ j, (P j).coeff p) = ∑ j : Fiber i, (P j.val).coeff p := by
          have huniv : (Finset.univ : Finset (Fiber i)) =
              (Finset.univ : Finset (Fin k)).subtype (fun j => ind j = i) :=
            (Finset.subtype_univ _).symm
          rw [huniv, Finset.sum_subtype_eq_sum_filter (fun j => (P j).coeff p)]
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hj
          apply (forms j).coeff_off
          intro t ht
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind i j z t ht⟩)
        _ = ∑ j : Fin (size i), g i j z.1 * h i j z.2 := by
          symm
          apply Fintype.sum_equiv (enumerate i)
          intro j
          let j' := enumerate i j
          have hchart : gridC u v (a j'.val) (z - shift i j') = p := by
            rw [← hshift i j', gridC_comp, add_sub_cancel]
          rw [← hchart, (forms j'.val).coeff_grid]
          rfl
    rw [hcoeff]
  · intro i p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact (hpiece i z).mp hz
  · intro p hp
    have hn := Finsupp.mem_support_iff.mp hp
    obtain ⟨j, hj⟩ : ∃ j, (P j).coeff p ≠ 0 := by
      by_contra! hz
      exact hn (by rw [sum_coeff]; simp [hz])
    obtain ⟨t, ht⟩ : ∃ t, gridC u v (a j) t = p := by
      by_contra! hz
      exact hj ((forms j).coeff_off p hz)
    let i := ind j
    obtain ⟨z, hz⟩ := hrel i j rfl
    have he : gridC u v (b i) (z + t) = p := by rw [← gridC_comp, hz, ht]
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z + t, ?_, he⟩⟩
    exact (hpiece i (z + t)).mpr (he ▸ hp)
  · change (∑ i : Fin count, Fintype.card (Fiber i)) = k
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv ind)).trans (Fintype.card_fin k)

end TauNewton
