import CyclicResultants.Base

namespace SZ

theorem place {K E : Type} [Field K] [Field E] {g : ℕ}
    (j : K →+* E) (y : Option (Fin g) → E)
    (hy : Function.Injective (MvPolynomial.eval₂Hom j y)) :
    Center j (fun i => y none * (1 + y (some i))) := by
  let f := MvPolynomial.eval₂Hom j y
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hy (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let reduce : f.range →+* K :=
    (MvPolynomial.eval (fun _ : Option (Fin g) => 0)).comp e.symm.toRingHom
  let I := RingHom.ker reduce
  have hI : I ≠ ⊤ := RingHom.ker_ne_top reduce
  obtain ⟨O, hO, hIO⟩ := I.image_subset_nonunits_valuationSubring hI
  have hyO (v : Option (Fin g)) : y v ∈ O.nonunits := by
    apply hIO
    refine ⟨e (MvPolynomial.X v), ?_, ?_⟩
    · change reduce (e (MvPolynomial.X v)) = 0
      simp [reduce]
    · change f (MvPolynomial.X v) = y v
      simp [f]
  have ht : y none ≠ 0 := by
    intro h
    apply MvPolynomial.X_ne_zero (R := K) (none : Option (Fin g))
    apply hy
    simpa using h
  refine ⟨O, y none, ht, ?_, hyO none, ?_⟩
  · intro x
    apply hO
    exact ⟨MvPolynomial.C x, by simp [f]⟩
  · intro i
    simpa [mul_comm (y none), ht] using hyO (some i)

end SZ
