import CyclicResultants.Signs

/-! Separation over an arbitrary centred valued extension. -/
noncomputable section
namespace SZ.Local

variable {K E : Type} [Field K] [Field E] {g : ℕ} {S : Fin g → Finset K} {a : Fin g → K}
  {j : K →+* E} {O : ValuationSubring E} {w v : Fin g → E}

lemma separate (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits) (hv : ∀ i, v i ∈ O.nonunits)
    (hp : ∀ i, v i * U j S a v i = w i * U j S a w i) : w = v := by
  by_contra hne
  obtain ⟨i, hn, hd⟩ := max_diff O hne
  have he : v i * ((U j S a w i - U j S a v i) / (w i - v i)) = -U j S a w i := by
    rw [← mul_div_assoc, div_eq_iff hn, mul_sub, hp]
    ring
  have hs := small_mul (hv i) (u_diff hj hw hv hd S a i)
  rw [he] at hs
  obtain ⟨hu, hi⟩ := unit_U h hj hw i
  exact not_one O (by simpa [hu] using O.nonunits.neg_mem (small_mul hs hi))

theorem branch_of_interpolation (interp : ∀ (E : Type) [Field E] (g : ℕ), Interpolation E g)
    (K : Type) [Field K] [CharZero K] (g : ℕ) (_hg : 0 < g)
    (S : Fin g → Finset K) (a : Fin g → K) (h : Good S a) : Branch S a := by
  intro E _ j w hc
  obtain ⟨O, t, ht, hj, ht', hwt⟩ := hc
  have hw := fun i => (scale hj ht ht' hwt i).2
  refine ⟨safe h hj hw (fun i => (scale hj ht ht' hwt i).1), ?_⟩
  intro v he
  have hv := extreme (interp E g) h hj hw he
  exact separate h hj hw hv (unsigned h hj hw hv hwt he)

#print axioms branch_of_interpolation
end SZ.Local
