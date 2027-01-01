import LemmaA

/-!
# CDMP Conjecture 1 over the rationals

Start at a tail with stable vanishing ideal. The open set from Lemma A
is reached within a bounded number of steps, giving a common good depth.
Glue the recursions there and restore the discarded prefix.
-/

namespace Ratrec

theorem cdmp_conjecture1_headline : Headline := by
  intro k d i0
  obtain ⟨N0, hd⟩ := exists_tailDense d
  apply simpleRatrec_of_shift (fun n => d.x n i0) N0
  let e := d.shift N0
  obtain ⟨t, G, hG, hA⟩ := lemmaA_orbit e hd i0
  obtain ⟨L0, hrun⟩ := runs_bounded_alg e hd G hG
  exact simpleRatrec_of_good (fun n => e.x n i0) (t + L0)
    (good_all _ t L0 (fun n => MvPolynomial.eval (e.x n) G ≠ 0) hA hrun)

theorem cdmp_conjecture1 (k : ℕ) (P Q : Fin k → MvPolynomial (Fin k) ℚ) (x : ℕ → Fin k → ℚ)
    (hQ : ∀ n i, MvPolynomial.eval (x n) (Q i) ≠ 0)
    (hx : ∀ n i, x (n + 1) i = MvPolynomial.eval (x n) (P i) / MvPolynomial.eval (x n) (Q i))
    (i0 : Fin k) : SimpleRatrec (fun n => x n i0) :=
  cdmp_conjecture1_headline k ⟨P, Q, x, hQ, hx⟩ i0

end Ratrec

#print axioms Ratrec.cdmp_conjecture1_headline
#print axioms Ratrec.cdmp_conjecture1
