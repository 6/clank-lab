import Main

/-!
The main theorem, restated with Mathlib's definitions only.

`x n` is the state at time `n`, a point of `ℚ^k`. Each coordinate is updated
by `P i / Q i`, and every denominator `Q i` is nonzero at every state, so the
recurrence is defined at every step. The conclusion is a single recursion
of depth `M` for the coordinate `i0`: its value at time `n + M` is
`N / D` evaluated at the window of the previous `M` values, and the
denominator `D` is nonzero at every window.
-/

example (k : ℕ) (P Q : Fin k → MvPolynomial (Fin k) ℚ) (x : ℕ → Fin k → ℚ)
    (hQ : ∀ n i, MvPolynomial.eval (x n) (Q i) ≠ 0)
    (hx : ∀ n i, x (n + 1) i = MvPolynomial.eval (x n) (P i) / MvPolynomial.eval (x n) (Q i))
    (i0 : Fin k) :
    ∃ M : ℕ, ∃ N D : MvPolynomial (Fin M) ℚ, ∀ n : ℕ,
      MvPolynomial.eval (fun i : Fin M => x (n + i) i0) D ≠ 0 ∧
      x (n + M) i0 = MvPolynomial.eval (fun i : Fin M => x (n + i) i0) N /
        MvPolynomial.eval (fun i : Fin M => x (n + i) i0) D := by
  obtain ⟨M, N, D, h⟩ := Ratrec.cdmp_conjecture1 k P Q x hQ hx i0
  exact ⟨M, N, D, fun n => ⟨(h n).1, by rw [eq_div_iff (h n).1]; exact (h n).2⟩⟩

/-- info: 'Ratrec.cdmp_conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ratrec.cdmp_conjecture1

/-- info: 'Ratrec.cdmp_conjecture1_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ratrec.cdmp_conjecture1_headline

/-- info: 'Ratrec.lemmaA_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ratrec.lemmaA_orbit

/-- info: 'lemmaA_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemmaA_core
