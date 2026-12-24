import LimitCycles.Functions

/-! The cubic system, the quintic curve and the cofactor, as polynomials. -/

open MvPolynomial

namespace AlgebraicLimitCycles

noncomputable def fP : MvPolynomial (Fin 2) ℝ :=
  X 1 ^ 3 + X 0 * (X 0 ^ 2 - 1) * X 1 ^ 2 +
    (X 0 ^ 2 - 1) ^ 2 * (C (17 / 20000) * (C 3 * X 0 + 1) + C (1 / 10) * X 1)

noncomputable def pP : MvPolynomial (Fin 2) ℝ :=
  -(X 0 * X 1 ^ 2) - (X 0 ^ 2 - 1) * (C (51 / 20000) * (C 3 * X 0 + 1) + C (1 / 5) * X 1)

noncomputable def qP : MvPolynomial (Fin 2) ℝ :=
  -(C 3 * X 1 ^ 3) + C 2 * X 0 * X 1 ^ 2 +
    (X 0 ^ 2 - 1) * (C (17 / 10000) * (C 3 * X 0 + 1) + C (1 / 5) * X 1) -
    C 4 * X 0 * X 1 * (C (17 / 20000) * (C 3 * X 0 + 1) + C (1 / 10) * X 1) -
    C (51 / 20000) * (X 0 ^ 2 - 1) * X 1

noncomputable def kP : MvPolynomial (Fin 2) ℝ :=
  C (647 / 4000) * X 0 ^ 2 + C (14 / 5) * X 0 * X 1 - C (51 / 5000) * X 0 - C 9 * X 1 ^ 2 -
    C (3847 / 20000)

theorem eval_fP (x y : ℝ) : eval ![x, y] fP = fR x y := by
  simp only [fP, fR, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_sub,
    map_pow, map_one, eval_X, eval_C]
  ring
theorem eval_pP (x y : ℝ) : eval ![x, y] pP = pR x y := by
  simp only [pP, pR, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_sub, map_neg,
    map_pow, map_one, eval_X, eval_C]
  ring
theorem eval_qP (x y : ℝ) : eval ![x, y] qP = qR x y := by
  simp only [qP, qR, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_sub, map_neg,
    map_pow, map_one, eval_X, eval_C]
  ring
theorem eval_kP (x y : ℝ) : eval ![x, y] kP = kR x y := by
  simp [kP, kR]

/-- The derivative of a polynomial function of two variables. -/
theorem hasFDerivAt_eval (F : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => eval ![p.1, p.2] F)
      (eval ![p.1, p.2] (pderiv 0 F) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        eval ![p.1, p.2] (pderiv 1 F) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a p
  | add F G hF hG =>
    have h := hF.add hG
    simp only [map_add]
    refine h.congr_fderiv ?_
    ext <;> simp
  | mul_X F i hF =>
    have hi : HasFDerivAt (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) i)
        (eval ![p.1, p.2] (pderiv 0 (X i : MvPolynomial (Fin 2) ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        eval ![p.1, p.2] (pderiv 1 (X i : MvPolynomial (Fin 2) ℝ)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      fin_cases i
      · refine (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).congr_fderiv ?_
        ext <;> simp [pderiv_X]
      · refine (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).congr_fderiv ?_
        ext <;> simp [pderiv_X]
    have h := hF.mul hi
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    ext <;> simp [Derivation.leibniz, mul_comm]

theorem fderiv_eval (F : MvPolynomial (Fin 2) ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => eval ![p.1, p.2] F) p w =
      eval ![p.1, p.2] (pderiv 0 F) * w.1 + eval ![p.1, p.2] (pderiv 1 F) * w.2 := by
  rw [(hasFDerivAt_eval F p).fderiv]; simp

theorem contDiff_eval (F : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => eval ![p.1, p.2] F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add F G hF hG => simpa using hF.add hG
  | mul_X F i hF =>
    simp only [map_mul, eval_X]
    refine hF.mul ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd

/-- The curve is invariant: `P f_x + Q f_y = K f`. -/
theorem invariant : pP * pderiv 0 fP + qP * pderiv 1 fP = kP * fP := by
  apply MvPolynomial.funext
  intro p
  have e : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [e]
  simp [fP, pP, qP, kP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem fx_eq (x y : ℝ) : eval ![x, y] (pderiv 0 fP) = (3 * x ^ 2 - 1) * y ^ 2 +
    4 * x * (x ^ 2 - 1) * (17 / 20000 * (3 * x + 1) + y / 10) + 51 / 20000 * (x ^ 2 - 1) ^ 2 := by
  simp [fP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem fy_eq (x y : ℝ) : eval ![x, y] (pderiv 1 fP) = 3 * y ^ 2 + 2 * x * (x ^ 2 - 1) * y +
    (x ^ 2 - 1) ^ 2 / 10 := by
  simp [fP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem div_eq (x y : ℝ) : eval ![x, y] (pderiv 0 pP + pderiv 1 qP) =
    1643 / 10000 * x ^ 2 + 14 / 5 * x * y - 17 / 2000 * x - 10 * y ^ 2 - 949 / 5000 := by
  simp [pP, qP, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

/-! ### Irreducibility -/

/-- No polynomial in `x` solves the cubic equation in `y`: at `x = 1` it would vanish to first
order, and then the equation divided by `(x-1)²` gives `4 · 17/5000 = 0`. -/
theorem no_root (r : Polynomial ℝ) : r ^ 3 + Polynomial.X * (Polynomial.X ^ 2 - 1) * r ^ 2 +
    (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.C (17 / 20000) * (3 * Polynomial.X + 1) + Polynomial.C (1 / 10) * r) ≠ 0 := by
  intro h
  have h1 : r.eval 1 = 0 := by
    have := congrArg (Polynomial.eval 1) h
    simpa using this
  obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h1
  have e : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 * ((Polynomial.X - Polynomial.C (1 : ℝ)) * s ^ 3 +
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (1 : ℝ)) * s ^ 2 +
      (Polynomial.X + 1) ^ 2 * (Polynomial.C (17 / 20000) * (3 * Polynomial.X + 1) +
        Polynomial.C (1 / 10) * ((Polynomial.X - Polynomial.C (1 : ℝ)) * s))) = 0 := by
    rw [← h]; simp only [Polynomial.C_1]; ring
  have e2 := (mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
  have := congrArg (Polynomial.eval 1) e2
  norm_num at this

/-- Read a polynomial in `x, y` as a polynomial in `y` over polynomials in `x`. -/
noncomputable def toY : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 1) ℝ) :=
  (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℝ 1)

theorem toY_X0 : toY (X 0) = Polynomial.C (X 0) := by
  have : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [toY, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
  rw [this, finSuccEquiv_X_succ]

theorem toY_X1 : toY (X 1) = Polynomial.X := by
  simp only [toY, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_right]
  exact finSuccEquiv_X_zero

theorem toY_C (a : ℝ) : toY (C a) = Polynomial.C (C a) := by
  have := toY.commutes a
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using this

theorem irreducible_fP : Irreducible fP := by
  rw [← MulEquiv.irreducible_iff toY]
  let q : MvPolynomial (Fin 1) ℝ := X 0 ^ 2 - 1
  let h : MvPolynomial (Fin 1) ℝ := C (17 / 20000) * (C 3 * X 0 + 1)
  have e : toY fP = Polynomial.X ^ 3 + Polynomial.C (X 0 * q) * Polynomial.X ^ 2 +
      Polynomial.C (q ^ 2 * C (1 / 10)) * Polynomial.X + Polynomial.C (q ^ 2 * h) := by
    simp only [fP, q, h, map_add, map_mul, map_sub, map_pow, map_one, toY_X0, toY_X1,
      toY_C]
    ring
  have hdeg : (toY fP).natDegree = 3 := by rw [e]; compute_degree!
  have hmonic : (toY fP).Monic := by rw [e]; monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hr0 := (Polynomial.mem_roots'.1 hr).2
  rw [Polynomial.IsRoot.def, e] at hr0
  have := congrArg (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))) hr0
  refine no_root (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)) r) ?_
  rw [← map_zero (aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))), ← hr0]
  have c3 : (Polynomial.C (3 : ℝ)) = 3 := map_ofNat _ 3
  simp [q, h]
  rw [c3]
  ring

/-! ### Degrees -/

theorem natDegree_restrict (F : MvPolynomial (Fin 2) ℝ) (a b : Polynomial ℝ)
    (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    (aeval ![a, b] F).natDegree ≤ F.totalDegree := by
  have := aeval_natDegree_le (m := F.totalDegree) (n := 1) F le_rfl ![a, b]
    (fun i => by fin_cases i <;> simpa)
  simpa using this

theorem totalDegree_linear (a b : ℝ) (i j : Fin 2) :
    (C a * (C 3 * X i + 1) + C b * X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have : (C 3 * X i + 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
    simpa using this
  · refine (totalDegree_mul _ _).trans ?_
    simp

theorem totalDegree_q : (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) ?_) <;> simp

theorem totalDegree_pP_le : pP.totalDegree ≤ 3 := by
  unfold pP
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_neg]
    refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (X 1 : MvPolynomial (Fin 2) ℝ) 2
    simp only [totalDegree_X] at this ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_q
    have h2 := totalDegree_linear (51 / 20000) (1 / 5) 0 1
    omega

theorem totalDegree_monomials (a : ℝ) (m n : ℕ) :
    (C a * X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) ℝ).totalDegree ≤ m + n := by
  have h1 := totalDegree_mul (C a * X 0 ^ m) (X 1 ^ n : MvPolynomial (Fin 2) ℝ)
  have h2 := totalDegree_mul (C a) (X 0 ^ m : MvPolynomial (Fin 2) ℝ)
  have h3 := totalDegree_pow (X 0 : MvPolynomial (Fin 2) ℝ) m
  have h4 := totalDegree_pow (X 1 : MvPolynomial (Fin 2) ℝ) n
  simp only [totalDegree_X, totalDegree_C, mul_one] at h2 h3 h4
  omega

theorem totalDegree_qP_le : qP.totalDegree ≤ 3 := by
  unfold qP
  have h1 := totalDegree_q
  have h2 := totalDegree_linear (17 / 10000) (1 / 5) 0 1
  have h3 := totalDegree_linear (17 / 20000) (1 / 10) 0 1
  have h4 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X _
  have e1 : (C 3 * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by
    simpa using totalDegree_monomials 3 0 3
  have e2 : (C 2 * X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by
    simpa using totalDegree_monomials 2 1 2
  have e3 : (C 4 * X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    simpa using totalDegree_monomials 4 1 1
  have e4 := totalDegree_mul (C (51 / 20000)) (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)
  rw [totalDegree_C] at e4
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ e2)) ?_)) ?_)) ?_)
  · rw [totalDegree_neg]; exact e1
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)

theorem three_le_totalDegree_qP : 3 ≤ qP.totalDegree := by
  have h := natDegree_restrict qP 0 Polynomial.X (by simp) (by simp)
  have e : aeval ![(0 : Polynomial ℝ), Polynomial.X] qP =
      Polynomial.C (-3) * Polynomial.X ^ 3 + Polynomial.C (-1 / 5 + 51 / 20000) * Polynomial.X +
        Polynomial.C (-17 / 10000) := by
    apply Polynomial.funext
    intro t
    simp [qP]
    ring
  rw [e] at h
  have : (Polynomial.C (-3 : ℝ) * Polynomial.X ^ 3 +
      Polynomial.C (-1 / 5 + 51 / 20000) * Polynomial.X +
        Polynomial.C (-17 / 10000)).natDegree = 3 := by compute_degree!
  omega

/-- The system has degree three. -/
theorem degree_eq : max pP.totalDegree qP.totalDegree = 3 :=
  le_antisymm (max_le totalDegree_pP_le totalDegree_qP_le)
    (three_le_totalDegree_qP.trans (le_max_right _ _))

/-- The curve has degree five. -/
theorem totalDegree_fP : fP.totalDegree = 5 := by
  have h1 := totalDegree_q
  have h3 := totalDegree_linear (17 / 20000) (1 / 10) 0 1
  have h4 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X _
  have h5 : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X _
  have p1 := totalDegree_pow (X 1 : MvPolynomial (Fin 2) ℝ) 3
  have p2 := totalDegree_pow (X 1 : MvPolynomial (Fin 2) ℝ) 2
  have p3 := totalDegree_pow (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) 2
  have m1 := totalDegree_mul (X 0) (X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)
  refine le_antisymm ?_ ?_
  · unfold fP
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · omega
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by omega)
  · have h := natDegree_restrict fP Polynomial.X 0 (by simp) (by simp)
    have e : aeval ![Polynomial.X, (0 : Polynomial ℝ)] fP =
        Polynomial.C (51 / 20000) * Polynomial.X ^ 5 + Polynomial.C (17 / 20000) * Polynomial.X ^ 4 +
        Polynomial.C (-51 / 10000) * Polynomial.X ^ 3 +
        Polynomial.C (-17 / 10000) * Polynomial.X ^ 2 + Polynomial.C (51 / 20000) * Polynomial.X +
        Polynomial.C (17 / 20000) := by
      apply Polynomial.funext
      intro t
      simp [fP]
      ring
    rw [e] at h
    have : (Polynomial.C (51 / 20000 : ℝ) * Polynomial.X ^ 5 +
        Polynomial.C (17 / 20000) * Polynomial.X ^ 4 +
        Polynomial.C (-51 / 10000) * Polynomial.X ^ 3 +
        Polynomial.C (-17 / 10000) * Polynomial.X ^ 2 + Polynomial.C (51 / 20000) * Polynomial.X +
        Polynomial.C (17 / 20000)).natDegree = 5 := by compute_degree!
    omega

end AlgebraicLimitCycles
