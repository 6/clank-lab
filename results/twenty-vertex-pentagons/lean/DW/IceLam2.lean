import DW.IceLam

open PowerSeries

namespace DW.IceP

variable {F : ℕ → ℚ⟦X⟧}

theorem ent_succ (b a r : ℕ) : ent F (b + 1) a (r + 1) = ent F b a r := by
  rw [ent, pow_succ', mul_assoc, coeff_succ_X_mul, ent]

/-- Division by all the `s j`, read backwards. -/
theorem Lam_shift (n : ℕ) (p : P) : Lam F 0 n p = Lam F 1 n (p * ∏ j ∈ Finset.range n, s j) := by
  have e : ∏ j ∈ Finset.range n, s j =
      MvPolynomial.monomial (∑ j ∈ Finset.range n, Finsupp.single (j, false) 1) (1 : ℚ) := by
    rw [MvPolynomial.monomial_sum_one]; rfl
  suffices h : Lam F 0 n p = (Lam F 1 n ∘ₗ LinearMap.mulRight ℚ (∏ j ∈ Finset.range n, s j)) p by
    simpa using h
  refine lin_ext (fun m => ?_) p
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [e, MvPolynomial.monomial_mul_monomial, mul_one, Lam_mono, Lam_mono]
  congr 1
  ext r j
  simp [Finsupp.single_apply, ent_succ]

/-- Exchange slots `i` and `i + 1`. -/
noncomputable def sg (i : ℕ) : P →ₐ[ℚ] P :=
  MvPolynomial.rename (Equiv.prodCongr (Equiv.swap i (i + 1)) (Equiv.refl Bool))

theorem Lam_swap (c n i : ℕ) (hi : i + 1 < n) (p : P) : Lam F c n (sg i p) = - Lam F c n p := by
  suffices h : (Lam F c n ∘ₗ (sg i).toLinearMap) p = (- Lam F c n) p by simpa using h
  refine lin_ext (fun m => ?_) p
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.neg_apply]
  rw [sg, MvPolynomial.rename_monomial, Lam_mono, Lam_mono]
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have h := Matrix.det_permute' (Equiv.swap a b) (Matrix.of fun r j : Fin n =>
      ent F (m ((j : ℕ), false)) (m ((j : ℕ), true)) (r + c))
  rw [Equiv.Perm.sign_swap hab] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  rw [← h]
  congr 1
  ext r j
  have hs : ((Equiv.swap a b j : Fin n) : ℕ) = Equiv.swap i (i + 1) (j : ℕ) := by
    simp only [Equiv.swap_apply_def, a, b, Fin.ext_iff]
    split_ifs <;> rfl
  have hm : ∀ (v : ℕ) (d : Bool), Finsupp.mapDomain
      (Equiv.prodCongr (Equiv.swap i (i + 1)) (Equiv.refl Bool)) m (v, d) =
      m (Equiv.swap i (i + 1) v, d) := fun v d => by
    rw [Finsupp.mapDomain_equiv_apply]; rfl
  simp only [Matrix.of_apply, Matrix.submatrix_apply, hm, id, hs]

/-- Put `z j = 0`. -/
noncomputable def ps (j : ℕ) : P →ₐ[ℚ] P :=
  MvPolynomial.aeval fun v => if v = (j, true) then 0 else MvPolynomial.X v

theorem ps_mono (j : ℕ) (m : ℕ × Bool →₀ ℕ) : ps j (MvPolynomial.monomial m 1) =
    if m (j, true) = 0 then MvPolynomial.monomial m 1 else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp [MvPolynomial.monomial_zero']
  | add f g hf hg =>
    rw [← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul_monomial, map_mul, hf, hg]
    by_cases h1 : f (j, true) = 0 <;> by_cases h2 : g (j, true) = 0 <;> simp [h1, h2]
  | single v e =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ps, MvPolynomial.aeval_X]
    by_cases h : v = (j, true)
    · subst h; rcases e with _ | e <;> simp
    · simp [h]

theorem Lam_ps (hF : Mom F) (c n j : ℕ) (hj : j < n) (p : P) : Lam F c n (ps j p) = 0 := by
  suffices h : (Lam F c n ∘ₗ (ps j).toLinearMap) p = (0 : P →ₗ[ℚ] ℚ) p by simpa using h
  refine lin_ext (fun m => ?_) p
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
  rw [ps_mono]
  split_ifs with h
  · rw [Lam_mono]
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨j, hj⟩ fun r => ?_
    simp [h, ent, hF.zero]
  · simp

/-- Put `s i = 0`, `z i = 1` and close up the slots. -/
noncomputable def ph (i : ℕ) : P →ₐ[ℚ] P :=
  MvPolynomial.aeval fun v => if v.1 < i then MvPolynomial.X v else
    if v.1 = i then (if v.2 then 1 else 0) else MvPolynomial.X (v.1 - 1, v.2)

def gap (i : ℕ) (v : ℕ × Bool) : ℕ × Bool := (if v.1 < i then v.1 else v.1 + 1, v.2)

theorem gap_inj (i : ℕ) : Function.Injective (gap i) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [gap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext ?_ h2
  simp only
  split_ifs at h1 <;> omega

theorem ph_mono (i : ℕ) (m : ℕ × Bool →₀ ℕ) : ph i (MvPolynomial.monomial m 1) =
    if m (i, false) = 0 then
      MvPolynomial.monomial (m.comapDomain (gap i) (gap_inj i).injOn) 1 else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp [MvPolynomial.monomial_zero']
  | add f g hf hg =>
    rw [← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul_monomial, map_mul, hf, hg,
      Finsupp.comapDomain_add_of_injective (gap_inj i)]
    by_cases h1 : f (i, false) = 0 <;> by_cases h2 : g (i, false) = 0 <;> simp [h1, h2]
  | single v e =>
    obtain ⟨j, b⟩ := v
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ph, MvPolynomial.aeval_X]
    by_cases h : j = i
    · subst h
      have h0 : (Finsupp.single (j, b) e).comapDomain (gap j) (gap_inj j).injOn = 0 := by
        ext ⟨l, d⟩
        simp only [Finsupp.comapDomain_apply, gap, Finsupp.single_apply, Prod.mk.injEq,
          Finsupp.zero_apply, ite_eq_right_iff, and_imp]
        intro h; split_ifs at h <;> omega
      rw [h0]
      cases b
      · rcases e with _ | e <;> simp
      · simp
    · have h0 : (Finsupp.single (j, b) e).comapDomain (gap i) (gap_inj i).injOn =
          Finsupp.single (if j < i then j else j - 1, b) e := by
        have : (j, b) = gap i (if j < i then j else j - 1, b) := by
          simp only [gap, Prod.mk.injEq, and_true]
          split_ifs <;> omega
        rw [this, Finsupp.comapDomain_single]
      rw [h0]
      simp only [h, Finsupp.single_apply, Prod.mk.injEq, false_and, ite_false, ite_true,
        ← MvPolynomial.X_pow_eq_monomial]
      split_ifs <;> rfl

/-- Expansion along the row of coefficients of degree zero. -/
theorem Lam_expand (hF : Mom F) (n : ℕ) (p : P) : Lam F 0 (n + 1) p =
    ∑ i ∈ Finset.range (n + 1), (-1) ^ i * (Lam F 1 n (ph i p) - Lam F 1 n (ph i (ps i p))) := by
  suffices h : Lam F 0 (n + 1) p = (∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i •
      (Lam F 1 n ∘ₗ (ph i).toLinearMap - Lam F 1 n ∘ₗ (ph i).toLinearMap ∘ₗ (ps i).toLinearMap)) p by
    simpa [LinearMap.sum_apply] using h
  refine lin_ext (fun m => ?_) p
  rw [Lam_mono, Matrix.det_succ_row_zero, LinearMap.sum_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, smul_eq_mul, mul_assoc]
  congr 1
  have hs : Lam F 1 n (MvPolynomial.monomial
      (m.comapDomain (gap i) (gap_inj i).injOn) 1) = Matrix.det (((Matrix.of fun r j : Fin (n + 1) =>
      ent F (m ((j : ℕ), false)) (m ((j : ℕ), true)) (r + 0))).submatrix Fin.succ i.succAbove) := by
    rw [Lam_mono]
    congr 1
    ext r j
    have : ((i.succAbove j : Fin (n + 1)) : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> rfl
    simp [gap, this]
  have h0 : ent F (m ((i : ℕ), false)) (m ((i : ℕ), true)) 0 =
      if m ((i : ℕ), false) = 0 then (if m ((i : ℕ), true) = 0 then 0 else 1) else 0 := by
    rw [ent]
    split_ifs with h1 h2
    · simp [h1, hF.coeff, h2]
    · simp [h1, hF.coeff, h2]
    · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [← hs]
  simp only [Matrix.of_apply, Fin.val_zero, Nat.zero_add]
  rw [h0, ps_mono]
  by_cases h1 : m ((i : ℕ), false) = 0 <;> by_cases h2 : m ((i : ℕ), true) = 0 <;>
    simp [h1, h2, ph_mono]

/-- Values on separated products. -/
theorem Lam_prod (c n : ℕ) (b a : ℕ → ℕ) :
    Lam F c n (∏ j ∈ Finset.range n, (s j ^ b j * z j ^ a j)) =
      Matrix.det (Matrix.of fun r j : Fin n => ent F (b j) (a j) (r + c)) := by
  have e : ∏ j ∈ Finset.range n, (s j ^ b j * z j ^ a j) = MvPolynomial.monomial
      (∑ j ∈ Finset.range n, (Finsupp.single (j, false) (b j) + Finsupp.single (j, true) (a j)))
      (1 : ℚ) := by
    rw [MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial]
  rw [e, Lam_mono]
  congr 1
  ext r j
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- `z i ↦ z i ^ 2`. -/
noncomputable def ta (n : ℕ) : MvPolynomial (Fin n × Bool) ℚ →ₐ[ℚ] P :=
  MvPolynomial.aeval fun v => if v.2 then z v.1 ^ 2 else s v.1

theorem L_eq (G : ℕ → ℚ⟦X⟧) (n k : ℕ) (hG : ∀ m, G m = F (2 * m + k + 1))
    (q : MvPolynomial (Fin n × Bool) ℚ) :
    L n G q = Lam F 0 n ((∏ j ∈ Finset.range n, z j ^ (k + 1)) * ta n q) := by
  suffices h : L n G q = (Lam F 0 n ∘ₗ LinearMap.mulLeft ℚ (∏ j ∈ Finset.range n, z j ^ (k + 1)) ∘ₗ
      (ta n).toLinearMap) q by simpa using h
  have hh : L n G = (Lam F 0 n ∘ₗ LinearMap.mulLeft ℚ (∏ j ∈ Finset.range n, z j ^ (k + 1)) ∘ₗ
      (ta n).toLinearMap) := by
    refine (MvPolynomial.basisMonomials (Fin n × Bool) ℚ).ext fun m => ?_
    rw [L, Module.Basis.constr_basis]
    simp only [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply]
    let b : ℕ → ℕ := fun j => if h : j < n then m (⟨j, h⟩, false) else 0
    let a : ℕ → ℕ := fun j => if h : j < n then 2 * m (⟨j, h⟩, true) + k + 1 else 0
    have e : (∏ j ∈ Finset.range n, z j ^ (k + 1)) * ta n (MvPolynomial.monomial m 1) =
        ∏ j ∈ Finset.range n, (s j ^ b j * z j ^ a j) := by
      rw [ta, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
        Finset.prod_range, Finset.prod_range, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, a, b, j.2, dite_true]
      ring
    rw [e, Lam_prod]
    congr 1
    ext r j
    simp [ent, a, b, hG]
  rw [hh]

end DW.IceP
