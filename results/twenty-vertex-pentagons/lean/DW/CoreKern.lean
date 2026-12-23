import DW.CoreDet

/-! Changing `F 0` by `t X^n` changes `L (n+1) F (kern (n+1))` by `t` times the value of the
smaller functional, with `F` shifted by one, on the smaller kernel. -/

open Finset PowerSeries

namespace DW

theorem L_monomial (n : ℕ) (F : ℕ → ℚ⟦X⟧) (m : Fin n × Bool →₀ ℕ) :
    L n F (MvPolynomial.monomial m 1) =
      cdet n (fun j => X ^ m (j, false) * F (m (j, true))) := by
  have := (MvPolynomial.basisMonomials (Fin n × Bool) ℚ).constr_basis ℚ (fun m =>
    Matrix.det (Matrix.of fun r j : Fin n =>
      coeff (r : ℕ) (X ^ m (j, false) * F (m (j, true))))) m
  rw [MvPolynomial.coe_basisMonomials] at this
  exact this

/-- Slot `j` occurs in every monomial. -/
def Uses {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n × Bool) ℚ) : Prop :=
  p ∈ Ideal.span ((MvPolynomial.X : _ → MvPolynomial (Fin n × Bool) ℚ) '' {(j, true), (j, false)})

theorem Uses.exists {n : ℕ} {j : Fin n} {p : MvPolynomial (Fin n × Bool) ℚ} (h : Uses j p)
    {m : Fin n × Bool →₀ ℕ} (hm : m ∈ p.support) : ∃ b, m (j, b) ≠ 0 := by
  obtain ⟨i, hi, h⟩ := MvPolynomial.mem_ideal_span_X_image.mp h m hm
  rcases hi with rfl | rfl
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem uses_X {n : ℕ} (j : Fin n) (b : Bool) : Uses j (MvPolynomial.X (j, b)) := by
  apply Ideal.subset_span
  cases b
  · exact ⟨_, Or.inr rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩

/-- A linear map vanishing on the monomials of `p` vanishes on `p`. -/
theorem map_eq_zero_of_support {σ : Type} (f : MvPolynomial σ ℚ →ₗ[ℚ] ℚ) (p : MvPolynomial σ ℚ)
    (h : ∀ m ∈ p.support, f (MvPolynomial.monomial m 1) = 0) : f p = 0 := by
  rw [p.as_sum, map_sum]
  refine sum_eq_zero fun m hm => ?_
  have : MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, h m hm, smul_zero]

/-- What is used about the changed sequence. -/
structure Bump (n : ℕ) (t : ℚ) (F G : ℕ → ℚ⟦X⟧) : Prop where
  zero : ∀ r ≤ n, coeff r (G 0) = coeff r (F 0) + if r = n then t else 0
  succ : ∀ a, ∀ r ≤ n, coeff r (G (a + 1)) = coeff r (F (a + 1))

theorem Bump.eq_of_ne {n : ℕ} {t : ℚ} {F G : ℕ → ℚ⟦X⟧} (h : Bump n t F G) (a b r : ℕ)
    (hr : r ≤ n) (hab : a ≠ 0 ∨ b ≠ 0) : coeff r (X ^ b * G a) = coeff r (X ^ b * F a) := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hb
  · cases a with
    | succ a => exact h.succ a _ (by omega)
    | zero =>
      rw [h.zero _ (by omega), ite_eq_right (by omega), add_zero]
  · rfl

/-- The change on a polynomial all of whose monomials use every slot. -/
theorem L_bump_uses {n : ℕ} {t : ℚ} {F G : ℕ → ℚ⟦X⟧} (h : Bump n t F G)
    (p : MvPolynomial (Fin (n + 1) × Bool) ℚ) (hp : ∀ j, Uses j p) :
    L (n + 1) G p = L (n + 1) F p := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  refine map_eq_zero_of_support _ _ fun m hm => ?_
  rw [LinearMap.sub_apply, L_monomial, L_monomial, sub_eq_zero]
  unfold cdet
  congr 1
  ext r j
  simp only [Matrix.of_apply]
  refine h.eq_of_ne _ _ _ (Nat.lt_succ_iff.mp r.2) ?_
  obtain ⟨b, hb⟩ := (hp j).exists hm
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- `∏ i<n, z i` times a polynomial in the first `n` slots. -/
noncomputable def lift (n : ℕ) :
    MvPolynomial (Fin n × Bool) ℚ →ₗ[ℚ] MvPolynomial (Fin (n + 1) × Bool) ℚ :=
  (LinearMap.mulLeft ℚ (∏ i : Fin n, MvPolynomial.X (i.castSucc, true))).comp
    (MvPolynomial.rename (Prod.map Fin.castSucc id)).toLinearMap

theorem lift_apply (n : ℕ) (q : MvPolynomial (Fin n × Bool) ℚ) :
    lift n q = (∏ i : Fin n, MvPolynomial.X (i.castSucc, true))
      * MvPolynomial.rename (Prod.map Fin.castSucc id) q := rfl

theorem cs_inj (n : ℕ) : Function.Injective
    (Prod.map Fin.castSucc id : Fin n × Bool → Fin (n + 1) × Bool) :=
  (Fin.castSucc_injective n).prodMap Function.injective_id

theorem lift_monomial (n : ℕ) (m : Fin n × Bool →₀ ℕ) :
    lift n (MvPolynomial.monomial m 1) = MvPolynomial.monomial
      ((∑ i : Fin n, Finsupp.single (i.castSucc, true) 1)
        + m.mapDomain (Prod.map Fin.castSucc id)) 1 := by
  rw [lift_apply, MvPolynomial.rename_monomial]
  have : (∏ i : Fin n, MvPolynomial.X (R := ℚ) (i.castSucc, true) :
      MvPolynomial (Fin (n + 1) × Bool) ℚ)
      = MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (i.castSucc, true) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]; rfl
  rw [this, MvPolynomial.monomial_mul_monomial, one_mul]

theorem L_bump_lift {n : ℕ} {t : ℚ} {F G : ℕ → ℚ⟦X⟧} (h : Bump n t F G)
    (q : MvPolynomial (Fin n × Bool) ℚ) :
    L (n + 1) G (lift n q) = L (n + 1) F (lift n q) + t * L n (fun m => F (m + 1)) q := by
  have key : (L (n + 1) G - L (n + 1) F).comp (lift n) - t • L n (fun m => F (m + 1)) = 0 := by
    refine LinearMap.ext fun q => map_eq_zero_of_support _ _ fun m _ => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [lift_monomial, L_monomial, L_monomial, L_monomial]
    set M := (∑ i : Fin n, Finsupp.single ((i.castSucc, true) : Fin (n + 1) × Bool) 1)
        + m.mapDomain (Prod.map Fin.castSucc id) with hM
    have hl : ∀ b, M (Fin.last n, b) = 0 := by
      intro b
      rw [hM, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.mapDomain_of_notMem_range]
      · rw [add_zero]
        refine sum_eq_zero fun i _ => ?_
        rw [Finsupp.single_apply, ite_eq_right]
        intro h; exact (Fin.castSucc_ne_last i) (congrArg Prod.fst h)
      · rintro ⟨⟨i, b'⟩, h⟩
        exact (Fin.castSucc_ne_last i) (congrArg Prod.fst h)
    have hc : ∀ (i : Fin n) b, M (i.castSucc, b) = (if b then 1 else 0) + m (i, b) := by
      intro i b
      rw [hM, Finsupp.add_apply, Finsupp.finsetSum_apply]
      congr 1
      · cases b <;> simp [Finsupp.single_apply]
      · exact Finsupp.mapDomain_apply_of_injective (cs_inj n) m (i, b)
    have hd := det_last_add n
      (Matrix.of fun r j : Fin (n + 1) => coeff (r : ℕ) (X ^ M (j, false) * F (M (j, true))))
      (Matrix.of fun r j : Fin (n + 1) => coeff (r : ℕ) (X ^ M (j, false) * G (M (j, true)))) t ?_
    · unfold cdet
      rw [hd, add_sub_cancel_left, sub_eq_zero]
      congr 2
      ext r j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hc, Fin.val_castSucc]
      simp [add_comm]
    · intro r j
      simp only [Matrix.of_apply]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hl, hl, pow_zero, one_mul, one_mul, h.zero _ (Nat.lt_succ_iff.mp r.2)]
        congr 1
        simp [Fin.ext_iff]
      · rw [ite_eq_right (fun h => Fin.castSucc_ne_last j h.2), add_zero]
        refine h.eq_of_ne _ _ _ (Nat.lt_succ_iff.mp r.2) (Or.inl ?_)
        rw [hc]; simp
  have := LinearMap.congr_fun key q
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at this
  linarith

theorem kern_succ (n : ℕ) : kern (n + 1) =
    (∏ i : Fin n, (MvPolynomial.X (i.castSucc, true)
      + MvPolynomial.X (i.castSucc, false) * MvPolynomial.X (Fin.last n, false)))
      * MvPolynomial.rename (Prod.map Fin.castSucc id) (kern n) := by
  simp only [kern, kernR]
  rw [Fin.prod_univ_castSucc]
  have h0 : Finset.Ioi (Fin.last n) = ∅ := by ext x; simp [Fin.le_last]
  have h1 : ∀ i : Fin n, Finset.Ioi i.castSucc
      = insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    intro i; ext x
    refine Fin.lastCases ?_ (fun x => ?_) x
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.le_last]
  rw [h0, prod_empty, mul_one, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [h1, prod_insert (by simp), prod_map, map_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp

theorem prod_sub_mem {R ι : Type*} [CommRing R] (I : Ideal R) (s : Finset ι) (f g : ι → R)
    (h : ∀ i ∈ s, f i - g i ∈ I) : ∏ i ∈ s, f i - ∏ i ∈ s, g i ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  exact prod_congr rfl fun i hi => Ideal.Quotient.eq.mpr (h i hi)

theorem uses_diff (n : ℕ) (j : Fin (n + 1)) : Uses j (kern (n + 1) - lift n (kern n)) := by
  rw [kern_succ, lift_apply, ← sub_mul]
  refine Ideal.mul_mem_right _ _ ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine prod_sub_mem _ _ _ _ fun i _ => ?_
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (uses_X _ _)
  · refine Ideal.sub_mem _ ?_ ?_
    · refine Ideal.mem_of_dvd _ (dvd_prod_of_mem _ (mem_univ j)) ?_
      exact Ideal.add_mem _ (uses_X _ _) (Ideal.mul_mem_right _ _ (uses_X _ _))
    · exact Ideal.mem_of_dvd _ (dvd_prod_of_mem _ (mem_univ j)) (uses_X _ _)

theorem L_kern_bump {n : ℕ} {t : ℚ} {F G : ℕ → ℚ⟦X⟧} (h : Bump n t F G) :
    L (n + 1) G (kern (n + 1)) = L (n + 1) F (kern (n + 1))
      + t * L n (fun m => F (m + 1)) (kern n) := by
  have h1 := L_bump_uses h _ (uses_diff n)
  have h2 := L_bump_lift h (kern n)
  rw [map_sub, map_sub] at h1
  linarith

theorem tileDet_bump {n : ℕ} {t : ℚ} {F G : ℕ → ℚ⟦X⟧} (h : Bump n t F G) :
    tileDet (n + 1) G = tileDet (n + 1) F + t * tileDet n (fun m => F (m + 1)) := by
  unfold tileDet
  rw [det_last_add n
    (Matrix.of fun r j : Fin (n + 1) =>
      coeff (r : ℕ) (F (n + 1 - 1 - j) * (1 - X ^ (2 * ((j : ℕ) + 1))))) _ t]
  · congr 3
    ext r j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castSucc]
    rw [show n + 1 - 1 - (j : ℕ) = n - 1 - j + 1 by omega]
  · intro r j
    simp only [Matrix.of_apply]
    have hr := Nat.lt_succ_iff.mp r.2
    rw [mul_sub, mul_sub, mul_one, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_mul_X_pow']
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.val_last, ite_eq_right (by omega), ite_eq_right (by omega),
        show n + 1 - 1 - n = 0 by omega, h.zero _ hr]
      simp [Fin.ext_iff]
    · rw [ite_eq_right (t := t) (fun h => Fin.castSucc_ne_last j h.2), add_zero, Fin.val_castSucc,
        show n + 1 - 1 - (j : ℕ) = n - 1 - j + 1 by omega, h.succ _ _ hr]
      split_ifs
      · rw [h.succ _ _ (by omega)]
      · rfl

end DW
