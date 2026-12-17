import Challenge

open scoped BigOperators

namespace Width

/-- Conjugacy of complex matrices by an explicit two-sided inverse pair. -/
def conj {n : ℕ} (A B : Challenge.MatrixN n) :=
  ∃ P Q : Challenge.MatrixN n, P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B

private lemma prod_mat {n : ℕ} (X Y : Challenge.MatrixN n) :
    prod (n := n) (K := ℂ) X Y = X * Y := by
  funext i j
  simp [prod, sum_eq_finset, Matrix.mul_apply]

private lemma scalar_one {n : ℕ} :
    (scalar (n := n) (1 : ℂ) : Mat ℂ n) = (1 : Challenge.MatrixN n) := by
  funext i j
  by_cases h : i = j <;> simp [scalar, diag, h, Matrix.one_apply]

/-- The simultaneous conjugation by the inverse of the last pair. -/
theorem lin_of_zero_sum {n h : ℕ} (D T : Mat ℂ n) (c : Fin h → ℂ)
    (hB : ∃ B : Fin (h+1) → Challenge.MatrixN n,
      (∀ i, conj ((Fin.snoc (α := fun _ => Challenge.MatrixN n)
        (fun i => c i • Matrix.of D) (-Matrix.of T)) i) (B i)) ∧ ∑ i, B i = 0) :
    Lin (Similar D) h T := by
  obtain ⟨B, hc, hs⟩ := hB
  choose P Q hPQ hQP hconj using hc
  have hlast := hconj (Fin.last h)
  have hcast (i : Fin h) := hconj i.castSucc
  simp only [Fin.snoc_last] at hlast
  simp only [Fin.snoc_castSucc] at hcast
  rw [Fin.sum_univ_castSucc] at hs
  -- T = Q_last (∑ B_i) P_last
  have hT : Matrix.of T =
      Q (Fin.last h) * (∑ i : Fin h, B i.castSucc) * P (Fin.last h) := by
    have e : ∑ i : Fin h, B i.castSucc = - B (Fin.last h) := eq_neg_of_add_eq_zero_left hs
    rw [e, ← hlast]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc Matrix.of T = (Q (Fin.last h) * P (Fin.last h)) * Matrix.of T *
          (Q (Fin.last h) * P (Fin.last h)) := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  let A' : Fin h → Mat ℂ n := fun i =>
    (Q (Fin.last h) * P i.castSucc) * Matrix.of D * (Q i.castSucc * P (Fin.last h))
  refine ⟨A', c, ?_, ?_⟩
  · intro i
    refine ⟨Q (Fin.last h) * P i.castSucc, Q i.castSucc * P (Fin.last h), ?_, ?_, ?_⟩
    · refine (prod_mat _ _).trans (Eq.trans ?_ scalar_one.symm)
      calc Q (Fin.last h) * P i.castSucc * (Q i.castSucc * P (Fin.last h))
          = Q (Fin.last h) * (P i.castSucc * Q i.castSucc) * P (Fin.last h) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPQ, Matrix.mul_one, hQP]
    · refine (prod_mat _ _).trans (Eq.trans ?_ scalar_one.symm)
      calc Q i.castSucc * P (Fin.last h) * (Q (Fin.last h) * P i.castSucc)
          = Q i.castSucc * (P (Fin.last h) * Q (Fin.last h)) * P i.castSucc := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPQ, Matrix.mul_one, hQP]
    · refine (prod_mat _ _).trans ?_
      have e : prod (n := n) (K := ℂ) (Q (Fin.last h) * P i.castSucc) D =
          Q (Fin.last h) * P i.castSucc * Matrix.of D := by
        funext i j
        simp [prod, sum_eq_finset, Matrix.mul_apply]
      rw [e]
  · intro i j
    rw [sum_eq_finset]
    have hB' (t : Fin h) : B t.castSucc = c t • (P t.castSucc * Matrix.of D * Q t.castSucc) := by
      rw [← hcast t, Matrix.mul_smul, Matrix.smul_mul]
    have key : Matrix.of T = ∑ t : Fin h, c t • Matrix.of (A' t) := by
      rw [hT, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hB', Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [A', Matrix.mul_assoc]
      rfl
    have := congrFun (congrFun key i) j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this

/-- Nonzero coefficients with zero total trace. -/
theorem exists_coeffs {n h : ℕ} (hh : 2 ≤ h) (D T : Mat ℂ n)
    (htr : tr D = 0 → tr T = 0) :
    ∃ c : Fin h → ℂ, (∀ i, c i ≠ 0) ∧
      ∑ i, ((Fin.snoc (α := fun _ => Challenge.MatrixN n)
        (fun i => c i • Matrix.of D) (-Matrix.of T)) i).trace = 0 := by
  classical
  set d := (Matrix.of D).trace with hd
  set t := (Matrix.of T).trace with ht
  have htr' : d = 0 → t = 0 := by
    have e (A : Mat ℂ n) : tr A = (Matrix.of A).trace := by
      rw [tr, sum_eq_finset]; rfl
    rw [hd, ht, ← e, ← e]
    exact htr
  let s : ℂ := t / d
  let i0 : Fin h := ⟨0, by omega⟩
  let cf (a : ℂ) : Fin h → ℂ := fun i => if i = i0 then s - ((h : ℂ) - 1) * a else a
  have hsum (a : ℂ) : ∑ i, cf a i = s := by
    have : ∀ i, cf a i = a + (if i = i0 then s - ((h : ℂ) - 1) * a - a else 0) := by
      intro i; by_cases hi : i = i0 <;> simp [cf, hi]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, ite_true]
    ring
  have htrace (c : Fin h → ℂ) :
      ∑ i, ((Fin.snoc (α := fun _ => Challenge.MatrixN n)
        (fun i => c i • Matrix.of D) (-Matrix.of T)) i).trace = (∑ i, c i) * d - t := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.trace_smul, Matrix.trace_neg,
      smul_eq_mul, Finset.sum_mul]
    ring
  have hval (a : ℂ) : (∑ i, cf a i) * d - t = 0 := by
    rw [hsum]
    by_cases h0 : d = 0
    · simp [h0, htr' h0]
    · simp only [s]; field_simp; ring
  have hgood : ∃ a : ℂ, a ≠ 0 ∧ s - ((h : ℂ) - 1) * a ≠ 0 := by
    by_cases h1 : s - ((h : ℂ) - 1) * 1 = 0
    · refine ⟨2, two_ne_zero, fun h2 => ?_⟩
      have : ((h : ℂ) - 1) = 0 := by linear_combination h1 - h2
      have : (h : ℂ) = 1 := by linear_combination this
      norm_cast at this
      omega
    · exact ⟨1, one_ne_zero, h1⟩
  obtain ⟨a, ha, ha0⟩ := hgood
  refine ⟨cf a, fun i => ?_, ?_⟩
  · by_cases hi : i = i0 <;> simp [cf, hi, ha, ha0]
  · rw [htrace, hval]

end Width

/-- info: 'Width.lin_of_zero_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.lin_of_zero_sum

/-- info: 'Width.exists_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.exists_coeffs
