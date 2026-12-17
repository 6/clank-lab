import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite

open Polynomial Matrix Finset

namespace TraceChar

variable {L : Type*} [Field L] {n : ℕ}

/-- An explicit polynomial matrix `F` with `charmatrix A * F = A.charpoly • 1`. -/
noncomputable def adjPoly (A : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L[X] :=
  ∑ j ∈ range (n + 1), A.charpoly.coeff j •
    ∑ i ∈ range j, (X : L[X]) ^ i • (A.map C) ^ (j - 1 - i)

lemma charmatrix_eq (A : Matrix (Fin n) (Fin n) L) :
    charmatrix A = (X : L[X]) • (1 : Matrix (Fin n) (Fin n) L[X]) - A.map C := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, one_apply_ne h]

lemma charpoly_natDegree' (A : Matrix (Fin n) (Fin n) L) : A.charpoly.natDegree = n := by
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma charmatrix_mul_adjPoly (A : Matrix (Fin n) (Fin n) L) :
    charmatrix A * adjPoly A = A.charpoly • (1 : Matrix (Fin n) (Fin n) L[X]) := by
  have hcomm : Commute ((X : L[X]) • (1 : Matrix (Fin n) (Fin n) L[X])) (A.map C) :=
    (Commute.one_left _).smul_left _
  have tele : ∀ j, charmatrix A * ∑ i ∈ range j, (X : L[X]) ^ i • (A.map C) ^ (j - 1 - i) =
      (X : L[X]) ^ j • (1 : Matrix (Fin n) (Fin n) L[X]) - (A.map C) ^ j := by
    intro j
    have h := hcomm.mul_geom_sum₂ j
    simp only [smul_pow, one_pow, smul_mul_assoc, one_mul] at h
    rw [charmatrix_eq, h]
  have hCH : ∑ j ∈ range (n + 1), A.charpoly.coeff j • (A.map C) ^ j = 0 := by
    have h1 : (Algebra.ofId L L[X]).mapMatrix A = A.map C := rfl
    have h2 := aeval_algHom_apply ((Algebra.ofId L L[X]).mapMatrix (m := Fin n)) A A.charpoly
    rw [aeval_self_charpoly, map_zero, h1, aeval_eq_sum_range, charpoly_natDegree'] at h2
    exact h2
  have hpoly : ∑ j ∈ range (n + 1), A.charpoly.coeff j • (X : L[X]) ^ j = A.charpoly := by
    conv_rhs => rw [as_sum_range' A.charpoly (n + 1) (by rw [charpoly_natDegree']; omega)]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
  rw [adjPoly, mul_sum]
  simp_rw [mul_smul_comm, tele, smul_sub, sum_sub_distrib, hCH, sub_zero]
  simp_rw [← smul_assoc, ← sum_smul, hpoly]


lemma eval_derivative_charpoly (A : Matrix (Fin n) (Fin n) L) (a : L)
    (ha : A.charpoly.eval a ≠ 0) :
    (derivative A.charpoly).eval a = (trace (adjPoly A)).eval a := by
  set N : Matrix (Fin n) (Fin n) L := a • 1 - A with hNdef
  have hmapN : (charmatrix A).map (eval a) = N := by
    ext i j
    by_cases h : i = j
    · subst h; simp [N]
    · simp [N, h, one_apply_ne h]
  have hN : N.det = A.charpoly.eval a := by
    rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      coe_evalRingHom, hmapN]
  have hNu : IsUnit N.det := by rw [hN]; exact ha.isUnit
  set B := N⁻¹ with hB
  have hNB : N * B = 1 := mul_nonsing_inv N hNu
  have hBN : B * N = 1 := nonsing_inv_mul N hNu
  -- the evaluated adjPoly is `χ(a) • B`
  have hG : (adjPoly A).map (eval a) = A.charpoly.eval a • B := by
    have h := congrArg (fun M => M.map (evalRingHom a)) (charmatrix_mul_adjPoly A)
    simp only [Matrix.map_mul] at h
    have h' : (charmatrix A).map (evalRingHom a) = N := hmapN
    rw [h'] at h
    have h3 : (A.charpoly • (1 : Matrix (Fin n) (Fin n) L[X])).map (evalRingHom a) =
        A.charpoly.eval a • (1 : Matrix (Fin n) (Fin n) L) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [one_apply_ne hij]
    rw [h3] at h
    calc (adjPoly A).map (eval a) = B * (N * (adjPoly A).map (evalRingHom a)) := by
          rw [← Matrix.mul_assoc, hBN, Matrix.one_mul]; rfl
      _ = _ := by rw [h, Matrix.mul_smul, Matrix.mul_one]
  have htr : (trace (adjPoly A)).eval a = A.charpoly.eval a * trace B := by
    rw [← coe_evalRingHom, AddMonoidHom.map_trace, coe_evalRingHom, hG, trace_smul, smul_eq_mul]
  -- Taylor shift
  have hcomp : A.charpoly.comp (X + C a) = C N.det * det (1 + (X : L[X]) • B.map C) := by
    have hm : (charmatrix A).map (compRingHom (X + C a)) =
        N.map C * (1 + (X : L[X]) • B.map C) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul, hNB]
      ext i j
      by_cases h : i = j
      · subst h; simp [N]; ring
      · simp [N, h, one_apply_ne h]
    have : A.charpoly.comp (X + C a) = compRingHom (X + C a) A.charpoly := rfl
    rw [this, Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply, hm, det_mul,
      RingHom.map_det C N]
    rfl
  have hd := congrArg (fun p => (derivative p).eval 0) hcomp
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    eval_comp, eval_add, eval_X, eval_C, zero_add, derivative_C_mul, eval_mul,
    derivative_det_one_add_X_smul] at hd
  rw [hd, htr, hN]


lemma derivative_charpoly_eq [CharZero L] (A : Matrix (Fin n) (Fin n) L) :
    derivative A.charpoly = trace (adjPoly A) := by
  have : Infinite L := CharZero.infinite L
  apply eq_of_infinite_eval_eq
  have hfin := finite_setOfPred_isRoot (charpoly_monic A).ne_zero
  refine Set.Infinite.mono ?_ hfin.infinite_compl
  intro a ha
  exact eval_derivative_charpoly A a ha

lemma trace_adjPoly (A : Matrix (Fin n) (Fin n) L) :
    trace (adjPoly A) = ∑ j ∈ range (n + 1), A.charpoly.coeff j •
      ∑ i ∈ range j, (X : L[X]) ^ i * C (trace (A ^ (j - 1 - i))) := by
  simp only [adjPoly, trace_sum, trace_smul, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.map_pow, AddMonoidHom.map_trace]

lemma coeff_identity [CharZero L] (A : Matrix (Fin n) (Fin n) L) (m : ℕ) :
    A.charpoly.coeff (m + 1) * ((m : L) + 1) = ∑ j ∈ range (n + 1),
      A.charpoly.coeff j * (if m < j then trace (A ^ (j - 1 - m)) else 0) := by
  have h := congrArg (fun p => p.coeff m) (derivative_charpoly_eq A)
  simp only [coeff_derivative, trace_adjPoly, finsetSum_coeff, coeff_smul, smul_eq_mul] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [sum_congr rfl (g := fun i => if m = i then trace (A ^ (j - 1 - i)) else 0)]
  · rw [sum_ite_eq]
    simp only [mem_range]
  · intro i _
    rw [coeff_X_pow_mul', coeff_C]
    split_ifs <;> first | rfl | omega


lemma split_sum (A : Matrix (Fin n) (Fin n) L) (m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n + 1), A.charpoly.coeff j * (if m ≤ j then trace (A ^ (j - m)) else 0) =
      A.charpoly.coeff m * (n : L) + ∑ j ∈ range (n + 1),
        A.charpoly.coeff j * (if m < j then trace (A ^ (j - m)) else 0) := by
  have hsingle : ∑ j ∈ range (n + 1), (if j = m then A.charpoly.coeff j * (n : L) else 0) =
      A.charpoly.coeff m * (n : L) := by
    have hm' : m < n + 1 := by omega
    rw [sum_ite_eq']; simp only [mem_range, hm', ↓reduceIte]
  rw [← hsingle, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = m
  · subst hj; simp [trace_one]
  · simp only [hj, ↓reduceIte, zero_add]
    congr 1
    by_cases hmj : m < j
    · simp only [hmj, hmj.le, ↓reduceIte]
    · have hmj' : ¬ m ≤ j := by omega
      simp only [hmj, hmj', ↓reduceIte]

/-- Newton's identities in the triangular form used for the recursion. -/
lemma newton (A : Matrix (Fin n) (Fin n) L) [CharZero L] (m : ℕ) (hm : m < n) :
    A.charpoly.coeff m * ((m : L) - n) = ∑ j ∈ range (n + 1),
      A.charpoly.coeff j * (if m < j then trace (A ^ (j - m)) else 0) := by
  rcases m with _ | k
  · -- Cayley–Hamilton, traced
    have hCH : ∑ j ∈ range (n + 1), A.charpoly.coeff j * trace (A ^ j) = 0 := by
      have h := congrArg trace (aeval_self_charpoly A)
      rw [aeval_eq_sum_range, charpoly_natDegree', trace_sum, trace_zero] at h
      simpa only [trace_smul, smul_eq_mul] using h
    have hs := split_sum A 0 (Nat.zero_le n)
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hs
    rw [hCH] at hs
    push_cast
    linear_combination hs
  · have h := coeff_identity A k
    have hs := split_sum A (k + 1) hm.le
    have hre : ∀ j, (if k < j then trace (A ^ (j - 1 - k)) else 0) =
        (if k + 1 ≤ j then trace (A ^ (j - (k + 1))) else 0) := by
      intro j
      by_cases hkj : k < j
      · have hkj' : k + 1 ≤ j := by omega
        simp only [hkj, hkj', ↓reduceIte]; congr 2; omega
      · have hkj' : ¬ k + 1 ≤ j := by omega
        simp only [hkj, hkj', ↓reduceIte]
    simp only [hre] at h
    rw [hs] at h
    push_cast
    linear_combination h

/-- If every power trace of `A` comes from `K`, the characteristic polynomial of `A`
is defined over `K`. No splitting of the characteristic polynomial is assumed. -/
theorem exists_map_eq_charpoly_of_trace_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero K] [CharZero L] (A : Matrix (Fin n) (Fin n) L)
    (h : ∀ i : ℕ, trace (A ^ i) ∈ Set.range (algebraMap K L)) :
    ∃ p : Polynomial K, p.map (algebraMap K L) = A.charpoly := by
  set S : Subfield L := (algebraMap K L).fieldRange
  have ht : ∀ i : ℕ, trace (A ^ i) ∈ S := fun i => by
    obtain ⟨y, hy⟩ := h i; exact ⟨y, hy⟩
  have step : ∀ m, (∀ j, m < j → A.charpoly.coeff j ∈ S) → A.charpoly.coeff m ∈ S := by
    intro m hhi
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hne : ((m : L) - n) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hlt.ne
      have hc : A.charpoly.coeff m = (∑ j ∈ range (n + 1),
          A.charpoly.coeff j * (if m < j then trace (A ^ (j - m)) else 0)) / ((m : L) - n) := by
        rw [← newton A m hlt, mul_div_cancel_right₀ _ hne]
      rw [hc]
      refine S.div_mem (S.sum_mem fun j _ => ?_) (S.sub_mem (natCast_mem S m) (natCast_mem S n))
      by_cases hmj : m < j
      · simp only [hmj, ↓reduceIte]
        exact S.mul_mem (hhi j hmj) (ht _)
      · simp only [hmj, ↓reduceIte, mul_zero]
        exact S.zero_mem
    · have h1 : A.charpoly.coeff A.charpoly.natDegree = 1 := (charpoly_monic A).coeff_natDegree
      rw [charpoly_natDegree'] at h1
      rw [heq, h1]
      exact S.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree']; exact hgt)]
      exact S.zero_mem
  have hall : ∀ d k, n < k + d + 1 → A.charpoly.coeff k ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hk
      exact step k fun j hj => by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree']; omega)]
        exact S.zero_mem
    | succ d ih =>
      intro k hk
      by_cases hkd : n < k + d + 1
      · exact ih k hkd
      · exact step k fun j hj => ih j (by omega)
  obtain ⟨p, hp⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts A.charpoly).2 fun k => by
    obtain ⟨y, hy⟩ := hall n k (by omega)
    exact ⟨y, hy⟩)
  exact ⟨p, hp⟩

end TraceChar
