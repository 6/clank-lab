import Reduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Schur–Cohn for the prefix forms of HJ. The reciprocal-root exclusion
is an explicit hypothesis of `schur`. All factors are indexed with
multiplicity, so the construction does not require simple roots.
-/
namespace HJ.Inertia
open Matrix Polynomial ComplexConjugate
open scoped BigOperators
noncomputable section

variable {n j : ℕ}

def signature (d : Fin n → ℝ) : Prop :=
  (∀ i, d i ≠ 0) ∧ (Finset.univ.filter fun i => d i < 0).card = 2

/-- A complex congruence with two negative weights and no zero weights. -/
def congruence (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (B : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ),
    IsUnit B.det ∧ signature d ∧
    Complex.ofRealHom.mapMatrix H = Bᴴ * diagonal (fun i => (d i : ℂ)) * B

private lemma prod_pos {d : Fin n → ℝ} (hd : signature d) : 0 < ∏ i, d i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i < 0) d]
  apply mul_pos
  · have h : 0 < ∏ i ∈ Finset.univ.filter (fun i => d i < 0), -d i :=
      Finset.prod_pos fun i hi => neg_pos.mpr (Finset.mem_filter.mp hi).2
    simpa [Finset.prod_neg, hd.2] using h
  · exact Finset.prod_pos fun i hi =>
      lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hi).2) (hd.1 i).symm

theorem det_pos {H : Matrix (Fin n) (Fin n) ℝ} (h : congruence H) : 0 < H.det := by
  obtain ⟨B, d, hB, hd, he⟩ := h
  have eq : H.det = Complex.normSq B.det * ∏ i, d i := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom H.det = _
    rw [RingHom.map_det, he, det_mul, det_mul, det_conjTranspose, det_diagonal,
      Complex.ofReal_mul, Complex.ofReal_prod, ← Complex.mul_conj, Complex.star_def]
    ring
  rw [eq, Complex.normSq_eq_norm_sq]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hB.ne_zero)) (prod_pos hd)

private lemma re_mv (P : Matrix (Fin j) (Fin n) ℝ) (x : Fin n → ℂ) :
    (fun i => ((P.map Complex.ofReal *ᵥ x) i).re) = P *ᵥ (fun i => (x i).re) := by
  ext i
  simp [mulVec, dotProduct, Complex.re_sum]

private lemma im_mv (P : Matrix (Fin j) (Fin n) ℝ) (x : Fin n → ℂ) :
    (fun i => ((P.map Complex.ofReal *ᵥ x) i).im) = P *ᵥ (fun i => (x i).im) := by
  ext i
  simp [mulVec, dotProduct, Complex.im_sum]

private lemma inj_map (P : Matrix (Fin j) (Fin n) ℝ) (hp : Function.Injective P.mulVec) :
    Function.Injective (P.map Complex.ofReal).mulVec := by
  intro x y h
  have r := hp (show P *ᵥ (fun i => (x i).re) = P *ᵥ (fun i => (y i).re) by
    rw [← re_mv, ← re_mv, h])
  have s := hp (show P *ᵥ (fun i => (x i).im) = P *ᵥ (fun i => (y i).im) by
    rw [← im_mv, ← im_mv, h])
  exact funext fun i => Complex.ext (congrFun r i) (congrFun s i)

private lemma split_q (A : Matrix (Fin j) (Fin j) ℝ) (v : Fin j → ℂ) :
    (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).re =
      (fun i => (v i).re) ⬝ᵥ (A *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (A *ᵥ fun i => (v i).im) := by
  rw [← re_mv, ← im_mv]
  simp [dotProduct, Complex.re_sum, Complex.mul_re, Finset.sum_add_distrib]

/-- A three-dimensional subspace contains a nonzero vector vanishing in
both negative coordinates. -/
private lemma pos_diag (d : Fin n → ℝ) (hd : signature d)
    (T : Matrix (Fin n) (Fin 3) ℂ) (ht : Function.Injective T.mulVec) :
    ∃ x : Fin 3 → ℂ, 0 < (star (T *ᵥ x) ⬝ᵥ
      (diagonal (fun i => (d i : ℂ)) *ᵥ (T *ᵥ x))).re := by
  let R := T.submatrix (fun i : {i // d i < 0} => i.val) id
  have hdim : Module.finrank ℂ ({i // d i < 0} → ℂ) < Module.finrank ℂ (Fin 3 → ℂ) := by
    simp [Fintype.card_subtype, hd.2]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := R.mulVecLin) hdim)
  have hz (i) (hi : d i < 0) : (T *ᵥ x) i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
  have hn : T *ᵥ x ≠ 0 := fun h => hx0 (ht (h.trans (mulVec_zero T).symm))
  have hp (i) (hi : (T *ᵥ x) i ≠ 0) : 0 < d i :=
    lt_of_le_of_ne (le_of_not_gt fun hg => hi (hz i hg)) (hd.1 i).symm
  refine ⟨x, ?_⟩
  have e (z : ℂ) (t : ℝ) : (star z * (↑t * z)).re = t * ‖z‖ ^ 2 := by
    rw [Complex.star_def, show conj z * (↑t * z) = ↑t * (z * conj z) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal, e]
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : (T *ᵥ x) i = 0
    · simp [hi]
    exact mul_nonneg (hp i hi).le (sq_nonneg _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, Finset.mem_univ _, mul_pos (hp i hi) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩


private lemma principal_pos {H : Matrix (Fin n) (Fin n) ℝ} (h : congruence H)
    (e : Fin j → Fin n) (he : Function.Injective e)
    (P : Matrix (Fin j) (Fin 3) ℝ) (hp : Function.Injective P.mulVec) :
    ∃ x, 0 < (P *ᵥ x) ⬝ᵥ (H.submatrix e e *ᵥ (P *ᵥ x)) := by
  obtain ⟨B, d, hB, hd, heq⟩ := h
  let A := B.submatrix id e
  let Q := P.map Complex.ofReal
  have left : B⁻¹.submatrix e id * A = 1 := by
    unfold A
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, nonsing_inv_mul _ hB]
    ext i k
    simp [Matrix.one_apply, he.eq_iff]
  have inj : Function.Injective (A * Q).mulVec := by
    intro x y hxy
    have hh := congrArg (B⁻¹.submatrix e id).mulVec hxy
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, left, Matrix.one_mul] at hh
    exact inj_map P hp hh
  have eq : (H.submatrix e e).map Complex.ofReal =
      Aᴴ * diagonal (fun i => (d i : ℂ)) * A := by
    change (Complex.ofRealHom.mapMatrix H).submatrix e e = _
    rw [heq, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id]
    unfold A
    rw [conjTranspose_submatrix]
    rfl
  obtain ⟨x, hx⟩ := pos_diag d hd (A * Q) inj
  have pos : 0 < (star (Q *ᵥ x) ⬝ᵥ ((H.submatrix e e).map Complex.ofReal *ᵥ (Q *ᵥ x))).re := by
    rw [eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
      mulVec_mulVec x A Q]
    exact hx
  unfold Q at pos
  rw [split_q, re_mv, im_mv] at pos
  by_contra! bad
  exact pos.not_ge (add_nonpos (bad _) (bad _))

private def entry (a : Word) (i l : ℕ) : ℝ :=
  if l ≤ i then (a (i-l) : ℝ) else 0

private lemma lower_entry (a : Word) (i k : Fin j) :
    (lower j a * (lower j a)ᵀ) i k =
      ∑ l ∈ Finset.range j, entry a i l * entry a k l := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma prefix_eq (a b : Word) (hj : j ≤ n) :
    (form n a b).submatrix (Fin.castLE hj) (Fin.castLE hj) = form j a b := by
  ext i k
  have eq (u : Word) : (∑ l ∈ Finset.range j, entry u i l * entry u k l) =
      ∑ l ∈ Finset.range n, entry u i l * entry u k l := by
    apply Finset.sum_subset (Finset.range_mono hj)
    intro l _ hl
    simp only [Finset.mem_range] at hl
    simp [entry, show ¬ l ≤ i.val by omega]
  simp only [submatrix_apply, form, Matrix.sub_apply, lower_entry, Fin.val_castLE, eq]

theorem schur_of_congruence {a : Word} (ha : binary (n+1) a) (he : a n = 1)
    (h : congruence (form n a (rev n a))) :
    (∀ j ≤ n, live j a (rev n a)) ∧ 0 < (form n a (rev n a)).det := by
  refine ⟨fun j hj => ⟨⟨ha.1, fun i hi => ha.2 i (by omega)⟩,
    ⟨by simpa [rev] using he, fun i _ => ha.2 (n-i) (by omega)⟩, ?_⟩, det_pos h⟩
  intro P hp
  rw [← prefix_eq a (rev n a) hj]
  exact principal_pos h _ (Fin.castLE_injective hj) P hp


/- The factors are indexed with multiplicity. -/
private def front (r : Fin n → ℂ) : ℂ[X] := ∏ t, (X - C (r t))
private def back (r : Fin n → ℂ) : ℂ[X] := ∏ t, (1 - C (conj (r t)) * X)
private def wt (z : ℂ) : ℝ := ‖z‖ ^ 2 - 1

private lemma front_deg (r : Fin n → ℂ) : (front r).natDegree ≤ n := by
  apply (natDegree_prod_le _ _).trans
  simp

private lemma back_deg (r : Fin n → ℂ) : (back r).natDegree ≤ n := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro t _
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · apply natDegree_mul_le.trans
        simp
    _ = _ := by simp

private lemma reflected (r : Fin n → ℂ) :
    (reflect n (front r)).map (starRingEnd ℂ) = back r := by
  induction n with
  | zero => simp [front, back, reflect_one]
  | succ n ih =>
    have f : front r = (X - C (r 0)) * front (fun t : Fin n => r t.succ) :=
      Fin.prod_univ_succ _
    have g : back r = (1 - C (conj (r 0)) * X) * back (fun t : Fin n => r t.succ) :=
      Fin.prod_univ_succ _
    rw [f, g, mul_comm (X - C (r 0)),
      reflect_mul _ _ (front_deg _) (natDegree_X_sub_C _).le, Polynomial.map_mul,
      ih, reflect_sub, reflect_one_X, reflect_C]
    rw [mul_comm, pow_one, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]

private def sqc (i k : ℕ) (p : ℂ[X]) : ℂ := p.coeff i * conj (p.coeff k)

private lemma step (i k : ℕ) (p : ℂ[X]) (z : ℂ) :
    sqc i k ((X - C z) * p) - sqc i k ((1 - C (conj z) * X) * p) =
      (wt z : ℂ) * (sqc i k p - sqc i k (X * p)) := by
  simp only [sqc, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, map_sub,
    map_mul, starRingEnd_self_apply, wt, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- The coefficient identity before summing the shifts. The multiplier
`q` lets the induction absorb each successive linear factor. -/
private def expands (r : Fin n → ℂ) (P : Fin n → ℂ[X]) : Prop :=
  ∀ (i k : ℕ) (q : ℂ[X]),
    sqc i k (q * front r) - sqc i k (q * back r) =
    ∑ t, (wt (r t) : ℂ) * (sqc i k (q * P t) - sqc i k (X * (q * P t)))

private def independent (P : Fin n → ℂ[X]) : Prop :=
  ∀ x : Fin n → ℂ, (∑ t, C (x t) * P t) = 0 → x = 0

/-- At each step the first column is the product of remaining reversed
factors. All later columns contain the first forward factor. Evaluating
at its root therefore isolates the first coefficient of any relation. -/
private lemma columns (r : Fin n → ℂ) (hr : ∀ i j, 1 - conj (r j) * r i ≠ 0) :
    ∃ P : Fin n → ℂ[X], (∀ t, (P t).natDegree < n) ∧ independent P ∧ expands r P := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun t => Fin.elim0 t, fun x _ => Subsingleton.elim _ _,
      by simp [expands, front, back]⟩
  | succ n ih =>
    let s := fun t : Fin n => r t.succ
    let z := r 0
    obtain ⟨P, hp, hi, he⟩ := ih s (fun i j => hr i.succ j.succ)
    let U := (X - C z : ℂ[X])
    let V := (1 - C (conj z) * X : ℂ[X])
    let Q : Fin (n+1) → ℂ[X] := Fin.cons (back s) (fun t => U * P t)
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro t
      cases t using Fin.cases with
      | zero => simpa [Q] using Nat.lt_succ_of_le (back_deg s)
      | succ t =>
        simp only [Q, Fin.cons_succ]
        apply lt_of_le_of_lt natDegree_mul_le
        rw [show U.natDegree = 1 from natDegree_X_sub_C z]
        have := hp t
        omega
    · intro x hx
      rw [Fin.sum_univ_succ] at hx
      simp only [Q, Fin.cons_zero, Fin.cons_succ] at hx
      have hv : (back s).eval z ≠ 0 := by
        rw [back, eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun t _ => by
          simpa only [eval_sub, eval_one, eval_mul, eval_C, eval_X] using hr 0 t.succ
      have hz := congrArg (Polynomial.eval z) hx
      simp [eval_finsetSum, U] at hz
      have hx0 : x 0 = 0 := hz.resolve_right hv
      rw [hx0, map_zero, zero_mul, zero_add] at hx
      have hu : U ≠ 0 := X_sub_C_ne_zero z
      have hy : (fun i : Fin n => x i.succ) = 0 := by
        apply hi
        apply (mul_eq_zero.mp (show U * (∑ i : Fin n, C (x i.succ) * P i) = 0 from ?_)).resolve_left hu
        rw [Finset.mul_sum]
        simpa only [mul_left_comm U] using hx
      funext t
      cases t using Fin.cases with
      | zero => exact hx0
      | succ i => exact congrFun hy i
    · intro i k q
      have f : front r = U * front s := Fin.prod_univ_succ _
      have g : back r = V * back s := Fin.prod_univ_succ _
      rw [Fin.sum_univ_succ, f, g]
      simp only [Q, Fin.cons_zero, Fin.cons_succ, ← mul_assoc q U]
      rw [← he i k (q * U), show r 0 = z from rfl, ← step]
      change sqc i k (q * U * front s) - sqc i k (q * (V * back s)) =
        (sqc i k (U * (q * back s)) - sqc i k (V * (q * back s))) + _
      rw [mul_left_comm U q, mul_left_comm V q, ← mul_assoc q U]
      ring


/-- Summing the coefficient identity for `q = X^l` telescopes. The last
term vanishes in every row of the matrix. -/
private lemma summed (r : Fin n → ℂ) (P : Fin n → ℂ[X]) (h : expands r P)
    (i k : Fin n) :
    (∑ l ∈ Finset.range n, (sqc i k (X^l * front r) - sqc i k (X^l * back r))) =
      ∑ t, (wt (r t) : ℂ) * sqc i k (P t) := by
  unfold expands at h
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  congr 1
  let F := fun l : ℕ => sqc i k (X^l * P t)
  have e (l : ℕ) : sqc i k (X * (X^l * P t)) = F (l+1) := by
    simp only [F, pow_succ', mul_assoc]
  simp_rw [e]
  change (∑ l ∈ Finset.range n, (F l - F (l+1))) = _
  rw [Finset.sum_range_sub']
  simp [F, sqc, coeff_X_pow_mul', Nat.not_le.mpr i.isLt]

private def coeffMat (P : Fin n → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i t => (P t).coeff i

private lemma coeffMat_unit (P : Fin n → ℂ[X]) (hp : ∀ t, (P t).natDegree < n)
    (hi : independent P) : IsUnit (coeffMat P).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (coeffMat P).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply hi
  ext i
  rw [finsetSum_coeff, coeff_zero]
  by_cases h : i < n
  · have e := congrFun hx ⟨i, h⟩
    simp only [mulVecLin_apply, mulVec, dotProduct, coeffMat, Matrix.of_apply,
      Pi.zero_apply] at e
    simp only [coeff_C_mul]
    simpa only [mul_comm] using e
  · apply Finset.sum_eq_zero
    intro t _
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hp t).trans_le (le_of_not_gt h)), mul_zero]

private lemma coeff_pol (a : Word) {i : ℕ} (h : i ≤ n) :
    (pol n a).coeff i = (a i : ℂ) := by
  simp [pol, Nat.lt_succ_of_le h]

private lemma shift_front (a : Word) (i : Fin n) (l : ℕ) :
    (X^l * pol n a).coeff i = (entry a i l : ℂ) := by
  rw [coeff_X_pow_mul', coeff_pol a (by omega)]
  by_cases h : l ≤ i.val <;> simp [entry, h]

private lemma shift_back (a : Word) (i : Fin n) (l : ℕ) :
    (X^l * (reflect n (pol n a)).map (starRingEnd ℂ)).coeff i =
      (entry (rev n a) i l : ℂ) := by
  rw [coeff_X_pow_mul', coeff_map, coeff_reflect, revAt_le (by omega), coeff_pol a (by omega)]
  by_cases h : l ≤ i.val <;> simp [entry, rev, h]

private lemma build_congruence (a : Word) (r : Fin n → ℂ) (hf : pol n a = front r)
    (hr : ∀ i j, 1 - conj (r j) * r i ≠ 0) (hs : signature (fun t => wt (r t))) :
    congruence (form n a (rev n a)) := by
  obtain ⟨P, hp, hi, hex⟩ := columns r hr
  refine ⟨(coeffMat P)ᴴ, _, ?_, hs, ?_⟩
  · rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (coeffMat_unit P hp hi).ne_zero)
  rw [conjTranspose_conjTranspose]
  ext i k : 1
  have eq := summed r P hex i k
  rw [← reflected, ← hf] at eq
  simp only [sqc, shift_front, shift_back, Complex.conj_ofReal, Finset.sum_sub_distrib] at eq
  rw [Matrix.mul_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, form,
    Matrix.sub_apply, lower_entry, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    eq, Matrix.mul_diagonal, coeffMat, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def]
  apply Finset.sum_congr rfl
  intro t _
  ring


private lemma enumerate (m : Multiset ℂ) (h : m.card = n) :
    ∃ r : Fin n → ℂ, m = Finset.univ.val.map r := by
  have hl : m.toList.length = n := by simpa using h
  clear h
  subst n
  refine ⟨m.toList.get, ?_⟩
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get,
    Multiset.coe_toList]

private lemma real_coeffs (n : ℕ) (a : Word) :
    (pol n a).map (starRingEnd ℂ) = pol n a := by
  simp [pol, Polynomial.map_sum]

/-- Construct the Schur–Cohn congruence with weights `‖r‖² - 1`. -/
theorem schur_congruence (n : ℕ) (a : Word) (he : a n = 1) (ht : two n a)
    (hcop : ∀ z : ℂ, (pol n a).eval z = 0 → (pol n a).eval (z⁻¹) ≠ 0) :
    congruence (form n a (rev n a)) := by
  have hle : (pol n a).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have htop : (pol n a).coeff n = 1 := by rw [coeff_pol a le_rfl, he, Int.cast_one]
  have hmon := monic_of_natDegree_le_of_coeff_eq_one n hle htop
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hle (htop ▸ one_ne_zero)
  have hs := IsAlgClosed.splits (pol n a)
  obtain ⟨r, er⟩ := enumerate (pol n a).roots (hs.natDegree_eq_card_roots.symm.trans hdeg)
  have hf : pol n a = front r := by
    have h := hs.eq_prod_roots_of_monic hmon
    rw [er, Multiset.map_map] at h
    exact h
  have hz (i : Fin n) : (pol n a).eval (r i) = 0 := by
    apply (mem_roots hmon.ne_zero).mp
    rw [er]
    exact Multiset.mem_map_of_mem _ (by simp)
  apply build_congruence a r hf
  · intro i j hij
    have hc := Polynomial.eval_map_apply (p := pol n a) (starRingEnd ℂ) (r j)
    rw [real_coeffs, hz, map_zero] at hc
    have eq : conj (r j) = (r i)⁻¹ :=
      eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hij).symm
    exact hcop (r i) (hz i) (eq ▸ hc)
  · constructor
    · intro i hi
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp hi) with h | h
      · exact ht.1 _ h (hz i)
      · linarith [norm_nonneg (r i)]
    · have h := ht.2
      rw [er, Multiset.filter_map, Multiset.card_map] at h
      have hw (i : Fin n) : wt (r i) < 0 ↔ ‖r i‖ < 1 :=
        sub_neg.trans (sq_lt_one_iff₀ (norm_nonneg _))
      simp only [hw]
      exact h

/-- The Schur field of HJ.Inputs, conditional on reciprocal coprimality. -/
theorem schur (n : ℕ) (a : Word) (_hn : 21 ≤ n) (ha : binary (n+1) a)
    (he : a n = 1) (ht : two n a)
    (hcop : ∀ z : ℂ, (pol n a).eval z = 0 → (pol n a).eval (z⁻¹) ≠ 0) :
    (∀ j ≤ n, live j a (rev n a)) ∧ 0 < (form n a (rev n a)).det :=
  schur_of_congruence ha he (schur_congruence n a he ht hcop)

end
end HJ.Inertia
#print axioms HJ.Inertia.schur

