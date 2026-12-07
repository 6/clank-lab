import Completion
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

open scoped BigOperators

namespace Suleimanova

/-- The Euclidean inner products of the columns of a real square matrix. -/
def OrthonormalColumns {n : ℕ} (Q : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0

theorem orthonormal_rows_of_columns {n : ℕ} {Q : Fin n → Fin n → ℝ}
    (hQ : OrthonormalColumns Q) :
    ∀ k l, ∑ i, Q k i * Q l i = if k = l then 1 else 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Q
  have hA : A.transpose * A = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hQ i j
  have hA' : A * A.transpose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hA
  intro k l
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun hA' k) l

private theorem sum_diagonal {n : ℕ} (f : Fin n → ℝ)
    {Q : Fin n → Fin n → ℝ} (hQ : OrthonormalColumns Q) :
    ∑ i, weightedGram f Q i i = ∑ k, f k := by
  unfold weightedGram
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [orthonormal_rows_of_columns hQ k k]

/-- The last diagonal is prescribed and the diagonals preceding it agree. -/
private def PrescribedColumn (m : ℕ) : Prop :=
  ∀ (f : Fin (m + 1) → ℝ) (y : ℝ),
    (∃ i, f i ≤ y) → (∃ i, y ≤ f i) →
    ∃ Q : Fin (m + 1) → Fin (m + 1) → ℝ,
      OrthonormalColumns Q ∧
      weightedGram f Q (Fin.last m) (Fin.last m) = y ∧
      ∀ i j : Fin m,
        weightedGram f Q i.castSucc i.castSucc = weightedGram f Q j.castSucc j.castSucc

private theorem flatten_of_prescribed {m : ℕ} (h : PrescribedColumn m)
    (f : Fin (m + 1) → ℝ) :
    ∃ Q : Fin (m + 1) → Fin (m + 1) → ℝ,
      OrthonormalColumns Q ∧
      ∀ i, weightedGram f Q i i = (∑ k, f k) / ((m : ℝ) + 1) := by
  let y : ℝ := (∑ k, f k) / ((m : ℝ) + 1)
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ f hne
  have hlow : f p ≤ y := by
    apply (le_div_iff₀ hpos).mpr
    calc
      f p * ((m : ℝ) + 1) = ∑ _ : Fin (m + 1), f p := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k, f k := Finset.sum_le_sum fun i hi => hp i hi
  have hhigh : y ≤ f q := by
    apply (div_le_iff₀ hpos).mpr
    calc
      ∑ k, f k ≤ ∑ _ : Fin (m + 1), f q := Finset.sum_le_sum fun i hi => hq i hi
      _ = f q * ((m : ℝ) + 1) := by simp [nsmul_eq_mul, mul_comm]
  obtain ⟨Q, hQ, hlast, heq⟩ := h f y ⟨p, hlow⟩ ⟨q, hhigh⟩
  refine ⟨Q, hQ, fun i => Fin.lastCases hlast (fun j => ?_) i⟩
  have htrace := sum_diagonal f hQ
  have hprefix :
      ∑ i : Fin m, weightedGram f Q i.castSucc i.castSucc =
        (m : ℝ) * weightedGram f Q j.castSucc j.castSucc := by
    calc
      _ = ∑ _ : Fin m, weightedGram f Q j.castSucc j.castSucc :=
        Finset.sum_congr rfl fun i _ => heq i j
      _ = _ := by simp [nsmul_eq_mul]
  rw [Fin.sum_univ_castSucc, hprefix, hlast] at htrace
  have hy : y * ((m : ℝ) + 1) = ∑ k, f k :=
    (div_mul_cancel₀ _ (ne_of_gt hpos))
  have hproduct : (m : ℝ) * (weightedGram f Q j.castSucc j.castSucc - y) = 0 := by
    linarith only [htrace, hy]
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_left hm)

/-- Insert an untouched eigenvector as the last column. -/
private theorem extend_by_eigenvector {m : ℕ} (f : Fin (m + 1) → ℝ) (p : Fin (m + 1))
    {T : Fin m → Fin m → ℝ} (hT : OrthonormalColumns T) :
    ∃ Q : Fin (m + 1) → Fin (m + 1) → ℝ,
      OrthonormalColumns Q ∧
      weightedGram f Q (Fin.last m) (Fin.last m) = f p ∧
      ∀ i : Fin m, weightedGram f Q i.castSucc i.castSucc =
        weightedGram (f ∘ p.succAbove) T i i := by
  let Q : Fin (m + 1) → Fin (m + 1) → ℝ :=
    Fin.insertNth p (Fin.snoc (fun _ => 0) 1) (fun k => Fin.snoc (T k) 0)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rw [Fin.sum_univ_succAbove _ p]
      simp [Q]
    · rw [Fin.sum_univ_succAbove _ p]
      simp [Q, Ne.symm (Fin.castSucc_ne_last _)]
    · rw [Fin.sum_univ_succAbove _ p]
      simp [Q, Fin.castSucc_ne_last]
    · rw [Fin.sum_univ_succAbove _ p]
      simpa [Q, (Fin.castSucc_injective m).eq_iff] using hT _ _
  · unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p]
    simp [Q]
  · intro i
    unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p]
    simp [Q]

private theorem sum_override {m : ℕ} (r : Fin m) (F : Fin m → ℝ) (z : ℝ) :
    (∑ k, if k = r then z else F k) = (∑ k, F k) + z - F r := by
  calc
    _ = ∑ k, (F k + if k = r then z - F r else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = r
      · subst k
        simp
      · simp [hk]
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

/-- Choose unit coefficients with the desired value in the two-dimensional plane. -/
private theorem rotation_coefficients {a b y : ℝ} (ha : a < y) (hb : y < b) :
    ∃ s t : ℝ, s * s + t * t = 1 ∧ a * s * s + b * t * t = y := by
  let s := Real.sqrt ((b - y) / (b - a))
  let t := Real.sqrt ((y - a) / (b - a))
  have hd : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have hs : s * s = (b - y) / (b - a) :=
    Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hb.le) hd.le)
  have ht : t * t = (y - a) / (b - a) :=
    Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr ha.le) hd.le)
  refine ⟨s, t, ?_, ?_⟩
  · rw [hs, ht, ← add_div]
    have hv : b - y + (y - a) = b - a := by ring
    rw [hv, div_self hd.ne']
  · rw [mul_assoc a, mul_assoc b, hs, ht, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff hd.ne').mpr
    ring

/-- Values of the original form on the compressed coordinate axes. -/
private def compressed {m : ℕ} (f : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (r : Fin m) (s t : ℝ) (k : Fin m) : ℝ :=
  if k = r then f p * t * t + f (p.succAbove r) * s * s else f (p.succAbove k)

/-- Adjoin the last unit column in the plane of rows p and p.succAbove r. The
remaining columns lift a basis of its orthogonal complement. -/
private theorem extend_by_rotation {m : ℕ} (f : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) (r : Fin m) (s t : ℝ)
    (hunit : s * s + t * t = 1) {T : Fin m → Fin m → ℝ} (hT : OrthonormalColumns T) :
    ∃ Q : Fin (m + 1) → Fin (m + 1) → ℝ,
      OrthonormalColumns Q ∧
      weightedGram f Q (Fin.last m) (Fin.last m) = f p * s * s + f (p.succAbove r) * t * t ∧
      ∀ i : Fin m, weightedGram f Q i.castSucc i.castSucc =
        weightedGram (compressed f p r s t) T i i := by
  let Q : Fin (m + 1) → Fin (m + 1) → ℝ :=
    Fin.insertNth p (Fin.snoc (fun i => t * T r i) s)
      (fun k => Fin.snoc (fun i => if k = r then -s * T r i else T k i)
        (if k = r then t else 0))
  have at_p_prefix (i : Fin m) : Q p i.castSucc = t * T r i := by simp [Q]
  have at_p_last : Q p (Fin.last m) = s := by simp [Q]
  have at_other_prefix (k i : Fin m) :
      Q (p.succAbove k) i.castSucc = if k = r then -s * T r i else T k i := by
    simp [Q]
  have at_other_last (k : Fin m) : Q (p.succAbove k) (Fin.last m) = if k = r then t else 0 := by
    simp [Q]
  refine ⟨Q, ?_, ?_, ?_⟩
  · have hcross (i : Fin m) : ∑ k, Q k i.castSucc * Q k (Fin.last m) = 0 := by
      rw [Fin.sum_univ_succAbove _ p, at_p_prefix, at_p_last]
      have hc (k : Fin m) : Q (p.succAbove k) i.castSucc * Q (p.succAbove k) (Fin.last m) =
          if k = r then (-s * T r i) * t else 0 := by
        by_cases hk : k = r <;> simp [at_other_prefix, at_other_last, hk]
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_succAbove _ p, at_p_last]
        have hc (k : Fin m) :
            Q (p.succAbove k) (Fin.last m) * Q (p.succAbove k) (Fin.last m) =
              if k = r then t * t else 0 := by
          by_cases hk : k = r <;> simp [at_other_last, hk]
        simpa only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hunit
      | cast j =>
        simp only [mul_comm (Q _ (Fin.last m)), hcross, ite_eq_right (Ne.symm (Fin.castSucc_ne_last j))]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [ite_eq_right (Fin.castSucc_ne_last i)] using hcross i
      | cast j =>
        rw [Fin.sum_univ_succAbove _ p, at_p_prefix, at_p_prefix]
        simp only [(Fin.castSucc_injective m).eq_iff]
        have hc (k : Fin m) : Q (p.succAbove k) i.castSucc * Q (p.succAbove k) j.castSucc =
            if k = r then (-s * T r i) * (-s * T r j) else T k i * T k j := by
          by_cases hk : k = r <;> simp [at_other_prefix, hk]
        simp only [hc, sum_override]
        rw [hT i j]
        nlinarith only [congrArg (fun u : ℝ => T r i * T r j * u) hunit]
  · unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p, at_p_last]
    have hc (k : Fin m) :
        f (p.succAbove k) * Q (p.succAbove k) (Fin.last m) *
            Q (p.succAbove k) (Fin.last m) =
          if k = r then f (p.succAbove r) * t * t else 0 := by
      by_cases hk : k = r
      · subst k
        simp [at_other_last]
      · simp [at_other_last, hk]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i
    unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p, at_p_prefix]
    have hc (k : Fin m) :
        f (p.succAbove k) * Q (p.succAbove k) i.castSucc * Q (p.succAbove k) i.castSucc =
          if k = r then f (p.succAbove r) * (-s * T r i) * (-s * T r i)
          else f (p.succAbove k) * T k i * T k i := by
      by_cases hk : k = r
      · subst k
        simp [at_other_prefix]
      · simp [at_other_prefix, hk]
    have hg (k : Fin m) : compressed f p r s t k * T k i * T k i =
        if k = r then (f p * t * t + f (p.succAbove r) * s * s) * T r i * T r i
        else f (p.succAbove k) * T k i * T k i := by
      by_cases hk : k = r
      · subst k
        simp [compressed]
      · simp [compressed, hk]
    simp only [hc, hg, sum_override]
    ring

private theorem prescribed_column (m : ℕ) : PrescribedColumn m := by
  induction m with
  | zero =>
    intro f y hlow hhigh
    obtain ⟨p, hp⟩ := hlow
    obtain ⟨q, hq⟩ := hhigh
    have hpq : p = q := by
      apply Fin.ext
      have := p.isLt
      have := q.isLt
      omega
    have hy : f p = y := le_antisymm hp (hpq ▸ hq)
    have hT : OrthonormalColumns (fun _ _ : Fin 0 => 0) := fun i => Fin.elim0 i
    obtain ⟨Q, hQ, hlast, _⟩ := extend_by_eigenvector f p hT
    exact ⟨Q, hQ, hlast.trans hy, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro f y hlow hhigh
    obtain ⟨p, hp⟩ := hlow
    obtain ⟨q, hq⟩ := hhigh
    have matching_eigenvalue (k : Fin (m + 2)) (hk : f k = y) :
        ∃ Q : Fin (m + 2) → Fin (m + 2) → ℝ,
          OrthonormalColumns Q ∧
          weightedGram f Q (Fin.last (m + 1)) (Fin.last (m + 1)) = y ∧
          ∀ i j : Fin (m + 1),
            weightedGram f Q i.castSucc i.castSucc = weightedGram f Q j.castSucc j.castSucc := by
      obtain ⟨T, hT, hflat⟩ := flatten_of_prescribed ih (f ∘ k.succAbove)
      obtain ⟨Q, hQ, hlast, hdiag⟩ := extend_by_eigenvector f k hT
      exact ⟨Q, hQ, hlast.trans hk, fun i j => by rw [hdiag i, hdiag j, hflat i, hflat j]⟩
    rcases eq_or_lt_of_le hp with hp | hp
    · exact matching_eigenvalue p hp
    rcases eq_or_lt_of_le hq with hq | hq
    · exact matching_eigenvalue q hq.symm
    have hqp : q ≠ p := by
      intro heq
      rw [heq] at hq
      exact (lt_asymm hp hq)
    obtain ⟨r, rfl⟩ : ∃ r : Fin (m + 1), p.succAbove r = q := by
      revert hqp
      refine Fin.succAboveCases p ?_ (fun r _ => ⟨r, rfl⟩) q
      simp
    obtain ⟨s, t, hunit, htarget⟩ := rotation_coefficients hp hq
    obtain ⟨T, hT, hflat⟩ := flatten_of_prescribed ih (compressed f p r s t)
    obtain ⟨Q, hQ, hlast, hdiag⟩ := extend_by_rotation f p r s t hunit hT
    exact ⟨Q, hQ, hlast.trans htarget, fun i j => by rw [hdiag i, hdiag j, hflat i, hflat j]⟩

/-- Prescribe any last diagonal entry between two spectral values and make all
preceding diagonal entries equal by real orthogonal conjugation. -/
theorem prescribed_last_diagonal : PrescribedLastDiagonal := by
  intro m f y hlow hhigh
  obtain ⟨Q, hQ, hlast, hprefix⟩ := prescribed_column m f y hlow hhigh
  exact ⟨Q, orthonormal_rows_of_columns hQ, hlast, hprefix⟩

/-- The sharp trace claim follows from the even-dimensional centered construction. -/
theorem main_of_even_centered_induction
    (induction : PrescribedLastDiagonal → EvenCenteredDiagonal) : Claim :=
  main_of_geometric_inputs prescribed_last_diagonal induction

#print axioms prescribed_last_diagonal
#print axioms main_of_even_centered_induction

end Suleimanova
