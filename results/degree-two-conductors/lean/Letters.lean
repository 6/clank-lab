import Shimizu

namespace KPR

noncomputable section

open scoped Matrix

inductive Letter where
  | s | sInv | t | tInv

def Letter.inverse : Letter → Letter
  | .s => .sInv
  | .sInv => .s
  | .t => .tInv
  | .tInv => .t

@[simp] theorem Letter.inverse_inverse (l : Letter) : l.inverse.inverse = l := by
  cases l <;> rfl

def letterMatrix (h : ℝ) : Letter → Matrix (Fin 2) (Fin 2) ℝ
  | .s => !![0, -1; 1, 0]
  | .sInv => !![0, 1; -1, 0]
  | .t => !![1, h; 0, 1]
  | .tInv => !![1, -h; 0, 1]

/-- The first letter acts first, so its matrix is the rightmost factor. -/
def wordMatrix (h : ℝ) : List Letter → Matrix (Fin 2) (Fin 2) ℝ
  | [] => 1
  | l :: w => wordMatrix h w * letterMatrix h l

@[simp] theorem wordMatrix_append (h : ℝ) (u v : List Letter) :
    wordMatrix h (u ++ v) = wordMatrix h v * wordMatrix h u := by
  induction u with
  | nil => simp [wordMatrix]
  | cons l u ih => simp [wordMatrix, ih, mul_assoc]

def inverseWord (w : List Letter) : List Letter := w.reverse.map Letter.inverse

@[simp] theorem inverseWord_append (u v : List Letter) :
    inverseWord (u ++ v) = inverseWord v ++ inverseWord u := by
  simp [inverseWord, List.reverse_append]

@[simp] theorem inverseWord_cons (l : Letter) (w : List Letter) :
    inverseWord (l :: w) = inverseWord w ++ [l.inverse] := by
  simp [inverseWord]

@[simp] theorem inverseWord_inverseWord (w : List Letter) :
    inverseWord (inverseWord w) = w := by
  simp [inverseWord, List.map_reverse, Function.comp_def]

@[simp] theorem inverseWord_length (w : List Letter) : (inverseWord w).length = w.length := by
  simp [inverseWord]

private theorem letterMatrix_det (h : ℝ) (l : Letter) :
    (letterMatrix h l).det = 1 := by
  cases l <;> simp [letterMatrix, Matrix.det_fin_two_of]

theorem wordMatrix_det (h : ℝ) (w : List Letter) : (wordMatrix h w).det = 1 := by
  induction w with
  | nil => simp [wordMatrix]
  | cons l w ih => simp [wordMatrix, Matrix.det_mul, ih, letterMatrix_det]

private theorem matrix_inv_of_det_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : A.det = 1) : A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  simp [Matrix.inv_def, hd, Matrix.adjugate_fin_two]

private theorem letterMatrix_inverse_mul (h : ℝ) (l : Letter) :
    letterMatrix h l.inverse * letterMatrix h l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases l <;>
    norm_num [letterMatrix, Letter.inverse, Matrix.mul_apply, Fin.sum_univ_two]

theorem wordMatrix_inverseWord (h : ℝ) (w : List Letter) :
    wordMatrix h (inverseWord w) = (wordMatrix h w)⁻¹ := by
  have hc : wordMatrix h (inverseWord w) * wordMatrix h w = 1 := by
    induction w with
    | nil => simp [inverseWord, wordMatrix]
    | cons l w ih =>
      simp only [inverseWord_cons, wordMatrix_append, wordMatrix, one_mul]
      calc
        (letterMatrix h l.inverse * wordMatrix h (inverseWord w)) *
            (wordMatrix h w * letterMatrix h l) =
            letterMatrix h l.inverse *
              ((wordMatrix h (inverseWord w) * wordMatrix h w) * letterMatrix h l) := by
          simp only [mul_assoc]
        _ = 1 := by rw [ih, one_mul, letterMatrix_inverse_mul]
  have hu : IsUnit (wordMatrix h w).det := by rw [wordMatrix_det]; exact isUnit_one
  calc
    wordMatrix h (inverseWord w) =
        wordMatrix h (inverseWord w) * (wordMatrix h w * (wordMatrix h w)⁻¹) := by
      have he : wordMatrix h w * (wordMatrix h w)⁻¹ = 1 := Matrix.mul_nonsing_inv (wordMatrix h w) hu
      rw [he, mul_one]
    _ = (wordMatrix h w)⁻¹ := by rw [← mul_assoc, hc, one_mul]

/-- The seed word applies T, then S, in each of its k pairs. -/
def shimizuSeedWord : ℕ → List Letter
  | 0 => []
  | k + 1 => shimizuSeedWord k ++ [.t, .s]

theorem wordMatrix_shimizuSeedWord (h : ℝ) (k : ℕ) :
    wordMatrix h (shimizuSeedWord k) = (letterMatrix h .s * letterMatrix h .t) ^ k := by
  induction k with
  | zero => simp [shimizuSeedWord, wordMatrix]
  | succ k ih => simp [shimizuSeedWord, wordMatrix, ih, pow_succ']

/-- The conjugation word applies G_n⁻¹, then T, then G_n. -/
def shimizuWord (k : ℕ) : ℕ → List Letter
  | 0 => shimizuSeedWord k
  | n + 1 => inverseWord (shimizuWord k n) ++ .t :: shimizuWord k n

theorem inverseWord_shimizuWord_succ (k n : ℕ) :
    inverseWord (shimizuWord k (n + 1)) =
      inverseWord (shimizuWord k n) ++ .tInv :: shimizuWord k n := by
  rw [shimizuWord, inverseWord_append, inverseWord_cons, inverseWord_inverseWord,
    List.append_assoc]
  rfl

private theorem shimizuSeedWord_length (k : ℕ) : (shimizuSeedWord k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shimizuSeedWord, ih, Nat.mul_succ]

theorem shimizuWord_length (k n : ℕ) :
    (shimizuWord k n).length + 1 = (2 * k + 1) * 2 ^ n := by
  induction n with
  | zero => simp [shimizuWord, shimizuSeedWord_length]
  | succ n ih =>
    simp only [shimizuWord, List.length_append, inverseWord_length, List.length_cons]
    rw [pow_succ, ← Nat.mul_assoc, ← ih]
    omega

/-- The seed matrix, followed by the explicit matrices of the parabolic iteration. -/
def shimizuG (h : ℝ) (k : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (letterMatrix h .s * letterMatrix h .t) ^ k
  | n + 1 => shimizuGNext h k n

private theorem seedProduct (h : ℝ) :
    letterMatrix h .s * letterMatrix h .t = !![0, -1; 1, h] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [letterMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem seed_firstColumn (h : ℝ) (k : ℕ) :
    let A := (letterMatrix h .s * letterMatrix h .t) ^ k
    A 0 0 = (col h k).1 ∧ A 1 0 = (col h k).2 := by
  dsimp only
  induction k with
  | zero => simp [col]
  | succ k ih =>
    rw [pow_succ', seedProduct h]
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, col]
    · rw [← seedProduct h, ih.2]
    · rw [← seedProduct h, ih.1, ih.2]

theorem shimizuG_firstColumn (h : ℝ) (k n : ℕ) :
    (shimizuG h k n) 0 0 = shimizuA h k n ∧ (shimizuG h k n) 1 0 = shimizuC h k n := by
  cases n with
  | zero => exact seed_firstColumn h k
  | succ n => simp [shimizuG, shimizuGNext, shimizuA_succ, shimizuC_succ]

theorem shimizuG_det (h : ℝ) (k n : ℕ) : (shimizuG h k n).det = 1 := by
  cases n with
  | zero => simp [shimizuG, Matrix.det_pow, Matrix.det_mul, letterMatrix_det]
  | succ n => simp [shimizuG, shimizuGNext, Matrix.det_fin_two_of]; ring

private theorem conjugate_t (h : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det = 1) :
    A * letterMatrix h .t * A⁻¹ =
      !![1 - h * A 0 0 * A 1 0, h * (A 0 0)^2;
        -h * (A 1 0)^2, 1 + h * A 0 0 * A 1 0] := by
  rw [matrix_inv_of_det_one A hd]
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letterMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf at hd ⊢
  · linear_combination hd
  · linear_combination hd

theorem shimizuG_succ (h : ℝ) (k n : ℕ) :
    shimizuG h k (n + 1) = shimizuG h k n * letterMatrix h .t * (shimizuG h k n)⁻¹ := by
  rw [conjugate_t h _ (shimizuG_det h k n), (shimizuG_firstColumn h k n).1,
    (shimizuG_firstColumn h k n).2]
  rfl

theorem wordMatrix_shimizuWord (h : ℝ) (k n : ℕ) :
    wordMatrix h (shimizuWord k n) = shimizuG h k n := by
  induction n with
  | zero => exact wordMatrix_shimizuSeedWord h k
  | succ n ih =>
    rw [shimizuWord, wordMatrix_append, wordMatrix, wordMatrix_inverseWord, ih, shimizuG_succ]

theorem wordMatrix_inverseShimizuWord (h : ℝ) (k n : ℕ) :
    wordMatrix h (inverseWord (shimizuWord k n)) = (shimizuG h k n)⁻¹ := by
  rw [wordMatrix_inverseWord, wordMatrix_shimizuWord]

/-- A common absolute bound on the four entries. -/
def MatrixEntriesBound (R : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j, |A i j| ≤ R

theorem MatrixEntriesBound.mono {R R' : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : MatrixEntriesBound R A) (hR : R ≤ R') : MatrixEntriesBound R' A :=
  fun i j => (hA i j).trans hR

private theorem matrixEntriesBound_one : MatrixEntriesBound 1 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem MatrixEntriesBound.mul {R U : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : MatrixEntriesBound R A) (hB : MatrixEntriesBound U B) :
    MatrixEntriesBound (2 * R * U) (A * B) := by
  intro i j
  have hR : 0 ≤ R := (abs_nonneg _).trans (hA i 0)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    _ ≤ |A i 0 * B 0 j| + |A i 1 * B 1 j| := abs_add_le _ _
    _ ≤ R * U + R * U := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (hA i 0) (hB 0 j) (abs_nonneg _) hR)
        (mul_le_mul (hA i 1) (hB 1 j) (abs_nonneg _) hR)
    _ = 2 * R * U := by ring

theorem MatrixEntriesBound.inv_of_det_one {R : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : MatrixEntriesBound R A) (hd : A.det = 1) : MatrixEntriesBound R A⁻¹ := by
  intro i j
  rw [matrix_inv_of_det_one A hd]
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · simpa using hA 0 1
  · simpa using hA 1 0
  · exact hA 0 0

private theorem letterMatrix_bound (h : ℝ) (l : Letter) :
    MatrixEntriesBound (1 + |h|) (letterMatrix h l) := by
  intro i j
  fin_cases i <;> fin_cases j <;> cases l <;>
    simp [letterMatrix] <;> linarith [abs_nonneg h]

/-- Includes the empty prefix and the full word. -/
def WordPrefixBound (h R : ℝ) (w : List Letter) : Prop :=
  ∀ p : List Letter, p <+: w → MatrixEntriesBound R (wordMatrix h p)

private theorem wordPrefixBound_exists (h : ℝ) (w : List Letter) :
    ∃ R : ℝ, 1 ≤ R ∧ WordPrefixBound h R w := by
  induction w with
  | nil =>
    refine ⟨1, le_rfl, fun p hp => ?_⟩
    have he : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hp.length_le)
    subst p
    exact matrixEntriesBound_one
  | cons l w ih =>
    obtain ⟨R, hR, hw⟩ := ih
    have hb : 1 ≤ 2 * R * (1 + |h|) := by
      nlinarith [abs_nonneg h, mul_nonneg (sub_nonneg.mpr hR) (abs_nonneg h)]
    refine ⟨_, hb, fun p hp => ?_⟩
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
    · exact matrixEntriesBound_one.mono hb
    · exact (hw q hq).mul (letterMatrix_bound h l)

/-- All full iterates, and their inverses, have a single entry bound. -/
theorem shimizuG_uniform_bound {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n,
      MatrixEntriesBound R (shimizuG h k n) ∧ MatrixEntriesBound R (shimizuG h k n)⁻¹ := by
  obtain ⟨M, hM, ha⟩ := shimizuA_bounded hh hq'
  have hc (n : ℕ) : |shimizuC h k n| ≤ 1 / h := by
    apply (le_div_iff₀ hh).2
    rw [mul_comm, shimizuC_rate hh k n]
    exact pow_le_one₀ hq.le hq'.le
  let U := M + 1 / h
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have haU (n : ℕ) : |shimizuA h k n| ≤ U := by
    dsimp [U]
    linarith [ha n, div_pos (by norm_num : (0 : ℝ) < 1) hh]
  have hcU (n : ℕ) : |shimizuC h k n| ≤ U := by
    dsimp [U]
    linarith [hc n]
  have hproduct (x y : ℝ) (hx : |x| ≤ U) (hy : |y| ≤ U) :
      |h * x * y| ≤ h * U ^ 2 := by
    simp only [abs_mul, abs_of_pos hh, mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg _) hU) hh.le
  obtain ⟨R₀, hR₀, hseed⟩ := wordPrefixBound_exists h (shimizuSeedWord k)
  let R := max R₀ (1 + h * U ^ 2)
  have hR₁ : R₀ ≤ R := le_max_left _ _
  have hR₂ : 1 + h * U ^ 2 ≤ R := le_max_right _ _
  refine ⟨R, hR₀.trans hR₁, fun n => ?_⟩
  suffices hb : MatrixEntriesBound R (shimizuG h k n) from
    ⟨hb, hb.inv_of_det_one (shimizuG_det h k n)⟩
  cases n with
  | zero =>
    change MatrixEntriesBound R ((letterMatrix h .s * letterMatrix h .t) ^ k)
    rw [← wordMatrix_shimizuSeedWord]
    exact (hseed (shimizuSeedWord k) (by simp)).mono hR₁
  | succ n =>
    have hac := hproduct _ _ (haU n) (hcU n)
    have haa : |h * shimizuA h k n ^ 2| ≤ h * U ^ 2 := by
      simpa only [pow_two, mul_assoc] using hproduct _ _ (haU n) (haU n)
    have hcc : |-h * shimizuC h k n ^ 2| ≤ h * U ^ 2 := by
      simpa only [pow_two, mul_assoc, neg_mul, abs_neg] using hproduct _ _ (hcU n) (hcU n)
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [shimizuG, shimizuGNext, Matrix.of_apply]
    · have ht := abs_add_le (1 : ℝ) (-(h * shimizuA h k n * shimizuC h k n))
      rw [← sub_eq_add_neg, abs_one, abs_neg] at ht
      exact ht.trans ((add_le_add_right hac 1).trans hR₂)
    · exact haa.trans (by linarith)
    · exact hcc.trans (by linarith)
    · have ht := abs_add_le (1 : ℝ) (h * shimizuA h k n * shimizuC h k n)
      rw [abs_one] at ht
      exact ht.trans ((add_le_add_right hac 1).trans hR₂)

/-- A prefix either ends in the first word, or begins the last word after
the full first word and the intervening letter. -/
private theorem prefix_bound_conjugation {h P R : ℝ} {u v : List Letter} (l : Letter)
    (hu : WordPrefixBound h P u) (hv : WordPrefixBound h P v)
    (hfull : MatrixEntriesBound R (wordMatrix h u)) (hP : 0 ≤ P) (hR : 1 ≤ R) :
    WordPrefixBound h (4 * (1 + |h|) * R * P) (u ++ l :: v) := by
  have hD : 1 ≤ 4 * (1 + |h|) * R := by
    nlinarith [abs_nonneg h, mul_nonneg (abs_nonneg h) (sub_nonneg.mpr hR)]
  have hsmall : P ≤ 4 * (1 + |h|) * R * P := by
    simpa using mul_le_mul_of_nonneg_right hD hP
  intro p hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u (l :: v)) with hp' | huv
  · exact (hu p hp').mono hsmall
  · obtain ⟨q, rfl⟩ := huv
    have hq := (List.prefix_append_right_inj u).mp hp
    rcases List.prefix_cons_iff.mp hq with rfl | ⟨r, rfl, hr⟩
    · simpa using (hu u (by simp)).mono hsmall
    · rw [wordMatrix_append, wordMatrix]
      convert ((hv r hr).mul (letterMatrix_bound h l)).mul hfull using 1
      ring

/-- One exponential bound controls the lengths and every prefix of both
the forward and inverse words. The base may depend on h and k. -/
theorem shimizuWord_bounds {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n,
      ((shimizuWord k n).length : ℝ) ≤ B ^ (n + 1) ∧
      ((inverseWord (shimizuWord k n)).length : ℝ) ≤ B ^ (n + 1) ∧
      WordPrefixBound h (B ^ (n + 1)) (shimizuWord k n) ∧
      WordPrefixBound h (B ^ (n + 1)) (inverseWord (shimizuWord k n)) := by
  obtain ⟨R, hR, hfull⟩ := shimizuG_uniform_bound hh hq hq'
  obtain ⟨P, _, hp⟩ := wordPrefixBound_exists h (shimizuWord k 0)
  obtain ⟨Q, _, hq₀⟩ := wordPrefixBound_exists h (inverseWord (shimizuWord k 0))
  let D := 4 * (1 + |h|) * R
  let B : ℝ := max (max 2 (2 * k + 1)) (max (max P Q) D)
  have hB : 2 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBk : 2 * (k : ℝ) + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBD : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBP : P ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBQ : Q ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB0 : 0 ≤ B := by linarith
  have hprefix (n : ℕ) :
      WordPrefixBound h (B ^ (n + 1)) (shimizuWord k n) ∧
      WordPrefixBound h (B ^ (n + 1)) (inverseWord (shimizuWord k n)) := by
    induction n with
    | zero =>
      rw [Nat.zero_add, pow_one]
      exact ⟨fun p hp' => (hp p hp').mono hBP, fun p hp' => (hq₀ p hp').mono hBQ⟩
    | succ n ih =>
      have hP : 0 ≤ B ^ (n + 1) := pow_nonneg hB0 _
      have hstep : D * B ^ (n + 1) ≤ B ^ (n + 1 + 1) := by
        rw [pow_succ' B (n + 1)]
        exact mul_le_mul_of_nonneg_right hBD hP
      have hu : MatrixEntriesBound R (wordMatrix h (inverseWord (shimizuWord k n))) := by
        rw [wordMatrix_inverseShimizuWord]
        exact (hfull n).2
      rw [inverseWord_shimizuWord_succ, shimizuWord]
      exact ⟨fun p hp' => (prefix_bound_conjugation .t ih.2 ih.1 hu hP hR p hp').mono hstep,
        fun p hp' => (prefix_bound_conjugation .tInv ih.2 ih.1 hu hP hR p hp').mono hstep⟩
  refine ⟨B, hB, fun n => ?_⟩
  have hlen : ((shimizuWord k n).length : ℝ) + 1 = (2 * (k : ℝ) + 1) * 2 ^ n := by
    exact_mod_cast shimizuWord_length k n
  have hlenB : ((shimizuWord k n).length : ℝ) ≤ B ^ (n + 1) := calc
    _ ≤ (2 * (k : ℝ) + 1) * 2 ^ n := by linarith
    _ ≤ B * B ^ n :=
      mul_le_mul hBk (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB _) (by positivity) hB0
    _ = B ^ (n + 1) := (pow_succ' B n).symm
  exact ⟨hlenB, by simpa using hlenB, hprefix n⟩

/-- The iterated conjugations have representing words with uniformly
controlled length and prefix entries. -/
theorem shimizuG_word_bounds {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n, ∃ w : List Letter,
      wordMatrix h w = shimizuG h k n ∧
      (w.length : ℝ) ≤ B ^ (n + 1) ∧ WordPrefixBound h (B ^ (n + 1)) w := by
  obtain ⟨B, hB, hb⟩ := shimizuWord_bounds hh hq hq'
  exact ⟨B, hB, fun n => ⟨shimizuWord k n, wordMatrix_shimizuWord h k n,
    (hb n).1, (hb n).2.2.1⟩⟩


end

#print axioms wordMatrix_shimizuWord
#print axioms wordMatrix_inverseShimizuWord
#print axioms shimizuWord_length
#print axioms shimizuG_uniform_bound
#print axioms shimizuWord_bounds
#print axioms shimizuG_word_bounds

end KPR
