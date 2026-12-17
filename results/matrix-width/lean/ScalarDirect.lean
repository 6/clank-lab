import Challenge
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

namespace ScalarDirect
open Width Matrix

abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

/-- Eigenvectors for k distinct eigenvalues give a diagonalization. -/
theorem sim_of_eigen {k : ℕ} (A : Sq k) (u : Fin k → ℂ) (hu : Function.Injective u)
    (hdet : ∀ i, (A - u i • (1 : Sq k)).det = 0) :
    ∃ P Q : Sq k, P * Q = 1 ∧ Q * P = 1 ∧ A = P * diagonal u * Q := by
  have ev : ∀ i, ∃ w : Fin k → ℂ, w ≠ 0 ∧ A *ᵥ w = u i • w := by
    intro i
    obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet i)
    refine ⟨w, hw, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact h
  choose w hw0 hw using ev
  let P : Sq k := Matrix.of fun r c => w c r
  have li : LinearIndependent ℂ P.col := by
    have : P.col = w := by funext c r; rfl
    rw [this]
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) u hu w fun i => ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact ⟨hw i, hw0 i⟩
  have pu : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp li
  have pd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp pu
  have ap : A * P = P * diagonal u := by
    ext r c
    rw [mul_diagonal]
    have := congrFun (hw c) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply]
    simpa [P, mul_comm] using this
  refine ⟨P, P⁻¹, Matrix.mul_nonsing_inv P pd, Matrix.nonsing_inv_mul P pd, ?_⟩
  calc A = A * P * P⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P pd, Matrix.mul_one]
    _ = _ := by rw [ap]

theorem sim_of_upper {k : ℕ} (A : Sq k) (hA : ∀ i j, j < i → A i j = 0)
    (hu : Function.Injective fun i => A i i) :
    ∃ P Q : Sq k, P * Q = 1 ∧ Q * P = 1 ∧ A = P * diagonal (fun i => A i i) * Q := by
  refine sim_of_eigen A _ hu fun i => ?_
  have tri : (A - A i i • (1 : Sq k)).IsUpperTriangular := by
    intro r c h
    have : r ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp [Matrix.sub_apply, one_apply, hA r c h, this]
  rw [det_of_isUpperTriangular tri]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem sim_of_lower {k : ℕ} (A : Sq k) (hA : ∀ i j, i < j → A i j = 0)
    (hu : Function.Injective fun i => A i i) :
    ∃ P Q : Sq k, P * Q = 1 ∧ Q * P = 1 ∧ A = P * diagonal (fun i => A i i) * Q := by
  refine sim_of_eigen A _ hu fun i => ?_
  have tri : (A - A i i • (1 : Sq k)).IsLowerTriangular := by
    intro r c h
    have : r ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp [Matrix.sub_apply, one_apply, hA r c h, this]
  rw [det_of_isLowerTriangular _ tri]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-! ## Prescribed diagonal for a diagonal matrix with distinct entries -/

/-- Supported in column z, off row z. -/
def ColZ {k : ℕ} (z : Fin k) (X : Sq k) : Prop := ∀ i j, (j ≠ z ∨ i = z) → X i j = 0
/-- Supported in row z, off column z. -/
def RowZ {k : ℕ} (z : Fin k) (X : Sq k) : Prop := ∀ i j, (i ≠ z ∨ j = z) → X i j = 0

theorem colZ_mul {k : ℕ} {z : Fin k} {X Y : Sq k} (hX : ColZ z X) (hY : ColZ z Y) :
    X * Y = 0 := by
  ext i j
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = z
  · subst hl; rw [hY l j (Or.inr rfl), mul_zero]
  · rw [hX i l (Or.inl hl), zero_mul]

theorem rowZ_mul {k : ℕ} {z : Fin k} {X Y : Sq k} (hX : RowZ z X) (hY : RowZ z Y) :
    X * Y = 0 := by
  ext i j
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = z
  · subst hl; rw [hX i l (Or.inr rfl), zero_mul]
  · rw [hY l j (Or.inl hl), mul_zero]

theorem sq_zero_inv {k : ℕ} {X : Sq k} (h : X * X = 0) :
    (1 + X) * (1 - X) = 1 ∧ (1 - X) * (1 + X) = 1 := by
  constructor
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h]; simp
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h]; simp

/-- Prescribed diagonal for a diagonal matrix with distinct entries. -/
theorem diag_prescribe {k : ℕ} (z : Fin k) (u : Fin k → ℂ) (hu : Function.Injective u)
    (a : Fin k → ℂ) (ha : ∑ i, a i = ∑ i, u i) :
    ∃ P Q : Sq k, P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, (Q * diagonal u * P) i i = a i := by
  let N : Sq k := Matrix.of fun i j => if j = z ∧ i ≠ z then 1 else 0
  have hN : ColZ z N := by
    intro i j h; simp only [N, of_apply, ite_eq_right_iff]; tauto
  let U : Sq k := diagonal u
  have hNU : ColZ z (N * U) := by
    intro i j h; rw [mul_diagonal, hN i j h, zero_mul]
  -- A1 = (1 - N) U (1 + N) = U + U N - N U
  let A1 : Sq k := (1 - N) * U * (1 + N)
  have hA1 : A1 = U + U * N - N * U := by
    have : N * U * N = 0 := colZ_mul hNU hN
    simp only [A1, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, this]
    abel
  have A1z : ∀ j, j ≠ z → A1 j z = u j - u z := by
    intro j hj
    rw [hA1]
    simp [U, N, hj, mul_diagonal, diagonal_mul]
  have A1jj : ∀ j, A1 j j = u j := by
    intro j
    rw [hA1]
    simp [U, N, mul_diagonal, diagonal_mul]
  let m : Fin k → ℂ := fun j => (a j - u j) / (u j - u z)
  let Mz : Sq k := Matrix.of fun i j => if i = z ∧ j ≠ z then m j else 0
  have hM : RowZ z Mz := by
    intro i j h; simp only [Mz, of_apply, ite_eq_right_iff]; tauto
  have nn := sq_zero_inv (colZ_mul hN hN)
  have mm := sq_zero_inv (rowZ_mul hM hM)
  refine ⟨(1 + N) * (1 + Mz), (1 - Mz) * (1 - N), ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Mz), mm.1, Matrix.one_mul, nn.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - N), nn.2, Matrix.one_mul, mm.2]
  have eq : (1 - Mz) * (1 - N) * diagonal u * ((1 + N) * (1 + Mz)) = (1 - Mz) * A1 * (1 + Mz) := by
    simp only [A1, U, Matrix.mul_assoc]
  have off : ∀ j, j ≠ z → ((1 - Mz) * A1 * (1 + Mz)) j j = a j := by
    intro j hj
    have huz : u j - u z ≠ 0 := sub_ne_zero.mpr (fun h => hj (hu h))
    have row : ∀ (X : Sq k) l, ((1 - Mz) * X) j l = X j l := by
      intro X l
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply,
        Finset.sum_eq_zero (fun p _ => by rw [hM j p (Or.inl hj), zero_mul]), sub_zero]
    rw [Matrix.mul_assoc, row, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, A1jj, mul_apply,
      Finset.sum_eq_single z (fun l _ hl => by rw [hM l j (Or.inl hl), mul_zero])
        (by simp), A1z j hj]
    simp only [Mz, m, of_apply, hj, ne_eq, not_false_eq_true, and_self, ite_true]
    field_simp
    ring
  intro i
  rw [eq]
  by_cases hi : i = z
  · subst hi
    have tr : trace ((1 - Mz) * A1 * (1 + Mz)) = ∑ l, u l := by
      rw [Matrix.trace_mul_cycle, mm.1, Matrix.one_mul]
      change trace ((1 - N) * U * (1 + N)) = _
      rw [Matrix.trace_mul_cycle, nn.1, Matrix.one_mul]
      simp [U]
    rw [ha.symm, Matrix.trace] at tr
    simp only [Matrix.diag_apply] at tr
    rw [← Finset.add_sum_erase _ (fun l => ((1 - Mz) * A1 * (1 + Mz)) l l) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ a (Finset.mem_univ i),
      Finset.sum_congr rfl (fun l hl => off l (Finset.ne_of_mem_erase hl))] at tr
    exact add_right_cancel tr
  · exact off i hi

theorem split_two (x : ℂ) : ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x := by
  by_cases hx : x = 0
  · exact ⟨1, -1, one_ne_zero, by norm_num, by rw [hx]; ring⟩
  · exact ⟨x/2, x/2, div_ne_zero hx two_ne_zero, div_ne_zero hx two_ne_zero, by ring⟩

theorem split {k : ℕ} (N : Sq k) (a b : ℂ) (v : Fin k → ℂ) (hv : Function.Injective v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hN : ∀ i, N i i = (a + b) * v i) :
    ∃ P₁ Q₁ P₂ Q₂ : Sq k, P₁ * Q₁ = 1 ∧ Q₁ * P₁ = 1 ∧ P₂ * Q₂ = 1 ∧ Q₂ * P₂ = 1 ∧
      N = a • (P₁ * diagonal v * Q₁) + b • (P₂ * diagonal v * Q₂) := by
  let U : Sq k := Matrix.of fun i j => if i < j then N i j else if i = j then a * v i else 0
  let W : Sq k := Matrix.of fun i j => if j < i then N i j else if i = j then b * v i else 0
  have hU : ∀ i, U i i = a * v i := by intro i; simp [U]
  have hW : ∀ i, W i i = b * v i := by intro i; simp [W]
  have uw : N = U + W := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [U, W, h, not_lt_of_gt h, ne_of_lt h]
    · subst h; simp [U, W, hN]; ring
    · simp [U, W, h, not_lt_of_gt h, (ne_of_lt h).symm]
  obtain ⟨P₁, Q₁, pq₁, qp₁, e₁⟩ := sim_of_upper U
    (by intro i j h; simp [U, not_lt_of_gt h, (ne_of_lt h).symm])
    (by intro i j h; simp only [hU] at h; exact hv (mul_left_cancel₀ ha h))
  obtain ⟨P₂, Q₂, pq₂, qp₂, e₂⟩ := sim_of_lower W
    (by intro i j h; simp [W, not_lt_of_gt h, ne_of_lt h])
    (by intro i j h; simp only [hW] at h; exact hv (mul_left_cancel₀ hb h))
  refine ⟨P₁, Q₁, P₂, Q₂, pq₁, qp₁, pq₂, qp₂, ?_⟩
  have d₁ : diagonal (fun i => U i i) = a • diagonal v := by
    rw [← diagonal_smul]; congr 1; funext i; simp [hU]
  have d₂ : diagonal (fun i => W i i) = b • diagonal v := by
    rw [← diagonal_smul]; congr 1; funext i; simp [hW]
  rw [uw]
  nth_rewrite 1 [e₁]
  nth_rewrite 1 [e₂]
  rw [d₁, d₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem core {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℂ) (hv : Function.Injective v)
    (τ S : ℂ) (hS : S * ∑ i, v i = k * τ) :
    ∃ (c : Fin 3 → ℂ) (P Q : Fin 3 → Sq k), (∀ t, P t * Q t = 1 ∧ Q t * P t = 1) ∧
      τ • (1 : Sq k) = ∑ t, c t • (P t * diagonal v * Q t) := by
  obtain ⟨a, b, ha, hb, hab⟩ := split_two (S - 1)
  let A : Sq k := τ • (1 : Sq k) - diagonal v
  have hAd : A = diagonal (fun i => τ - v i) := by
    ext i j; by_cases h : i = j <;> simp [A, h]
  have tr : ∑ i, ((a + b) * v i) = ∑ i, (τ - v i) := by
    rw [show (∑ i, (τ - v i)) = trace A by rw [hAd, trace_diagonal]]
    simp only [A, trace_sub, trace_smul, trace_one, trace_diagonal, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, hab]
    linear_combination hS
  have inj : Function.Injective fun i => τ - v i := fun i j h => hv (sub_right_injective h)
  obtain ⟨P, Q, pq, qp, hP⟩ := diag_prescribe ⟨0, by omega⟩ _ inj _ tr
  rw [← hAd] at hP
  obtain ⟨P₁, Q₁, P₂, Q₂, pq₁, qp₁, pq₂, qp₂, e⟩ := split (Q * A * P) a b v hv ha hb hP
  have hA : A = P * (Q * A * P) * Q := by
    simp only [← Matrix.mul_assoc, pq, Matrix.one_mul]
    rw [Matrix.mul_assoc, pq, Matrix.mul_one]
  refine ⟨![1, a, b], ![1, P * P₁, P * P₂], ![1, Q₁ * Q, Q₂ * Q], ?_, ?_⟩
  · intro t
    fin_cases t
    · simp
    · show (P * P₁) * (Q₁ * Q) = 1 ∧ (Q₁ * Q) * (P * P₁) = 1
      constructor
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₁, pq₁, Matrix.one_mul, pq]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, qp, Matrix.one_mul, qp₁]
    · show (P * P₂) * (Q₂ * Q) = 1 ∧ (Q₂ * Q) * (P * P₂) = 1
      constructor
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₂, pq₂, Matrix.one_mul, pq]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, qp, Matrix.one_mul, qp₂]
  · have : τ • (1 : Sq k) = diagonal v + A := by simp [A]
    rw [this, hA, e, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel

/-! ## Lifting a k×k identity to n = k·d through `Blocks` -/

section Lift
variable {k d n : ℕ} (e : Fin n ≃ Fin k × Fin d)

/-- `X ⊗ I_d`, reindexed along `e`. -/
noncomputable def lift (X : Sq k) : Matrix (Fin n) (Fin n) ℂ :=
  (kroneckerMap (· * ·) X (1 : Matrix (Fin d) (Fin d) ℂ)).submatrix e e

theorem lift_mul (X Y : Sq k) : lift e (X * Y) = lift e X * lift e Y := by
  unfold lift
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

theorem lift_one : lift e (1 : Sq k) = 1 := by
  unfold lift
  rw [one_kronecker_one, submatrix_one_equiv]

theorem lift_smul (c : ℂ) (X : Sq k) : lift e (c • X) = c • lift e X := by
  ext i j
  simp [lift, kroneckerMap_apply, mul_assoc]

theorem lift_sum {r : ℕ} (c : Fin r → ℂ) (X : Fin r → Sq k) :
    lift e (∑ t, c t • X t) = ∑ t, c t • lift e (X t) := by
  unfold lift
  ext i j
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, mul_assoc]

theorem lift_diagonal (b : Fin n → Fin k) (he : ∀ j, (e j).1 = b j) (v : Fin k → ℂ) :
    lift e (diagonal v) = diagonal (fun j => v (b j)) := by
  ext i j
  simp only [lift, submatrix_apply, kroneckerMap_apply, diagonal_apply, one_apply]
  by_cases h : i = j
  · subst h; simp [he]
  · have : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := fun ⟨h1, h2⟩ =>
      h (e.injective (Prod.ext h1 h2))
    by_cases h1 : (e i).1 = (e j).1
    · simp [h, h1, show ¬ (e i).2 = (e j).2 from fun h2 => this ⟨h1, h2⟩]
    · simp [h, h1]

end Lift

/-! ## Conversion to the `Width` vocabulary -/

theorem tr_eq {n : ℕ} (A : Mat ℂ n) : tr A = trace (Matrix.of A) := by
  rw [tr, sum_eq_finset]; rfl

theorem of_prod {n : ℕ} (A B : Mat ℂ n) :
    Matrix.of (prod A B) = Matrix.of A * Matrix.of B := by
  rw [prod_eq_mul, Equiv.apply_symm_apply]

theorem of_scalar {n : ℕ} (c : ℂ) : Matrix.of (scalar (n := n) c) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Width.scalar, Width.diag, one_apply, h]

theorem similar_of {n : ℕ} {A B : Mat ℂ n} (P Q : Matrix (Fin n) (Fin n) ℂ) (h1 : P * Q = 1)
    (h2 : Q * P = 1) (h : P * Matrix.of A * Q = Matrix.of B) : Width.Similar A B := by
  refine ⟨Matrix.of.symm P, Matrix.of.symm Q, ?_, ?_, ?_⟩ <;> apply Matrix.of.injective
  · rw [of_prod, of_scalar, one_smul]; simpa using h1
  · rw [of_prod, of_scalar, one_smul]; simpa using h2
  · rw [of_prod, of_prod]; simpa using h

theorem lin_succ {n r : ℕ} {S : Mat ℂ n → Prop} {T x : Mat ℂ n} (hx : S x) (h : Lin S r T) :
    Lin S (r + 1) T := by
  obtain ⟨A, c, hA, hT⟩ := h
  refine ⟨Fin.snoc A x, Fin.snoc c 0, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hA j
  · intro i j
    rw [hT, sum_eq_finset, sum_eq_finset, Fin.sum_univ_castSucc]
    simp

/-! ## The scalar-target orbit statements -/

def OrbitScalar (n : ℕ) := ∀ (D T : Mat ℂ n) k, 2 ≤ k → Blocks D k → (tr D = 0 → tr T = 0) →
  (∃ c, T = scalar c) → Lin (Width.Similar D) (if k = 2 then 4 else 3) T

def OrbitNonscalar (n : ℕ) := ∀ (D T : Mat ℂ n) k, 2 ≤ k → Blocks D k → (tr D = 0 → tr T = 0) →
  (¬ ∃ c, T = scalar c) → Lin (Width.Similar D) (if k = 2 then 4 else 3) T

/-- Scalar targets admit three scaled conjugates for every k ≥ 2. -/
theorem orbit_scalar_three {n : ℕ} (D : Mat ℂ n) (τ : ℂ) (k : ℕ) (hk : 2 ≤ k)
    (bl : Blocks D k) (htr : tr D = 0 → tr (scalar (n := n) τ) = 0) :
    Lin (Width.Similar D) 3 (scalar τ) := by
  obtain ⟨d, v, b, hd, hn, inj, cnt, P0, Q0, pq0, qp0, hD⟩ := bl
  have card : ∀ i, Fintype.card {j // b j = i} = d := by
    intro i
    rw [← cnt i, Fintype.card_subtype, Fin.univ_def]
    simp only [Finset.filter, Finset.card_mk, Multiset.filter_coe, Multiset.coe_card]
    congr 2
  let e : Fin n ≃ Fin k × Fin d := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (card i)).trans
      (Equiv.sigmaEquivProd _ _))
  have he : ∀ j, (e j).1 = b j := fun j => rfl
  let E : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => v (b j))
  have hE : Matrix.of (Width.diag fun j => v (b j)) = E := by
    ext i j; by_cases h : i = j <;> simp [E, Width.diag, h]
  -- D = P0 E Q0 in matrix form
  have hD' : Matrix.of P0 * E * Matrix.of Q0 = Matrix.of D := by
    rw [← hD, of_prod, of_prod, hE]
  have pq : Matrix.of P0 * Matrix.of Q0 = 1 := by rw [← of_prod, pq0, of_scalar, one_smul]
  have qp : Matrix.of Q0 * Matrix.of P0 = 1 := by rw [← of_prod, qp0, of_scalar, one_smul]
  have hEd : E = Matrix.of Q0 * Matrix.of D * Matrix.of P0 := by
    rw [← hD']
    simp only [← Matrix.mul_assoc, qp, Matrix.one_mul]
    rw [Matrix.mul_assoc, qp, Matrix.mul_one]
  -- traces
  have trD : tr D = d * ∑ i, v i := by
    rw [tr_eq, ← hD', Matrix.trace_mul_cycle, qp, Matrix.one_mul]
    simp only [E, trace_diagonal]
    rw [show (fun j => v (b j)) = fun j => v (e j).1 from rfl,
      Equiv.sum_comp e (fun x => v x.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  have trT : tr (scalar (n := n) τ) = n * τ := by
    rw [tr_eq, of_scalar]; simp [mul_comm]
  have npos : (n : ℂ) ≠ 0 := by
    have : 0 < n := by rw [hn]; exact Nat.mul_pos (by omega) hd
    exact_mod_cast this.ne'
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S * ∑ i, v i = k * τ := by
    by_cases h : ∑ i, v i = 0
    · refine ⟨0, ?_⟩
      have h0 := htr (by rw [trD, h, mul_zero])
      rw [trT] at h0
      have : τ = 0 := (mul_eq_zero.mp h0).resolve_left npos
      simp [this]
    · exact ⟨k * τ / ∑ i, v i, div_mul_cancel₀ _ h⟩
  obtain ⟨c, P, Q, hPQ, hsum⟩ := core hk v inj τ S hS
  refine ⟨fun t => Matrix.of.symm (lift e (P t * diagonal v * Q t)), c, fun t => ?_, fun i j => ?_⟩
  · refine similar_of (lift e (P t) * Matrix.of Q0) (Matrix.of P0 * lift e (Q t)) ?_ ?_ ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of Q0), qp, Matrix.one_mul, ← lift_mul,
        (hPQ t).1, lift_one]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lift e (Q t)), ← lift_mul, (hPQ t).2, lift_one,
        Matrix.one_mul, pq]
    · rw [Equiv.apply_symm_apply, lift_mul, lift_mul, lift_diagonal e b he]
      change _ = _ * E * _
      rw [hEd]
      simp only [Matrix.mul_assoc]
  · have h := congrArg (lift e) hsum
    rw [lift_smul, lift_one, lift_sum] at h
    have h' := congrFun (congrFun h i) j
    rw [← of_scalar] at h'
    rw [sum_eq_finset]
    simpa [Matrix.sum_apply] using h'

theorem orbit_scalar (n : ℕ) : OrbitScalar n := by
  intro D T k hk bl htr ⟨τ, hT⟩
  subst hT
  have three := orbit_scalar_three D τ k hk bl htr
  have refl : Width.Similar D D :=
    similar_of 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1) (by simp)
  split
  · exact lin_succ refl three
  · exact three

theorem orbit_of_nonscalar (n : ℕ) (h : OrbitNonscalar n) : Orbit ℂ n := by
  intro D T k hk bl htr
  by_cases hs : ∃ c, T = scalar c
  · exact orbit_scalar n D T k hk bl htr hs
  · exact h D T k hk bl htr hs

/-- info: 'ScalarDirect.orbit_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orbit_scalar

/-- info: 'ScalarDirect.orbit_of_nonscalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orbit_of_nonscalar

/-- info: 'ScalarDirect.diag_prescribe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diag_prescribe

end ScalarDirect
