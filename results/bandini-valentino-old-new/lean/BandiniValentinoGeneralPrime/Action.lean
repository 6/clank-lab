import BandiniValentinoGeneralPrime.Statements
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Valuation Arithmetic, $\mathrm{GL}_2(K)$-Action Laws, and Equivariant Vertex Norms

Establishes Step 1 and Step 2 of the proof:
- Basic arithmetic for `degK` on `RatFunc F` and `InftyDegree F L`.
- Closure of `IsOInfty` and `IsGL2OInfty` under ring/group operations.
- Exact left group-action laws `symAct_one` and `symAct_mul` via `MvPolynomial.aeval`.
- Well-definedness (`doubledVertexNorm_mul_scalarGL_gl2OInfty`) and equivariance
  (`doubledVertexNorm_equivariant`) of the doubled vertex norm `doubledVertexNorm`.
- Basic properties of `doubledRayEdgeNorm` and `doubledW2Norm`.
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators Matrix

section DegKLemmas

variable {F : Type*} [Field F]

lemma degK_zero : degK (0 : RatFunc F) = ⊥ := by
  simp [degK]

lemma degK_of_ne_zero {x : RatFunc F} (hx : x ≠ 0) :
    degK x = (RatFunc.intDegree x : ℤ) := by
  simp [degK, hx]

lemma degK_eq_bot_iff {x : RatFunc F} : degK x = ⊥ ↔ x = 0 := by
  classical
  unfold degK
  split_ifs with h
  · simp [h]
  · simp [h]

lemma degK_one : degK (1 : RatFunc F) = (0 : ℤ) := by
  have h1 : (1 : RatFunc F) ≠ 0 := one_ne_zero
  rw [degK_of_ne_zero h1, RatFunc.intDegree_one]

lemma degK_neg (x : RatFunc F) : degK (-x) = degK x := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [degK]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [degK_of_ne_zero hnx, degK_of_ne_zero hx, RatFunc.intDegree_neg]

lemma degK_mul (x y : RatFunc F) : degK (x * y) = degK x + degK y := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [degK]
  · by_cases hy : y = 0
    · subst hy; simp [degK]
    · rw [degK_of_ne_zero (mul_ne_zero hx hy), degK_of_ne_zero hx, degK_of_ne_zero hy,
        RatFunc.intDegree_mul hx hy]
      rfl

lemma degK_add_le (x y : RatFunc F) : degK (x + y) ≤ max (degK x) (degK y) := by
  classical
  by_cases hxy : x + y = 0
  · rw [hxy, degK_zero]; exact bot_le
  · by_cases hx : x = 0
    · subst hx; simp [degK]
    · by_cases hy : y = 0
      · subst hy; simp [degK]
      · rw [degK_of_ne_zero hxy, degK_of_ne_zero hx, degK_of_ne_zero hy]
        have h := RatFunc.intDegree_add_le hy hxy
        exact WithBot.coe_le_coe.mpr h

lemma degK_sub_le (x y : RatFunc F) : degK (x - y) ≤ max (degK x) (degK y) := by
  rw [sub_eq_add_neg, ← degK_neg y]
  exact degK_add_le x (-y)

lemma degK_inv (x : RatFunc F) (hx : x ≠ 0) :
    degK x⁻¹ = (-RatFunc.intDegree x : ℤ) := by
  have h1 : degK (x * x⁻¹) = (0 : ℤ) := by
    rw [mul_inv_cancel₀ hx, degK_one]
  rw [degK_mul, degK_of_ne_zero hx, degK_of_ne_zero (inv_ne_zero hx)] at h1
  have h2 : RatFunc.intDegree x + RatFunc.intDegree x⁻¹ = 0 := WithBot.coe_injective h1
  rw [degK_of_ne_zero (inv_ne_zero hx)]
  congr 1
  omega

lemma degK_algebraMap_poly_of_ne_zero {p : F[X]} (hp : p ≠ 0) :
    degK (algebraMap F[X] (RatFunc F) p) = ((p.natDegree : ℤ) : WithBot ℤ) := by
  have hne : algebraMap F[X] (RatFunc F) p ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hp
  rw [degK_of_ne_zero hne, RatFunc.intDegree_polynomial]

lemma degK_X : degK (RatFunc.X : RatFunc F) = (1 : ℤ) := by
  rw [degK_of_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X]

lemma degK_pow_of_ne_zero {x : RatFunc F} (hx : x ≠ 0) (k : ℕ) :
    degK (x ^ k) = (((k : ℤ) * RatFunc.intDegree x : ℤ) : WithBot ℤ) := by
  induction k with
  | zero =>
    simp [degK_one]
  | succ k ih =>
    rw [pow_succ, degK_mul, ih, degK_of_ne_zero hx, ← WithBot.coe_add]
    congr 1
    push_cast
    ring

lemma degK_zpow {x : RatFunc F} (hx : x ≠ 0) (k : ℤ) :
    degK (x ^ k) = ((k * RatFunc.intDegree x : ℤ) : WithBot ℤ) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact degK_pow_of_ne_zero hx n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [degK_inv _ (pow_ne_zero _ hx)]
    have hp := degK_pow_of_ne_zero hx (n + 1)
    rw [degK_of_ne_zero (pow_ne_zero _ hx)] at hp
    have heq := WithBot.coe_injective hp
    rw [heq]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

lemma isOInfty_zero : IsOInfty (0 : RatFunc F) := by
  unfold IsOInfty
  rw [degK_zero]
  exact bot_le

lemma isOInfty_one : IsOInfty (1 : RatFunc F) := by
  unfold IsOInfty
  rw [degK_one]

lemma isOInfty_neg {x : RatFunc F} (hx : IsOInfty x) : IsOInfty (-x) := by
  unfold IsOInfty at hx ⊢
  rwa [degK_neg]

lemma isOInfty_add {x y : RatFunc F} (hx : IsOInfty x) (hy : IsOInfty y) :
    IsOInfty (x + y) :=
  le_trans (degK_add_le x y) (max_le hx hy)

lemma isOInfty_sub {x y : RatFunc F} (hx : IsOInfty x) (hy : IsOInfty y) :
    IsOInfty (x - y) :=
  le_trans (degK_sub_le x y) (max_le hx hy)

lemma isOInfty_mul {x y : RatFunc F} (hx : IsOInfty x) (hy : IsOInfty y) :
    IsOInfty (x * y) := by
  unfold IsOInfty at hx hy ⊢
  rw [degK_mul]
  exact (add_le_add hx hy).trans (by simp)

lemma isOInfty_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc F)
    (hf : ∀ i ∈ s, IsOInfty (f i)) : IsOInfty (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOInfty_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isOInfty_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isGL2OInfty_one : IsGL2OInfty (1 : GL (Fin 2) (RatFunc F)) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [isOInfty_one, isOInfty_zero]
  · simp [degK_one]

lemma isGL2OInfty_mul {u v : GL (Fin 2) (RatFunc F)}
    (hu : IsGL2OInfty u) (hv : IsGL2OInfty v) : IsGL2OInfty (u * v) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change IsOInfty (∑ k : Fin 2, u.1 i k * v.1 k j)
    exact isOInfty_sum _ _ fun k _ => isOInfty_mul (hu.1 i k) (hv.1 k j)
  · have hdet : (u * v).det.1 = u.det.1 * v.det.1 := by
      simp [Matrix.GeneralLinearGroup.det]
    rw [hdet, degK_mul, hu.2, hv.2]
    rfl

lemma isGL2OInfty_inv {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u) :
    IsGL2OInfty u⁻¹ := by
  have hdet_ne : u.det.1 ≠ 0 := u.det.ne_zero
  have hdet_eq : u.1.det = u.det.1 := rfl
  have hdet_int : RatFunc.intDegree u.det.1 = 0 := by
    have := hu.2
    rw [degK_of_ne_zero hdet_ne] at this
    exact WithBot.coe_injective this
  have hdet_inv : degK u.det.1⁻¹ = (0 : ℤ) := by
    rw [degK_inv _ hdet_ne, hdet_int]
    rfl
  have hinv_mat : u⁻¹.1 = u.det.1⁻¹ • Matrix.adjugate u.1 := by
    have h1 : u.1 * (u.det.1⁻¹ • Matrix.adjugate u.1) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet_eq,
        smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have h2 : u⁻¹.1 * (u.1 * (u.det.1⁻¹ • Matrix.adjugate u.1)) = u⁻¹.1 := by rw [h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc] at h2
    have h3 : u⁻¹.1 * u.1 = 1 := by
      change (u⁻¹ * u).1 = (1 : GL (Fin 2) (RatFunc F)).1
      rw [inv_mul_cancel]
    rw [h3, Matrix.one_mul] at h2
    exact h2.symm
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hinv_mat]
    change IsOInfty (u.det.1⁻¹ * Matrix.adjugate u.1 i j)
    refine isOInfty_mul (by unfold IsOInfty; rw [hdet_inv]) ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    · exact hu.1 1 1
    · exact isOInfty_neg (hu.1 0 1)
    · exact isOInfty_neg (hu.1 1 0)
    · exact hu.1 0 0
  · have hdet : u⁻¹.det.1 = u.det.1⁻¹ := by
      simp [Matrix.GeneralLinearGroup.det]
    rw [hdet, hdet_inv]

end DegKLemmas

section InftyDegreeLemmas

variable {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]

lemma InftyDegree.deg_one (ν : InftyDegree F L) : ν.deg 1 = (0 : ℝ) := by
  have h := ν.deg_algebraMap 1
  simp only [map_one, one_ne_zero, ↓reduceIte, RatFunc.intDegree_one, Int.cast_zero] at h
  exact h

lemma InftyDegree.deg_ne_bot_of_ne_zero (ν : InftyDegree F L) {x : L} (hx : x ≠ 0) :
    ν.deg x ≠ ⊥ :=
  fun h => hx (ν.eq_zero_of_deg_bot x h)

lemma InftyDegree.deg_neg_one (ν : InftyDegree F L) : ν.deg (-1 : L) = (0 : ℝ) := by
  have h1 : ν.deg ((-1 : L) * (-1 : L)) = (0 : ℝ) := by
    rw [neg_mul_neg, mul_one, ν.deg_one]
  rw [ν.deg_mul] at h1
  have hne : ν.deg (-1 : L) ≠ ⊥ := ν.deg_ne_bot_of_ne_zero (neg_ne_zero.mpr one_ne_zero)
  cases hd : ν.deg (-1 : L) with
  | bot => exact absurd hd hne
  | coe r =>
    rw [hd] at h1
    have hr : r + r = 0 := WithBot.coe_injective h1
    have hr0 : r = 0 := by linarith
    subst hr0
    rfl

lemma InftyDegree.deg_neg (ν : InftyDegree F L) (x : L) : ν.deg (-x) = ν.deg x := by
  rw [neg_eq_neg_one_mul, ν.deg_mul, ν.deg_neg_one, WithBot.coe_zero, zero_add]

lemma InftyDegree.deg_sub_le (ν : InftyDegree F L) (x y : L) :
    ν.deg (x - y) ≤ max (ν.deg x) (ν.deg y) := by
  rw [sub_eq_add_neg, ← ν.deg_neg y]
  exact ν.deg_add_le x (-y)

lemma InftyDegree.deg_sum_le (ν : InftyDegree F L) {ι : Type*} (s : Finset ι) (f : ι → L)
    (B : WithBot ℝ) (h : ∀ i ∈ s, ν.deg (f i) ≤ B) :
    ν.deg (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ν.deg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (ν.deg_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma InftyDegree.deg_inv (ν : InftyDegree F L) {x : L} (hx : x ≠ 0) :
    ν.deg x⁻¹ + ν.deg x = (0 : ℝ) := by
  rw [← ν.deg_mul, inv_mul_cancel₀ hx, ν.deg_one]

lemma InftyDegree.deg_algebraMap_le_zero_of_isOInfty (ν : InftyDegree F L)
    {x : RatFunc F} (hx : IsOInfty x) :
    ν.deg (algebraMap (RatFunc F) L x) ≤ (0 : ℝ) := by
  classical
  rw [ν.deg_algebraMap]
  split_ifs with hx0
  · exact bot_le
  · unfold IsOInfty at hx
    rw [degK_of_ne_zero hx0] at hx
    have hle : RatFunc.intDegree x ≤ 0 := WithBot.coe_le_coe.mp hx
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast hle)

lemma InftyDegree.deg_algebraMap_poly (ν : InftyDegree F L) (p : F[X]) (hp : p ≠ 0) :
    ν.deg (algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) p)) =
      ((p.natDegree : ℝ) : WithBot ℝ) := by
  have hne : algebraMap F[X] (RatFunc F) p ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hp
  rw [ν.deg_algebraMap]
  simp only [hne, ↓reduceIte, RatFunc.intDegree_polynomial, Int.cast_natCast]

lemma InftyDegree.deg_algebraMap_zpow (ν : InftyDegree F L)
    {x : RatFunc F} (hx : x ≠ 0) (k : ℤ) :
    ν.deg (algebraMap (RatFunc F) L (x ^ k)) =
      (((k * RatFunc.intDegree x : ℤ) : ℝ) : WithBot ℝ) := by
  have hne : x ^ k ≠ 0 := zpow_ne_zero k hx
  rw [ν.deg_algebraMap]
  simp only [hne, ↓reduceIte]
  have hdk := degK_zpow hx k
  rw [degK_of_ne_zero hne] at hdk
  rw [WithBot.coe_injective hdk]

end InftyDegreeLemmas

section SymActLaws

variable {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]

/-- Monomial exponent $(i, n - i)$ as a `Fin 2 →₀ ℕ`. -/
noncomputable def monomExp (n : ℕ) (i : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.1, n - i.1]

/-- Monomial $X^i Y^{n-i} \in K[X, Y]$. -/
noncomputable def monomXY (F : Type*) [Field F] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin 2) (RatFunc F) :=
  MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (n - (i : ℕ))

/-- Algebra endomorphism of $K[X, Y]$ substituting $X \mapsto M_{00}X + M_{01}Y$,
$Y \mapsto M_{10}X + M_{11}Y$. -/
noncomputable def substMat (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) :
    MvPolynomial (Fin 2) (RatFunc F) →ₐ[RatFunc F] MvPolynomial (Fin 2) (RatFunc F) :=
  MvPolynomial.aeval (matLinForm M)

lemma substMat_X (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) (r : Fin 2) :
    substMat M (MvPolynomial.X r) = matLinForm M r := by
  simp [substMat]

lemma substMat_C (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) (a : RatFunc F) :
    substMat M (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [substMat, MvPolynomial.algebraMap_eq]

lemma substMat_monomXY (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) (n : ℕ) (i : Fin (n + 1)) :
    substMat M (monomXY F n i) =
      (matLinForm M 0) ^ (i : ℕ) * (matLinForm M 1) ^ (n - (i : ℕ)) := by
  simp [monomXY, substMat]

lemma substMat_one :
    substMat (1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) = AlgHom.id (RatFunc F) _ := by
  apply MvPolynomial.algHom_ext
  intro r
  fin_cases r <;> simp [substMat, matLinForm]

lemma substMat_comp (left right : Matrix (Fin 2) (Fin 2) (RatFunc F)) :
    (substMat right).comp (substMat left) = substMat (left * right) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [AlgHom.comp_apply, substMat_X]
  fin_cases r <;>
    simp only [matLinForm, map_add, map_mul, substMat_C, substMat_X,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

lemma matLinForm_isHomogeneous (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) (r : Fin 2) :
    (matLinForm M r).IsHomogeneous 1 := by
  unfold matLinForm
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (M r 0)).mul
      (MvPolynomial.isHomogeneous_X (RatFunc F) (0 : Fin 2))
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (M r 1)).mul
      (MvPolynomial.isHomogeneous_X (RatFunc F) (1 : Fin 2))

lemma substMat_monomXY_isHomogeneous (M : Matrix (Fin 2) (Fin 2) (RatFunc F))
    (n : ℕ) (i : Fin (n + 1)) :
    (substMat M (monomXY F n i)).IsHomogeneous n := by
  rw [substMat_monomXY]
  have h0 := (matLinForm_isHomogeneous M 0).pow (i : ℕ)
  have h1 := (matLinForm_isHomogeneous M 1).pow (n - (i : ℕ))
  have hmul := h0.mul h1
  have hsum : 1 * (i : ℕ) + 1 * (n - (i : ℕ)) = n := by omega
  rwa [hsum] at hmul

lemma monomXY_eq_monomial (n : ℕ) (i : Fin (n + 1)) :
    monomXY F n i = MvPolynomial.monomial (monomExp n i) 1 := by
  unfold monomXY monomExp
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : RatFunc F)) ?_
  ext r
  fin_cases r <;> simp

lemma eq_sum_monomXY_of_isHomogeneous {n : ℕ} {Q : MvPolynomial (Fin 2) (RatFunc F)}
    (hQ : Q.IsHomogeneous n) :
    Q = ∑ j : Fin (n + 1), MvPolynomial.C (Q.coeff (monomExp n j)) * monomXY F n j := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin (n + 1),
      (MvPolynomial.C (Q.coeff (monomExp n j)) * monomXY F n j).coeff d =
        if d = monomExp n j then Q.coeff (monomExp n j) else 0 := by
    intro j
    rw [monomXY_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : monomExp n j = d
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hd : Q.coeff d = 0
  · rw [hd]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rw [← h, hd]
    · rfl
  · have hdeg : ∑ r : Fin 2, d r = n := by
      have h' := hQ hd
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h'
    rw [Fin.sum_univ_two] at hdeg
    have hlt : d 0 < n + 1 := by omega
    let j0 : Fin (n + 1) := ⟨d 0, hlt⟩
    have hj0 : d = monomExp n j0 := by
      ext r
      fin_cases r
      · simp [monomExp, j0]
      · simp [monomExp, j0]; omega
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro j _ hne
      have hne' : d ≠ monomExp n j := by
        intro heq
        apply hne
        ext
        have h0 := congr_arg (fun f => f 0) heq
        simpa [monomExp, j0] using h0.symm
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot

lemma evalHom_zero (n : ℕ) (ω : Fin (n + 1) → L) :
    evalHom (F := F) n ω 0 = 0 := by
  simp [evalHom]

lemma evalHom_add (n : ℕ) (ω : Fin (n + 1) → L) (Q₁ Q₂ : MvPolynomial (Fin 2) (RatFunc F)) :
    evalHom n ω (Q₁ + Q₂) = evalHom n ω Q₁ + evalHom n ω Q₂ := by
  unfold evalHom
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma evalHom_C_mul (n : ℕ) (ω : Fin (n + 1) → L) (a : RatFunc F)
    (Q : MvPolynomial (Fin 2) (RatFunc F)) :
    evalHom n ω (MvPolynomial.C a * Q) = algebraMap (RatFunc F) L a * evalHom n ω Q := by
  unfold evalHom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.coeff_C_mul, map_mul, mul_assoc]

lemma evalHom_sum {ι : Type*} (n : ℕ) (ω : Fin (n + 1) → L) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) (RatFunc F)) :
    evalHom n ω (∑ i ∈ s, f i) = ∑ i ∈ s, evalHom n ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalHom_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalHom_add, ih, Finset.sum_insert ha]

lemma evalHom_monomXY (n : ℕ) (ω : Fin (n + 1) → L) (i : Fin (n + 1)) :
    evalHom n ω (monomXY F n i) = ω i := by
  unfold evalHom
  rw [monomXY_eq_monomial]
  rw [Finset.sum_eq_single i]
  · change algebraMap (RatFunc F) L ((MvPolynomial.monomial (monomExp n i) 1).coeff (monomExp n i)) * ω i = ω i
    rw [MvPolynomial.coeff_monomial]
    simp
  · intro j _ hji
    change algebraMap (RatFunc F) L ((MvPolynomial.monomial (monomExp n i) 1).coeff (monomExp n j)) * ω j = 0
    have hne : monomExp n i ≠ monomExp n j := by
      intro heq
      apply hji
      ext
      have h0 := congr_arg (fun f => f 0) heq
      simpa [monomExp] using h0.symm
    rw [MvPolynomial.coeff_monomial]
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma evalHom_substMat_of_isHomogeneous (M : Matrix (Fin 2) (Fin 2) (RatFunc F))
    {n : ℕ} (ω : Fin (n + 1) → L) {Q : MvPolynomial (Fin 2) (RatFunc F)}
    (hQ : Q.IsHomogeneous n) :
    evalHom n ω (substMat M Q) =
      evalHom n (fun j => evalHom n ω (substMat M (monomXY F n j))) Q := by
  conv_lhs => rw [eq_sum_monomXY_of_isHomogeneous hQ]
  rw [map_sum, evalHom_sum]
  change ∑ j : Fin (n + 1), evalHom n ω (substMat M (MvPolynomial.C (Q.coeff (monomExp n j)) * monomXY F n j)) =
    ∑ j : Fin (n + 1), algebraMap (RatFunc F) L (Q.coeff (monomExp n j)) *
      evalHom n ω (substMat M (monomXY F n j))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, substMat_C, evalHom_C_mul]

lemma symAct_eq_substMat (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F))
    (ω : Fin (n + 1) → L) (i : Fin (n + 1)) :
    symAct n m g ω i =
      algebraMap (RatFunc F) L (g.det.1 ^ ((1 : ℤ) - m)) *
        evalHom n ω (substMat g.1 (monomXY F n i)) := by
  simp [symAct, substMat_monomXY]

lemma symAct_one (n : ℕ) (m : ℤ) (ω : Fin (n + 1) → L) :
    symAct n m (1 : GL (Fin 2) (RatFunc F)) ω = ω := by
  ext i
  rw [symAct_eq_substMat]
  have h1 : (1 : GL (Fin 2) (RatFunc F)).1 = 1 := rfl
  have hd : (1 : GL (Fin 2) (RatFunc F)).det.1 = 1 := by simp [Matrix.GeneralLinearGroup.det]
  rw [h1, hd, one_zpow, map_one, one_mul, substMat_one, AlgHom.id_apply, evalHom_monomXY]

lemma symAct_mul (n : ℕ) (m : ℤ) (g₁ g₂ : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    symAct n m (g₁ * g₂) ω = symAct n m g₁ (symAct n m g₂ ω) := by
  ext i
  rw [symAct_eq_substMat, symAct_eq_substMat]
  have hmul_val : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
  have hdet : (g₁ * g₂).det.1 = g₁.det.1 * g₂.det.1 := by
    simp [Matrix.GeneralLinearGroup.det]
  rw [hmul_val, hdet, mul_zpow, map_mul]
  have hcomp : substMat (g₁.1 * g₂.1) (monomXY F n i) =
      substMat g₂.1 (substMat g₁.1 (monomXY F n i)) := by
    rw [← substMat_comp, AlgHom.comp_apply]
  rw [hcomp, evalHom_substMat_of_isHomogeneous g₂.1 ω (substMat_monomXY_isHomogeneous g₁.1 n i)]
  have hpull : evalHom n (symAct n m g₂ ω) (substMat g₁.1 (monomXY F n i)) =
      algebraMap (RatFunc F) L (g₂.det.1 ^ ((1 : ℤ) - m)) *
        evalHom n (fun j => evalHom n ω (substMat g₂.1 (monomXY F n j)))
          (substMat g₁.1 (monomXY F n i)) := by
    change ∑ j : Fin (n + 1), algebraMap (RatFunc F) L ((substMat g₁.1 (monomXY F n i)).coeff (monomExp n j)) *
        symAct n m g₂ ω j =
      algebraMap (RatFunc F) L (g₂.det.1 ^ ((1 : ℤ) - m)) *
        ∑ j : Fin (n + 1), algebraMap (RatFunc F) L ((substMat g₁.1 (monomXY F n i)).coeff (monomExp n j)) *
          evalHom n ω (substMat g₂.1 (monomXY F n j))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symAct_eq_substMat]
    ring
  rw [hpull]
  ring

lemma symAct_zero (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) :
    symAct n m g (0 : Fin (n + 1) → L) = 0 := by
  ext i
  simp [symAct, evalHom]

lemma symAct_add (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) (ω₁ ω₂ : Fin (n + 1) → L) :
    symAct n m g (ω₁ + ω₂) = symAct n m g ω₁ + symAct n m g ω₂ := by
  ext i
  simp only [symAct, evalHom, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma symAct_neg (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    symAct n m g (-ω) = -symAct n m g ω := by
  ext i
  simp only [symAct, evalHom, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma symAct_smul (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) (a : L) (ω : Fin (n + 1) → L) :
    symAct n m g (a • ω) = a • symAct n m g ω := by
  ext i
  simp only [symAct, evalHom, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma symAct_sum {ι : Type*} (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) (s : Finset ι)
    (f : ι → Fin (n + 1) → L) :
    symAct n m g (∑ i ∈ s, f i) = ∑ i ∈ s, symAct n m g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symAct_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symAct_add, ih, Finset.sum_insert ha]

lemma scalarGL_val (lam : (RatFunc F)ˣ) :
    (scalarGL lam).1 = Matrix.scalar (Fin 2) lam.1 := rfl

lemma scalarGL_det (lam : (RatFunc F)ˣ) :
    (scalarGL lam).det.1 = lam.1 ^ 2 := by
  simp [scalarGL, Matrix.GeneralLinearGroup.det, Matrix.scalar_apply, pow_two]

lemma symAct_scalarGL (n : ℕ) (m : ℤ) (lam : (RatFunc F)ˣ) (ω : Fin (n + 1) → L) :
    symAct n m (scalarGL lam) ω =
      algebraMap (RatFunc F) L (lam.1 ^ ((n + 2 : ℤ) - 2 * m)) • ω := by
  ext i
  rw [symAct_eq_substMat, scalarGL_det]
  have hlin : ∀ r : Fin 2, matLinForm (scalarGL lam).1 r = MvPolynomial.C lam.1 * MvPolynomial.X r := by
    intro r
    fin_cases r <;> simp [matLinForm, scalarGL_val, Matrix.scalar_apply]
  have hsub : substMat (scalarGL lam).1 (monomXY F n i) =
      MvPolynomial.C (lam.1 ^ n) * monomXY F n i := by
    rw [substMat_monomXY, hlin 0, hlin 1, mul_pow, mul_pow, ← map_pow, ← map_pow]
    unfold monomXY
    have hpow : lam.1 ^ (i : ℕ) * lam.1 ^ (n - (i : ℕ)) = lam.1 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
    let C' := (MvPolynomial.C (σ := Fin 2) (R := RatFunc F))
    change (C' (lam.1 ^ (i : ℕ)) * MvPolynomial.X (0 : Fin 2) ^ (i : ℕ)) *
        (C' (lam.1 ^ (n - (i : ℕ))) * MvPolynomial.X (1 : Fin 2) ^ (n - (i : ℕ))) =
      C' (lam.1 ^ n) * (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (i : ℕ)))
    calc
      (C' (lam.1 ^ (i : ℕ)) * MvPolynomial.X (0 : Fin 2) ^ (i : ℕ)) *
          (C' (lam.1 ^ (n - (i : ℕ))) * MvPolynomial.X (1 : Fin 2) ^ (n - (i : ℕ)))
          = (C' (lam.1 ^ (i : ℕ)) * C' (lam.1 ^ (n - (i : ℕ)))) *
              (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (i : ℕ))) := by ring
      _ = C' (lam.1 ^ n) * (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (n - (i : ℕ))) := by
            rw [← map_mul, hpow]
  rw [hsub, evalHom_C_mul, evalHom_monomXY]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← map_mul]
  congr 2
  have h1 : (lam.1 ^ 2) ^ ((1 : ℤ) - m) * lam.1 ^ n = lam.1 ^ ((n + 2 : ℤ) - 2 * m) := by
    rw [← zpow_natCast lam.1 2, ← zpow_natCast lam.1 n, ← zpow_mul, ← zpow_add₀ lam.ne_zero]
    congr 1
    ring
  exact h1

end SymActLaws

section NormLemmas

variable {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]

lemma baseNorm_zero (ν : InftyDegree F L) (n : ℕ) :
    baseNorm ν (0 : Fin (n + 1) → L) = ⊥ := by
  unfold baseNorm
  simp [ν.deg_zero]

lemma baseNorm_le_iff (ν : InftyDegree F L) {n : ℕ} (ω : Fin (n + 1) → L) (B : WithBot ℝ) :
    baseNorm ν ω ≤ B ↔ ∀ i : Fin (n + 1), ν.deg (ω i) ≤ B := by
  unfold baseNorm
  simp [Finset.sup_le_iff]

lemma deg_le_baseNorm (ν : InftyDegree F L) {n : ℕ} (ω : Fin (n + 1) → L) (i : Fin (n + 1)) :
    ν.deg (ω i) ≤ baseNorm ν ω :=
  Finset.le_sup (f := fun j : Fin (n + 1) => ν.deg (ω j)) (Finset.mem_univ i)

lemma baseNorm_eq_bot_iff (ν : InftyDegree F L) {n : ℕ} (ω : Fin (n + 1) → L) :
    baseNorm ν ω = ⊥ ↔ ω = 0 := by
  constructor
  · intro h
    ext i
    have hi : ν.deg (ω i) ≤ ⊥ := h ▸ deg_le_baseNorm ν ω i
    exact ν.eq_zero_of_deg_bot _ (le_bot_iff.mp hi)
  · rintro rfl
    exact baseNorm_zero ν n

lemma baseNorm_neg (ν : InftyDegree F L) {n : ℕ} (ω : Fin (n + 1) → L) :
    baseNorm ν (-ω) = baseNorm ν ω := by
  unfold baseNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  exact ν.deg_neg (ω i)

lemma baseNorm_add_le (ν : InftyDegree F L) {n : ℕ} (ω₁ ω₂ : Fin (n + 1) → L) :
    baseNorm ν (ω₁ + ω₂) ≤ max (baseNorm ν ω₁) (baseNorm ν ω₂) := by
  rw [baseNorm_le_iff]
  intro i
  exact le_trans (ν.deg_add_le (ω₁ i) (ω₂ i))
    (max_le_max (deg_le_baseNorm ν ω₁ i) (deg_le_baseNorm ν ω₂ i))

lemma baseNorm_sum_le (ν : InftyDegree F L) {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → Fin (n + 1) → L) (B : WithBot ℝ) (h : ∀ i ∈ s, baseNorm ν (f i) ≤ B) :
    baseNorm ν (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [baseNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (baseNorm_add_le ν _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma baseNorm_smul (ν : InftyDegree F L) {n : ℕ} (a : L) (ω : Fin (n + 1) → L) :
    baseNorm ν (a • ω) = ν.deg a + baseNorm ν ω := by
  by_cases ha : a = 0
  · subst ha; simp [ν.deg_zero, baseNorm_zero]
  · by_cases hω : ω = 0
    · subst hω; simp [baseNorm_zero]
    · apply le_antisymm
      · rw [baseNorm_le_iff]
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, ν.deg_mul]
        exact add_le_add le_rfl (deg_le_baseNorm ν ω i)
      · have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin (n + 1) => ν.deg (ω j))
        change ν.deg a + Finset.univ.sup (fun j : Fin (n + 1) => ν.deg (ω j)) ≤ baseNorm ν (a • ω)
        rw [hi, ← ν.deg_mul]
        exact deg_le_baseNorm ν (a • ω) i

/-- Helper: every coefficient of a product of `IsOInfty`-coefficient multivariate polynomials
is again in `IsOInfty`. -/
lemma coeff_isOInfty_mul {P Q : MvPolynomial (Fin 2) (RatFunc F)}
    (hP : ∀ d, IsOInfty (P.coeff d)) (hQ : ∀ d, IsOInfty (Q.coeff d)) :
    ∀ d, IsOInfty ((P * Q).coeff d) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  exact isOInfty_sum _ _ fun x _ => isOInfty_mul (hP x.1) (hQ x.2)

lemma coeff_isOInfty_pow {P : MvPolynomial (Fin 2) (RatFunc F)}
    (hP : ∀ d, IsOInfty (P.coeff d)) : ∀ k d, IsOInfty ((P ^ k).coeff d)
  | 0, d => by
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact isOInfty_one
    · exact isOInfty_zero
  | k + 1, d => by
    rw [pow_succ]
    exact coeff_isOInfty_mul (coeff_isOInfty_pow hP k) hP d

lemma coeff_isOInfty_matLinForm {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u) (r : Fin 2) :
    ∀ d, IsOInfty ((matLinForm u.1 r).coeff d) := by
  intro d
  unfold matLinForm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  refine isOInfty_add (isOInfty_mul (hu.1 r 0) ?_) (isOInfty_mul (hu.1 r 1) ?_)
  · rw [MvPolynomial.coeff_X]
    split_ifs <;> [exact isOInfty_one; exact isOInfty_zero]
  · rw [MvPolynomial.coeff_X]
    split_ifs <;> [exact isOInfty_one; exact isOInfty_zero]

lemma baseNorm_gl2OInfty_le (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u) (ω : Fin (n + 1) → L) :
    baseNorm ν (symAct n m u ω) ≤ baseNorm ν ω := by
  rw [baseNorm_le_iff]
  intro i
  unfold symAct
  rw [ν.deg_mul]
  have hdet0 : RatFunc.intDegree u.det.1 = 0 := by
    have := hu.2
    rw [degK_of_ne_zero u.det.ne_zero] at this
    exact WithBot.coe_injective this
  have hdet_deg : ν.deg (algebraMap (RatFunc F) L (u.det.1 ^ ((1 : ℤ) - m))) = (0 : ℝ) := by
    rw [ν.deg_algebraMap_zpow u.det.ne_zero, hdet0, mul_zero, Int.cast_zero]
  rw [hdet_deg, WithBot.coe_zero, zero_add]
  unfold evalHom
  refine ν.deg_sum_le Finset.univ _ (baseNorm ν ω) fun j _ => ?_
  rw [ν.deg_mul]
  have hcoeff : IsOInfty (((matLinForm u.1 0) ^ (i : ℕ) * (matLinForm u.1 1) ^ (n - (i : ℕ))).coeff
      (Finsupp.equivFunOnFinite.symm ![j.1, n - j.1])) :=
    coeff_isOInfty_mul
      (coeff_isOInfty_pow (coeff_isOInfty_matLinForm hu 0) (i : ℕ))
      (coeff_isOInfty_pow (coeff_isOInfty_matLinForm hu 1) (n - (i : ℕ))) _
  have hle0 := ν.deg_algebraMap_le_zero_of_isOInfty hcoeff
  have hleω := deg_le_baseNorm ν ω j
  exact (add_le_add hle0 hleω).trans (by simp)

/-- **Step 1a:** $\mathrm{GL}_2(\mathcal{O}_\infty)$ acts isometrically on `baseNorm`. -/
lemma baseNorm_gl2OInfty_eq (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u) (ω : Fin (n + 1) → L) :
    baseNorm ν (symAct n m u ω) = baseNorm ν ω := by
  apply le_antisymm
  · exact baseNorm_gl2OInfty_le ν m hu ω
  · have h := baseNorm_gl2OInfty_le ν m (isGL2OInfty_inv hu) (symAct n m u ω)
    rwa [← symAct_mul, inv_mul_cancel, symAct_one] at h

/-- **Step 1b (Well-definedness):** `doubledVertexNorm` depends only on the Bruhat–Tits vertex
$g v_0 \in \mathrm{GL}_2(K) / K^\times \mathrm{GL}_2(\mathcal{O}_\infty)$. -/
lemma doubledVertexNorm_mul_scalarGL_gl2OInfty (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (lam : (RatFunc F)ˣ)
    {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m (g * scalarGL lam * u) ω = doubledVertexNorm ν m g ω := by
  unfold doubledVertexNorm
  have hdet_u : RatFunc.intDegree u.det.1 = 0 := by
    have := hu.2
    rw [degK_of_ne_zero u.det.ne_zero] at this
    exact WithBot.coe_injective this
  have hdet_eq : RatFunc.intDegree (g * scalarGL lam * u).det.1 =
      RatFunc.intDegree g.det.1 + 2 * RatFunc.intDegree lam.1 := by
    have hmul : (g * scalarGL lam * u).det.1 = g.det.1 * lam.1 ^ 2 * u.det.1 := by
      have h1 : (g * scalarGL lam * u).det.1 = g.det.1 * (scalarGL lam).det.1 * u.det.1 := by
        simp [Matrix.GeneralLinearGroup.det]
      rw [h1, scalarGL_det]
    rw [hmul, RatFunc.intDegree_mul (mul_ne_zero g.det.ne_zero (pow_ne_zero 2 lam.ne_zero)) u.det.ne_zero,
      hdet_u, add_zero, RatFunc.intDegree_mul g.det.ne_zero (pow_ne_zero 2 lam.ne_zero),
      pow_two, RatFunc.intDegree_mul lam.ne_zero lam.ne_zero]
    ring
  have hact : baseNorm ν (symAct n m (g * scalarGL lam * u)⁻¹ ω) =
      ν.deg (algebraMap (RatFunc F) L (lam.1⁻¹ ^ ((n + 2 : ℤ) - 2 * m))) +
        baseNorm ν (symAct n m g⁻¹ ω) := by
    rw [mul_inv_rev, mul_inv_rev, symAct_mul, baseNorm_gl2OInfty_eq ν m (isGL2OInfty_inv hu),
      symAct_mul]
    have hinv_sc : (scalarGL lam)⁻¹ = scalarGL lam⁻¹ := by
      have hmul : scalarGL lam * scalarGL lam⁻¹ = 1 := by
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [scalarGL]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hinv_sc, symAct_scalarGL, baseNorm_smul, Units.val_inv_eq_inv_val]
  rw [hdet_eq, hact]
  have hlam_deg : ν.deg (algebraMap (RatFunc F) L (lam.1⁻¹ ^ ((n + 2 : ℤ) - 2 * m))) =
      ((-(((n + 2 : ℤ) - 2 * m) * RatFunc.intDegree lam.1 : ℤ) : ℝ) : WithBot ℝ) := by
    rw [ν.deg_algebraMap_zpow (inv_ne_zero lam.ne_zero)]
    have hinv_deg : RatFunc.intDegree lam.1⁻¹ = -RatFunc.intDegree lam.1 := by
      have h := degK_inv lam.1 lam.ne_zero
      rw [degK_of_ne_zero (inv_ne_zero lam.ne_zero)] at h
      exact WithBot.coe_injective h
    rw [hinv_deg]
    congr 1
    push_cast
    ring
  rw [hlam_deg]
  cases hb : baseNorm ν (symAct n m g⁻¹ ω) with
  | bot => simp
  | coe x =>
    simp only [← WithBot.coe_add]
    congr 1
    push_cast
    ring

/-- **Step 1c (Equivariance):** For ALL $h, g \in \mathrm{GL}_2(K)$ and $\omega$,
$2 N_{h g v_0}(h \cdot \omega) = (n + 2 - 2 m)\deg_\infty(\det h) + 2 N_{g v_0}(\omega)$. -/
lemma doubledVertexNorm_equivariant (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (h g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m (h * g) (symAct n m h ω) =
      (((((n + 2 : ℤ) - 2 * m) * RatFunc.intDegree h.det.1 : ℤ) : ℝ) : WithBot ℝ) +
        doubledVertexNorm ν m g ω := by
  unfold doubledVertexNorm
  have hact : symAct n m (h * g)⁻¹ (symAct n m h ω) = symAct n m g⁻¹ ω := by
    rw [mul_inv_rev, ← symAct_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [hact]
  have hdet : RatFunc.intDegree (h * g).det.1 =
      RatFunc.intDegree h.det.1 + RatFunc.intDegree g.det.1 := by
    have hm : (h * g).det.1 = h.det.1 * g.det.1 := by simp [Matrix.GeneralLinearGroup.det]
    rw [hm, RatFunc.intDegree_mul h.det.ne_zero g.det.ne_zero]
  rw [hdet]
  cases hb : baseNorm ν (symAct n m g⁻¹ ω) with
  | bot => simp
  | coe x =>
    simp only [← WithBot.coe_add]
    congr 1
    push_cast
    ring

lemma gl2AToK_det_intDegree (γ : GL (Fin 2) F[X]) :
    RatFunc.intDegree (gl2AToK γ).det.1 = 0 := by
  have hunit : IsUnit (γ.det : F[X]) := γ.det.isUnit
  have hdeg0 : (γ.det : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdet : (gl2AToK γ).det.1 = algebraMap F[X] (RatFunc F) γ.det.1 := by
    simp [gl2AToK, Matrix.GeneralLinearGroup.det, RingHom.map_det]
  rw [hdet, RatFunc.intDegree_polynomial, hdeg0]
  rfl

/-- $\mathrm{GL}_2(F[t])$-invariance of `doubledVertexNorm`. -/
lemma doubledVertexNorm_gl2A (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (γ : GL (Fin 2) F[X]) (g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m (gl2AToK γ * g) (symAct n m (gl2AToK γ) ω) =
      doubledVertexNorm ν m g ω := by
  rw [doubledVertexNorm_equivariant, gl2AToK_det_intDegree]
  simp

lemma doubledVertexNorm_zero (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) :
    doubledVertexNorm ν m g (0 : Fin (n + 1) → L) = ⊥ := by
  unfold doubledVertexNorm
  rw [symAct_zero, baseNorm_zero]
  simp

lemma doubledVertexNorm_neg (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m g (-ω) = doubledVertexNorm ν m g ω := by
  unfold doubledVertexNorm
  rw [symAct_neg, baseNorm_neg]

lemma doubledVertexNorm_smul (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (a : L) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m g (a • ω) = (ν.deg a + ν.deg a) + doubledVertexNorm ν m g ω := by
  unfold doubledVertexNorm
  rw [symAct_smul, baseNorm_smul]
  cases ha : ν.deg a with
  | bot => simp
  | coe ra =>
    cases hb : baseNorm ν (symAct n m g⁻¹ ω) with
    | bot => simp
    | coe rb =>
      simp only [← WithBot.coe_add]
      congr 1
      ring

lemma doubledVertexNorm_add_le (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (ω₁ ω₂ : Fin (n + 1) → L) :
    doubledVertexNorm ν m g (ω₁ + ω₂) ≤
      max (doubledVertexNorm ν m g ω₁) (doubledVertexNorm ν m g ω₂) := by
  unfold doubledVertexNorm
  rw [symAct_add]
  have h := baseNorm_add_le ν (symAct n m g⁻¹ ω₁) (symAct n m g⁻¹ ω₂)
  rcases max_choice (baseNorm ν (symAct n m g⁻¹ ω₁)) (baseNorm ν (symAct n m g⁻¹ ω₂)) with hm | hm
  · rw [hm] at h
    exact le_trans (add_le_add le_rfl (add_le_add h h)) (le_max_left _ _)
  · rw [hm] at h
    exact le_trans (add_le_add le_rfl (add_le_add h h)) (le_max_right _ _)

lemma doubledVertexNorm_sum_le (ν : InftyDegree F L) {ι : Type*} {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (s : Finset ι) (f : ι → Fin (n + 1) → L) (B : WithBot ℝ)
    (h : ∀ i ∈ s, doubledVertexNorm ν m g (f i) ≤ B) :
    doubledVertexNorm ν m g (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [doubledVertexNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (doubledVertexNorm_add_le ν m g _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma doubledVertexNorm_eq_bot_iff (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    doubledVertexNorm ν m g ω = ⊥ ↔ ω = 0 := by
  unfold doubledVertexNorm
  constructor
  · intro h
    cases hb : baseNorm ν (symAct n m g⁻¹ ω) with
    | bot =>
      have h0 := (baseNorm_eq_bot_iff ν _).mp hb
      have := congr_arg (symAct n m g) h0
      rwa [← symAct_mul, mul_inv_cancel, symAct_one, symAct_zero] at this
    | coe x =>
      rw [hb, ← WithBot.coe_add, ← WithBot.coe_add] at h
      exact absurd h WithBot.coe_ne_bot
  · rintro rfl
    rw [symAct_zero, baseNorm_zero]
    simp

lemma doubledRayEdgeNorm_zero [Fintype F] (ν : InftyDegree F L) {n : ℕ} (m : ℤ) (r : ℕ) :
    doubledRayEdgeNorm ν m r (0 : Fin (n + 1) → L) = ⊥ := by
  unfold doubledRayEdgeNorm
  rw [doubledVertexNorm_zero, doubledVertexNorm_zero]
  simp

lemma doubledRayEdgeNorm_smul [Fintype F] (ν : InftyDegree F L) {n : ℕ} (m : ℤ) (r : ℕ)
    (a : L) (ω : Fin (n + 1) → L) :
    doubledRayEdgeNorm ν m r (a • ω) = (ν.deg a + ν.deg a) + doubledRayEdgeNorm ν m r ω := by
  unfold doubledRayEdgeNorm
  dsimp only
  rw [doubledVertexNorm_smul, doubledVertexNorm_smul]
  have h1 : ∀ u v w : WithBot ℝ, (u + v) + w = u + (v + w) := add_assoc
  rw [h1 (ν.deg a + ν.deg a), h1 (ν.deg a + ν.deg a), ← add_max]

lemma doubledRayEdgeNorm_le_doubledW2Norm [Fintype F] (ν : InftyDegree F L)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L) (r : ℕ) :
    doubledRayEdgeNorm ν m r (c.toFun (rayMat r)) ≤ doubledW2Norm ν c := by
  unfold doubledW2Norm
  by_cases hr : r < Classical.choose c.finite_support
  · exact Finset.le_sup (f := fun j => doubledRayEdgeNorm ν m j (c.toFun (rayMat j)))
      (Finset.mem_range.mpr hr)
  · have hge : Classical.choose c.finite_support ≤ r := Nat.le_of_not_lt hr
    rw [Classical.choose_spec c.finite_support r hge, doubledRayEdgeNorm_zero]
    exact bot_le

lemma doubledW2Norm_le [Fintype F] (ν : InftyDegree F L)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L) (B : WithBot ℝ)
    (h : ∀ r : ℕ, doubledRayEdgeNorm ν m r (c.toFun (rayMat r)) ≤ B) :
    doubledW2Norm ν c ≤ B := by
  unfold doubledW2Norm
  exact Finset.sup_le fun r _ => h r

lemma doubledW2Norm_eq_bot_iff_ray [Fintype F] (ν : InftyDegree F L)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L) :
    doubledW2Norm ν c = ⊥ ↔ ∀ r : ℕ, c.toFun (rayMat r) = 0 := by
  constructor
  · intro h r
    have hr := le_bot_iff.mp (h ▸ doubledRayEdgeNorm_le_doubledW2Norm ν c r)
    unfold doubledRayEdgeNorm at hr
    have h1 : doubledVertexNorm ν m (rayMat r) (c.toFun (rayMat r)) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r : ℝ) : ℝ) : WithBot ℝ) = ⊥ :=
      le_bot_iff.mp (hr ▸ le_max_left _ _)
    cases hv : doubledVertexNorm ν m (rayMat r) (c.toFun (rayMat r)) with
    | bot => exact (doubledVertexNorm_eq_bot_iff ν m _ _).mp hv
    | coe x =>
      rw [hv, ← WithBot.coe_add] at h1
      exact absurd h1 WithBot.coe_ne_bot
  · intro h
    exact le_bot_iff.mp (doubledW2Norm_le ν c ⊥ fun r => by rw [h r, doubledRayEdgeNorm_zero])

end NormLemmas

end BandiniValentinoGeneralPrime
