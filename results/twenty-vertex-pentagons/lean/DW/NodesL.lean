import DW.NodesBasic

/-!
# The functional at distinct nodes: row scaling and expansion along the last slot
-/

namespace DW

section
variable {K : Type} [Field K]

open MvPolynomial

/-- `nodeL` with the nodes indexed by `Fin n`. -/
noncomputable def nodeLF (n : ℕ) (b : Fin n → K) (φ : Fin n → (K × K →ₗ[K] K)) :
    MvPolynomial (Fin n × Bool) K →ₗ[K] K :=
  (MvPolynomial.basisMonomials (Fin n × Bool) K).constr K fun m =>
    Matrix.det (Matrix.of fun i j : Fin n =>
      b i ^ m (j, false) * φ i (pw (b i) (m (j, true))))

theorem nodeL_eq (n : ℕ) (a : ℕ → K) (φ : Fin n → (K × K →ₗ[K] K)) :
    nodeL n a φ = nodeLF n (fun i => a i) φ := rfl

/-- The functional with one functional per entry. -/
noncomputable def genL (n : ℕ) (b : Fin n → K) (Φ : Fin n → Fin n → (K × K →ₗ[K] K)) :
    MvPolynomial (Fin n × Bool) K →ₗ[K] K :=
  (MvPolynomial.basisMonomials (Fin n × Bool) K).constr K fun m =>
    Matrix.det (Matrix.of fun i j : Fin n =>
      b i ^ m (j, false) * Φ i j (pw (b i) (m (j, true))))

theorem nodeLF_eq_genL (n : ℕ) (b : Fin n → K) (φ : Fin n → (K × K →ₗ[K] K)) :
    nodeLF n b φ = genL n b (fun i _ => φ i) := rfl

theorem genL_monomial (n : ℕ) (b : Fin n → K) (Φ : Fin n → Fin n → (K × K →ₗ[K] K))
    (m : Fin n × Bool →₀ ℕ) (c : K) :
    genL n b Φ (monomial m c) = c * Matrix.det (Matrix.of fun i j : Fin n =>
      b i ^ m (j, false) * Φ i j (pw (b i) (m (j, true)))) := by
  have e : monomial m c = c • (basisMonomials (Fin n × Bool) K) m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, genL, Module.Basis.constr_basis, smul_eq_mul]

theorem nodeLF_monomial (n : ℕ) (b : Fin n → K) (φ : Fin n → (K × K →ₗ[K] K))
    (m : Fin n × Bool →₀ ℕ) (c : K) :
    nodeLF n b φ (monomial m c) = c * Matrix.det (Matrix.of fun i j : Fin n =>
      b i ^ m (j, false) * φ i (pw (b i) (m (j, true)))) :=
  genL_monomial n b _ m c

/-- Scaling the functional of each row. -/
theorem nodeLF_smul (n : ℕ) (b : Fin n → K) (c : Fin n → K) (φ : Fin n → (K × K →ₗ[K] K))
    (P : MvPolynomial (Fin n × Bool) K) :
    nodeLF n b (fun i => c i • φ i) P = (∏ i, c i) * nodeLF n b φ P := by
  have : nodeLF n b (fun i => c i • φ i) = (∏ i, c i) • nodeLF n b φ := by
    apply (basisMonomials (Fin n × Bool) K).ext
    intro m
    rw [coe_basisMonomials]
    simp only [LinearMap.smul_apply, nodeLF_monomial, one_mul, smul_eq_mul]
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    ring
  rw [this, LinearMap.smul_apply, smul_eq_mul]

theorem mulXc_eq (c s : K) (g : K × K) : mulXc c s g = mulX s g + c • g := by
  obtain ⟨p, q⟩ := g
  ext <;> simp [mulXc, mulX]; ring

/-- Multiplying by `z_j + c s_j` changes the functionals of column `j`. -/
theorem genL_mul_col (n : ℕ) (b : Fin n → K) (Φ : Fin n → Fin n → (K × K →ₗ[K] K))
    (j0 : Fin n) (c : K) (P : MvPolynomial (Fin n × Bool) K) :
    genL n b Φ (P * (X (j0, true) + C c * X (j0, false))) =
      genL n b (fun i j => if j = j0 then (Φ i j).comp (mulXcL (c * b i) (b i)) else Φ i j) P := by
  have : (genL n b Φ).comp (LinearMap.mulRight K (X (j0, true) + C c * X (j0, false))) =
      genL n b (fun i j => if j = j0 then (Φ i j).comp (mulXcL (c * b i) (b i)) else Φ i j) := by
    apply (basisMonomials (Fin n × Bool) K).ext
    intro m
    rw [coe_basisMonomials]
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_add, X, C_mul_monomial,
      monomial_mul_monomial, map_add, genL_monomial, one_mul, mul_one]
    set M1 := Matrix.of fun i j : Fin n => b i ^ (m + Finsupp.single (j0, true) 1 : Fin n × Bool →₀ ℕ) (j, false) *
      Φ i j (pw (b i) ((m + Finsupp.single (j0, true) 1 : Fin n × Bool →₀ ℕ) (j, true))) with hM1
    set M2 := Matrix.of fun i j : Fin n => b i ^ (m + Finsupp.single (j0, false) 1 : Fin n × Bool →₀ ℕ) (j, false) *
      Φ i j (pw (b i) ((m + Finsupp.single (j0, false) 1 : Fin n × Bool →₀ ℕ) (j, true))) with hM2
    have h2 : M2 = M1.updateCol j0 (fun i => M2 i j0) := by
      ext i j
      rw [Matrix.updateCol_apply]
      split_ifs with h
      · subst h; rfl
      · simp [hM1, hM2, Finsupp.single_apply, Ne.symm h]
    have h3 : (Matrix.of fun i j : Fin n => b i ^ m (j, false) *
        (if j = j0 then (Φ i j).comp (mulXcL (c * b i) (b i)) else Φ i j) (pw (b i) (m (j, true))))
        = M1.updateCol j0 ((fun i => M1 i j0) + c • (fun i => M2 i j0)) := by
      ext i j
      rw [Matrix.updateCol_apply]
      split_ifs with h
      · subst h
        simp only [hM1, hM2, Matrix.of_apply, Finsupp.add_apply, Finsupp.single_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ite_true, LinearMap.comp_apply, mulXcL_apply, mulXc_eq,
          map_add, map_smul]
        simp only [Prod.mk.injEq, and_false, ite_false, add_zero, reduceCtorEq]
        rw [show pw (b i) (m (j, true) + 1) = mulX (b i) (pw (b i) (m (j, true))) from rfl]
        ring
      · simp [hM1, Finsupp.single_apply, Ne.symm h, h]
    rw [h3, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, ← h2]
  rw [← this]
  rfl

/-- Multiplying by `∏_{j ∈ S} (z_j + c s_j)`. -/
theorem genL_mul_prod (n : ℕ) (b : Fin n → K) (c : K) (S : Finset (Fin n)) :
    ∀ (Φ : Fin n → Fin n → (K × K →ₗ[K] K)) (P : MvPolynomial (Fin n × Bool) K),
    genL n b Φ (P * ∏ j ∈ S, (X (j, true) + C c * X (j, false))) =
      genL n b (fun i j => if j ∈ S then (Φ i j).comp (mulXcL (c * b i) (b i)) else Φ i j) P := by
  induction S using Finset.induction_on with
  | empty => intro Φ P; simp
  | insert j0 S hj ih =>
    intro Φ P
    rw [Finset.prod_insert hj, ← mul_assoc, ih, genL_mul_col]
    congr 2
    funext i j
    by_cases h1 : j = j0
    · subst h1; simp [hj]
    · by_cases h2 : j ∈ S <;> simp [h1, h2]

/-- Row scaling: multiplying by `∏_j (z_j + c s_j)`. -/
theorem nodeLF_mul_scale (n : ℕ) (b : Fin n → K) (c : K) (φ : Fin n → (K × K →ₗ[K] K))
    (P : MvPolynomial (Fin n × Bool) K) :
    nodeLF n b φ (P * ∏ j, (X (j, true) + C c * X (j, false))) =
      nodeLF n b (fun i => (φ i).comp (mulXcL (c * b i) (b i))) P := by
  rw [nodeLF_eq_genL, genL_mul_prod]
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- The inclusion of slots. -/
def csF (n : ℕ) : Fin n × Bool → Fin (n + 1) × Bool := fun x => (x.1.castSucc, x.2)

theorem csF_inj (n : ℕ) : Function.Injective (csF n) := by
  intro x y h
  simp only [csF, Prod.mk.injEq, Fin.castSucc_inj] at h
  exact Prod.ext h.1 h.2

/-- Expansion along the last slot for polynomials in `s_last` and the other slots. -/
theorem nodeLF_rename_mul (n : ℕ) (b : Fin (n + 1) → K) (φ : Fin (n + 1) → (K × K →ₗ[K] K))
    (k : ℕ) (Q : MvPolynomial (Fin n × Bool) K) :
    nodeLF (n + 1) b φ (rename (csF n) Q * X (Fin.last n, false) ^ k) =
      ∑ i : Fin (n + 1), (-1) ^ ((i : ℕ) + n) * φ i (0, 1) *
        (b i ^ k * nodeLF n (fun r => b (i.succAbove r)) (fun r => φ (i.succAbove r)) Q) := by
  have key : (nodeLF (n + 1) b φ).comp ((LinearMap.mulRight K (X (Fin.last n, false) ^ k)).comp
      (rename (csF n) : MvPolynomial (Fin n × Bool) K →ₐ[K] _).toLinearMap) =
      ∑ i : Fin (n + 1), ((-1) ^ ((i : ℕ) + n) * φ i (0, 1) * b i ^ k) •
        nodeLF n (fun r => b (i.succAbove r)) (fun r => φ (i.succAbove r)) := by
    apply (basisMonomials (Fin n × Bool) K).ext
    intro m
    rw [coe_basisMonomials]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_monomial,
      LinearMap.mulRight_apply, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      nodeLF_monomial, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Matrix.det_succ_column _ (Fin.last n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl : ∀ β, (Fin.last n, β) ∉ Set.range (csF n) := by
      rintro β ⟨x, hx⟩
      simp only [csF, Prod.mk.injEq] at hx
      exact (Fin.castSucc_lt_last x.1).ne hx.1
    have hlast : ∀ β, (Finsupp.mapDomain (csF n) m + Finsupp.single (Fin.last n, false) k :
        Fin (n + 1) × Bool →₀ ℕ) (Fin.last n, β) = if β = false then k else 0 := by
      intro β
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (hl β), zero_add,
        Finsupp.single_apply]
      cases β <;> simp
    have hcs : ∀ (j : Fin n) β, (Finsupp.mapDomain (csF n) m +
        Finsupp.single (Fin.last n, false) k : Fin (n + 1) × Bool →₀ ℕ) (j.castSucc, β) =
        m (j, β) := by
      intro j β
      rw [Finsupp.add_apply, show ((j.castSucc, β) : Fin (n + 1) × Bool) = csF n (j, β) from rfl,
        Finsupp.mapDomain_apply_of_injective (csF_inj n), Finsupp.single_apply]
      have : ¬ (Fin.last n, false) = csF n (j, β) := by
        simp only [csF, Prod.mk.injEq, not_and]
        intro h
        exact absurd h.symm (Fin.castSucc_lt_last j).ne
      simp [this]
    have hsub : (Matrix.of fun i j : Fin (n + 1) =>
        b i ^ (Finsupp.mapDomain (csF n) m + Finsupp.single (Fin.last n, false) k :
          Fin (n + 1) × Bool →₀ ℕ) (j, false) *
        φ i (pw (b i) ((Finsupp.mapDomain (csF n) m + Finsupp.single (Fin.last n, false) k :
          Fin (n + 1) × Bool →₀ ℕ) (j, true)))).submatrix i.succAbove (Fin.last n).succAbove =
        Matrix.of fun r j : Fin n => b (i.succAbove r) ^ m (j, false) *
          φ (i.succAbove r) (pw (b (i.succAbove r)) (m (j, true))) := by
      ext r j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, hcs]
    rw [hsub]
    simp only [Matrix.of_apply, hlast, Fin.val_last, ite_true, reduceCtorEq, ite_false]
    rw [show pw (b i) 0 = ((0 : K), (1 : K)) from rfl]
    ring
  have := congrArg (fun L => L Q) key
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem prod_Ioi_eq {M : Type} [CommMonoid M] {n : ℕ} (x : Fin n) (f : Fin n → M) :
    ∏ j ∈ Finset.Ioi x, f j = ∏ j, if x < j then f j else 1 := by
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

/-- The kernel with one more slot. -/
theorem kernR_succ (n : ℕ) : kernR K (n + 1) = rename (csF n) (kernR K n) *
    ∏ i : Fin n, (X (i.castSucc, true) + X (i.castSucc, false) * X (Fin.last n, false)) := by
  unfold kernR
  rw [Fin.prod_univ_castSucc]
  have hl : Finset.Ioi (Fin.last n) = ∅ := by ext x; simp [Fin.le_last]
  rw [hl, Finset.prod_empty, mul_one, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, prod_Ioi_eq, prod_Ioi_eq, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [csF]

/-- Expansion of the kernel along the last slot. -/
theorem nodeLF_kern_succ (n : ℕ) (b : Fin (n + 1) → K) (φ : Fin (n + 1) → (K × K →ₗ[K] K)) :
    nodeLF (n + 1) b φ (kernR K (n + 1)) =
      ∑ i : Fin (n + 1), (-1) ^ ((i : ℕ) + n) * φ i (0, 1) *
        nodeLF n (fun r => b (i.succAbove r))
          (fun r => (φ (i.succAbove r)).comp
            (mulXcL (b i * b (i.succAbove r)) (b (i.succAbove r))))
          (kernR K n) := by
  classical
  set Q : Finset (Fin n) → MvPolynomial (Fin n × Bool) K := fun t =>
    (∏ j ∈ t, X (j, true)) * ∏ j ∈ Finset.univ \ t, X (j, false) with hQ
  have e1 : ∏ i : Fin n, (X (i.castSucc, true) + X (i.castSucc, false) * X (Fin.last n, false)) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        rename (csF n) (Q t) * X (Fin.last n, false) ^ (Finset.univ \ t).card := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hQ, map_mul, map_prod, rename_X, Finset.prod_mul_distrib, Finset.prod_const, csF]
    ring
  have e2 : ∀ c : K, ∏ j : Fin n, (X (j, true) + C c * X (j, false)) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        C (c ^ (Finset.univ \ t).card) * Q t := by
    intro c
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hQ, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
    ring
  rw [kernR_succ, e1, Finset.mul_sum, map_sum]
  simp_rw [← mul_assoc, ← map_mul, nodeLF_rename_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nodeLF_mul_scale, e2, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show kernR K n * (C (b i ^ (Finset.univ \ t).card) * Q t) =
    (b i ^ (Finset.univ \ t).card) • (kernR K n * Q t) by rw [C_mul', mul_smul_comm],
    map_smul, smul_eq_mul]

/-- One node. -/
theorem nodeLF_kern_one (b : Fin 1 → K) (φ : Fin 1 → (K × K →ₗ[K] K)) :
    nodeLF 1 b φ (kernR K 1) = φ 0 (0, 1) := by
  have hk : kernR K 1 = monomial 0 1 := by
    unfold kernR
    have : Finset.Ioi (0 : Fin 1) = ∅ := by ext x; simp [Fin.fin_one_eq_zero x]
    simp
  rw [hk, nodeLF_monomial, one_mul, Matrix.det_unique]
  simp
  rfl

end

end DW
