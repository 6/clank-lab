import Bound
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bidegree grading and degree-9 cutoff for G₄ (`Bidegree.lean`)

Defines the `(a, b)` bidegree decomposition on `P = ℂ[x₀, x₁, y₀, y₁]`,
proves bihomogeneity of `hilbertIdeal zeta`, proves that every monomial of
`x`-degree ≥ 9 or `y`-degree ≥ 9 lies in `hilbertIdeal zeta`, and establishes
the direct-sum dimension identity
`finrank g4Component = ∑ a ∈ range 9, ∑ b ∈ range 9, finrank (g4ComponentBideg a b)`.
-/

noncomputable section
set_option maxHeartbeats 600000
namespace Stump
open MvPolynomial
open scoped BigOperators

/-- Bidegree `(a, b)` subspace `P_{a,b} ⊆ ℂ[x₀, x₁, y₀, y₁]`. -/
def bidegP (a b : ℕ) : Submodule ℂ P where
  carrier := {p | ∀ m ∈ p.support, m 0 + m 1 = a ∧ m 2 + m 3 = b}
  add_mem' {p q} hp hq m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' m hm := by simp at hm
  smul_mem' c {p} hp m hm := hp m (MvPolynomial.support_smul hm)

lemma mem_bidegP {a b : ℕ} {p : P} :
    p ∈ bidegP a b ↔ ∀ m ∈ p.support, m 0 + m 1 = a ∧ m 2 + m 3 = b := Iff.rfl

lemma C_mem_bidegP (c : ℂ) : (C c : P) ∈ bidegP 0 0 := by
  intro m hm
  have h0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp [Ne.symm hne] at hm
  subst h0
  simp

lemma X_mem_bidegP_0 : (X 0 : P) ∈ bidegP 1 0 := by
  intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
  simp [Finsupp.single_apply]

lemma X_mem_bidegP_1 : (X 1 : P) ∈ bidegP 1 0 := by
  intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
  simp [Finsupp.single_apply]

lemma X_mem_bidegP_2 : (X 2 : P) ∈ bidegP 0 1 := by
  intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
  simp [Finsupp.single_apply]

lemma X_mem_bidegP_3 : (X 3 : P) ∈ bidegP 0 1 := by
  intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
  simp [Finsupp.single_apply]

lemma mul_mem_bidegP {a₁ b₁ a₂ b₂ : ℕ} {p q : P}
    (hp : p ∈ bidegP a₁ b₁) (hq : q ∈ bidegP a₂ b₂) :
    p * q ∈ bidegP (a₁ + a₂) (b₁ + b₂) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hu : u ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hv : v ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hadd : u + v = m := Finset.mem_antidiagonal.mp huv
  subst hadd
  have hpu := hp u hu
  have hqv := hq v hv
  simp only [Finsupp.add_apply]
  omega

lemma pow_mem_bidegP {a b : ℕ} {p : P} (hp : p ∈ bidegP a b) (k : ℕ) :
    p ^ k ∈ bidegP (k * a) (k * b) := by
  induction k with
  | zero => simpa using C_mem_bidegP 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact mul_mem_bidegP ih hp

lemma monomial_eq_X_pows (m : Fin 4 →₀ ℕ) (c : ℂ) :
    monomial m c = C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3) := by
  rw [monomial_eq]
  congr 1
  rw [Finsupp.prod]
  have hsub : m.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.prod_subset hsub]
  · simp [Fin.prod_univ_four, mul_assoc]
  · intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]

lemma diagonal_mem_bidegP (g : Mat) {a b : ℕ} {p : P} (hp : p ∈ bidegP a b) :
    diagonal g p ∈ bidegP a b := by
  have hx0 : diagonal g (X 0) ∈ bidegP 1 0 := by
    simp only [diagonal, aeval_X, Matrix.cons_val_zero]
    exact Submodule.add_mem _ (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_0)
      (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_1)
  have hx1 : diagonal g (X 1) ∈ bidegP 1 0 := by
    simp only [diagonal, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact Submodule.add_mem _ (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_0)
      (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_1)
  have hy0 : diagonal g (X 2) ∈ bidegP 0 1 := by
    simp only [diagonal, aeval_X, Matrix.cons_val_two, Matrix.cons_val_zero]
    exact Submodule.add_mem _ (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_2)
      (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_3)
  have hy1 : diagonal g (X 3) ∈ bidegP 0 1 := by
    simp only [diagonal, aeval_X, Matrix.cons_val_three]
    exact Submodule.add_mem _ (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_2)
      (by simpa only [← smul_eq_C_mul] using Submodule.smul_mem _ _ X_mem_bidegP_3)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have ⟨hmx, hmy⟩ := hp m hm
  rw [monomial_eq_X_pows, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hC : diagonal g (C (p.coeff m)) = C (p.coeff m) := by simp [diagonal]
  rw [hC, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have h1 := pow_mem_bidegP hx0 (m 0)
  have h2 := pow_mem_bidegP hx1 (m 1)
  have h3 := pow_mem_bidegP hy0 (m 2)
  have h4 := pow_mem_bidegP hy1 (m 3)
  have hprod := mul_mem_bidegP (mul_mem_bidegP (mul_mem_bidegP h1 h2) h3) h4
  simpa [hmx, hmy] using hprod

private def bidegCompFun (a b : ℕ) (p : P) : P :=
  ∑ m ∈ p.support.filter (fun m => m 0 + m 1 = a ∧ m 2 + m 3 = b),
    monomial m (p.coeff m)

private lemma coeff_bidegCompFun (a b : ℕ) (p : P) (m : Fin 4 →₀ ℕ) :
    (bidegCompFun a b p).coeff m = if m 0 + m 1 = a ∧ m 2 + m 3 = b then p.coeff m else 0 := by
  simp only [bidegCompFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : m 0 + m 1 = a ∧ m 2 + m 3 = b
  · simp only [h, and_self, ↓reduceIte]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hm, h⟩)).elim
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro n hn
        have hne : n ≠ m := fun he => hm (he ▸ (Finset.mem_filter.mp hn).1)
        simp [hne]
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun n hn => by
      have hne : n ≠ m := fun he => h (he ▸ (Finset.mem_filter.mp hn).2)
      simp [hne]

/-- Bidegree `(a, b)` projection `bidegComp a b : P →ₗ[ℂ] P`. -/
def bidegComp (a b : ℕ) : P →ₗ[ℂ] P where
  toFun := bidegCompFun a b
  map_add' p q := by
    ext m
    simp only [coeff_bidegCompFun, MvPolynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c p := by
    ext m
    simp only [RingHom.id_apply, coeff_bidegCompFun, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs <;> simp

lemma coeff_bidegComp (a b : ℕ) (p : P) (m : Fin 4 →₀ ℕ) :
    (bidegComp a b p).coeff m = if m 0 + m 1 = a ∧ m 2 + m 3 = b then p.coeff m else 0 :=
  coeff_bidegCompFun a b p m

lemma bidegComp_mem_bidegP (a b : ℕ) (p : P) : bidegComp a b p ∈ bidegP a b := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_bidegComp] at hm
  by_contra h
  simp [h] at hm

lemma bidegComp_eq_self {a b : ℕ} {p : P} (hp : p ∈ bidegP a b) :
    bidegComp a b p = p := by
  ext m
  rw [coeff_bidegComp]
  by_cases hm : m ∈ p.support
  · simp [hp m hm]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

lemma bidegComp_eq_zero_of_ne {a b a' b' : ℕ} {p : P} (hp : p ∈ bidegP a' b')
    (hne : (a, b) ≠ (a', b')) : bidegComp a b p = 0 := by
  ext m
  rw [coeff_bidegComp]
  by_cases hm : m ∈ p.support
  · have ⟨h1, h2⟩ := hp m hm
    have hnot : ¬ (m 0 + m 1 = a ∧ m 2 + m 3 = b) := fun ⟨ha, hb⟩ =>
      hne (Prod.ext (ha.symm.trans h1) (hb.symm.trans h2))
    simp [hnot]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

lemma sum_bidegComp (p : P) (N : ℕ)
    (hN : ∀ m ∈ p.support, m 0 + m 1 < N ∧ m 2 + m 3 < N) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, bidegComp a b p = p := by
  ext m
  simp only [MvPolynomial.coeff_sum, coeff_bidegComp]
  by_cases hm : m ∈ p.support
  · have ⟨hx, hy⟩ := hN m hm
    rw [Finset.sum_eq_single (m 0 + m 1)]
    · rw [Finset.sum_eq_single (m 2 + m 3)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hy)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hx)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

lemma sum_bidegComp_ge (p : P) (M : ℕ) (hM : p.totalDegree + 1 ≤ M) :
    ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, bidegComp a b p = p := by
  apply sum_bidegComp p M
  intro m hm
  have hle : ∑ i : Fin 4, m i ≤ p.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree hm
    simpa [Finsupp.sum_fintype] using h1
  have h4 : ∑ i : Fin 4, m i = m 0 + m 1 + (m 2 + m 3) := by
    simp [Fin.sum_univ_four]; ring
  omega

lemma bidegComp_diagonal (g : Mat) (a b : ℕ) (p : P) :
    bidegComp a b (diagonal g p) = diagonal g (bidegComp a b p) := by
  let M := max (p.totalDegree + 1) (max a b + 1)
  have hsum := sum_bidegComp_ge p M (le_max_left _ _)
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact bidegComp_eq_self (diagonal_mem_bidegP g (bidegComp_mem_bidegP a b p))
    · intro j _ hj
      exact bidegComp_eq_zero_of_ne (diagonal_mem_bidegP g (bidegComp_mem_bidegP a j p))
        (by intro h; exact hj (Prod.mk.inj h).2.symm)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ =>
      bidegComp_eq_zero_of_ne (diagonal_mem_bidegP g (bidegComp_mem_bidegP i j p))
        (by intro h; exact hi (Prod.mk.inj h).1.symm)
  · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim

lemma bidegComp_mul (a b : ℕ) (r x : P) :
    bidegComp a b (r * x) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        bidegComp i j r * bidegComp (a - i) (b - j) x := by
  let M := max (max (r.totalDegree + 1) (x.totalDegree + 1)) (max a b + 1)
  have hr := sum_bidegComp_ge r M (le_trans (le_max_left _ _) (le_max_left _ _))
  have hx := sum_bidegComp_ge x M (le_trans (le_max_right _ _) (le_max_left _ _))
  conv_lhs => rw [← hr, ← hx]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [← Finset.sum_subset (Finset.range_mono (show a + 1 ≤ M by omega))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_subset (Finset.range_mono (show b + 1 ≤ M by omega))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_eq_single (a - i)]
      · rw [Finset.sum_eq_single (b - j)]
        · have hmem : bidegComp i j r * bidegComp (a - i) (b - j) x ∈ bidegP a b := by
            have := mul_mem_bidegP (bidegComp_mem_bidegP i j r) (bidegComp_mem_bidegP (a - i) (b - j) x)
            rwa [Nat.add_sub_of_le hia, Nat.add_sub_of_le hjb] at this
          exact bidegComp_eq_self hmem
        · intro v _ hv
          exact bidegComp_eq_zero_of_ne
            (mul_mem_bidegP (bidegComp_mem_bidegP i j r) (bidegComp_mem_bidegP (a - i) v x))
            (by intro h; have := (Prod.mk.inj h).2; omega)
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ =>
          bidegComp_eq_zero_of_ne
            (mul_mem_bidegP (bidegComp_mem_bidegP i j r) (bidegComp_mem_bidegP u v x))
            (by intro h; have := (Prod.mk.inj h).1; omega)
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro j _ hj
      have hjgt : b < j := by
        simp only [Finset.mem_range] at hj; omega
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
        bidegComp_eq_zero_of_ne
          (mul_mem_bidegP (bidegComp_mem_bidegP i j r) (bidegComp_mem_bidegP u v x))
          (by intro h; have := (Prod.mk.inj h).2; omega)
  · intro i _ hi
    have higt : a < i := by
      simp only [Finset.mem_range] at hi; omega
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      bidegComp_eq_zero_of_ne
        (mul_mem_bidegP (bidegComp_mem_bidegP i j r) (bidegComp_mem_bidegP u v x))
        (by intro h; have := (Prod.mk.inj h).1; omega)

lemma constantCoeff_bidegComp (a b : ℕ) (p : P) :
    constantCoeff (bidegComp a b p) = if a = 0 ∧ b = 0 then constantCoeff p else 0 := by
  rw [MvPolynomial.constantCoeff_eq, coeff_bidegComp, MvPolynomial.constantCoeff_eq]
  simp [eq_comm]

/-- `hilbertIdeal z` is bihomogeneous: it contains every bidegree component of its elements. -/
theorem hilbertIdeal_bidegComp (z : ℂ) (hz : Root z) {p : P} (hp : p ∈ hilbertIdeal z)
    (a b : ℕ) : bidegComp a b p ∈ hilbertIdeal z := by
  change p ∈ Submodule.span P {f | positive z f} at hp
  induction hp using Submodule.span_induction generalizing a b with
  | mem f hf =>
    have hs : sAct z (bidegComp a b f) = bidegComp a b f := by
      rw [← actS hz, ← bidegComp_diagonal, actS hz, hf.1]
    have ht : tAct z (bidegComp a b f) = bidegComp a b f := by
      rw [← actT hz, ← bidegComp_diagonal, actT hz, hf.2.1]
    have hc : constantCoeff (bidegComp a b f) = 0 := by
      rw [constantCoeff_bidegComp, hf.2.2]
      split_ifs <;> rfl
    exact Ideal.subset_span ⟨hs, ht, hc⟩
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add]; exact Ideal.add_mem _ (hu a b) (hv a b)
  | smul r x _ hx =>
    rw [smul_eq_mul, bidegComp_mul]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (hx (a - i) (b - j))

/-! ### Degree-9 pure monomial cutoff -/

private theorem invx_deg9_0 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 9 * b ^ 0 = (-4 * a ^ 5 * w - 2 * a ^ 5 - a ^ 4 * b * w + a ^ 3 * b ^ 2 * w - a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3) * invx4 w a b + (-a ^ 3 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (a ^ 9 + 2 * a ^ 7 * b ^ 2 - 2 * a ^ 6 * b ^ 3 + a ^ 5 * b ^ 4 - 2 * a ^ 4 * b ^ 5 + a ^ 3 * b ^ 6) * h

private theorem invx_deg9_1 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 8 * b ^ 1 = (-4 * a ^ 4 * b * w - 2 * a ^ 4 * b - a ^ 3 * b ^ 2 * w + a ^ 2 * b ^ 3 * w - a ^ 2 * b ^ 3 + a * b ^ 4) * invx4 w a b + (-a ^ 2 * b * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (a ^ 8 * b + 2 * a ^ 6 * b ^ 3 - 2 * a ^ 5 * b ^ 4 + a ^ 4 * b ^ 5 - 2 * a ^ 3 * b ^ 6 + a ^ 2 * b ^ 7) * h

private theorem invx_deg9_2 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 7 * b ^ 2 = (-4 * a ^ 3 * b ^ 2 * w - 2 * a ^ 3 * b ^ 2 - a ^ 2 * b ^ 3 * w + a * b ^ 4 * w - a * b ^ 4 + b ^ 5) * invx4 w a b + (-a * b ^ 2 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (a ^ 7 * b ^ 2 + 2 * a ^ 5 * b ^ 4 - 2 * a ^ 4 * b ^ 5 + a ^ 3 * b ^ 6 - 2 * a ^ 2 * b ^ 7 + a * b ^ 8) * h

private theorem invx_deg9_3 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 6 * b ^ 3 = (-a ^ 5 + 2 * a ^ 4 * b * w + 4 * a ^ 4 * b - 5 * a ^ 3 * b ^ 2 * w - 5 * a ^ 3 * b ^ 2 - 4 * a ^ 2 * b ^ 3 * w - 2 * a ^ 2 * b ^ 3 + 4 * a * b ^ 4 * w - b ^ 5 * w + b ^ 5) * invx4 w a b + (a ^ 2 * b * w + a ^ 2 * b - 2 * a * b ^ 2 * w - a * b ^ 2) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 8 * b + 4 * a ^ 7 * b ^ 2 - 6 * a ^ 6 * b ^ 3 + 9 * a ^ 5 * b ^ 4 - 8 * a ^ 4 * b ^ 5 + 7 * a ^ 3 * b ^ 6 - 6 * a ^ 2 * b ^ 7 + 2 * a * b ^ 8) * h

private theorem invx_deg9_4 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 5 * b ^ 4 = (a ^ 5 * w - a ^ 5 + 5 * a ^ 4 * b - 3 * a ^ 3 * b ^ 2 * w - 6 * a ^ 3 * b ^ 2 - 5 * a ^ 2 * b ^ 3 * w - 5 * a ^ 2 * b ^ 3 + 6 * a * b ^ 4 * w + 3 * a * b ^ 4 - 2 * b ^ 5 * w) * invx4 w a b + (a ^ 2 * b * w + 2 * a ^ 2 * b - 2 * a * b ^ 2 * w - 2 * a * b ^ 2) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-2 * a ^ 8 * b + 7 * a ^ 7 * b ^ 2 - 10 * a ^ 6 * b ^ 3 + 12 * a ^ 5 * b ^ 4 - 11 * a ^ 4 * b ^ 5 + 10 * a ^ 3 * b ^ 6 - 7 * a ^ 2 * b ^ 7 + 2 * a * b ^ 8) * h

private theorem invx_deg9_5 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 4 * b ^ 5 = (2 * a ^ 5 * w - 3 * a ^ 4 * b * w + 3 * a ^ 4 * b - 5 * a ^ 3 * b ^ 2 - 3 * a ^ 2 * b ^ 3 * w - 6 * a ^ 2 * b ^ 3 + 5 * a * b ^ 4 * w + 5 * a * b ^ 4 - 2 * b ^ 5 * w - b ^ 5) * invx4 w a b + (2 * a ^ 2 * b - a * b ^ 2 * w - 2 * a * b ^ 2) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-2 * a ^ 8 * b + 6 * a ^ 7 * b ^ 2 - 7 * a ^ 6 * b ^ 3 + 8 * a ^ 5 * b ^ 4 - 8 * a ^ 4 * b ^ 5 + 7 * a ^ 3 * b ^ 6 - 4 * a ^ 2 * b ^ 7 + a * b ^ 8) * h

private theorem invx_deg9_6 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 3 * b ^ 6 = (2 * a ^ 5 * w + a ^ 5 - 4 * a ^ 4 * b * w + 2 * a ^ 3 * b ^ 2 * w - 2 * a ^ 3 * b ^ 2 - 5 * a ^ 2 * b ^ 3 + 2 * a * b ^ 4 * w + 4 * a * b ^ 4 - b ^ 5 * w - b ^ 5) * invx4 w a b + (-a ^ 2 * b * w + a ^ 2 * b - a * b ^ 2) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 8 * b + 2 * a ^ 7 * b ^ 2 - a ^ 6 * b ^ 3 + 2 * a ^ 5 * b ^ 4 - 2 * a ^ 4 * b ^ 5 + a ^ 3 * b ^ 6) * h

private theorem invx_deg9_7 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 2 * b ^ 7 = (a ^ 5 * w + a ^ 5 - 2 * a ^ 4 * b * w - a ^ 4 * b + a ^ 3 * b ^ 2 * w + 2 * a ^ 2 * b ^ 3 * w - 2 * a ^ 2 * b ^ 3) * invx4 w a b + (-a ^ 2 * b * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 7 * b ^ 2 + 2 * a ^ 6 * b ^ 3 - a ^ 5 * b ^ 4 + 2 * a ^ 4 * b ^ 5 - 2 * a ^ 3 * b ^ 6 + a ^ 2 * b ^ 7) * h

private theorem invx_deg9_8 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 1 * b ^ 8 = (a ^ 4 * b * w + a ^ 4 * b - 2 * a ^ 3 * b ^ 2 * w - a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 * w + 2 * a * b ^ 4 * w - 2 * a * b ^ 4) * invx4 w a b + (-a * b ^ 2 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 6 * b ^ 3 + 2 * a ^ 5 * b ^ 4 - a ^ 4 * b ^ 5 + 2 * a ^ 3 * b ^ 6 - 2 * a ^ 2 * b ^ 7 + a * b ^ 8) * h

private theorem invx_deg9_9 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    a ^ 0 * b ^ 9 = (a ^ 3 * b ^ 2 * w + a ^ 3 * b ^ 2 - 2 * a ^ 2 * b ^ 3 * w - a ^ 2 * b ^ 3 + a * b ^ 4 * w + 2 * b ^ 5 * w - 2 * b ^ 5) * invx4 w a b + (-b ^ 3 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 5 * b ^ 4 + 2 * a ^ 4 * b ^ 5 - a ^ 3 * b ^ 6 + 2 * a ^ 2 * b ^ 7 - 2 * a * b ^ 8 + b ^ 9) * h

private theorem invy_deg9_0 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 9 * b ^ 0) = (15 * a ^ 5 * w - 15 * a ^ 5 + 83 * a ^ 4 * b * w + 48 * a ^ 3 * b ^ 2 * w + 24 * a ^ 3 * b ^ 2 - 70 * a ^ 2 * b ^ 3 * w - 70 * a ^ 2 * b ^ 3 - 35 * a * b ^ 4 * w - 70 * a * b ^ 4 - 21 * b ^ 5) * invy4 w a b + (61 * a ^ 3 * w + 61 * a ^ 3 + 21 * a ^ 2 * b * w + 42 * a ^ 2 * b + 63 * a * b ^ 2 - 21 * b ^ 3 * w + 21 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (46 * a ^ 9 + 182 * a ^ 8 * b + 371 * a ^ 7 * b ^ 2 + 380 * a ^ 6 * b ^ 3 + 409 * a ^ 5 * b ^ 4 + 235 * a ^ 4 * b ^ 5 - 151 * a ^ 3 * b ^ 6 - 259 * a ^ 2 * b ^ 7 - 112 * a * b ^ 8 - 21 * b ^ 9) * h

private theorem invy_deg9_1 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 8 * b ^ 1) = (21 * a ^ 5 - 27 * a ^ 4 * b * w + 27 * a ^ 4 * b - 22 * a ^ 3 * b ^ 2 * w + 48 * a ^ 2 * b ^ 3 * w + 24 * a ^ 2 * b ^ 3 + 35 * a * b ^ 4 * w + 35 * a * b ^ 4 + 7 * b ^ 5 * w + 14 * b ^ 5) * invy4 w a b + (-42 * a ^ 3 * w - 21 * a ^ 3 - 23 * a ^ 2 * b * w - 23 * a ^ 2 * b - 21 * a * b ^ 2 * w - 42 * a * b ^ 2 - 21 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (-42 * a ^ 9 - 164 * a ^ 8 * b - 301 * a ^ 7 * b ^ 2 - 301 * a ^ 6 * b ^ 3 - 292 * a ^ 5 * b ^ 4 - 137 * a ^ 4 * b ^ 5 + 130 * a ^ 3 * b ^ 6 + 185 * a ^ 2 * b ^ 7 + 77 * a * b ^ 8 + 14 * b ^ 9) * h

private theorem invy_deg9_2 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 7 * b ^ 2) = (-7 * a ^ 5 * w - 14 * a ^ 5 - 21 * a ^ 4 * b + 8 * a ^ 3 * b ^ 2 * w - 8 * a ^ 3 * b ^ 2 - 22 * a ^ 2 * b ^ 3 * w - 22 * a * b ^ 4 * w - 11 * a * b ^ 4 - 7 * b ^ 5 * w - 7 * b ^ 5) * invy4 w a b + (21 * a ^ 3 * w + 14 * a ^ 2 * b * w + 7 * a ^ 2 * b + 19 * a * b ^ 2 * w + 19 * a * b ^ 2 + 7 * b ^ 3 * w + 14 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (28 * a ^ 9 + 98 * a ^ 8 * b + 158 * a ^ 7 * b ^ 2 + 147 * a ^ 6 * b ^ 3 + 147 * a ^ 5 * b ^ 4 + 72 * a ^ 4 * b ^ 5 - 67 * a ^ 3 * b ^ 6 - 94 * a ^ 2 * b ^ 7 - 39 * a * b ^ 8 - 7 * b ^ 9) * h

private theorem invy_deg9_3 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 6 * b ^ 3) = (7 * a ^ 5 * w + 7 * a ^ 5 + 7 * a ^ 4 * b * w + 14 * a ^ 4 * b + 14 * a ^ 3 * b ^ 2 + 8 * a ^ 2 * b ^ 3 * w - 8 * a ^ 2 * b ^ 3 + 13 * a * b ^ 4 * w + 6 * b ^ 5 * w + 3 * b ^ 5) * invy4 w a b + (-7 * a ^ 3 * w + 7 * a ^ 3 - 7 * a ^ 2 * b * w - 14 * a * b ^ 2 * w - 7 * a * b ^ 2 - 9 * b ^ 3 * w - 9 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (-14 * a ^ 9 - 42 * a ^ 8 * b - 63 * a ^ 7 * b ^ 2 - 66 * a ^ 6 * b ^ 3 - 77 * a ^ 5 * b ^ 4 - 35 * a ^ 4 * b ^ 5 + 37 * a ^ 3 * b ^ 6 + 45 * a ^ 2 * b ^ 7 + 18 * a * b ^ 8 + 3 * b ^ 9) * h

private theorem invy_deg9_4 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 5 * b ^ 4) = (-6 * a ^ 5 * w - 3 * a ^ 5 - 11 * a ^ 4 * b * w - 11 * a ^ 4 * b - 8 * a ^ 3 * b ^ 2 * w - 16 * a ^ 3 * b ^ 2 + 14 * a ^ 2 * b ^ 3 - 7 * a * b ^ 4 * w + 7 * a * b ^ 4 - 5 * b ^ 5 * w) * invy4 w a b + (-9 * a ^ 3 + 5 * a ^ 2 * b * w - 5 * a ^ 2 * b + 11 * a * b ^ 2 * w + 10 * b ^ 3 * w + 5 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (6 * a ^ 9 + 16 * a ^ 8 * b + 27 * a ^ 7 * b ^ 2 + 33 * a ^ 6 * b ^ 3 + 30 * a ^ 5 * b ^ 4 + a ^ 4 * b ^ 5 - 20 * a ^ 3 * b ^ 6 - 11 * a ^ 2 * b ^ 7 - 3 * a * b ^ 8) * h

private theorem invy_deg9_5 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 4 * b ^ 5) = (5 * a ^ 5 * w + 14 * a ^ 4 * b * w + 7 * a ^ 4 * b + 14 * a ^ 3 * b ^ 2 * w + 14 * a ^ 3 * b ^ 2 - 8 * a ^ 2 * b ^ 3 * w - 16 * a ^ 2 * b ^ 3 - 11 * a * b ^ 4 + 3 * b ^ 5 * w - 3 * b ^ 5) * invy4 w a b + (5 * a ^ 3 * w + 10 * a ^ 3 + 11 * a ^ 2 * b - 5 * a * b ^ 2 * w + 5 * a * b ^ 2 - 9 * b ^ 3 * w) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (6 * a ^ 8 * b + 16 * a ^ 7 * b ^ 2 + 27 * a ^ 6 * b ^ 3 + 33 * a ^ 5 * b ^ 4 + 30 * a ^ 4 * b ^ 5 + a ^ 3 * b ^ 6 - 20 * a ^ 2 * b ^ 7 - 11 * a * b ^ 8 - 3 * b ^ 9) * h

private theorem invy_deg9_6 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 3 * b ^ 6) = (-3 * a ^ 5 * w + 3 * a ^ 5 - 13 * a ^ 4 * b * w - 16 * a ^ 3 * b ^ 2 * w - 8 * a ^ 3 * b ^ 2 + 14 * a ^ 2 * b ^ 3 * w + 14 * a ^ 2 * b ^ 3 + 7 * a * b ^ 4 * w + 14 * a * b ^ 4 + 7 * b ^ 5) * invy4 w a b + (-9 * a ^ 3 * w - 9 * a ^ 3 - 7 * a ^ 2 * b * w - 14 * a ^ 2 * b - 7 * a * b ^ 2 + 7 * b ^ 3 * w - 7 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (-6 * a ^ 9 - 30 * a ^ 8 * b - 63 * a ^ 7 * b ^ 2 - 80 * a ^ 6 * b ^ 3 - 69 * a ^ 5 * b ^ 4 - 45 * a ^ 4 * b ^ 5 + 15 * a ^ 3 * b ^ 6 + 49 * a ^ 2 * b ^ 7 + 28 * a * b ^ 8 + 7 * b ^ 9) * h

private theorem invy_deg9_7 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 2 * b ^ 7) = (-7 * a ^ 5 + 11 * a ^ 4 * b * w - 11 * a ^ 4 * b + 22 * a ^ 3 * b ^ 2 * w - 16 * a ^ 2 * b ^ 3 * w - 8 * a ^ 2 * b ^ 3 - 21 * a * b ^ 4 * w - 21 * a * b ^ 4 - 7 * b ^ 5 * w - 14 * b ^ 5) * invy4 w a b + (14 * a ^ 3 * w + 7 * a ^ 3 + 19 * a ^ 2 * b * w + 19 * a ^ 2 * b + 7 * a * b ^ 2 * w + 14 * a * b ^ 2 + 21 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (14 * a ^ 9 + 64 * a ^ 8 * b + 131 * a ^ 7 * b ^ 2 + 161 * a ^ 6 * b ^ 3 + 144 * a ^ 5 * b ^ 4 + 113 * a ^ 4 * b ^ 5 - 10 * a ^ 3 * b ^ 6 - 97 * a ^ 2 * b ^ 7 - 63 * a * b ^ 8 - 14 * b ^ 9) * h

private theorem invy_deg9_8 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 1 * b ^ 8) = (7 * a ^ 5 * w + 14 * a ^ 5 + 35 * a ^ 4 * b - 24 * a ^ 3 * b ^ 2 * w + 24 * a ^ 3 * b ^ 2 + 22 * a ^ 2 * b ^ 3 * w + 54 * a * b ^ 4 * w + 27 * a * b ^ 4 + 21 * b ^ 5 * w + 21 * b ^ 5) * invy4 w a b + (-21 * a ^ 3 * w - 42 * a ^ 2 * b * w - 21 * a ^ 2 * b - 23 * a * b ^ 2 * w - 23 * a * b ^ 2 - 21 * b ^ 3 * w - 42 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (-28 * a ^ 9 - 126 * a ^ 8 * b - 258 * a ^ 7 * b ^ 2 - 317 * a ^ 6 * b ^ 3 - 287 * a ^ 5 * b ^ 4 - 220 * a ^ 4 * b ^ 5 + 43 * a ^ 3 * b ^ 6 + 214 * a ^ 2 * b ^ 7 + 127 * a * b ^ 8 + 21 * b ^ 9) * h

private theorem invy_deg9_9 {A : Type*} [CommRing A] (w a b : A) (h : w ^ 2 + w + 1 = 0) :
    16 * (a ^ 0 * b ^ 9) = (-21 * a ^ 5 * w - 21 * a ^ 5 - 35 * a ^ 4 * b * w - 70 * a ^ 4 * b - 70 * a ^ 3 * b ^ 2 - 24 * a ^ 2 * b ^ 3 * w + 24 * a ^ 2 * b ^ 3 - 83 * a * b ^ 4 * w - 30 * b ^ 5 * w - 15 * b ^ 5) * invy4 w a b + (21 * a ^ 3 * w - 21 * a ^ 3 + 63 * a ^ 2 * b * w + 42 * a * b ^ 2 * w + 21 * a * b ^ 2 + 61 * b ^ 3 * w + 61 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (42 * a ^ 9 + 182 * a ^ 8 * b + 357 * a ^ 7 * b ^ 2 + 414 * a ^ 6 * b ^ 3 + 355 * a ^ 5 * b ^ 4 + 259 * a ^ 4 * b ^ 5 - 115 * a ^ 3 * b ^ 6 - 293 * a ^ 2 * b ^ 7 - 122 * a * b ^ 8 + b ^ 9) * h

/-- Every pure `x`-monomial of degree 9 lies in `hilbertIdeal z`. -/
theorem deg9_x_mem (z : ℂ) (hz : Root z) (k : Fin 10) :
    (X 0 : P) ^ (9 - k.1) * (X 1 : P) ^ k.1 ∈ hilbertIdeal z := by
  have hx4 : invx4 (C z : P) (X 0) (X 1) ∈ hilbertIdeal z :=
    Ideal.subset_span (invx4_positive z hz)
  have hx6 : invx6 (C z : P) (X 0) (X 1) ∈ hilbertIdeal z :=
    Ideal.subset_span (invx6_positive z hz)
  have hr := rootC z hz
  fin_cases k <;> dsimp only
  · rw [invx_deg9_0 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_1 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_2 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_3 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_4 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_5 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_6 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_7 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_8 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · rw [invx_deg9_9 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)

/-- Every pure `y`-monomial of degree 9 lies in `hilbertIdeal z`. -/
theorem deg9_y_mem (z : ℂ) (hz : Root z) (k : Fin 10) :
    (X 2 : P) ^ (9 - k.1) * (X 3 : P) ^ k.1 ∈ hilbertIdeal z := by
  have hy4 : invy4 (C z : P) (X 2) (X 3) ∈ hilbertIdeal z :=
    Ideal.subset_span (invy4_positive z hz)
  have hy6 : invy6 (C z : P) (X 2) (X 3) ∈ hilbertIdeal z :=
    Ideal.subset_span (invy6_positive z hz)
  have hu : IsUnit (16 : P) := by
    have h : IsUnit (16 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (C : ℂ →+* P)
  have hr := rootC z hz
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  fin_cases k <;> dsimp only
  · rw [invy_deg9_0 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_1 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_2 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_3 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_4 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_5 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_6 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_7 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_8 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · rw [invy_deg9_9 _ _ _ hr]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)

/-- Every polynomial of bidegree `(a, b)` with `a ≥ 9` or `b ≥ 9` lies in `hilbertIdeal z`. -/
theorem bidegP_le_hilbertIdeal (z : ℂ) (hz : Root z) {a b : ℕ} (h : 9 ≤ a ∨ 9 ≤ b)
    {p : P} (hp : p ∈ bidegP a b) : p ∈ hilbertIdeal z := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have ⟨hx, hy⟩ := hp m hm
  rw [monomial_eq_X_pows]
  rcases h with ha | hb
  · -- Pick k ≤ 9 with k ≤ m 1 and 9 - k ≤ m 0
    let k := min 9 (m 1)
    have hk10 : k < 10 := by omega
    have hk0 : 9 - k ≤ m 0 := by omega
    have hk1 : k ≤ m 1 := min_le_right _ _
    have hfac : (X 0 : P) ^ m 0 * (X 1 : P) ^ m 1 =
        ((X 0 : P) ^ (m 0 - (9 - k)) * (X 1 : P) ^ (m 1 - k)) *
          ((X 0 : P) ^ (9 - k) * (X 1 : P) ^ k) := by
      have h0 : m 0 = (m 0 - (9 - k)) + (9 - k) := (Nat.sub_add_cancel hk0).symm
      have h1 : m 1 = (m 1 - k) + k := (Nat.sub_add_cancel hk1).symm
      conv_lhs => rw [h0, h1, pow_add, pow_add]
      ring
    rw [hfac]
    have hmem := deg9_x_mem z hz ⟨k, hk10⟩
    have hrearr : C (p.coeff m) * (((X 0 : P) ^ (m 0 - (9 - k)) * (X 1 : P) ^ (m 1 - k)) *
        ((X 0 : P) ^ (9 - k) * (X 1 : P) ^ k) * (X 2 : P) ^ m 2 * (X 3 : P) ^ m 3) =
        (C (p.coeff m) * ((X 0 : P) ^ (m 0 - (9 - k)) * (X 1 : P) ^ (m 1 - k)) *
          (X 2 : P) ^ m 2 * (X 3 : P) ^ m 3) * ((X 0 : P) ^ (9 - k) * (X 1 : P) ^ k) := by ring
    rw [hrearr]
    exact Ideal.mul_mem_left _ _ hmem
  · let k := min 9 (m 3)
    have hk10 : k < 10 := by omega
    have hk2 : 9 - k ≤ m 2 := by omega
    have hk3 : k ≤ m 3 := min_le_right _ _
    have hfac : (X 2 : P) ^ m 2 * (X 3 : P) ^ m 3 =
        ((X 2 : P) ^ (m 2 - (9 - k)) * (X 3 : P) ^ (m 3 - k)) *
          ((X 2 : P) ^ (9 - k) * (X 3 : P) ^ k) := by
      have h2 : m 2 = (m 2 - (9 - k)) + (9 - k) := (Nat.sub_add_cancel hk2).symm
      have h3 : m 3 = (m 3 - k) + k := (Nat.sub_add_cancel hk3).symm
      conv_lhs => rw [h2, h3, pow_add, pow_add]
      ring
    have hmem := deg9_y_mem z hz ⟨k, hk10⟩
    have hrearr : C (p.coeff m) * ((X 0 : P) ^ m 0 * (X 1 : P) ^ m 1 * (X 2 : P) ^ m 2 * (X 3 : P) ^ m 3) =
        (C (p.coeff m) * ((X 0 : P) ^ m 0 * (X 1 : P) ^ m 1) *
          ((X 2 : P) ^ (m 2 - (9 - k)) * (X 3 : P) ^ (m 3 - k))) *
          ((X 2 : P) ^ (9 - k) * (X 3 : P) ^ k) := by
      calc C (p.coeff m) * ((X 0 : P) ^ m 0 * (X 1 : P) ^ m 1 * (X 2 : P) ^ m 2 * (X 3 : P) ^ m 3)
          = C (p.coeff m) * ((X 0 : P) ^ m 0 * (X 1 : P) ^ m 1 * ((X 2 : P) ^ m 2 * (X 3 : P) ^ m 3)) := by ring
        _ = C (p.coeff m) * ((X 0 : P) ^ m 0 * (X 1 : P) ^ m 1 *
            (((X 2 : P) ^ (m 2 - (9 - k)) * (X 3 : P) ^ (m 3 - k)) * ((X 2 : P) ^ (9 - k) * (X 3 : P) ^ k))) := by rw [hfac]
        _ = _ := by ring
    rw [hrearr]
    exact Ideal.mul_mem_left _ _ hmem

/-! ### Bidegree subspaces of `DR zeta` and `g4Component` -/

/-- Bidegree `(a, b)` subspace `DR^(1)(G₄)_{a,b}`. -/
def DRBideg (a b : ℕ) : Submodule ℂ (DR zeta) :=
  (bidegP a b).map (quotientMap zeta).toLinearMap

/-- Bidegree `(a, b)` determinantal subspace `D_{a,b} ⊆ P`. -/
def DBideg (a b : ℕ) : Submodule ℂ P :=
  bidegP a b ⊓
    LinearMap.ker ((sAct zeta).toLinearMap - zeta • LinearMap.id) ⊓
    LinearMap.ker ((tAct zeta).toLinearMap - zeta • LinearMap.id)

lemma mem_DBideg {a b : ℕ} {p : P} :
    p ∈ DBideg a b ↔ p ∈ bidegP a b ∧ sAct zeta p = zeta • p ∧ tAct zeta p = zeta • p := by
  simp only [DBideg, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, and_assoc]

/-- Bidegree `(a, b)` component `M^(1)(G₄)_{a,b} = e_ε DR^(1)(G₄)_{a,b}`. -/
def g4ComponentBideg (a b : ℕ) : Submodule ℂ (DR zeta) :=
  g4Component ⊓ DRBideg a b

/-- Upstairs Reynolds projector `e_ε` on `P`. -/
def eDetP : P →ₗ[ℂ] P :=
  letI := groupEnumeration
  (Fintype.card (G4 zeta) : ℂ)⁻¹ •
    ∑ g : G4 zeta, (g.val.det)⁻¹ • (diagonal g.val).toLinearMap

lemma eDetP_apply (p : P) :
    letI := groupEnumeration
    eDetP p = (Fintype.card (G4 zeta) : ℂ)⁻¹ • ∑ g : G4 zeta, (g.val.det)⁻¹ • diagonal g.val p := by
  simp [eDetP, LinearMap.sum_apply]

lemma eDetP_mem_bidegP {a b : ℕ} {p : P} (hp : p ∈ bidegP a b) :
    eDetP p ∈ bidegP a b := by
  let := groupEnumeration
  rw [eDetP_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (diagonal_mem_bidegP g.val hp))

lemma quotientMap_eDetP (p : P) :
    quotientMap zeta (eDetP p) =
      letI := groupEnumeration
      eDet zeta_root (quotientMap zeta p) := by
  let := groupEnumeration
  rw [eDetP_apply, eDet_apply, map_smul, map_sum]
  refine congrArg ((Fintype.card (G4 zeta) : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul]
  rfl

lemma eDetP_mem_DBideg {a b : ℕ} {p : P} (hp : p ∈ bidegP a b) :
    eDetP p ∈ DBideg a b := by
  let := groupEnumeration
  rw [mem_DBideg]
  refine ⟨eDetP_mem_bidegP hp, ?_, ?_⟩
  · rw [← actS zeta_root]
    have hdiag : ∀ g : G4 zeta, diagonal g.val (eDetP p) = g.val.det • eDetP p := fun g => by
      rw [eDetP_apply, map_smul, map_sum, smul_comm g.val.det]
      refine congrArg ((Fintype.card (G4 zeta) : ℂ)⁻¹ • ·) ?_
      rw [Finset.smul_sum]
      apply Fintype.sum_equiv (leftTranslation zeta_root g)
      intro a
      change diagonal g.val ((a.val.det)⁻¹ • diagonal a.val p) =
        g.val.det • (((g.val * a.val).det)⁻¹ • diagonal (g.val * a.val) p)
      rw [map_smul, diagonal_mul, AlgHom.comp_apply, Matrix.det_mul, mul_inv,
        smul_smul, ← mul_assoc, mul_inv_cancel₀ (det_unit zeta_root g).ne_zero, one_mul]
    have hs := hdiag ⟨S zeta, Submonoid.subset_closure (by simp)⟩
    simpa [S, Matrix.det_fin_two] using hs
  · rw [← actT zeta_root]
    have hdiag : ∀ g : G4 zeta, diagonal g.val (eDetP p) = g.val.det • eDetP p := fun g => by
      rw [eDetP_apply, map_smul, map_sum, smul_comm g.val.det]
      refine congrArg ((Fintype.card (G4 zeta) : ℂ)⁻¹ • ·) ?_
      rw [Finset.smul_sum]
      apply Fintype.sum_equiv (leftTranslation zeta_root g)
      intro a
      change diagonal g.val ((a.val.det)⁻¹ • diagonal a.val p) =
        g.val.det • (((g.val * a.val).det)⁻¹ • diagonal (g.val * a.val) p)
      rw [map_smul, diagonal_mul, AlgHom.comp_apply, Matrix.det_mul, mul_inv,
        smul_smul, ← mul_assoc, mul_inv_cancel₀ (det_unit zeta_root g).ne_zero, one_mul]
    have ht := hdiag ⟨T zeta, Submonoid.subset_closure (by simp)⟩
    simpa [T, Matrix.det_fin_two] using ht

lemma eDet_eq_self_of_mem_g4Component {x : DR zeta} (hx : x ∈ g4Component) :
    letI := groupEnumeration
    eDet zeta_root x = x := by
  let := groupEnumeration
  rw [component_eq, detPart_iff zeta_root] at hx
  rw [eDet_apply]
  have eq : ∀ g : G4 zeta, g.val.det⁻¹ • onDR zeta_root g x = x := fun g => by
    rw [hx g, inv_smul_smul₀ (det_unit zeta_root g).ne_zero]
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    (groupFacts zeta zeta_root).2.1]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by norm_num)]

theorem g4ComponentBideg_eq_map_DBideg (a b : ℕ) :
    g4ComponentBideg a b = (DBideg a b).map (quotientMap zeta).toLinearMap := by
  apply le_antisymm
  · rintro x ⟨hxC, ⟨p, hp, rfl⟩⟩
    refine ⟨eDetP p, eDetP_mem_DBideg hp, ?_⟩
    change quotientMap zeta (eDetP p) = quotientMap zeta p
    rw [quotientMap_eDetP]
    exact eDet_eq_self_of_mem_g4Component hxC
  · rintro x ⟨p, hp, rfl⟩
    change p ∈ DBideg a b at hp
    rw [mem_DBideg] at hp
    refine ⟨?_, ⟨p, hp.1, rfl⟩⟩
    change quotientMap zeta p ∈ g4Component
    rw [component_eq]
    exact detClass zeta p hp.2.1 hp.2.2

theorem g4ComponentBideg_eq_bot_of_cutoff {a b : ℕ} (h : 9 ≤ a ∨ 9 ≤ b) :
    g4ComponentBideg a b = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨_, ⟨p, hp, rfl⟩⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (bidegP_le_hilbertIdeal zeta zeta_root h hp)

theorem finrank_g4ComponentBideg_eq_zero_of_cutoff {a b : ℕ} (h : 9 ≤ a ∨ 9 ≤ b) :
    Module.finrank ℂ (g4ComponentBideg a b) = 0 := by
  rw [g4ComponentBideg_eq_bot_of_cutoff h, finrank_bot]

/-- `bidegP a b` is finite-dimensional over `ℂ` (spanned by `(a+1)(b+1)` monomials). -/
lemma finite_bidegP (a b : ℕ) : Module.Finite ℂ (bidegP a b) := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).image fun ij =>
      Finsupp.single 0 (a - ij.1) + Finsupp.single 1 ij.1 +
      Finsupp.single 2 (b - ij.2) + Finsupp.single 3 ij.2
  have hle : bidegP a b ≤ Submodule.span ℂ (S.image fun m => (monomial m (1 : ℂ) : P)) := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have ⟨hmx, hmy⟩ := hp m hm
    have hmS : m ∈ S := by
      refine Finset.mem_image.mpr ⟨(m 1, m 3), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext i
      fin_cases i <;> simp <;> omega
    have hmon : monomial m (p.coeff m) = p.coeff m • monomial m (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hmS))
  have hfg : (Submodule.span ℂ (S.image fun m => (monomial m (1 : ℂ) : P) : Set P)).FG :=
    ⟨S.image fun m => monomial m 1, by simp⟩
  have : Module.Finite ℂ (Submodule.span ℂ (S.image fun m => (monomial m (1 : ℂ) : P) : Set P)) :=
    Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.of_injective
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

instance instFinite_bidegP (a b : ℕ) : Module.Finite ℂ (bidegP a b) := finite_bidegP a b

instance instFinite_DBideg (a b : ℕ) : Module.Finite ℂ (DBideg a b) :=
  Module.Finite.of_injective
    (Submodule.inclusion (show DBideg a b ≤ bidegP a b from fun _ h => h.1.1))
    (Submodule.inclusion_injective _)

theorem finrank_g4ComponentBideg_le_DBideg (a b : ℕ) :
    Module.finrank ℂ (g4ComponentBideg a b) ≤ Module.finrank ℂ (DBideg a b) := by
  rw [g4ComponentBideg_eq_map_DBideg]
  let f : DBideg a b →ₗ[ℂ] (DBideg a b).map (quotientMap zeta).toLinearMap :=
    ((quotientMap zeta).toLinearMap.comp (DBideg a b).subtype).codRestrict _ fun x =>
      ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

theorem finrank_g4ComponentBideg_eq_zero_of_le_ideal {a b : ℕ}
    (h : DBideg a b ≤ (hilbertIdeal zeta).restrictScalars ℂ) :
    Module.finrank ℂ (g4ComponentBideg a b) = 0 := by
  have hbot : g4ComponentBideg a b = ⊥ := by
    rw [g4ComponentBideg_eq_map_DBideg, Submodule.eq_bot_iff]
    rintro x ⟨p, hp, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hp)
  rw [hbot, finrank_bot]

/-- Lift `bidegComp a b` to `DR zeta →ₗ[ℂ] DR zeta`. -/
def bidegCompDR (a b : ℕ) : DR zeta →ₗ[ℂ] DR zeta :=
  Submodule.liftQ ((hilbertIdeal zeta).restrictScalars ℂ)
    ((quotientMap zeta).toLinearMap.comp (bidegComp a b))
    fun p hp => by
      change quotientMap zeta (bidegComp a b p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hilbertIdeal_bidegComp zeta zeta_root hp a b)

lemma bidegCompDR_mk (a b : ℕ) (p : P) :
    bidegCompDR a b (quotientMap zeta p) = quotientMap zeta (bidegComp a b p) := rfl

lemma bidegCompDR_mem_g4ComponentBideg (a b : ℕ) {x : DR zeta} (hx : x ∈ g4Component) :
    bidegCompDR a b x ∈ g4ComponentBideg a b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change bidegCompDR a b (quotientMap zeta p) ∈ g4ComponentBideg a b
  rw [bidegCompDR_mk]
  refine ⟨?_, ⟨bidegComp a b p, bidegComp_mem_bidegP a b p, rfl⟩⟩
  change quotientMap zeta (bidegComp a b p) ∈ g4Component
  rw [component_eq, mem_detPart] at hx ⊢
  constructor
  · change quotientMap zeta (sAct zeta (bidegComp a b p)) = zeta • quotientMap zeta (bidegComp a b p)
    rw [← actS zeta_root, ← bidegComp_diagonal, actS zeta_root, ← bidegCompDR_mk]
    have h1 : quotientMap zeta (sAct zeta p) = zeta • quotientMap zeta p := hx.1
    rw [h1, map_smul, bidegCompDR_mk]
  · change quotientMap zeta (tAct zeta (bidegComp a b p)) = zeta • quotientMap zeta (bidegComp a b p)
    rw [← actT zeta_root, ← bidegComp_diagonal, actT zeta_root, ← bidegCompDR_mk]
    have h2 : quotientMap zeta (tAct zeta p) = zeta • quotientMap zeta p := hx.2
    rw [h2, map_smul, bidegCompDR_mk]

lemma sum_bidegCompDR (x : DR zeta) :
    ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9, bidegCompDR a b x = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9, bidegCompDR a b (quotientMap zeta p) =
    quotientMap zeta p
  let M := max (p.totalDegree + 1) 9
  have hM := sum_bidegComp_ge p M (le_max_left _ _)
  have hq : quotientMap zeta p =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, quotientMap zeta (bidegComp a b p) := by
    conv_lhs => rw [← hM]
    simp_rw [map_sum]
  conv_rhs => rw [hq]
  simp_rw [bidegCompDR_mk]
  rw [Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
    intro b _ hb
    have hb9 : 9 ≤ b := by simp only [Finset.mem_range] at hb; omega
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (bidegP_le_hilbertIdeal zeta zeta_root (Or.inr hb9) (bidegComp_mem_bidegP a b p))
  · intro a _ ha
    have ha9 : 9 ≤ a := by simp only [Finset.mem_range] at ha; omega
    exact Finset.sum_eq_zero fun b _ => Ideal.Quotient.eq_zero_iff_mem.mpr
      (bidegP_le_hilbertIdeal zeta zeta_root (Or.inl ha9) (bidegComp_mem_bidegP a b p))

lemma bidegCompDR_of_mem_DRBideg {a b a' b' : ℕ} {x : DR zeta} (hx : x ∈ DRBideg a' b') :
    bidegCompDR a b x = if a = a' ∧ b = b' then x else 0 := by
  rcases hx with ⟨p, hp, rfl⟩
  change bidegCompDR a b (quotientMap zeta p) = _
  rw [bidegCompDR_mk]
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [bidegComp_eq_self hp]
    rfl
  · simp only [h, ↓reduceIte]
    rw [bidegComp_eq_zero_of_ne hp (by intro he; exact h (Prod.mk.inj he)), map_zero]

/-- Direct-sum decomposition of `g4Component` into its 81 bidegree subspaces on `{0..8}²`. -/
def g4ComponentEquivPi :
    g4Component ≃ₗ[ℂ] ((ij : Fin 9 × Fin 9) → g4ComponentBideg ij.1 ij.2) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ij => ⟨bidegCompDR ij.1 ij.2 x.1, bidegCompDR_mem_g4ComponentBideg ij.1 ij.2 x.2⟩
      map_add' := fun x y => by ext ij; exact map_add (bidegCompDR ij.1 ij.2) x.1 y.1
      map_smul' := fun c x => by ext ij; exact map_smul (bidegCompDR ij.1 ij.2) c x.1 }
    { toFun := fun f => ⟨∑ ij : Fin 9 × Fin 9, (f ij).1,
        Submodule.sum_mem _ fun ij _ => (f ij).2.1⟩
      map_add' := fun f g => by apply Subtype.ext; simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by apply Subtype.ext; simp [Finset.smul_sum] }
    (by
      apply LinearMap.ext; intro f; funext ij; apply Subtype.ext
      change bidegCompDR ij.1 ij.2 (∑ kl : Fin 9 × Fin 9, (f kl).1) = (f ij).1
      rw [map_sum, Finset.sum_eq_single ij]
      · rw [bidegCompDR_of_mem_DRBideg (f ij).2.2]
        simp
      · intro kl _ hne
        rw [bidegCompDR_of_mem_DRBideg (f kl).2.2]
        refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => ?_
        exact (hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))).elim
      · intro h; exact (h (Finset.mem_univ ij)).elim)
    (by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change (∑ ij : Fin 9 × Fin 9, bidegCompDR ij.1 ij.2 x.1) = x.1
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : Fin 9, (∑ b : Fin 9, bidegCompDR a.1 b.1 x.1) =
          ∑ b ∈ Finset.range 9, bidegCompDR a.1 b x.1 := fun a =>
        Fin.sum_univ_eq_sum_range (fun b => bidegCompDR a.1 b x.1) 9
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range 9, bidegCompDR a b x.1) 9]
      exact sum_bidegCompDR x.1)

/-- The total dimension of `M^(1)(G₄)` is the sum of its bidegree dimensions on `{0..8}²`. -/
theorem finrank_g4Component_eq_sum :
    Module.finrank ℂ g4Component =
      ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9, Module.finrank ℂ (g4ComponentBideg a b) := by
  have : ∀ ij : Fin 9 × Fin 9, Module.Finite ℂ (g4ComponentBideg ij.1 ij.2) := fun ij => by
    have := finiteDR zeta zeta_root
    exact Module.Finite.of_injective (g4ComponentBideg ij.1 ij.2).subtype Subtype.val_injective
  rw [g4ComponentEquivPi.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 9, (∑ b : Fin 9, Module.finrank ℂ (g4ComponentBideg a.1 b.1)) =
      ∑ b ∈ Finset.range 9, Module.finrank ℂ (g4ComponentBideg a.1 b) := fun a =>
    Fin.sum_univ_eq_sum_range (fun b => Module.finrank ℂ (g4ComponentBideg a.1 b)) 9
  simp_rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range 9, Module.finrank ℂ (g4ComponentBideg a b)) 9

#print axioms hilbertIdeal_bidegComp
#print axioms bidegP_le_hilbertIdeal
#print axioms finrank_g4Component_eq_sum
end Stump
