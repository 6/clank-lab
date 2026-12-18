import Bidegree
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact determinantal bidegree dimensions `dim D_{a,b}` for G₄ (`G4Char.lean`)

Uses `LinearMap.trace` on the idempotent Reynolds projector `e_ε` restricted to `bidegP a b`,
together with the explicit monomial-basis diagonal-entry formula for `diagonal g` and
kernel-checked Eisenstein arithmetic over the 24 matrices of `G4`, to prove
`Module.finrank ℂ (DBideg a b) = dMult a b` for all `(a, b) ∈ {0..8}²`.
-/

noncomputable section
set_option maxHeartbeats 600000
namespace Stump
open MvPolynomial Matrix
open scoped BigOperators

/-- For an idempotent endomorphism `e` of a finite-dimensional `ℂ`-vector space `V`,
`dim (range e) = tr(e)`. -/
theorem finrank_range_of_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (e : V →ₗ[ℂ] V) (he : e.comp e = e) :
    (Module.finrank ℂ (LinearMap.range e) : ℂ) = LinearMap.trace ℂ V e := by
  have he_app : ∀ x, e (e x) = e x := fun x => LinearMap.congr_fun he x
  have hcompl : IsCompl (LinearMap.range e) (LinearMap.ker e) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      rw [← he_app y, hx]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = e x + (x - e x) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, he_app, sub_self]
  let eProd : (LinearMap.range e × LinearMap.ker e) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e) hcompl
  let B₁ := Module.finBasis ℂ (LinearMap.range e)
  let B₂ := Module.finBasis ℂ (LinearMap.ker e)
  let B : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range e)) ⊕
      Fin (Module.finrank ℂ (LinearMap.ker e))) ℂ V :=
    (B₁.prod B₂).map eProd
  rw [LinearMap.trace_eq_matrix_trace ℂ B e, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  rw [Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix B B e (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    rw [LinearMap.toMatrix_apply]
    have hfix : e (B (Sum.inl i)) = B (Sum.inl i) := by
      have hmem : B (Sum.inl i) ∈ LinearMap.range e := by
        simpa [B, eProd] using (B₁ i).2
      rcases hmem with ⟨y, hy⟩
      rw [← hy, he_app]
    rw [hfix, B.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, LinearMap.toMatrix B B e (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    rw [LinearMap.toMatrix_apply]
    have hzero : e (B (Sum.inr j)) = 0 := by
      have hmem : B (Sum.inr j) ∈ LinearMap.ker e := by
        simpa [B, eProd] using (B₂ j).2
      exact LinearMap.mem_ker.mp hmem
    rw [hzero, map_zero, Finsupp.zero_apply]
  simp [hleft, hright]

/-- The monomial exponent `(a - i, i, b - j, j)` in bidegree `(a, b)`. -/
def bidegExp (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (a - i.1) + Finsupp.single 1 i.1 +
  Finsupp.single 2 (b - j.1) + Finsupp.single 3 j.1

lemma bidegExp_apply_0 (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    bidegExp a b i j 0 = a - i.1 := by simp [bidegExp, Finsupp.single_apply]

lemma bidegExp_apply_1 (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    bidegExp a b i j 1 = i.1 := by simp [bidegExp, Finsupp.single_apply]

lemma bidegExp_apply_2 (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    bidegExp a b i j 2 = b - j.1 := by simp [bidegExp, Finsupp.single_apply]

lemma bidegExp_apply_3 (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    bidegExp a b i j 3 = j.1 := by simp [bidegExp, Finsupp.single_apply]

lemma bidegExp_mem_bidegP (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    monomial (bidegExp a b i j) (1 : ℂ) ∈ bidegP a b := by
  intro m hm
  have heq : m = bidegExp a b i j := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    simp [Ne.symm hne] at hm
  subst heq
  rw [bidegExp_apply_0, bidegExp_apply_1, bidegExp_apply_2, bidegExp_apply_3]
  have hi : i.1 ≤ a := Nat.lt_succ_iff.mp i.2
  have hj : j.1 ≤ b := Nat.lt_succ_iff.mp j.2
  exact ⟨Nat.sub_add_cancel hi, Nat.sub_add_cancel hj⟩

lemma bidegExp_injective (a b : ℕ) : Function.Injective (fun ij : Fin (a + 1) × Fin (b + 1) =>
    bidegExp a b ij.1 ij.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
  have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
  rw [bidegExp_apply_1, bidegExp_apply_1] at h1
  rw [bidegExp_apply_3, bidegExp_apply_3] at h3
  exact Prod.ext (Fin.ext h1) (Fin.ext h3)

/-- Explicit monomial basis of `bidegP a b`, indexed by `Fin (a + 1) × Fin (b + 1)`. -/
def bidegBasis (a b : ℕ) : Module.Basis (Fin (a + 1) × Fin (b + 1)) ℂ (bidegP a b) :=
  Module.Basis.mk (v := fun ij => ⟨monomial (bidegExp a b ij.1 ij.2) 1, bidegExp_mem_bidegP a b ij.1 ij.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc ij
      have hval := congrArg Subtype.val hc
      rw [Submodule.coe_zero, AddSubmonoidClass.coe_finsetSum] at hval
      have hcoeff := congrArg (fun p : P => p.coeff (bidegExp a b ij.1 ij.2)) hval
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
      rw [Finset.sum_eq_single ij] at hcoeff
      · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hcoeff
      · intro kl _ hne
        have hne' : bidegExp a b kl.1 kl.2 ≠ bidegExp a b ij.1 ij.2 :=
          fun h => hne (bidegExp_injective a b h)
        simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne']
      · intro h; exact (h (Finset.mem_univ ij)).elim)
    (by
      rintro ⟨p, hp⟩ _
      have hdecomp : (⟨p, hp⟩ : bidegP a b) =
          ∑ ij : Fin (a + 1) × Fin (b + 1),
            p.coeff (bidegExp a b ij.1 ij.2) •
              (⟨monomial (bidegExp a b ij.1 ij.2) 1, bidegExp_mem_bidegP a b ij.1 ij.2⟩ : bidegP a b) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        ext m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ p.support
        · have ⟨hmx, hmy⟩ := hp m hm
          let ij : Fin (a + 1) × Fin (b + 1) := (⟨m 1, by omega⟩, ⟨m 3, by omega⟩)
          have hmij : bidegExp a b ij.1 ij.2 = m := by
            ext k; fin_cases k <;> simp [bidegExp, Finsupp.single_apply, ij] <;> omega
          rw [Finset.sum_eq_single ij]
          · simp [hmij, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
          · intro kl _ hne
            have hne' : bidegExp a b kl.1 kl.2 ≠ m := by
              intro h; exact hne (bidegExp_injective a b (h.trans hmij.symm))
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne']
          · intro h; exact (h (Finset.mem_univ ij)).elim
        · rw [MvPolynomial.notMem_support_iff.mp hm]
          symm
          refine Finset.sum_eq_zero fun kl _ => ?_
          simp only [Submodule.coe_smul_of_tower, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            smul_eq_mul]
          by_cases h : bidegExp a b kl.1 kl.2 = m
          · rw [h, MvPolynomial.notMem_support_iff.mp hm, zero_mul]
          · simp [h]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩))

lemma bidegBasis_repr (a b : ℕ) (p : bidegP a b) (ij : Fin (a + 1) × Fin (b + 1)) :
    (bidegBasis a b).repr p ij = p.1.coeff (bidegExp a b ij.1 ij.2) := by
  have hsum := ((bidegBasis a b).sum_repr p).symm
  have hval := congrArg Subtype.val hsum
  rw [AddSubmonoidClass.coe_finsetSum] at hval
  have hc := congrArg (fun q : P => q.coeff (bidegExp a b ij.1 ij.2)) hval
  rw [MvPolynomial.coeff_sum] at hc
  rw [Finset.sum_eq_single ij] at hc
  · simpa [bidegBasis, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hc.symm
  · intro kl _ hne
    have hne' : bidegExp a b kl.1 kl.2 ≠ bidegExp a b ij.1 ij.2 :=
      fun h => hne (bidegExp_injective a b h)
    simp [bidegBasis, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne']
  · intro h; exact (h (Finset.mem_univ ij)).elim

/-- Diagonal action restricted to `bidegP a b`. -/
def diagBideg (g : Mat) (a b : ℕ) : bidegP a b →ₗ[ℂ] bidegP a b where
  toFun p := ⟨diagonal g p.1, diagonal_mem_bidegP g p.2⟩
  map_add' p q := Subtype.ext (map_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (map_smul _ c p.1)

/-- Explicit binomial diagonal entry of a 2×2 matrix acting on degree `k` polynomials. -/
def symDiagEntry (p q r s : ℂ) (k i : ℕ) : ℂ :=
  ∑ t ∈ Finset.range (min (k - i) i + 1),
    ((Nat.choose (k - i) t * Nat.choose i t : ℕ) : ℂ) * p ^ (k - i - t) * s ^ (i - t) * (q * r) ^ t

/-- Explicit trace of a 2×2 matrix acting on degree `k` homogeneous polynomials. -/
def symTrace (p q r s : ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin (k + 1), symDiagEntry p q r s k i.1

/-- Key 2-variable binomial coefficient identity for the diagonal matrix entry. -/
lemma coeff_two_var_pow_mul (u v : Fin 4) (huv : u ≠ v) (p q r s : ℂ) (a b : ℕ) :
    ((C p * X u + C q * X v) ^ a * (C r * X u + C s * X v) ^ b).coeff
      (Finsupp.single u a + Finsupp.single v b) =
      ∑ t ∈ Finset.range (min a b + 1),
        ((Nat.choose a t * Nat.choose b t : ℕ) : ℂ) * p ^ (a - t) * s ^ (b - t) * (q * r) ^ t := by
  rw [add_pow, add_pow, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m₁ m₂,
      ((C p * X u) ^ m₁ * (C q * X v) ^ (a - m₁) * (a.choose m₁ : P) *
        ((C r * X u) ^ m₂ * (C s * X v) ^ (b - m₂) * (b.choose m₂ : P))).coeff
        (Finsupp.single u a + Finsupp.single v b) =
      if m₁ + m₂ = a ∧ (a - m₁) + (b - m₂) = b then
        ((a.choose m₁ * b.choose m₂ : ℕ) : ℂ) * p ^ m₁ * q ^ (a - m₁) * r ^ m₂ * s ^ (b - m₂)
      else 0 := fun m₁ m₂ => by
    have hrearr :
        (C p * X u) ^ m₁ * (C q * X v) ^ (a - m₁) * (a.choose m₁ : P) *
          ((C r * X u) ^ m₂ * (C s * X v) ^ (b - m₂) * (b.choose m₂ : P)) =
        monomial (Finsupp.single u (m₁ + m₂) + Finsupp.single v ((a - m₁) + (b - m₂)))
          (((a.choose m₁ * b.choose m₂ : ℕ) : ℂ) * p ^ m₁ * q ^ (a - m₁) * r ^ m₂ * s ^ (b - m₂)) := by
      have hmon :
          monomial (Finsupp.single u (m₁ + m₂) + Finsupp.single v ((a - m₁) + (b - m₂)))
            (((a.choose m₁ * b.choose m₂ : ℕ) : ℂ) * p ^ m₁ * q ^ (a - m₁) * r ^ m₂ * s ^ (b - m₂)) =
          monomial (Finsupp.single u (m₁ + m₂))
            (((a.choose m₁ * b.choose m₂ : ℕ) : ℂ) * p ^ m₁ * q ^ (a - m₁) * r ^ m₂ * s ^ (b - m₂)) *
            monomial (Finsupp.single v ((a - m₁) + (b - m₂))) (1 : ℂ) := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_one, one_mul]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow]
      simp only [map_mul, map_natCast, Nat.cast_mul, pow_add]
      ring
    rw [hrearr, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.single u (m₁ + m₂) + Finsupp.single v ((a - m₁) + (b - m₂)) =
        Finsupp.single u a + Finsupp.single v b) ↔ (m₁ + m₂ = a ∧ (a - m₁) + (b - m₂) = b) := by
      constructor
      · intro h
        have hu := congrArg (fun f : Fin 4 →₀ ℕ => f u) h
        have hv := congrArg (fun f : Fin 4 →₀ ℕ => f v) h
        simp [huv, huv.symm] at hu hv
        exact ⟨hu, hv⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rw [if_congr hiff rfl rfl]
  simp_rw [hterm]
  -- Reindex by `t = a - m₁` (so `m₁ = a - t`, `m₂ = t`):
  have hinner : ∀ m₁ ∈ Finset.range (a + 1),
      (∑ m₂ ∈ Finset.range (b + 1),
        if m₁ + m₂ = a ∧ a - m₁ + (b - m₂) = b then
          ((a.choose m₁ * b.choose m₂ : ℕ) : ℂ) * p ^ m₁ * q ^ (a - m₁) * r ^ m₂ * s ^ (b - m₂)
        else 0) =
      if a - m₁ ≤ b then
        ((a.choose (a - m₁) * b.choose (a - m₁) : ℕ) : ℂ) *
          p ^ m₁ * s ^ (b - (a - m₁)) * (q * r) ^ (a - m₁)
      else 0 := fun m₁ hm₁ => by
    have hm1 : m₁ ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    by_cases hle : a - m₁ ≤ b
    · rw [ite_eq_left_iff.mpr fun h => (h hle).elim, Finset.sum_eq_single (a - m₁)]
      · rw [ite_eq_left_iff.mpr fun h => (h ⟨by omega, by omega⟩).elim, Nat.choose_symm hm1, mul_pow]
        ring
      · intro m₂ _ hne
        exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ => (hne (by omega)).elim
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right_iff.mpr fun h => (hle h).elim]
      exact Finset.sum_eq_zero fun m₂ hm₂ => by
        have hm2 : m₂ ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
        exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ => by omega
  rw [Finset.sum_congr rfl hinner]
  have hrefl : ∀ m₁ ∈ Finset.range (a + 1),
      (if a - m₁ ≤ b then
        ((a.choose (a - m₁) * b.choose (a - m₁) : ℕ) : ℂ) * p ^ m₁ * s ^ (b - (a - m₁)) * (q * r) ^ (a - m₁)
      else 0) =
      (if a + 1 - 1 - m₁ ≤ b then
        ((a.choose (a + 1 - 1 - m₁) * b.choose (a + 1 - 1 - m₁) : ℕ) : ℂ) *
          p ^ (a - (a + 1 - 1 - m₁)) * s ^ (b - (a + 1 - 1 - m₁)) * (q * r) ^ (a + 1 - 1 - m₁)
      else 0) := fun m₁ hm₁ => by
    have hm1 : m₁ ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    have h1 : a + 1 - 1 - m₁ = a - m₁ := by omega
    have h2 : a - (a - m₁) = m₁ := by omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hrefl]
  rw [Finset.sum_range_reflect (fun t =>
    if t ≤ b then ((a.choose t * b.choose t : ℕ) : ℂ) * p ^ (a - t) * s ^ (b - t) * (q * r) ^ t else 0) (a + 1)]
  -- Now LHS is `∑ t ∈ range (a + 1), if t ≤ b then F t else 0`
  rw [← Finset.sum_subset (Finset.range_mono (show min a b + 1 ≤ a + 1 by omega))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htb : t ≤ b := by simp only [Finset.mem_range] at ht; omega
    exact ite_eq_left_iff.mpr fun h => (h htb).elim
  · intro t ht hnot
    have htb : ¬ t ≤ b := by simp only [Finset.mem_range] at ht hnot; omega
    exact ite_eq_right_iff.mpr fun h => (htb h).elim

/-- Product of a polynomial in `X 0, X 1` and a polynomial in `X 2, X 3` has factorized coefficients. -/
lemma coeff_mul_disjoint_vars {f g : P}
    (hf : ∀ m ∈ f.support, m 2 = 0 ∧ m 3 = 0)
    (hg : ∀ m ∈ g.support, m 0 = 0 ∧ m 1 = 0)
    (m₁ m₂ : Fin 4 →₀ ℕ)
    (hm₁ : m₁ 2 = 0 ∧ m₁ 3 = 0)
    (hm₂ : m₂ 0 = 0 ∧ m₂ 1 = 0) :
    (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m₁, m₂)]
  · rintro ⟨u, v⟩ huv hne
    by_cases hfu : u ∈ f.support
    · by_cases hgv : v ∈ g.support
      · exfalso
        have hadd : u + v = m₁ + m₂ := Finset.mem_antidiagonal.mp huv
        have ⟨hu2, hu3⟩ := hf u hfu
        have ⟨hv0, hv1⟩ := hg v hgv
        rcases hm₁ with ⟨hm12, hm13⟩
        rcases hm₂ with ⟨hm20, hm21⟩
        have h0 : u 0 + v 0 = m₁ 0 + m₂ 0 := congrArg (fun x : Fin 4 →₀ ℕ => x 0) hadd
        have h1 : u 1 + v 1 = m₁ 1 + m₂ 1 := congrArg (fun x : Fin 4 →₀ ℕ => x 1) hadd
        have h2 : u 2 + v 2 = m₁ 2 + m₂ 2 := congrArg (fun x : Fin 4 →₀ ℕ => x 2) hadd
        have h3 : u 3 + v 3 = m₁ 3 + m₂ 3 := congrArg (fun x : Fin 4 →₀ ℕ => x 3) hadd
        have hu_eq : u = m₁ := by
          ext k; fin_cases k
          · exact show u 0 = m₁ 0 by omega
          · exact show u 1 = m₁ 1 by omega
          · exact show u 2 = m₁ 2 by omega
          · exact show u 3 = m₁ 3 by omega
        have hv_eq : v = m₂ := by
          ext k; fin_cases k
          · exact show v 0 = m₂ 0 by omega
          · exact show v 1 = m₂ 1 by omega
          · exact show v 2 = m₂ 2 by omega
          · exact show v 3 = m₂ 3 by omega
        exact hne (Prod.ext hu_eq hv_eq)
      · rw [MvPolynomial.notMem_support_iff.mp hgv, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hfu, zero_mul]
  · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

lemma trace_diagBideg (g : Mat) (a b : ℕ) :
    LinearMap.trace ℂ (bidegP a b) (diagBideg g a b) =
      symTrace (g⁻¹ 0 0) (g⁻¹ 0 1) (g⁻¹ 1 0) (g⁻¹ 1 1) a *
      symTrace (g 0 0) (g 1 0) (g 0 1) (g 1 1) b := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (bidegBasis a b) (diagBideg g a b), Matrix.trace]
  simp_rw [Matrix.diag_apply]
  simp only [symTrace]
  rw [Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.toMatrix_apply, bidegBasis_repr]
  simp only [diagBideg, LinearMap.coe_mk, AddHom.coe_mk, bidegBasis, Module.Basis.coe_mk]
  rw [monomial_eq_X_pows, map_one, one_mul, bidegExp_apply_0, bidegExp_apply_1,
    bidegExp_apply_2, bidegExp_apply_3]
  have hmul : (X 0 : P) ^ (a - i.1) * X 1 ^ i.1 * X 2 ^ (b - j.1) * X 3 ^ j.1 =
      (X 0 ^ (a - i.1) * X 1 ^ i.1) * (X 2 ^ (b - j.1) * X 3 ^ j.1) := by ring
  rw [hmul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hsplit : bidegExp a b i j =
      (Finsupp.single 0 (a - i.1) + Finsupp.single 1 i.1) +
      (Finsupp.single 2 (b - j.1) + Finsupp.single 3 j.1) := by
    simp [bidegExp, add_assoc]
  rw [hsplit]
  have hf_supp : ∀ m ∈ (diagonal g (X 0) ^ (a - i.1) * diagonal g (X 1) ^ i.1).support,
      m 2 = 0 ∧ m 3 = 0 := by
    have hmem : diagonal g (X 0) ^ (a - i.1) * diagonal g (X 1) ^ i.1 ∈ bidegP a 0 := by
      have h0 : diagonal g (X 0) ∈ bidegP 1 0 := diagonal_mem_bidegP g X_mem_bidegP_0
      have h1 : diagonal g (X 1) ∈ bidegP 1 0 := diagonal_mem_bidegP g X_mem_bidegP_1
      have hi : i.1 ≤ a := Nat.lt_succ_iff.mp i.2
      have := mul_mem_bidegP (pow_mem_bidegP h0 (a - i.1)) (pow_mem_bidegP h1 i.1)
      simpa [Nat.sub_add_cancel hi] using this
    intro m hm
    have h23 := (hmem m hm).2
    omega
  have hg_supp : ∀ m ∈ (diagonal g (X 2) ^ (b - j.1) * diagonal g (X 3) ^ j.1).support,
      m 0 = 0 ∧ m 1 = 0 := by
    have hmem : diagonal g (X 2) ^ (b - j.1) * diagonal g (X 3) ^ j.1 ∈ bidegP 0 b := by
      have h2 : diagonal g (X 2) ∈ bidegP 0 1 := diagonal_mem_bidegP g X_mem_bidegP_2
      have h3 : diagonal g (X 3) ∈ bidegP 0 1 := diagonal_mem_bidegP g X_mem_bidegP_3
      have hj : j.1 ≤ b := Nat.lt_succ_iff.mp j.2
      have := mul_mem_bidegP (pow_mem_bidegP h2 (b - j.1)) (pow_mem_bidegP h3 j.1)
      simpa [Nat.sub_add_cancel hj] using this
    intro m hm
    have h01 := (hmem m hm).1
    omega
  rw [coeff_mul_disjoint_vars hf_supp hg_supp _ _ (by simp) (by simp)]
  simp only [diagonal, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [coeff_two_var_pow_mul 0 1 (by decide), coeff_two_var_pow_mul 2 3 (by decide)]
  rfl

/-! ### Kernel-checked Eisenstein character table over the 24 elements of `G4` -/

def rawSub (x y : Raw) : Raw := (x.1 - y.1, x.2 - y.2)

def rawPow : Raw → ℕ → Raw
  | _, 0 => (1, 0)
  | x, k + 1 => rawProd (rawPow x k) x

def rawScale (n : ℕ) (x : Raw) : Raw := ((n : ℤ) * x.1, (n : ℤ) * x.2)

def rawDet (m : RawMat) : Raw := rawSub (rawProd m.a m.d) (rawProd m.b m.c)

lemma rawAdd_comm (x y : Raw) : rawAdd x y = rawAdd y x := by
  ext <;> simp [rawAdd, add_comm]

lemma rawAdd_assoc (x y w : Raw) : rawAdd (rawAdd x y) w = rawAdd x (rawAdd y w) := by
  ext <;> simp [rawAdd, add_assoc]

instance : Std.Commutative rawAdd := ⟨rawAdd_comm⟩
instance : Std.Associative rawAdd := ⟨rawAdd_assoc⟩

def rawSymDiagEntry (p q r s : Raw) (k i : ℕ) : Raw :=
  (Finset.range (min (k - i) i + 1)).fold rawAdd (0, 0) fun t =>
    rawScale (Nat.choose (k - i) t * Nat.choose i t)
      (rawProd (rawProd (rawPow p (k - i - t)) (rawPow s (i - t))) (rawPow (rawProd q r) t))

def rawSymTrace (p q r s : Raw) (k : ℕ) : Raw :=
  (Finset.univ : Finset (Fin (k + 1))).fold rawAdd (0, 0) fun i =>
    rawSymDiagEntry p q r s k i.1

def rawCharSum (a b : ℕ) : Raw :=
  (Finset.univ : Finset (Fin 24)).fold rawAdd (0, 0) fun idx =>
    let g := rawTable idx
    let gi := rawTable (inverseIndex idx)
    rawProd (rawDet gi)
      (rawProd (rawSymTrace gi.a gi.b gi.c gi.d a) (rawSymTrace g.a g.c g.b g.d b))

/-- Exact determinant multiplicity `D(a, b)` for `G₄` on `{0..8}²`. -/
def dMult (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 4 => 1 | 0, 8 => 1
  | 1, 5 => 1 | 1, 7 => 1
  | 2, 2 => 1 | 2, 4 => 1 | 2, 6 => 2 | 2, 8 => 2
  | 3, 1 => 1 | 3, 3 => 1 | 3, 5 => 2 | 3, 7 => 3
  | 4, 2 => 1 | 4, 4 => 2 | 4, 6 => 2 | 4, 8 => 4
  | 5, 1 => 1 | 5, 3 => 2 | 5, 5 => 3 | 5, 7 => 4
  | 6, 2 => 2 | 6, 4 => 3 | 6, 6 => 4 | 6, 8 => 5
  | 7, 1 => 1 | 7, 3 => 2 | 7, 5 => 4 | 7, 7 => 5
  | 8, 0 => 1 | 8, 2 => 2 | 8, 4 => 4 | 8, 6 => 5 | 8, 8 => 7
  | _, _ => 0

lemma rawCharSum_eq : ∀ a b : Fin 9, rawCharSum a.1 b.1 = (24 * (dMult a.1 b.1 : ℤ), 0) := by
  decide

lemma eval_sub (z : ℂ) (x y : Raw) : evalRaw z (rawSub x y) = evalRaw z x - evalRaw z y := by
  simp [evalRaw, rawSub]; ring

lemma eval_pow (z : ℂ) (hz : Root z) (x : Raw) (k : ℕ) :
    evalRaw z (rawPow x k) = evalRaw z x ^ k := by
  induction k with
  | zero => simp [rawPow, evalRaw]
  | succ k ih => simp [rawPow, eval_prod z hz, ih, pow_succ]

lemma eval_scale (z : ℂ) (n : ℕ) (x : Raw) :
    evalRaw z (rawScale n x) = (n : ℂ) * evalRaw z x := by
  simp [evalRaw, rawScale]; ring

lemma eval_det (z : ℂ) (hz : Root z) (m : RawMat) :
    evalRaw z (rawDet m) = (evalMat z m).det := by
  simp [rawDet, evalMat, Matrix.det_fin_two, eval_sub, eval_prod z hz]

lemma eval_fold_rawAdd {α : Type*} (z : ℂ) (s : Finset α) (f : α → Raw) :
    evalRaw z (s.fold rawAdd (0, 0) f) = ∑ x ∈ s, evalRaw z (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRaw]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, eval_add, ih, Finset.sum_insert ha]

lemma eval_rawSymTrace (z : ℂ) (hz : Root z) (p q r s : Raw) (k : ℕ) :
    evalRaw z (rawSymTrace p q r s k) =
      symTrace (evalRaw z p) (evalRaw z q) (evalRaw z r) (evalRaw z s) k := by
  unfold rawSymTrace symTrace
  rw [eval_fold_rawAdd]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rawSymDiagEntry symDiagEntry
  rw [eval_fold_rawAdd]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_scale, eval_prod z hz, eval_prod z hz, eval_pow z hz, eval_pow z hz, eval_pow z hz,
    eval_prod z hz]
  ring

lemma evalMat_inv_eq (i : Fin 24) :
    (evalMat zeta (rawTable i))⁻¹ = evalMat zeta (rawTable (inverseIndex i)) := by
  have hraw : rawMul (rawTable i) (rawTable (inverseIndex i)) = ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩ :=
    (by decide : ∀ j : Fin 24, rawMul (rawTable j) (rawTable (inverseIndex j)) = ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩) i
  have h1 : evalMat zeta (rawTable i) * evalMat zeta (rawTable (inverseIndex i)) = 1 := by
    rw [← eval_mul zeta zeta_root, hraw]
    ext a b; fin_cases a <;> fin_cases b <;> simp [evalMat, evalRaw]
  have hd : IsUnit (evalMat zeta (rawTable i)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (g4_isUnit zeta zeta_root _ (rawTable_mem zeta zeta_root i))
  calc (evalMat zeta (rawTable i))⁻¹
      = (evalMat zeta (rawTable i))⁻¹ * 1 := by simp
    _ = (evalMat zeta (rawTable i))⁻¹ * (evalMat zeta (rawTable i) * evalMat zeta (rawTable (inverseIndex i))) := by rw [h1]
    _ = evalMat zeta (rawTable (inverseIndex i)) := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]

/-- Exact determinantal bidegree dimension `dim D_{a,b} = dMult a b` on `{0..8}²`. -/
theorem dim_DBideg (a b : Fin 9) : Module.finrank ℂ (DBideg a.1 b.1) = dMult a.1 b.1 := by
  let := groupEnumeration
  -- Restrict `eDetP` to `bidegP a b`
  let eB : bidegP a.1 b.1 →ₗ[ℂ] bidegP a.1 b.1 :=
    (Fintype.card (G4 zeta) : ℂ)⁻¹ •
      ∑ g : G4 zeta, (g.val.det)⁻¹ • diagBideg g.val a.1 b.1
  have heB_apply : ∀ p : bidegP a.1 b.1, (eB p).1 = eDetP p.1 := fun p => by
    simp only [eB, eDetP_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Submodule.coe_smul_of_tower, AddSubmonoidClass.coe_finsetSum, diagBideg,
      LinearMap.coe_mk, AddHom.coe_mk]
  have heB_idem : eB.comp eB = eB := by
    apply LinearMap.ext; intro p; apply Subtype.ext
    change (eB (eB p)).1 = (eB p).1
    rw [heB_apply, heB_apply]
    have hmem := eDetP_mem_DBideg p.2
    rw [mem_DBideg] at hmem
    have hdiag : ∀ g : G4 zeta, diagonal g.val (eDetP p.1) = g.val.det • eDetP p.1 := by
      rintro ⟨g, hg⟩
      induction hg using Submonoid.closure_induction with
      | mem x hx =>
        rcases (show x = S zeta ∨ x = T zeta from hx) with rfl | rfl
        · rw [actS zeta_root, hmem.2.1]; simp [S, Matrix.det_fin_two]
        · rw [actT zeta_root, hmem.2.2]; simp [T, Matrix.det_fin_two]
      | one => simp [diagonal_one]
      | mul x y _ _ ix iy =>
        rw [diagonal_mul, AlgHom.comp_apply, iy, map_smul, ix, Matrix.det_mul, smul_smul, mul_comm]
    rw [eDetP_apply]
    have eq : ∀ g : G4 zeta, g.val.det⁻¹ • diagonal g.val (eDetP p.1) = eDetP p.1 := fun g => by
      rw [hdiag g, inv_smul_smul₀ (det_unit zeta_root g).ne_zero]
    simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      (groupFacts zeta zeta_root).2.1]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by norm_num)]
  have hrange : (LinearMap.range eB).map (bidegP a.1 b.1).subtype = DBideg a.1 b.1 := by
    apply le_antisymm
    · rintro x ⟨⟨y, hy⟩, ⟨p, hp⟩, rfl⟩
      have hye : y = eDetP p.1 := by rw [← heB_apply, hp]
      change y ∈ DBideg a.1 b.1
      rw [hye]
      exact eDetP_mem_DBideg p.2
    · intro p hp
      have hbp : p ∈ bidegP a.1 b.1 := (mem_DBideg.mp hp).1
      refine ⟨⟨p, hbp⟩, ⟨⟨p, hbp⟩, ?_⟩, rfl⟩
      apply Subtype.ext
      rw [heB_apply]
      rw [mem_DBideg] at hp
      have hdiag : ∀ g : G4 zeta, diagonal g.val p = g.val.det • p := by
        rintro ⟨g, hg⟩
        induction hg using Submonoid.closure_induction with
        | mem x hx =>
          rcases (show x = S zeta ∨ x = T zeta from hx) with rfl | rfl
          · rw [actS zeta_root, hp.2.1]; simp [S, Matrix.det_fin_two]
          · rw [actT zeta_root, hp.2.2]; simp [T, Matrix.det_fin_two]
        | one => simp [diagonal_one]
        | mul x y _ _ ix iy =>
          rw [diagonal_mul, AlgHom.comp_apply, iy, map_smul, ix, Matrix.det_mul, smul_smul, mul_comm]
      rw [eDetP_apply]
      have eq : ∀ g : G4 zeta, g.val.det⁻¹ • diagonal g.val p = p := fun g => by
        rw [hdiag g, inv_smul_smul₀ (det_unit zeta_root g).ne_zero]
      simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
        (groupFacts zeta zeta_root).2.1]
      rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by norm_num)]
  have hfin_eq : Module.finrank ℂ (DBideg a.1 b.1) = Module.finrank ℂ (LinearMap.range eB) := by
    rw [← hrange]
    exact (Submodule.equivMapOfInjective (bidegP a.1 b.1).subtype
      (bidegP a.1 b.1).injective_subtype (LinearMap.range eB)).symm.finrank_eq
  -- Compute trace of eB
  have htr : (Module.finrank ℂ (DBideg a.1 b.1) : ℂ) = (dMult a.1 b.1 : ℂ) := by
    rw [hfin_eq, finrank_range_of_idempotent eB heB_idem]
    simp only [eB, map_smul, map_sum, smul_eq_mul, Fintype.card_eq_nat_card,
      (groupFacts zeta zeta_root).2.1]
    have hsum : ∑ g : G4 zeta, (g.val.det)⁻¹ * LinearMap.trace ℂ (bidegP a.1 b.1) (diagBideg g.val a.1 b.1) =
        evalRaw zeta (rawCharSum a.1 b.1) := by
      rw [← Fintype.sum_equiv (g4Equiv zeta zeta_root)
        (fun idx => ((g4Equiv zeta zeta_root idx).val.det)⁻¹ *
          LinearMap.trace ℂ (bidegP a.1 b.1) (diagBideg (g4Equiv zeta zeta_root idx).val a.1 b.1))
        (fun g => (g.val.det)⁻¹ * LinearMap.trace ℂ (bidegP a.1 b.1) (diagBideg g.val a.1 b.1))
        (fun _ => rfl)]
      unfold rawCharSum
      rw [eval_fold_rawAdd]
      refine Finset.sum_congr rfl fun idx _ => ?_
      change ((evalMat zeta (rawTable idx)).det)⁻¹ *
          LinearMap.trace ℂ (bidegP a.1 b.1) (diagBideg (evalMat zeta (rawTable idx)) a.1 b.1) = _
      rw [trace_diagBideg, eval_prod zeta zeta_root, eval_prod zeta zeta_root,
        eval_det zeta zeta_root, eval_rawSymTrace zeta zeta_root, eval_rawSymTrace zeta zeta_root]
      have hinv := evalMat_inv_eq idx
      have hdet : ((evalMat zeta (rawTable idx)).det)⁻¹ =
          (evalMat zeta (rawTable (inverseIndex idx))).det := by
        rw [← hinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      rw [hdet, hinv]
      simp [evalMat]
    rw [hsum, rawCharSum_eq a b]
    simp only [evalRaw, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero, zero_mul,
      add_zero]
    ring
  exact Nat.cast_injective htr

#print axioms dim_DBideg
end Stump
