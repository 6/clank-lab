import G4Exact
import Disproof
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Main theorem for `G₄` at `m = 1` (`MainG4.lean`, `thm:main(i)`)

Combines `G4Exact.prop_g4`, `Bidegree.finrank_g4Component_eq_sum`, and `Disproof` to prove
every clause of Theorem 1(a) (`thm:main(i)`):
- `G₄` is an irreducible well-generated rank-2 complex reflection group of order 24
  with basic degrees `(4, 6)` and `Cat^(1)(G₄) = 5`;
- Exact total dimension `dim M^(1)(G₄) = 6 ≠ 5`;
- Exact bigraded Hilbert series
  `Cat^(1)(G₄; q, t) = t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8`;
- Exact shifted `q`-specializations:
  `q^4 Cat^(1)(G₄; q, q⁻¹) = [10]_q [12]_q / ([4]_q [6]_q) + q^2` and
  `q^8 Cat^(1)(G₄; q⁻¹, q) = [10]_q [12]_q / ([4]_q [6]_q) + q^10`,
  refuting Stump's Conjectures 2 and 3 (both shift conventions);
- Non-palindromy of `q^4 Cat^(1)(G₄; q, q⁻¹)`.
-/

noncomputable section
set_option maxHeartbeats 600000
namespace Stump
open MvPolynomial Matrix
open scoped BigOperators

/-- Bigraded Hilbert series `Cat^(1)(G₄; q, t) = ∑_{a,b} dim M^(1)(G₄)_{a,b} q^a t^b`
with `q = X 0` and `t = X 1`. -/
def g4HilbertSeries : MvPolynomial (Fin 2) ℤ :=
  ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9,
    MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b)
      (Module.finrank ℂ (g4ComponentBideg a b) : ℤ)

/-- The `q`-integer `[n]_q = 1 + q + ⋯ + q^{n-1} ∈ ℚ[q]`. -/
def qInt (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n, Polynomial.X ^ k

/-- The rational `q`-Catalan polynomial `[10]_q [12]_q / ([4]_q [6]_q)` for `G₄` at `m = 1`. -/
def qCatG4 : Polynomial ℚ :=
  1 + Polynomial.X ^ 4 + Polynomial.X ^ 6 + Polynomial.X ^ 8 + Polynomial.X ^ 12

/-- First shifted specialization `q^4 Cat^(1)(G₄; q, q⁻¹)`. -/
def g4Spec1 : LaurentPolynomial ℚ :=
  LaurentPolynomial.T 4 *
    MvPolynomial.aeval ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] g4HilbertSeries

/-- Second shifted specialization `q^8 Cat^(1)(G₄; q⁻¹, q)`. -/
def g4Spec2 : LaurentPolynomial ℚ :=
  LaurentPolynomial.T 8 *
    MvPolynomial.aeval ![LaurentPolynomial.T (-1), LaurentPolynomial.T 1] g4HilbertSeries

/-- Swapped-shift specialization `q^8 Cat^(1)(G₄; q, q⁻¹)`. -/
def g4Spec1Swapped : LaurentPolynomial ℚ :=
  LaurentPolynomial.T 8 *
    MvPolynomial.aeval ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] g4HilbertSeries

/-- Swapped-shift specialization `q^4 Cat^(1)(G₄; q⁻¹, q)`. -/
def g4Spec2Swapped : LaurentPolynomial ℚ :=
  LaurentPolynomial.T 4 *
    MvPolynomial.aeval ![LaurentPolynomial.T (-1), LaurentPolynomial.T 1] g4HilbertSeries

/-- Exact total dimension `dim M^(1)(G₄) = 6`. -/
theorem finrank_g4Component_eq_six : Module.finrank ℂ g4Component = 6 := by
  rw [finrank_g4Component_eq_sum]
  have hsum :
      (∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9, Module.finrank ℂ (g4ComponentBideg a b)) =
      ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9,
        if (a, b) ∈ witnessBidegrees then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => prop_g4 a b
  rw [hsum]
  decide

private lemma single_pair_inj {a b a' b' : ℕ}
    (h : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
         Finsupp.single (0 : Fin 2) a' + Finsupp.single 1 b') :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- Every `(a, b)` coefficient of `g4HilbertSeries` equals `dim M^(1)(G₄)_{a,b}` for all `a, b ∈ ℕ`. -/
theorem coeff_g4HilbertSeries (a b : ℕ) :
    g4HilbertSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      (Module.finrank ℂ (g4ComponentBideg a b) : ℤ) := by
  unfold g4HilbertSeries
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : a < 9
  · by_cases hb : b < 9
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'
          exact ite_eq_right_iff.mpr fun heq => (hb' (single_pair_inj heq).2).elim
        · intro hnot; exact (hnot (Finset.mem_range.mpr hb)).elim
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ =>
          ite_eq_right_iff.mpr fun heq => (ha' (single_pair_inj heq).1).elim
      · intro hnot; exact (hnot (Finset.mem_range.mpr ha)).elim
    · have hb9 : 9 ≤ b := by omega
      rw [finrank_g4ComponentBideg_eq_zero_of_cutoff (Or.inr hb9), Nat.cast_zero]
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' hb' => ?_
      refine ite_eq_right_iff.mpr fun heq => ?_
      have hbb := (single_pair_inj heq).2
      have hlt : b' < 9 := Finset.mem_range.mp hb'
      omega
  · have ha9 : 9 ≤ a := by omega
    rw [finrank_g4ComponentBideg_eq_zero_of_cutoff (Or.inl ha9), Nat.cast_zero]
    refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' _ => ?_
    refine ite_eq_right_iff.mpr fun heq => ?_
    have haa := (single_pair_inj heq).1
    have hlt : a' < 9 := Finset.mem_range.mp ha'
    omega

/-- Exact bigraded Hilbert series formula `t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8`. -/
theorem g4HilbertSeries_eq :
    g4HilbertSeries =
      X 1 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 +
      X 0 ^ 3 * X 1 + X 0 ^ 5 * X 1 + X 0 ^ 8 := by
  have hmon : ∀ a b : ℕ,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ) =
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ a * X 1 ^ b := fun a b => by
    rw [← mul_one (1 : ℤ), ← MvPolynomial.monomial_mul_monomial,
      ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_one, one_mul, one_mul]
  have h1 : g4HilbertSeries =
      ∑ p ∈ witnessBidegrees,
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2) (1 : ℤ) := by
    unfold g4HilbertSeries
    rw [← Finset.sum_product']
    have hsub : witnessBidegrees ⊆ Finset.range 9 ×ˢ Finset.range 9 := by decide
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [prop_g4 p.1 p.2, ite_eq_left_iff.mpr fun h => (h hp).elim, Nat.cast_one]
    · intro p _ hp
      rw [prop_g4 p.1 p.2, ite_eq_right_iff.mpr fun h => (hp h).elim, Nat.cast_zero, map_zero]
  rw [h1]
  simp only [witnessBidegrees, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Finset.sum_singleton, OfNat.ofNat_ne_zero, and_false,
    false_and, or_self, not_false_eq_true, Nat.reduceEqDiff, hmon, pow_zero, pow_one, one_mul,
    mul_one]
  ring

/-- Polynomial identity `[4]_q [6]_q * qCatG4 = [10]_q [12]_q`. -/
theorem qInt_mul_qCatG4 : qInt 4 * qInt 6 * qCatG4 = qInt 10 * qInt 12 := by
  unfold qInt qCatG4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  ring

private lemma T_pow (k : ℤ) (n : ℕ) : (LaurentPolynomial.T k : LaurentPolynomial ℚ) ^ n =
    LaurentPolynomial.T (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]
    congr 1
    push_cast
    ring

private lemma toLaurent_X_pow (n : ℕ) :
    Polynomial.toLaurent ((Polynomial.X : Polynomial ℚ) ^ n) = LaurentPolynomial.T (n : ℤ) := by
  rw [map_pow, Polynomial.toLaurent_X, T_pow, mul_one]

/-- First shifted specialization `q^4 Cat^(1)(G₄; q, q⁻¹) = [10]_q [12]_q / ([4]_q [6]_q) + q^2`. -/
theorem g4Spec1_eq : g4Spec1 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 2) := by
  unfold g4Spec1 qCatG4
  rw [g4HilbertSeries_eq]
  simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    T_pow, mul_add, ← LaurentPolynomial.T_add, Polynomial.toLaurent_one, Polynomial.toLaurent_X]
  norm_num
  ring

/-- Second shifted specialization `q^8 Cat^(1)(G₄; q⁻¹, q) = [10]_q [12]_q / ([4]_q [6]_q) + q^10`. -/
theorem g4Spec2_eq : g4Spec2 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 10) := by
  unfold g4Spec2 qCatG4
  rw [g4HilbertSeries_eq]
  simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    T_pow, mul_add, ← LaurentPolynomial.T_add, Polynomial.toLaurent_one, Polynomial.toLaurent_X]
  norm_num
  ring

private lemma laurent_coeff_add (p q : LaurentPolynomial ℚ) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := rfl

private lemma laurent_coeff_T (n k : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℚ).coeff k = if n = k then 1 else 0 := by
  change (Finsupp.single n (1 : ℚ)) k = _
  exact Finsupp.single_apply

private lemma laurent_coeff_one (k : ℤ) :
    (1 : LaurentPolynomial ℚ).coeff k = if (0 : ℤ) = k then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero]
  exact laurent_coeff_T 0 k

private lemma coeff_toLaurent_qCatG4_add_X2 (k : ℤ) :
    (Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 2)).coeff k =
      if k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12 then 1 else 0 := by
  unfold qCatG4
  simp only [map_add, Polynomial.toLaurent_one, toLaurent_X_pow, laurent_coeff_add,
    laurent_coeff_one, laurent_coeff_T]
  by_cases h0 : k = 0
  · subst h0; norm_num
  by_cases h2 : k = 2
  · subst h2; norm_num
  by_cases h4 : k = 4
  · subst h4; norm_num
  by_cases h6 : k = 6
  · subst h6; norm_num
  by_cases h8 : k = 8
  · subst h8; norm_num
  by_cases h12 : k = 12
  · subst h12; norm_num
  simp [h0, h2, h4, h6, h8, h12, Ne.symm h0, Ne.symm h2, Ne.symm h4, Ne.symm h6, Ne.symm h8,
    Ne.symm h12]

private lemma coeff_toLaurent_qCatG4 (k : ℤ) :
    (Polynomial.toLaurent qCatG4).coeff k =
      if k = 0 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12 then 1 else 0 := by
  unfold qCatG4
  simp only [map_add, Polynomial.toLaurent_one, toLaurent_X_pow, laurent_coeff_add,
    laurent_coeff_one, laurent_coeff_T]
  by_cases h0 : k = 0
  · subst h0; norm_num
  by_cases h4 : k = 4
  · subst h4; norm_num
  by_cases h6 : k = 6
  · subst h6; norm_num
  by_cases h8 : k = 8
  · subst h8; norm_num
  by_cases h12 : k = 12
  · subst h12; norm_num
  simp [h0, h4, h6, h8, h12, Ne.symm h0, Ne.symm h4, Ne.symm h6, Ne.symm h8, Ne.symm h12]

theorem g4Spec1_ne_qCatG4 : g4Spec1 ≠ Polynomial.toLaurent qCatG4 := by
  rw [g4Spec1_eq]
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℚ => p.coeff 2) h
  rw [coeff_toLaurent_qCatG4_add_X2, coeff_toLaurent_qCatG4] at hc
  norm_num at hc

theorem g4Spec2_ne_qCatG4 : g4Spec2 ≠ Polynomial.toLaurent qCatG4 := by
  rw [g4Spec2_eq]
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℚ => p.coeff 10) h
  have h1 : (Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 10)).coeff 10 = 1 := by
    rw [map_add, laurent_coeff_add, coeff_toLaurent_qCatG4, toLaurent_X_pow, laurent_coeff_T]
    norm_num
  rw [h1, coeff_toLaurent_qCatG4] at hc
  norm_num at hc

theorem g4Spec1Swapped_ne_qCatG4 : g4Spec1Swapped ≠ Polynomial.toLaurent qCatG4 := by
  have hsw : g4Spec1Swapped =
      LaurentPolynomial.T 4 + LaurentPolynomial.T 6 + LaurentPolynomial.T 8 +
      LaurentPolynomial.T 10 + LaurentPolynomial.T 12 + LaurentPolynomial.T 16 := by
    unfold g4Spec1Swapped
    rw [g4HilbertSeries_eq]
    simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      T_pow, mul_add, ← LaurentPolynomial.T_add]
    norm_num
    ring
  rw [hsw]
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℚ => p.coeff 0) h
  simp only [laurent_coeff_add, laurent_coeff_T, coeff_toLaurent_qCatG4] at hc
  norm_num at hc

theorem g4Spec2Swapped_ne_qCatG4 : g4Spec2Swapped ≠ Polynomial.toLaurent qCatG4 := by
  have hsw : g4Spec2Swapped =
      LaurentPolynomial.T (-4) + LaurentPolynomial.T 0 + LaurentPolynomial.T 2 +
      LaurentPolynomial.T 4 + LaurentPolynomial.T 6 + LaurentPolynomial.T 8 := by
    unfold g4Spec2Swapped
    rw [g4HilbertSeries_eq]
    simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      T_pow, mul_add, ← LaurentPolynomial.T_add]
    norm_num
    ring
  rw [hsw]
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℚ => p.coeff (-4)) h
  simp only [laurent_coeff_add, laurent_coeff_T, coeff_toLaurent_qCatG4] at hc
  norm_num at hc

/-- `q^4 Cat^(1)(G₄; q, q⁻¹)` is not palindromic about any integer center `c`. -/
theorem g4Spec1_not_palindromic :
    ¬ ∃ c : ℤ, ∀ k : ℤ, g4Spec1.coeff k = g4Spec1.coeff (c - k) := by
  rintro ⟨c, hc⟩
  rw [g4Spec1_eq] at hc
  have h0 := hc 0
  have h12 := hc 12
  rw [coeff_toLaurent_qCatG4_add_X2, coeff_toLaurent_qCatG4_add_X2] at h0 h12
  have hc_pos : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 12 := by
    by_contra hnot
    simp [hnot] at h0
  have hc12 : c - 12 = 0 ∨ c - 12 = 2 ∨ c - 12 = 4 ∨ c - 12 = 6 ∨ c - 12 = 8 ∨ c - 12 = 12 := by
    by_contra hnot
    simp [hnot] at h12
  have hc_eq : c = 12 := by omega
  have h2 := hc 2
  rw [hc_eq, coeff_toLaurent_qCatG4_add_X2, coeff_toLaurent_qCatG4_add_X2] at h2
  norm_num at h2

/-- Polynomial reversal non-palindromy `(qCatG4 + X^2).reverse ≠ qCatG4 + X^2`. -/
theorem g4Spec1_poly_not_palindromic :
    (qCatG4 + Polynomial.X ^ 2).reverse ≠ (qCatG4 + Polynomial.X ^ 2) := by
  have hdeg : (qCatG4 + Polynomial.X ^ 2).natDegree = 12 := by
    unfold qCatG4
    have h1 : (1 + Polynomial.X ^ 4 + Polynomial.X ^ 6 + Polynomial.X ^ 8 +
        Polynomial.X ^ 12 + Polynomial.X ^ 2 : Polynomial ℚ) =
        Polynomial.X ^ 12 + (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 +
          Polynomial.X ^ 6 + Polynomial.X ^ 8) := by ring
    rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 12
    · rw [Polynomial.natDegree_X_pow]
      compute_degree!
  intro hrev
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 10) hrev
  rw [Polynomial.coeff_reverse, hdeg] at hc
  unfold qCatG4 at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  norm_num at hc

/-- The Coxeter number `h = max d₁ d₂` for a well-generated rank-2 group with degrees `(d₁, d₂)`. -/
def coxeterNumber (d₁ d₂ : ℕ) : ℕ := max d₁ d₂

/-- Degree formula `N = (d₁ - 1) + (d₂ - 1)` for the number of reflections. -/
def reflectionCountFormula (d₁ d₂ : ℕ) : ℕ := (d₁ - 1) + (d₂ - 1)

/-- Codegree formula `N* = (h - d₂ + 1) + (h - d₁ + 1)` for the number of reflecting hyperplanes. -/
def hyperplaneCountFormula (d₁ d₂ : ℕ) : ℕ :=
  (max d₁ d₂ - d₂ + 1) + (max d₁ d₂ - d₁ + 1)

/-! ### Exact count of reflections (`N = 8`) and reflecting hyperplanes (`N* = 4`) in `G4 zeta` -/

private def reflIndices : Finset (Fin 24) := {1, 2, 3, 6, 12, 14, 19, 21}

private def rawHyperplane : Fin 4 → Raw × Raw :=
  ![((1, 0), (1, -1)), ((2, 1), (1, 0)), ((0, 1), (-1, 0)), ((1, 0), (-1, -1))]

private def hyperplaneOfIdx : Fin 24 → Fin 4 := fun idx =>
  if idx = 1 ∨ idx = 3 then 0
  else if idx = 2 ∨ idx = 6 then 1
  else if idx = 12 ∨ idx = 19 then 2
  else 3

private def evalVec (v : Raw × Raw) : Fin 2 → ℂ :=
  ![evalRaw zeta v.1, evalRaw zeta v.2]

private def rawMatSubOne (m : RawMat) : RawMat :=
  ⟨rawSub m.a (1, 0), m.b, m.c, rawSub m.d (1, 0)⟩

private def rawMulVec (m : RawMat) (v : Raw × Raw) : Raw × Raw :=
  (rawAdd (rawProd m.a v.1) (rawProd m.b v.2),
   rawAdd (rawProd m.c v.1) (rawProd m.d v.2))

private lemma eval_rawMulVec (m : RawMat) (v : Raw × Raw) :
    evalMat zeta m *ᵥ evalVec v = evalVec (rawMulVec m v) := by
  ext i
  fin_cases i <;>
    simp [evalMat, evalVec, rawMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      eval_add, eval_prod zeta zeta_root]

private lemma eval_det_sub_one (m : RawMat) :
    (evalMat zeta m - 1).det = evalRaw zeta (rawDet (rawMatSubOne m)) := by
  rw [eval_det zeta zeta_root]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, rawMatSubOne, rawSub, evalRaw] <;> ring

private lemma fixed_line_of_ne_one {g : Mat} {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (hgw : g *ᵥ w = w) (hne1 : g ≠ 1) (v : Fin 2 → ℂ) :
    g *ᵥ v = v ↔ ∃ c : ℂ, v = c • w := by
  constructor
  · intro hgv
    have hfixed_basis : ∀ u : Fin 2 → ℂ, g *ᵥ u = u → (∀ c : ℂ, u ≠ c • w) → False := by
      intro u hgu hnot
      have hdet : (Matrix.of ![w, u]).det ≠ 0 := by
        intro h0
        rw [Matrix.det_fin_two] at h0
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        by_cases hw0 : w 0 = 0
        · have hw1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> assumption)
          have hu0 : u 0 = 0 := by
            rw [hw0, zero_mul, zero_sub, neg_eq_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hw1
          apply hnot (u 1 / w 1)
          ext i; fin_cases i
          · simp [hw0, hu0]
          · simp [div_mul_cancel₀ _ hw1]
        · apply hnot (u 0 / w 0)
          ext i; fin_cases i
          · simp [div_mul_cancel₀ _ hw0]
          · change u 1 = (u 0 / w 0) * w 1
            have h1 : w 0 * u 1 = w 1 * u 0 := sub_eq_zero.mp h0
            field_simp [hw0]
            linear_combination h1
      -- Since `w` and `u` are fixed by `g` and form a basis, `g * Mᵀ = Mᵀ`, hence `g = 1`.
      let M : Mat := (Matrix.of ![w, u])ᵀ
      have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
      have hgM : g * M = M := by
        ext i j
        have hcol : (g * M) i j = (g *ᵥ (fun k => M k j)) i := rfl
        rw [hcol]
        fin_cases j
        · change (g *ᵥ w) i = w i; rw [hgw]
        · change (g *ᵥ u) i = u i; rw [hgu]
      have hg1 : g = 1 := by
        calc g = g * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hMdet, mul_one]
          _ = (g * M) * M⁻¹ := by rw [Matrix.mul_assoc]
          _ = M * M⁻¹ := by rw [hgM]
          _ = 1 := Matrix.mul_nonsing_inv _ hMdet
      exact hne1 hg1
    by_contra hnot
    push Not at hnot
    exact hfixed_basis v hgv hnot
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hgw]

private lemma raw_hyperplane_ne_zero (k : Fin 4) : evalVec (rawHyperplane k) ≠ 0 := by
  have hcheck : ∀ k : Fin 4, (rawHyperplane k).1 ≠ (0, 0) ∨ (rawHyperplane k).2 ≠ (0, 0) := by
    decide
  intro h0
  rcases hcheck k with h1 | h2
  · apply h1
    apply evalRaw_injective zeta zeta_root
    have := congrFun h0 0
    simpa [evalVec, evalRaw] using this
  · apply h2
    apply evalRaw_injective zeta zeta_root
    have := congrFun h0 1
    simpa [evalVec, evalRaw] using this

private lemma raw_hyperplanes_distinct (i j : Fin 4) (hij : i ≠ j) (c : ℂ) :
    evalVec (rawHyperplane i) ≠ c • evalVec (rawHyperplane j) := by
  have hdet_raw : ∀ i j : Fin 4, i ≠ j →
      rawSub (rawProd (rawHyperplane i).1 (rawHyperplane j).2)
             (rawProd (rawHyperplane i).2 (rawHyperplane j).1) ≠ (0, 0) := by decide
  intro heq
  apply hdet_raw i j hij
  apply evalRaw_injective zeta zeta_root
  rw [eval_sub, eval_prod zeta zeta_root, eval_prod zeta zeta_root]
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [evalVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [h0, h1]
  simp only [evalRaw, Int.cast_zero, zero_mul, add_zero]
  ring

private lemma evalMat_ne_one {m : RawMat}
    (hm : m ≠ ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩) : evalMat zeta m ≠ 1 := by
  intro heq
  apply hm
  have h00 : evalRaw zeta m.a = evalRaw zeta (1, 0) := by
    have h := congrFun (congrFun heq 0) 0
    simp only [evalMat, Matrix.one_apply_eq] at h
    simpa [evalRaw] using h
  have h01 : evalRaw zeta m.b = evalRaw zeta (0, 0) := by
    have h := congrFun (congrFun heq 0) 1
    simp only [evalMat, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa [evalRaw] using h
  have h10 : evalRaw zeta m.c = evalRaw zeta (0, 0) := by
    have h := congrFun (congrFun heq 1) 0
    simp only [evalMat, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h
    simpa [evalRaw] using h
  have h11 : evalRaw zeta m.d = evalRaw zeta (1, 0) := by
    have h := congrFun (congrFun heq 1) 1
    simp only [evalMat, Matrix.one_apply_eq] at h
    simpa [evalRaw] using h
  cases m
  simp only at h00 h01 h10 h11
  have ha := evalRaw_injective zeta zeta_root h00
  have hb := evalRaw_injective zeta zeta_root h01
  have hc := evalRaw_injective zeta zeta_root h10
  have hd := evalRaw_injective zeta zeta_root h11
  subst ha hb hc hd
  rfl

private lemma refl_iff_mem_reflIndices (idx : Fin 24) :
    Reflection (evalMat zeta (rawTable idx)) ↔ idx ∈ reflIndices := by
  have hraw_fix : ∀ idx : Fin 24, idx ∈ reflIndices →
      rawMulVec (rawTable idx) (rawHyperplane (hyperplaneOfIdx idx)) =
        rawHyperplane (hyperplaneOfIdx idx) := by decide
  have hraw_ne1 : ∀ idx : Fin 24, idx ∈ reflIndices →
      rawTable idx ≠ ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩ := by decide
  have hraw_nonrefl : ∀ idx : Fin 24, idx ∉ reflIndices →
      rawTable idx = ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩ ∨
      rawDet (rawMatSubOne (rawTable idx)) ≠ (0, 0) := by decide
  constructor
  · intro hrefl
    by_contra hnot
    rcases hraw_nonrefl idx hnot with h1 | hdet
    · have hmat1 : evalMat zeta (rawTable idx) = 1 := by
        rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [evalMat, evalRaw]
      rcases hrefl with ⟨_, w, hw, hfix⟩
      obtain ⟨c0, hc0⟩ := (hfix ![1, 0]).mp (by rw [hmat1, Matrix.one_mulVec])
      obtain ⟨c1, hc1⟩ := (hfix ![0, 1]).mp (by rw [hmat1, Matrix.one_mulVec])
      have h10 := congrFun hc0 1
      have h01 := congrFun hc1 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] at h10 h01
      have hc0_ne : c0 ≠ 0 := by
        intro h; have := congrFun hc0 0; simp [h] at this
      have hc1_ne : c1 ≠ 0 := by
        intro h; have := congrFun hc1 1; simp [h] at this
      have hw1 : w 1 = 0 := (mul_eq_zero.mp h10.symm).resolve_left hc0_ne
      have hw0 : w 0 = 0 := (mul_eq_zero.mp h01.symm).resolve_left hc1_ne
      exact hw (by ext i; fin_cases i <;> assumption)
    · rcases hrefl with ⟨_, w, hw, hfix⟩
      have hgw : evalMat zeta (rawTable idx) *ᵥ w = w := (hfix w).mpr ⟨1, by simp⟩
      have hsub0 : (evalMat zeta (rawTable idx) - 1) *ᵥ w = 0 := by
        rw [Matrix.sub_mulVec, hgw, Matrix.one_mulVec, sub_self]
      have hdet0 : (evalMat zeta (rawTable idx) - 1).det = 0 := by
        by_contra hd
        have hinj := Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
        exact hw (hinj (by rw [hsub0, Matrix.mulVec_zero]))
      rw [eval_det_sub_one] at hdet0
      exact hdet (evalRaw_injective zeta zeta_root (by simpa [evalRaw] using hdet0))
  · intro hmem
    have hunit : IsUnit (evalMat zeta (rawTable idx)) :=
      g4_isUnit zeta zeta_root _ (rawTable_mem zeta zeta_root idx)
    have hne1 : evalMat zeta (rawTable idx) ≠ 1 := evalMat_ne_one (hraw_ne1 idx hmem)
    have hgw : evalMat zeta (rawTable idx) *ᵥ evalVec (rawHyperplane (hyperplaneOfIdx idx)) =
        evalVec (rawHyperplane (hyperplaneOfIdx idx)) := by
      rw [eval_rawMulVec, hraw_fix idx hmem]
    exact ⟨hunit, evalVec (rawHyperplane (hyperplaneOfIdx idx)),
      raw_hyperplane_ne_zero (hyperplaneOfIdx idx),
      fixed_line_of_ne_one (raw_hyperplane_ne_zero _) hgw hne1⟩

/-- Exact reflection count `N = 8` for `G4 zeta`. -/
theorem g4_reflection_count : Nat.card {g : G4 zeta // Reflection g.val} = 8 := by
  let e : {idx : Fin 24 // idx ∈ reflIndices} ≃ {g : G4 zeta // Reflection g.val} :=
    { toFun := fun x => ⟨g4Equiv zeta zeta_root x.1,
        (refl_iff_mem_reflIndices x.1).mpr x.2⟩
      invFun := fun g => ⟨(g4Equiv zeta zeta_root).symm g.1,
        (refl_iff_mem_reflIndices _).mp (by
          have h := (g4Equiv zeta zeta_root).apply_symm_apply g.1
          change Reflection (g4Equiv zeta zeta_root ((g4Equiv zeta zeta_root).symm g.1)).val
          rw [h]; exact g.2)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun g => by ext; simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Exact reflecting hyperplane count `N* = 4` for `G4 zeta`. -/
theorem g4_hyperplanes_four :
    ∃ H : Fin 4 → (Fin 2 → ℂ),
      (∀ i, H i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, H i ≠ c • H j) ∧
      (∀ g : G4 zeta, Reflection g.val → ∃ i, ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i) ∧
      (∀ i, ∃ g : G4 zeta, Reflection g.val ∧ ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i) := by
  have hraw_fix : ∀ idx : Fin 24, idx ∈ reflIndices →
      rawMulVec (rawTable idx) (rawHyperplane (hyperplaneOfIdx idx)) =
        rawHyperplane (hyperplaneOfIdx idx) := by decide
  have hraw_ne1 : ∀ idx : Fin 24, idx ∈ reflIndices →
      rawTable idx ≠ ⟨(1, 0), (0, 0), (0, 0), (1, 0)⟩ := by decide
  refine ⟨fun i => evalVec (rawHyperplane i), raw_hyperplane_ne_zero, raw_hyperplanes_distinct,
    ?_, ?_⟩
  · intro g hg
    let idx := (g4Equiv zeta zeta_root).symm g
    have hg_eq : g = g4Equiv zeta zeta_root idx := ((g4Equiv zeta zeta_root).apply_symm_apply g).symm
    have hmem : idx ∈ reflIndices := (refl_iff_mem_reflIndices idx).mp (by
      change Reflection (g4Equiv zeta zeta_root idx).val
      rw [← hg_eq]; exact hg)
    have hne1 : evalMat zeta (rawTable idx) ≠ 1 := evalMat_ne_one (hraw_ne1 idx hmem)
    refine ⟨hyperplaneOfIdx idx, ?_⟩
    rw [hg_eq]
    exact fixed_line_of_ne_one (raw_hyperplane_ne_zero _)
      (by change evalMat zeta (rawTable idx) *ᵥ _ = _; rw [eval_rawMulVec, hraw_fix idx hmem])
      hne1
  · intro i
    let rep : Fin 4 → Fin 24 := ![1, 2, 12, 14]
    have hrep_mem : ∀ k : Fin 4, rep k ∈ reflIndices := by decide
    have hrep_hyp : ∀ k : Fin 4, hyperplaneOfIdx (rep k) = k := by decide
    let idx := rep i
    have hmem : idx ∈ reflIndices := hrep_mem i
    have hne1 : evalMat zeta (rawTable idx) ≠ 1 := evalMat_ne_one (hraw_ne1 idx hmem)
    refine ⟨g4Equiv zeta zeta_root idx, (refl_iff_mem_reflIndices idx).mpr hmem, ?_⟩
    have hgw : evalMat zeta (rawTable idx) *ᵥ evalVec (rawHyperplane i) =
        evalVec (rawHyperplane i) := by
      rw [← hrep_hyp i, eval_rawMulVec, hraw_fix idx hmem]
    exact fixed_line_of_ne_one (raw_hyperplane_ne_zero i) hgw hne1

/-- Theorem 1(a) (`thm:main(i)`): exact dimension, bigraded Hilbert series, shifted
`q`-specializations, and non-palindromy for `G₄ := ⟨S, T⟩` at `m = 1`, refuting Stump's
Conjectures 2 and 3. -/
theorem thm_main_g4 :
    WellGeneratedTwo (G4 zeta) ∧
    Nat.card (G4 zeta) = 24 ∧
    (∀ (v : Fin 2 → ℂ) (a b : ℂ), S zeta *ᵥ v = a • v → T zeta *ᵥ v = b • v → v = 0) ∧
    (S zeta) ^ 3 = 1 ∧ (T zeta) ^ 3 = 1 ∧ S zeta * T zeta ≠ T zeta * S zeta ∧
    HasDegrees zeta 4 6 ∧
    coxeterNumber 4 6 = 6 ∧
    reflectionCountFormula 4 6 = 8 ∧
    hyperplaneCountFormula 4 6 = 4 ∧
    Nat.card {g : G4 zeta // Reflection g.val} = 8 ∧
    (∃ H : Fin 4 → (Fin 2 → ℂ),
      (∀ i, H i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, H i ≠ c • H j) ∧
      (∀ g : G4 zeta, Reflection g.val → ∃ i, ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i) ∧
      (∀ i, ∃ g : G4 zeta, Reflection g.val ∧ ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i)) ∧
    catOne 4 6 = 5 ∧
    Module.finrank ℂ g4Component = 6 ∧
    (Module.finrank ℂ g4Component : ℚ) ≠ catOne 4 6 ∧
    (∀ a b : ℕ,
      g4HilbertSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        (Module.finrank ℂ (g4ComponentBideg a b) : ℤ)) ∧
    g4HilbertSeries =
      X 1 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 +
      X 0 ^ 3 * X 1 + X 0 ^ 5 * X 1 + X 0 ^ 8 ∧
    qInt 4 * qInt 6 * qCatG4 = qInt 10 * qInt 12 ∧
    g4Spec1 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 2) ∧
    g4Spec1 ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec2 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 10) ∧
    g4Spec2 ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec1Swapped ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec2Swapped ≠ Polynomial.toLaurent qCatG4 ∧
    (qCatG4 + Polynomial.X ^ 2).reverse ≠ (qCatG4 + Polynomial.X ^ 2) ∧
    ¬ ∃ c : ℤ, ∀ k : ℤ, g4Spec1.coeff k = g4Spec1.coeff (c - k) := by
  have hgf := groupFacts zeta zeta_root
  have hne : S zeta * T zeta ≠ T zeta * S zeta := by
    intro h
    have hdet0 : (S zeta * T zeta - T zeta * S zeta).det = 0 := by rw [h, sub_self, Matrix.det_zero]
    exact hgf.2.2.2.2.2.2.2.2.2.2 hdet0
  refine ⟨g4_wellGenerated, hgf.2.1, no_eigenline zeta_root, hgf.2.2.2.1, hgf.2.2.2.2.1, hne,
    g4_degrees, rfl, rfl, rfl, g4_reflection_count, g4_hyperplanes_four, prediction,
    finrank_g4Component_eq_six, ?_, coeff_g4HilbertSeries,
    g4HilbertSeries_eq, qInt_mul_qCatG4, g4Spec1_eq, g4Spec1_ne_qCatG4, g4Spec2_eq,
    g4Spec2_ne_qCatG4, g4Spec1Swapped_ne_qCatG4, g4Spec2Swapped_ne_qCatG4,
    g4Spec1_poly_not_palindromic, g4Spec1_not_palindromic⟩
  rw [finrank_g4Component_eq_six, prediction]
  norm_num

#print axioms thm_main_g4
end Stump
