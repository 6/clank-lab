import Challenge
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace MorphicWordCost

open Polynomial

/-- An integral cumulative length polynomial shifted by one candidate gap. -/
noncomputable def intervalPolynomial (Q : Polynomial ℤ) (gap length : ℕ) :
    Polynomial ℤ :=
  taylor (gap : ℤ) Q - Q - C (length : ℤ)

private theorem intervalPolynomial_natDegree_le (Q : Polynomial ℤ)
    (gap length : ℕ) (hQ : 2 ≤ Q.natDegree) :
    (intervalPolynomial Q gap length).natDegree ≤ Q.natDegree - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [intervalPolynomial, coeff_sub, coeff_sub, coeff_C, ite_eq_right (by omega)]
  by_cases h : i = Q.natDegree
  · subst i
    simp [coeff_natDegree]
  · have hlt : Q.natDegree < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (p := taylor (gap : ℤ) Q) (by simpa using hlt),
      coeff_eq_zero_of_natDegree_lt hlt]
    simp

private theorem intervalPolynomial_ne_zero (Q : Polynomial ℤ) {gap : ℕ}
    (length : ℕ) (hgap : 0 < gap) (hQ : 2 ≤ Q.natDegree) :
    intervalPolynomial Q gap length ≠ 0 := by
  let k := Q.natDegree - 1
  have hk : 0 < k := by omega
  have hk1 : 1 + k = Q.natDegree := by omega
  have hdegree : (hasseDeriv k Q).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le Q k).trans (by omega)
  have hlc : Q.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro h
    simp [h] at hQ
  have hcoefficient : (hasseDeriv k Q).coeff 1 ≠ 0 := by
    rw [hasseDeriv_coeff, hk1, coeff_natDegree]
    exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : k ≤ Q.natDegree)).ne') hlc
  intro hz
  have he := congrArg (fun p : Polynomial ℤ => p.coeff k) hz
  simp only [intervalPolynomial, coeff_sub, coeff_C, ite_eq_right hk.ne', sub_zero,
    coeff_zero, taylor_coeff] at he
  have h0 : (hasseDeriv k Q).eval 0 = Q.coeff k := by
    rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
    simp
  have hval (x : ℤ) : (hasseDeriv k Q).eval x =
      (hasseDeriv k Q).coeff 1 * x + (hasseDeriv k Q).coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdegree]
    simp
  rw [← h0, hval, hval] at he
  have hone : (hasseDeriv k Q).coeff 1 * (gap : ℤ) = 0 := by simpa using he
  exact (mul_ne_zero hcoefficient (by exact_mod_cast hgap.ne')) hone

/-- Counts all ordered endpoints with the same positive change in cumulative length.
    Clearing denominators in a word application replaces (N) by a fixed multiple of length. -/
theorem card_polynomialIntervals_le (Q : Polynomial ℤ) (hQ : 2 ≤ Q.natDegree)
    (N : ℕ) (hN : 0 < N) :
    Finite {ij : ℕ × ℕ // ij.1 < ij.2 ∧ Q.eval (ij.2 : ℤ) - Q.eval (ij.1 : ℤ) = (N : ℤ)} ∧
    Nat.card {ij : ℕ × ℕ // ij.1 < ij.2 ∧ Q.eval (ij.2 : ℤ) - Q.eval (ij.1 : ℤ) = (N : ℤ)} ≤
      N.divisors.card * (Q.natDegree - 1) := by
  classical
  let candidates := N.divisors.sigma fun h => (intervalPolynomial Q h N).roots.toFinset
  let encode (ij : {ij : ℕ × ℕ //
      ij.1 < ij.2 ∧ Q.eval (ij.2 : ℤ) - Q.eval (ij.1 : ℤ) = (N : ℤ)}) :
      {pair // pair ∈ candidates} := by
    let i := ij.val.1
    let j := ij.val.2
    let h := j - i
    have hij : i < j := ij.property.1
    have he : Q.eval (j : ℤ) - Q.eval (i : ℤ) = (N : ℤ) := ij.property.2
    have hh : 0 < h := by omega
    have hji : j = i + h := by omega
    have hcast : (h : ℤ) = (j : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
    have hdvd : h ∣ N := by
      have hd := Polynomial.sub_dvd_eval_sub (j : ℤ) (i : ℤ) Q
      rw [← hcast, he] at hd
      exact_mod_cast hd
    refine ⟨⟨h, (i : ℤ)⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hN.ne'⟩, ?_⟩⟩
    rw [Multiset.mem_toFinset, mem_roots (intervalPolynomial_ne_zero Q N hh hQ)]
    change (intervalPolynomial Q h N).eval (i : ℤ) = 0
    simp only [intervalPolynomial, eval_sub, eval_C, taylor_eval]
    rw [← Nat.cast_add, ← hji, he, sub_self]
  have hinj : Function.Injective encode := by
    intro a b hab
    have hs := congrArg Subtype.val hab
    change (⟨a.val.2 - a.val.1, (a.val.1 : ℤ)⟩ : Σ _ : ℕ, ℤ) =
      ⟨b.val.2 - b.val.1, (b.val.1 : ℤ)⟩ at hs
    obtain ⟨hgap, hstart⟩ := Sigma.mk.inj_iff.mp hs
    have hi : a.val.1 = b.val.1 := by exact_mod_cast eq_of_heq hstart
    have ha := a.property.1
    have hb := b.property.1
    exact Subtype.ext (Prod.ext hi (by omega))
  refine ⟨Finite.of_injective encode hinj, ?_⟩
  calc
    _ ≤ Nat.card {pair // pair ∈ candidates} := Nat.card_le_card_of_injective encode hinj
    _ = candidates.card := by simp
    _ ≤ N.divisors.card * (Q.natDegree - 1) := by
      rw [Finset.card_sigma]
      calc
        _ ≤ ∑ h ∈ N.divisors, (Q.natDegree - 1) :=
          Finset.sum_le_sum fun h _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (intervalPolynomial_natDegree_le Q h N hQ))
        _ = _ := by simp


private theorem primePower_divisorBound {ε M : ℝ} (hε : 0 < ε)
    (hM : (2 : ℝ) ^ ε⁻¹ ≤ M) (p e : ℕ) (hp : 2 ≤ p) :
    (e : ℝ) + 1 ≤
      (if (p : ℝ) < M then max 1 (((2 : ℝ) ^ ε - 1)⁻¹) else 1) *
        ((p : ℝ) ^ e) ^ ε := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [← Real.rpow_natCast_mul hp0, mul_comm (e : ℝ) ε, Real.rpow_mul_natCast hp0]
  by_cases hsmall : (p : ℝ) < M
  · rw [ite_eq_left hsmall]
    let t := (2 : ℝ) ^ ε - 1
    let K := max 1 t⁻¹
    change _ ≤ K * ((p : ℝ) ^ ε) ^ e
    have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
    have hK : 1 ≤ K := le_max_left _ _
    have hKt : 1 ≤ K * t := by
      rw [← inv_mul_cancel₀ ht.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
    have hBernoulli := one_add_mul_le_pow (a := t) (by linarith : -2 ≤ t) e
    have htbase : 1 + t ≤ (p : ℝ) ^ ε := by
      dsimp [t]
      rw [add_comm 1, sub_add_cancel]
      exact Real.rpow_le_rpow (by norm_num) hp' hε.le
    calc
      _ ≤ K * (1 + (e : ℝ) * t) := by
        have hm := mul_le_mul_of_nonneg_left hKt (Nat.cast_nonneg e)
        nlinarith only [hm, hK]
      _ ≤ K * (1 + t) ^ e := mul_le_mul_of_nonneg_left hBernoulli (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) htbase _) (by linarith)
  · rw [ite_eq_right hsmall, one_mul]
    have hbase := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ ε⁻¹)
      (hM.trans (le_of_not_gt hsmall)) hε.le
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), inv_mul_cancel₀ hε.ne', Real.rpow_one]
      at hbase
    calc
      _ ≤ (2 : ℝ) ^ e := by
        simpa only [mul_one, add_comm (1 : ℝ) (e : ℝ), one_add_one_eq_two] using
          one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) e
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbase _

/-- The positive divisor count is bounded by a constant times every positive power. -/
theorem divisors_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  let K := max (1 : ℝ) (((2 : ℝ) ^ ε - 1)⁻¹)
  let weight (p : ℕ) := if p < M then K else 1
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ M, pow_pos (by linarith) _, fun n hn => ?_⟩
  have hprod (s : Finset ℕ) :
      (∏ p ∈ s, weight p) = K ^ (s.filter (fun p => p < M)).card := by
    simp [weight, Finset.prod_ite]
  have hcount : (n.primeFactors.filter (fun p => p < M)).card ≤ M := by
    calc
      _ ≤ (Finset.range M).card := Finset.card_le_card fun _ hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = M := Finset.card_range M
  have hfact : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      simp [Nat.card_divisors hn.ne']
    _ ≤ ∏ p ∈ n.primeFactors, weight p * ((p : ℝ) ^ n.factorization p) ^ ε := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      simpa [weight, K] using
        primePower_divisorBound hε hM p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity), hfact, hprod]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hcount) (by positivity)


/-- Turns the endpoint estimate into the per-length growth bound used by a dictionary.
    The integer scale clears the denominators in the cumulative length polynomial. -/
theorem hasGrowth_siblingIntervals {A : Type*} (interval : ℕ → ℕ → List A)
    (Q : Polynomial ℤ) (hQ : 2 ≤ Q.natDegree) (scale : ℕ) (hscale : 0 < scale)
    (hsum : ∀ i j : ℕ, i < j → Q.eval (j : ℤ) - Q.eval (i : ℤ) =
      (scale : ℤ) * ((interval i j).length : ℤ))
    (ε : ℝ) (hε : 0 < ε) :
    HasGrowth {w | ∃ i j, i < j ∧ interval i j = w} ε := by
  classical
  obtain ⟨C, hC, hdiv⟩ := divisors_subpower ε hε
  let m := Q.natDegree - 1
  have hm : 0 < m := by omega
  refine ⟨C * (scale : ℝ) ^ ε * m, by positivity, fun n hn => ?_⟩
  let Endpoints := {ij : ℕ × ℕ // ij.1 < ij.2 ∧
    Q.eval (ij.2 : ℤ) - Q.eval (ij.1 : ℤ) = (↑(scale * n) : ℤ)}
  let Words := {w : Fin n → A // List.ofFn w ∈ {w | ∃ i j, i < j ∧ interval i j = w}}
  have surjWitness (w : Words) : ∃ ij : Endpoints, interval ij.val.1 ij.val.2 =
      List.ofFn w.val := by
    obtain ⟨i, j, hij, hw⟩ := w.property
    have hlen : (interval i j).length = n := by rw [hw, List.length_ofFn]
    refine ⟨⟨(i, j), hij, ?_⟩, hw⟩
    simpa only [hlen, Nat.cast_mul] using hsum i j hij
  let encode (w : Words) : Endpoints := (surjWitness w).choose
  have hinj : Function.Injective encode := by
    intro a b hab
    have ha := (surjWitness a).choose_spec
    have hb := (surjWitness b).choose_spec
    change (surjWitness a).choose = (surjWitness b).choose at hab
    rw [hab, hb] at ha
    exact Subtype.ext (List.ofFn_injective ha.symm)
  have hsn : 0 < scale * n := Nat.mul_pos hscale (by omega)
  obtain ⟨hfinite, hendpoints⟩ := card_polynomialIntervals_le Q hQ (scale * n) hsn
  have : Finite Endpoints := hfinite
  have hcount : lengthCount {w | ∃ i j, i < j ∧ interval i j = w} n ≤
      (scale * n).divisors.card * m :=
    (Nat.card_le_card_of_injective encode hinj).trans hendpoints
  calc
    _ ≤ ((scale * n).divisors.card : ℝ) * m := by exact_mod_cast hcount
    _ ≤ C * (↑(scale * n) : ℝ) ^ ε * m :=
      mul_le_mul_of_nonneg_right (hdiv _ hsn) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      ring

end MorphicWordCost
