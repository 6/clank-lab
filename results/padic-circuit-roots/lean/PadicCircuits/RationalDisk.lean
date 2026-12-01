import PadicCircuits.Denominator
import PadicCircuits.DiskRoots
import Mathlib.RingTheory.Polynomial.GaussNorm

/-! Clearing a root-free denominator preserves the disk counts in the derivative bound. -/

namespace LocalFewnomial

open Polynomial GaussRoots

/-- The number of roots in the closed disk of radius `r` over the p-adic algebraic
closure, counted with multiplicity. The zero polynomial has empty `Polynomial.roots`. -/
noncomputable def closedDiskRootCount {p : ℕ} [Fact p.Prime] (T : ℚ_[p][X]) (r : ℝ) : ℕ :=
  ((T.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter fun a => ‖a‖ ≤ r).card

private theorem padic_weight_map {p : ℕ} [Fact p.Prime]
    (T : ℚ_[p][X]) (r : ℝ) (i : ℕ) :
    coeffWeight (T.map (algebraMap ℚ_[p] (PadicAlgCl p))) r i =
      ‖T.coeff i‖ * r ^ i := by
  rw [coeffWeight, coeff_map]
  exact congrArg (fun x : ℝ => x * r ^ i) (PadicAlgCl.norm_extends p (T.coeff i))

private theorem closedDiskRootCount_mul_pow {p : ℕ} [Fact p.Prime]
    (A Q : ℚ_[p][X]) (hA : A ≠ 0) (hQ : Q ≠ 0) (k : ℕ) {r : ℝ}
    (hfree : ∀ a : PadicAlgCl p, ‖a‖ ≤ r →
      (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).eval a ≠ 0) :
    closedDiskRootCount (A * Q ^ k) r = closedDiskRootCount A r := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  have hpow : (Q ^ k).map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr (pow_ne_zero _ hQ)
  have hfiltered : (((Q ^ k).map f).roots.filter fun a => ‖a‖ ≤ r) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    obtain ⟨haRoot, haDisk⟩ := Multiset.mem_filter.mp ha
    have heval := (mem_roots hpow).mp haRoot
    exact pow_ne_zero k (hfree a haDisk) (by
      simpa only [Polynomial.IsRoot, Polynomial.map_pow, eval_pow] using heval)
  unfold closedDiskRootCount
  change (((A * Q ^ k).map f).roots.filter _).card = _
  rw [Polynomial.map_mul, roots_mul, Multiset.filter_add, hfiltered, add_zero]
  exact mul_ne_zero ((Polynomial.map_ne_zero_iff f.injective).mpr hA) hpow

private theorem exists_clearing_preserving_disk {p : ℕ} [Fact p.Prime]
    (W B : ℚ_[p][X]) (hW : W ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 2 ≤ p ^ N ∧
      let V := W + C ((p ^ N : ℕ) : ℚ_[p]) * B
      V ≠ 0 ∧ closedDiskRootCount V r = closedDiskRootCount W r := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let J := closedDiskRootCount W r
  have hLast : IsLast (W.map f) r J :=
    isLast_roots_closedDisk ((Polynomial.map_ne_zero_iff f.injective).mpr hW)
      IsAlgClosed.card_roots_eq_natDegree hr
  let b := ‖W.coeff J‖ * r ^ J
  have hmax (i : ℕ) : ‖W.coeff i‖ * r ^ i ≤ b := by
    simpa only [f, padic_weight_map] using hLast.maximal i
  have hb : 0 < b :=
    (mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hW)) (pow_pos hr _)).trans_le
      (hmax W.natDegree)
  let a := B.gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) r
  have ha : 0 ≤ a := B.gaussNorm_nonneg _ hr.le
  obtain ⟨N, hN, hsmall⟩ := exists_small_clearing_power (p := p) a b ha hb
  let m := ((p ^ N : ℕ) : ℚ_[p])
  let E := C m * B
  have hE (i : ℕ) : ‖E.coeff i‖ * r ^ i < b := by
    change ‖(C m * B).coeff i‖ * r ^ i < b
    rw [coeff_C_mul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (B.le_gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) hr.le i) (norm_nonneg m)).trans_lt hsmall
  have hpert := weighted_maxima_of_small_error W E hr hmax hE
  have hpeak : ‖(W + E).coeff J‖ * r ^ J = b := (hpert J).2.mpr rfl
  have hne : W + E ≠ 0 := by
    intro hz
    have hzero : 0 = b := by simpa [hz] using hpeak
    exact hb.ne' hzero.symm
  have hSameLast : IsLast ((W + E).map f) r J := by
    constructor
    · intro i
      simpa only [f, padic_weight_map, hpeak] using (hpert i).1
    · intro i hi
      have hstrict : ‖W.coeff i‖ * r ^ i < b := by
        simpa only [f, padic_weight_map] using hLast.strict i hi
      simpa only [f, padic_weight_map, hpeak] using
        lt_of_le_of_ne (hpert i).1 (fun hEq => hstrict.ne ((hpert i).2.mp hEq))
  have hNewLast : IsLast ((W + E).map f) r (closedDiskRootCount (W + E) r) :=
    isLast_roots_closedDisk ((Polynomial.map_ne_zero_iff f.injective).mpr hne)
      IsAlgClosed.card_roots_eq_natDegree hr
  refine ⟨N, hN, hne, ?_⟩
  change closedDiskRootCount (W + E) r = J
  rcases lt_trichotomy (closedDiskRootCount (W + E) r) J with h | h | h
  · exact ((hNewLast.strict _ h).not_ge (hSameLast.maximal _)).elim
  · exact h
  · exact ((hSameLast.strict _ h).not_ge (hNewLast.maximal _)).elim

/-- Over any prime p-adic field, the multiplicity count of `P - Q` in the closed
unit disk is at most sixteen plus twice the multiplicity count of the Wronskian
in the closed disk of radius `√p`, provided the denominator is root-free there. -/
theorem roots_closedDisk_le_of_wronskian {p : ℕ} [hp : Fact p.Prime]
    (P Q : ℚ_[p][X]) (hW : P.derivative * Q - P * Q.derivative ≠ 0)
    (hfree : ∀ a : PadicAlgCl p, ‖a‖ ≤ Real.sqrt (p : ℝ) →
      (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).eval a ≠ 0) :
    closedDiskRootCount (P - Q) 1 ≤
      16 + 2 * closedDiskRootCount (P.derivative * Q - P * Q.derivative) (Real.sqrt (p : ℝ)) := by
  let A := P - Q
  let W := P.derivative * Q - P * Q.derivative
  let r := Real.sqrt (p : ℝ)
  change closedDiskRootCount A 1 ≤ 16 + 2 * closedDiskRootCount W r
  by_cases hdeg : A.natDegree = 0
  · have hcard := card_roots' (A.map (algebraMap ℚ_[p] (PadicAlgCl p)))
    rw [natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective, hdeg] at hcard
    have hroots : (A.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [closedDiskRootCount, hroots]
  have hA : A ≠ 0 := by
    intro h
    exact hdeg (by simp [h])
  have hQ : Q ≠ 0 := by
    intro h
    exact hW (by simp [h])
  have hr : 1 ≤ r := by
    have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt hp₁
  let B := A * Q.derivative
  obtain ⟨N, hN, hV, hcount⟩ :=
    exists_clearing_preserving_disk W B hW (zero_lt_one.trans_le hr)
  let k := p ^ N - 2
  have hk : p ^ N = k + 2 := by omega
  have hcast : ((p ^ N : ℕ) : ℚ_[p]) = (k + 2 : ℚ_[p]) := by exact_mod_cast hk
  let V := W + C (k + 2 : ℚ_[p]) * B
  rw [hcast] at hV hcount
  let H := A * Q ^ (k + 1)
  have hderiv : H.derivative = Q ^ k * V := by
    simpa only [H, V, W, A, B, mul_assoc] using derivative_clear_denominator P Q k
  have hH : 0 < H.natDegree := by
    apply Nat.pos_of_ne_zero (derivative_ne_zero.mp ?_)
    rw [hderiv]
    exact mul_ne_zero (pow_ne_zero k hQ) hV
  have hsmallDisk : closedDiskRootCount H 1 = closedDiskRootCount A 1 :=
    closedDiskRootCount_mul_pow A Q hA hQ (k + 1) (fun a ha => hfree a (ha.trans hr))
  have hlargeDisk : closedDiskRootCount H.derivative r = closedDiskRootCount W r := by
    rw [hderiv, mul_comm, closedDiskRootCount_mul_pow V Q hV hQ k hfree]
    exact hcount
  have hbound : closedDiskRootCount H 1 ≤ 16 + 2 * closedDiskRootCount H.derivative r :=
    roots_closedDisk_le_of_derivative H hH
  rwa [hsmallDisk, hlargeDisk] at hbound

end LocalFewnomial
