import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic implications of the cyclic-cover order bound. -/

namespace ArrangementOrder

open scoped BigOperators

theorem cube_lt_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hquad := Nat.mul_le_mul_right n hn
      have hcubic := Nat.mul_le_mul_right (n * n) hn
      have h : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith only [hn, hquad, hcubic]
      calc
        (n + 1) ^ 3 ≤ 2 * n ^ 3 := h
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem powerWindow {n b d w : ℕ}
    (hb : 1 < b) (hcube : n ^ 3 < b ^ n)
    (hexp : n * d ≤ 3 * w) (hw : 0 < w) :
    n ^ d < b ^ w := by
  by_cases hd : d = 0
  · simpa [hd] using (one_lt_pow₀ hb (Nat.ne_of_gt hw))
  · apply lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
    calc
      (n ^ d) ^ 3 = (n ^ 3) ^ d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (b ^ n) ^ d := pow_lt_pow_left₀ hcube (Nat.zero_le _) hd
      _ ≤ (b ^ w) ^ 3 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm w 3]
        exact pow_le_pow_right₀ (by omega : 1 ≤ b) hexp

private theorem order_gt_one {base χ defect order : ℕ}
    (hsmall : defect < base ^ χ) (horder : base ^ χ ≤ defect * order) :
    1 < order := by
  by_contra! h
  have := Nat.mul_le_mul_left defect h
  omega

/-- The division-free incidence argument for the threshold used in the no-rich-point case. -/
theorem noRich_arithmetic {n b t incidences w χ defect order : ℕ}
    (hn : 9 ≤ n) (hb : 1 < b) (hcube : n ^ 3 < b ^ n)
    (hpoints : n ≤ t) (hincidences : n * (n + 3) ≤ 3 * incidences)
    (hweight : w + 2 * t = incidences)
    (heuler : χ + 2 * n + t = incidences + 3)
    (hdefect : b ^ w * defect ≤ n ^ w)
    (horder : n ^ χ ≤ defect * order) : 1 < order := by
  apply order_gt_one _ horder
  have hnBase : 1 < n := by omega
  have hbPos : 0 < b := by omega
  have hdefect' : defect ≤ n ^ w := by
    calc
      defect = 1 * defect := by simp
      _ ≤ b ^ w * defect :=
        Nat.mul_le_mul_right defect (Nat.succ_le_of_lt (pow_pos hbPos _))
      _ ≤ n ^ w := hdefect
  by_cases hwχ : w < χ
  · exact hdefect'.trans_lt (pow_lt_pow_right₀ hnBase hwχ)
  · let d := w - χ
    have hwEq : w = χ + d := by dsimp [d]; omega
    have hdt : d + t + 3 = 2 * n := by omega
    have htn := Nat.mul_le_mul_left (n - 6) hpoints
    have hspan : n - 6 + 6 = n := Nat.sub_add_cancel (by omega)
    have hmul : 6 * t + n * n ≤ n * t + 6 * n := by
      have ht : (n - 6) * t + 6 * t = n * t := by rw [← Nat.add_mul, hspan]
      have hn' : (n - 6) * n + 6 * n = n * n := by rw [← Nat.add_mul, hspan]
      omega
    have hdMul := congrArg (fun x : ℕ => n * x) hdt
    have hwindow : n * d ≤ 3 * w := by
      nlinarith only [hweight, hincidences, hmul, hdMul]
    have hincidenceLower : 12 * n ≤ 3 * incidences := by
      calc
        12 * n ≤ n * (n + 3) := by
          rw [Nat.mul_comm 12 n]
          exact Nat.mul_le_mul_left n (by omega)
        _ ≤ 3 * incidences := hincidences
    have hwPos : 0 < w := by omega
    have hp : n ^ d < b ^ w := powerWindow hb hcube hwindow hwPos
    have hscaled : b ^ w * defect < b ^ w * n ^ χ := by
      calc
        b ^ w * defect ≤ n ^ w := hdefect
        _ = n ^ d * n ^ χ := by rw [hwEq, pow_add, Nat.mul_comm]
        _ < b ^ w * n ^ χ := Nat.mul_lt_mul_of_pos_right hp (pow_pos (by omega) _)
    exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Uniform pointwise caps multiply to the defect estimate used in the no-rich case. -/
theorem scaledDefect_le {P : Type*} (s : Finset P) (m g : P → ℕ) {b n : ℕ}
    (hcap : ∀ p ∈ s, b * g p ≤ n) :
    b ^ (∑ p ∈ s, (m p - 2)) * (∏ p ∈ s, g p ^ (m p - 2))
      ≤ n ^ (∑ p ∈ s, (m p - 2)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Nat.zero_le _
  · intro p hp
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (hcap p hp) _

/-- Multiplication by two implements the proper divisor bound. -/
theorem twice_gcd_le {m n : ℕ} (hmPos : 0 < m) (hm : m < n) :
    2 * Nat.gcd m n ≤ n := by
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right m n
  have hproper : Nat.gcd m n < n := (Nat.gcd_le_left n hmPos).trans_lt hm
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp at ha <;> omega
  calc
    2 * Nat.gcd m n = Nat.gcd m n * 2 := Nat.mul_comm _ _
    _ ≤ Nat.gcd m n * a := Nat.mul_le_mul_left _ ha2
    _ = n := ha.symm

/-- For degree nine, every proper gcd is at most three. -/
theorem thrice_gcd_nine {m : ℕ} (hm : 0 < m) (hm9 : m < 9) : 3 * Nat.gcd m 9 ≤ 9 := by
  interval_cases m <;> decide

private theorem weight_sum {P : Type*} (s : Finset P) (m : P → ℕ)
    (hm : ∀ p ∈ s, 2 ≤ m p) :
    (∑ p ∈ s, (m p - 2)) + 2 * s.card = ∑ p ∈ s, m p := by
  rw [mul_comm 2, ← Finset.sum_const_nat (fun _ _ => rfl), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (hm p hp))

/-- The incidence and defect bounds imply positive torsion order for degree at least ten. -/
theorem noRich_large {P : Type*} (s : Finset P) (m : P → ℕ) {n χ order : ℕ}
    (hn : 10 ≤ n) (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p < n)
    (hpoints : n ≤ s.card) (hincidences : n * (n + 3) ≤ 3 * ∑ p ∈ s, m p)
    (heuler : χ + 2 * n + s.card = (∑ p ∈ s, m p) + 3)
    (horder : n ^ χ ≤ (∏ p ∈ s, (m p).gcd n ^ (m p - 2)) * order) : 1 < order := by
  exact noRich_arithmetic (by omega) (by decide : 1 < 2) (cube_lt_two_pow hn)
    hpoints hincidences (weight_sum s m fun p hp => (hm p hp).1) heuler
    (scaledDefect_le s m (fun p => (m p).gcd n) fun p hp =>
      twice_gcd_le (by have := (hm p hp).1; omega) (hm p hp).2) horder

/-- The same argument at degree nine, using its stricter divisor cap. -/
theorem noRich_nine {P : Type*} (s : Finset P) (m : P → ℕ) {χ order : ℕ}
    (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p < 9)
    (hpoints : 9 ≤ s.card) (hincidences : 9 * (9 + 3) ≤ 3 * ∑ p ∈ s, m p)
    (heuler : χ + 2 * 9 + s.card = (∑ p ∈ s, m p) + 3)
    (horder : 9 ^ χ ≤ (∏ p ∈ s, (m p).gcd 9 ^ (m p - 2)) * order) : 1 < order := by
  exact noRich_arithmetic (by decide : 9 ≤ 9) (by decide : 1 < 3)
    (by decide : 9 ^ 3 < 3 ^ 9) hpoints hincidences
    (weight_sum s m fun p hp => (hm p hp).1) heuler
    (scaledDefect_le s m (fun p => (m p).gcd 9) fun p hp =>
      thrice_gcd_nine (by have := (hm p hp).1; omega) (hm p hp).2) horder

private theorem defect_le {P : Type*} (s : Finset P) (m : P → ℕ) {n : ℕ}
    (hn : 0 < n) : (∏ p ∈ s, (m p).gcd n ^ (m p - 2)) ≤ n ^ (∑ p ∈ s, (m p - 2)) := by
  simpa using scaledDefect_le s m (fun p => (m p).gcd n) (b := 1)
    (fun p _ => by simpa using Nat.gcd_le_right (m p) hn)

private theorem rich_k_ge_three_exponent {M k w χ : ℕ}
    (hk : 3 ≤ k) (hM : 2 * k + 1 ≤ M)
    (houtside : 2 * w ≤ k * (k - 1))
    (heuler : (M - 2) * (k - 1) ≤ χ) : (M - 2) + w < χ := by
  let a := M - 2
  let b := k - 2
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hk' : k = b + 2 := by dsimp [b]; omega
  have hk1 : k - 1 = b + 1 := by omega
  have ha : 2 * b + 3 ≤ a := by dsimp [a, b]; omega
  have hmul := Nat.mul_le_mul_right b ha
  have houtside' : 2 * w ≤ (b + 2) * (b + 1) := by
    exact (congrArg₂ (· * ·) hk' hk1) ▸ houtside
  change a * (k - 1) ≤ χ at heuler
  rw [hk1, Nat.mul_add, Nat.mul_one] at heuler
  have hw : w < a * b := by
    nlinarith only [hmul, houtside', hb, Nat.zero_le (b * b)]
  change a + w < χ
  omega

/-- For a rich point with at least three outside lines, the pair budget makes the
full pointwise defect strictly smaller than the Euler power. -/
theorem rich_k_ge_three {P : Type*} (outside : Finset P) (m : P → ℕ) {M k χ order : ℕ}
    (hk : 3 ≤ k) (hM : 2 * k + 1 ≤ M)
    (houtside : 2 * (∑ p ∈ outside, (m p - 2)) ≤ k * (k - 1))
    (heuler : (M - 2) * (k - 1) ≤ χ)
    (horder : (M + k) ^ χ ≤
      (M.gcd (M + k) ^ (M - 2) * ∏ p ∈ outside, (m p).gcd (M + k) ^ (m p - 2)) * order) :
    1 < order := by
  apply order_gt_one _ horder
  have hnPos : 0 < M + k := by omega
  calc
    _ ≤ (M + k) ^ (M - 2) * (M + k) ^ (∑ p ∈ outside, (m p - 2)) :=
      Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.gcd_le_right M hnPos) _) (defect_le outside m hnPos)
    _ = (M + k) ^ (M - 2 + ∑ p ∈ outside, (m p - 2)) := (pow_add ..).symm
    _ < (M + k) ^ χ :=
      pow_lt_pow_right₀ (by omega) (rich_k_ge_three_exponent hk hM houtside heuler)

private theorem rich_k_two_exponent {n a : ℕ} (hn : 7 ≤ n) (ha : 3 ≤ a) :
    2 ^ a * n < n ^ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  have hquad : 8 < n * n := (by decide : 8 < 7 * 7).trans_le (Nat.mul_le_mul hn hn)
  have hbase : 2 ^ 3 * n < n ^ 3 := by
    have h := Nat.mul_lt_mul_of_pos_right hquad (by omega : 0 < n)
    simpa [pow_succ] using h
  rw [hd, pow_add, pow_add]
  calc
    2 ^ 3 * 2 ^ d * n = (2 ^ 3 * n) * 2 ^ d := by ring
    _ ≤ (2 ^ 3 * n) * n ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ < n ^ 3 * n ^ d := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _)

/-- With two outside lines, the central gcd is at most two and the other points
contribute total weight at most one. -/
theorem rich_k_two {P : Type*} (outside : Finset P) (m : P → ℕ) {M χ order : ℕ}
    (hM : 5 ≤ M)
    (houtside : (∑ p ∈ outside, (m p - 2)) ≤ 1)
    (heuler : M - 2 ≤ χ)
    (horder : (M + 2) ^ χ ≤
      (M.gcd (M + 2) ^ (M - 2) * ∏ p ∈ outside, (m p).gcd (M + 2) ^ (m p - 2)) * order) :
    1 < order := by
  apply order_gt_one _ horder
  have hnPos : 0 < M + 2 := by omega
  have hcenter : M.gcd (M + 2) ≤ 2 := by
    rw [Nat.add_comm M 2, Nat.gcd_add_self_right]
    exact Nat.gcd_le_right M (by decide)
  have houtside' : (∏ p ∈ outside, (m p).gcd (M + 2) ^ (m p - 2)) ≤ M + 2 := by
    apply (defect_le outside m hnPos).trans
    simpa using pow_le_pow_right₀ (by omega : 1 ≤ M + 2) houtside
  calc
    _ ≤ 2 ^ (M - 2) * (M + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hcenter _) houtside'
    _ < (M + 2) ^ (M - 2) := rich_k_two_exponent (by omega) (by omega)
    _ ≤ (M + 2) ^ χ := pow_le_pow_right₀ (by omega) heuler

theorem euler_pos_of_center {M k χ : ℕ}
    (hM : 3 ≤ M) (hk : 2 ≤ k) (heuler : (M - 2) * (k - 1) ≤ χ) : 0 < χ :=
  (Nat.mul_pos (by omega) (by omega)).trans_le heuler

theorem euler_pos_of_double_points {n χ : ℕ}
    (hn : 4 ≤ n) (heuler : 2 * χ = (n - 2) * (n - 3)) : 0 < χ := by
  have := Nat.mul_pos (by omega : 0 < n - 2) (by omega : 0 < n - 3)
  omega

/-- The local defects are trivial in degrees four, five and seven. -/
theorem small_four_five_seven {P : Type*} (s : Finset P) (m : P → ℕ) {n χ order : ℕ}
    (hn : n = 4 ∨ n = 5 ∨ n = 7) (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p ≤ n - 2)
    (heuler : 0 < χ)
    (horder : n ^ χ ≤ (∏ p ∈ s, (m p).gcd n ^ (m p - 2)) * order) : 1 < order := by
  apply order_gt_one _ horder
  rw [Finset.prod_eq_one]
  · exact one_lt_pow₀ (by omega : 1 < n) (by omega)
  · intro p hp
    have hlo := (hm p hp).1
    have hhi := (hm p hp).2
    rcases hn with rfl | rfl | rfl <;> interval_cases m p <;> decide

private theorem order_gt_one_of_primeExponent {prime order : ℕ}
    (h : 0 < order.factorization prime) : 1 < order := by
  by_contra! hsmall
  interval_cases order <;> simp [Nat.factorization_one] at h

/-- At degree six and maximum multiplicity at most three, the local 2-defect vanishes.
The hypothesis is the additive form of the 2-primary order bound. -/
theorem small_six_low {P : Type*} (s : Finset P) (m : P → ℕ) {χ order : ℕ}
    (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p ≤ 3) (heuler : 0 < χ)
    (horder : χ ≤ order.factorization 2 +
      ∑ p ∈ s, (m p - 2) * ((m p).gcd 6).factorization 2) : 1 < order := by
  have hdefect : (∑ p ∈ s, (m p - 2) * ((m p).gcd 6).factorization 2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hlo := (hm p hp).1
    have hhi := (hm p hp).2
    interval_cases m p
    · simp
    · change 1 * (3 : ℕ).factorization 2 = 0
      simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  rw [hdefect, Nat.add_zero] at horder
  exact order_gt_one_of_primeExponent (heuler.trans_le horder)

/-- At degree six and maximum multiplicity four, only triple points have local
3-defect, and each contributes one. -/
theorem small_six_high {P : Type*} (s : Finset P) (m : P → ℕ) {χ order : ℕ}
    (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p ≤ 4) (heuler : 2 ≤ χ)
    (htriple : (s.filter fun p => m p = 3).card ≤ 1)
    (horder : χ ≤ order.factorization 3 +
      ∑ p ∈ s, (m p - 2) * ((m p).gcd 6).factorization 3) : 1 < order := by
  have hdefect : (∑ p ∈ s, (m p - 2) * ((m p).gcd 6).factorization 3) =
      (s.filter fun p => m p = 3).card := by
    calc
      _ = ∑ p ∈ s, if m p = 3 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        have hlo := (hm p hp).1
        have hhi := (hm p hp).2
        interval_cases m p
        · simp
        · change 1 * (3 : ℕ).factorization 3 = 1
          simp [Nat.prime_three.factorization]
        · change 2 * (2 : ℕ).factorization 3 = 0
          simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
      _ = ∑ _p ∈ s.filter (fun p => m p = 3), 1 :=
        (Finset.sum_filter (fun p => m p = 3) (fun _ => 1)).symm
      _ = _ := by simp
  rw [hdefect] at horder
  exact order_gt_one_of_primeExponent (by omega : 0 < order.factorization 3)

/-- At degree eight with maximum multiplicity at most three, all local defects vanish. -/
theorem small_eight_low {P : Type*} (s : Finset P) (m : P → ℕ) {χ order : ℕ}
    (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p ≤ 3) (heuler : 0 < χ)
    (horder : 8 ^ χ ≤ (∏ p ∈ s, (m p).gcd 8 ^ (m p - 2)) * order) : 1 < order := by
  apply order_gt_one _ horder
  rw [Finset.prod_eq_one]
  · exact one_lt_pow₀ (by decide : 1 < 8) (by omega)
  · intro p hp
    have hlo := (hm p hp).1
    have hhi := (hm p hp).2
    interval_cases m p <;> decide

/-- At degree eight with maximum multiplicity four or five, a quadruple point
contributes sixteen and every other point contributes one. -/
theorem small_eight_middle {P : Type*} (s : Finset P) (m : P → ℕ) {χ order : ℕ}
    (hm : ∀ p ∈ s, 2 ≤ m p ∧ m p ≤ 5) (heuler : 6 ≤ χ)
    (hquadruple : (s.filter fun p => m p = 4).card ≤ 2)
    (horder : 8 ^ χ ≤ (∏ p ∈ s, (m p).gcd 8 ^ (m p - 2)) * order) : 1 < order := by
  apply order_gt_one _ horder
  calc
    _ = ∏ p ∈ s, if m p = 4 then 16 else 1 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hlo := (hm p hp).1
      have hhi := (hm p hp).2
      interval_cases m p <;> decide
    _ = ∏ _p ∈ s.filter (fun p => m p = 4), 16 :=
      (Finset.prod_filter (fun p => m p = 4) (fun _ => 16)).symm
    _ = 16 ^ (s.filter fun p => m p = 4).card := Finset.prod_const 16
    _ ≤ 16 ^ 2 := pow_le_pow_right₀ (by decide) hquadruple
    _ < 8 ^ 6 := by decide
    _ ≤ 8 ^ χ := pow_le_pow_right₀ (by decide) heuler

/-- Three quadruple points with pairwise at most one shared line require at least nine lines. -/
theorem atMostTwoQuadruples {P L : Type*} [DecidableEq L]
    (points : Finset P) (lines : P → Finset L) (allLines : Finset L)
    (hdegree : allLines.card ≤ 8)
    (hfour : ∀ p ∈ points, (lines p).card = 4)
    (hcontain : ∀ p ∈ points, lines p ⊆ allLines)
    (hunique : ∀ p ∈ points, ∀ q ∈ points, p ≠ q → ((lines p) ∩ (lines q)).card ≤ 1) :
    points.card ≤ 2 := by
  by_contra! h
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp h
  have hpqCap := hunique p hp q hq hpq
  have hprCap := hunique p hp r hr hpr
  have hqrCap := hunique q hq r hr hqr
  have hfirst := Finset.card_union_add_card_inter (lines p) (lines q)
  rw [hfour p hp, hfour q hq] at hfirst
  have hsecond := Finset.card_union_add_card_inter (lines p ∪ lines q) (lines r)
  rw [hfour r hr] at hsecond
  have hlastCap : ((lines p ∪ lines q) ∩ lines r).card ≤ 2 := by
    have hdistrib : (lines p ∪ lines q) ∩ lines r =
        (lines p ∩ lines r) ∪ (lines q ∩ lines r) := by
      ext line
      simp only [Finset.mem_inter, Finset.mem_union]
      grind
    rw [hdistrib]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hallCap := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (hcontain p hp) (hcontain q hq)) (hcontain r hr))
  omega

/-- Each of these points lies on all outside lines and there are at least two
such lines. Pairwise uniqueness then permits at most one of these points. -/
theorem atMostOnePointUsingAllOutsiders {P L : Type*} [DecidableEq L]
    (points : Finset P) (lines : P → Finset L) (outsiders : Finset L)
    (houtside : 2 ≤ outsiders.card)
    (hlarge : ∀ p ∈ points, outsiders.card + 1 ≤ (lines p).card)
    (hcenter : ∀ p ∈ points, (lines p \ outsiders).card ≤ 1)
    (hunique : ∀ p ∈ points, ∀ q ∈ points, p ≠ q → ((lines p) ∩ (lines q)).card ≤ 1) :
    points.card ≤ 1 := by
  have hcontains : ∀ p ∈ points, outsiders ⊆ lines p := by
    intro p hp
    have hcard := Finset.card_sdiff_add_card_inter (lines p) outsiders
    have hinter : outsiders.card ≤ (lines p ∩ outsiders).card := by
      have := hlarge p hp
      have := hcenter p hp
      omega
    have heq : lines p ∩ outsiders = outsiders :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hinter
    rw [← heq]
    exact Finset.inter_subset_left
  by_contra! h
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
  have hsub := Finset.card_le_card (Finset.subset_inter (hcontains p hp) (hcontains q hq))
  have hcap := hunique p hp q hq hpq
  omega

end ArrangementOrder

#print axioms ArrangementOrder.noRich_large
#print axioms ArrangementOrder.noRich_nine
#print axioms ArrangementOrder.rich_k_ge_three
#print axioms ArrangementOrder.rich_k_two
#print axioms ArrangementOrder.small_four_five_seven
#print axioms ArrangementOrder.small_six_low
#print axioms ArrangementOrder.small_six_high
#print axioms ArrangementOrder.small_eight_low
#print axioms ArrangementOrder.small_eight_middle
#print axioms ArrangementOrder.atMostTwoQuadruples
#print axioms ArrangementOrder.atMostOnePointUsingAllOutsiders
