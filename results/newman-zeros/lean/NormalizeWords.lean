import Reduction
import Energy

/-! Normalization of a pair of words with a common period and delay. -/
namespace HJ.NormalizeWords
open Bridge

/-- Coefficients of the product with `1 - z^p`. -/
def difference (p : ℕ) (U : Word) : Word := fun i =>
  U i - if p ≤ i then U (i-p) else 0

/-- Actual minus predicted coefficients, starting at position `k`. -/
def departure (k d : ℕ) (U a : Word) : Word := fun i =>
  a (k+i) - delayed d U (k+i)

/-- The delay operator is injective on prefixes, including for the no-delay code 0. -/
theorem delayed_inj_prefix {d n : ℕ} {x y : Word}
    (h : ∀ i < n, delayed d x i = delayed d y i) :
    ∀ i < n, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := h i hi
    unfold delayed at e
    by_cases hd : 0 < d ∧ d ≤ i
    · rw [ite_eq_left hd, ite_eq_left hd, ih (i-d) (by omega) (by omega)] at e
      exact add_right_cancel e
    · simpa only [ite_eq_right hd, add_zero] using e

private def undelay (d : ℕ) (x : Word) (i : ℕ) : ℤ :=
  x i - if _h : 0 < d ∧ d ≤ i then undelay d x (i-d) else 0
termination_by i
decreasing_by omega

private theorem delayed_undelay (d : ℕ) (x : Word) : delayed d (undelay d x) = x := by
  funext i
  unfold delayed
  rw [undelay]
  split <;> simp_all

private def shift (m : ℕ) (x : Word) : Word := fun i =>
  if m ≤ i then x (i-m) else 0

private theorem conv_comm (x y : Word) : conv x y = conv y x := by
  funext i
  unfold conv
  rw [← Finset.sum_range_reflect (fun j => x j * y (i-j))]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj', mul_comm]

private theorem conv_shift (m : ℕ) (x y : Word) :
    conv (shift m x) y = shift m (conv x y) := by
  funext i
  unfold conv shift
  by_cases h : m ≤ i
  · rw [ite_eq_left h, show i+1 = m+(i-m+1) by omega, Finset.sum_range_add]
    have hz : ∑ j ∈ Finset.range m, (if m ≤ j then x (j-m) else 0) * y (i-j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
    rw [hz, zero_add]
    simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, Nat.sub_add_eq]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [ite_eq_right (show ¬m ≤ j by omega), zero_mul]

private theorem conv_add (x y a : Word) : conv (x+y) a = conv x a + conv y a := by
  funext i
  simp only [conv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem conv_delayed (d : ℕ) (x a : Word) :
    conv (delayed d x) a = delayed d (conv x a) := by
  by_cases hd : 0 < d
  · have add (y : Word) : delayed d y = y + shift d y := by
      funext i
      simp [delayed, hd, shift]
    rw [add, conv_add, conv_shift, add]
  · have plain (y : Word) : delayed d y = y := by
      funext i
      simp [delayed, hd]
    rw [plain, plain]

private def unitWord : Word := fun i => if i = 0 then 1 else 0

private theorem conv_unit (a : Word) : conv unitWord a = a := by
  funext i
  simp [conv, unitWord, ite_mul]

private theorem conv_difference_unit (p : ℕ) (a : Word) :
    conv (difference p unitWord) a = difference p a := by
  change conv (unitWord - shift p unitWord) a = a - shift p a
  have sub (x y : Word) : conv (x-y) a = conv x a - conv y a := by
    funext i
    simp only [conv, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [sub, conv_shift, conv_unit]

/-- Common multiplier `(1 - z^p) / (1 + z^d)`, omitting the denominator if `d = 0`. -/
private def multiplier (p d : ℕ) : Word := undelay d (difference p unitWord)

private theorem multiplier_zero {p : ℕ} (hp : 0 < p) (d : ℕ) :
    multiplier p d 0 = 1 := by
  have h := congrFun (delayed_undelay d (difference p unitWord)) 0
  change delayed d (multiplier p d) 0 = _ at h
  have hd : ¬ (0 < d ∧ d ≤ 0) := by omega
  simp only [delayed, ite_eq_right hd, add_zero, difference, ite_eq_right (Nat.not_le.mpr hp),
    sub_zero, unitWord, ite_true] at h
  exact h

private theorem delayed_conv (p d : ℕ) (x : Word) :
    delayed d (conv (multiplier p d) x) = difference p x := by
  rw [← conv_delayed, multiplier, delayed_undelay, conv_difference_unit]

private theorem conv_predicted (p d : ℕ) (U : Word) :
    conv (multiplier p d) (delayed d U) = difference p U := by
  rw [conv_comm, conv_delayed, conv_comm U, delayed_conv]

/-- Every right hand side has a correction, even as an infinite word. -/
theorem exists_correction (p d : ℕ) (D : Word) :
    ∃ R : Word, delayed d R = difference p D :=
  ⟨conv (multiplier p d) D, delayed_conv p d D⟩

private theorem normalize_one {p k d : ℕ} {U a R : Word}
    (hp8 : p ≤ 8) (hU : ∀ i, 9 ≤ i → U i = U (i-p))
    (ha : ∀ i < k, a i = delayed d U i)
    (hR : ∀ i < 16, delayed d R i = difference p (departure k d U a) i) :
    ∀ i < k+16, conv (multiplier p d) a i = Bridge.split k (difference p U) R i := by
  let D := departure k d U a
  have decomp : a = delayed d U + shift k D := by
    funext i
    simp only [Pi.add_apply, shift]
    by_cases h : k ≤ i
    · rw [ite_eq_left h]
      unfold D departure
      rw [Nat.add_sub_of_le h, add_sub_cancel]
    · rw [ite_eq_right h, add_zero, ha i (by omega)]
  have formula : conv (multiplier p d) a =
      difference p U + shift k (conv (multiplier p d) D) := by
    calc
      _ = conv (delayed d U + shift k D) (multiplier p d) :=
        (conv_comm _ _).trans (congrArg (fun x => conv x (multiplier p d)) decomp)
      _ = _ := by
        rw [conv_add, conv_shift, conv_comm (delayed d U), conv_predicted, conv_comm D]
  have eqR : ∀ j < 16, conv (multiplier p d) D j = R j := by
    apply delayed_inj_prefix (d := d)
    intro j hj
    rw [delayed_conv, hR j hj]
  intro i hi
  rw [formula, Pi.add_apply]
  unfold Bridge.split shift
  congr 1
  · by_cases h : i < 9
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      unfold difference
      rw [ite_eq_left (show p ≤ i by omega), hU i (by omega), sub_self]
  · by_cases h : k ≤ i
    · rw [ite_eq_left h, ite_eq_left h, eqR _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- The same multiplier normalizes both words. No lower bound on `k` is needed. -/
theorem normal_of_corrections {p k d : ℕ} {U V a b R S : Word}
    (hp : 0 < p) (hp8 : p ≤ 8)
    (hU : ∀ i, 9 ≤ i → U i = U (i-p)) (hV : ∀ i, 9 ≤ i → V i = V (i-p))
    (ha : ∀ i < k, a i = delayed d U i) (hb : ∀ i < k, b i = delayed d V i)
    (hR : ∀ i < 16, delayed d R i = difference p (departure k d U a) i)
    (hS : ∀ i < 16, delayed d S i = difference p (departure k d V b) i) :
    normal k a b (difference p U) (difference p V) R S :=
  ⟨multiplier p d, multiplier_zero hp d, fun i hi =>
    ⟨normalize_one hp8 hU ha hR i hi, normalize_one hp8 hV hb hS i hi⟩⟩

/-- Existence with both defining prefix equations, for use in transporting corrections. -/
theorem exists_normal {p k d : ℕ} {U V a b : Word}
    (hp : 0 < p) (hp8 : p ≤ 8)
    (hU : ∀ i, 9 ≤ i → U i = U (i-p)) (hV : ∀ i, 9 ≤ i → V i = V (i-p))
    (ha : ∀ i < k, a i = delayed d U i) (hb : ∀ i < k, b i = delayed d V i) :
    ∃ R S : Word,
      (∀ i < 16, delayed d R i = difference p (departure k d U a) i) ∧
      (∀ i < 16, delayed d S i = difference p (departure k d V b) i) ∧
      normal k a b (difference p U) (difference p V) R S := by
  obtain ⟨R, hR⟩ := exists_correction p d (departure k d U a)
  obtain ⟨S, hS⟩ := exists_correction p d (departure k d V b)
  refine ⟨R, S, fun i _ => congrFun hR i, fun i _ => congrFun hS i, ?_⟩
  exact normal_of_corrections hp hp8 hU hV ha hb
    (fun i _ => congrFun hR i) (fun i _ => congrFun hS i)

end HJ.NormalizeWords
