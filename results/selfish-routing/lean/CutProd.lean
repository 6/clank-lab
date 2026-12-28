import Reduction

/-! Finite bounds on triples crossing a cut in a single block. -/

namespace Traffic.CutProd
noncomputable section
open Finset

/-- Product over the half-open interval, equal to one for an empty interval. -/
def Q (R : ℕ → ℝ) (i j : ℕ) : ℝ := ∏ a ∈ Ico i j, (1 - R a)

variable {R : ℕ → ℝ} {n w : ℕ}

theorem Q_nonneg (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) {i j : ℕ} (hj : j ≤ n) :
    0 ≤ Q R i j :=
  prod_nonneg fun a ha => sub_nonneg.mpr (hR a ((mem_Ico.mp ha).2.trans_le hj)).2

theorem Q_le_one (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) {i j : ℕ} (hj : j ≤ n) :
    Q R i j ≤ 1 :=
  prod_le_one₀ (fun a ha => sub_nonneg.mpr (hR a ((mem_Ico.mp ha).2.trans_le hj)).2)
    fun a ha => sub_le_self _ (hR a ((mem_Ico.mp ha).2.trans_le hj)).1

theorem Q_mul (R : ℕ → ℝ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    Q R i j * Q R j k = Q R i k := by
  unfold Q
  exact prod_Ico_consecutive _ hij hjk

private theorem short_sum {i j : ℕ} {f : ℕ → ℝ} (len : j - i ≤ w)
    (hf : ∀ a ∈ Ico i j, f a ≤ 1) : ∑ a ∈ Ico i j, f a ≤ (w : ℝ) := by
  calc
    _ ≤ ∑ _a ∈ Ico i j, (1 : ℝ) := sum_le_sum hf
    _ = ((j - i : ℕ) : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr len

/-- Sum of the products looking forward from a starting point. -/
theorem forward_sum (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
    (win : ∀ a, a + w ≤ n → Q R a (a + w) ≤ 1 / 2)
    (i j : ℕ) (hj : j ≤ n) :
    ∑ a ∈ Ico i j, Q R i a ≤ 2 * (w : ℝ) := by
  by_cases h : i + w ≤ j
  · have ih := forward_sum hR hw win (i + w) j hj
    rw [← sum_Ico_consecutive _ (Nat.le_add_right i w) h]
    have hs : ∑ a ∈ Ico i (i + w), Q R i a ≤ (w : ℝ) :=
      short_sum (by omega) fun _ ha =>
        Q_le_one hR ((mem_Ico.mp ha).2.le.trans (h.trans hj))
    have ht : ∑ a ∈ Ico (i + w) j, Q R i a ≤ (1 / 2 : ℝ) * (2 * w) := by
      calc
        _ = Q R i (i + w) * ∑ a ∈ Ico (i + w) j, Q R (i + w) a := by
          rw [mul_sum]
          exact sum_congr rfl fun a ha =>
            (Q_mul R (Nat.le_add_right i w) (mem_Ico.mp ha).1).symm
        _ ≤ _ := mul_le_mul (win i (h.trans hj)) ih
          (sum_nonneg fun _ ha => Q_nonneg hR ((mem_Ico.mp ha).2.trans_le hj).le)
          (by norm_num)
    linarith
  · have hs : ∑ a ∈ Ico i j, Q R i a ≤ (w : ℝ) :=
      short_sum (by omega) fun _ ha => Q_le_one hR ((mem_Ico.mp ha).2.trans_le hj).le
    linarith [Nat.cast_nonneg (α := ℝ) w]
termination_by j - i
decreasing_by omega

/-- Sum of the products looking backward from an end point. -/
theorem backward_sum (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
    (win : ∀ a, a + w ≤ n → Q R a (a + w) ≤ 1 / 2)
    (i j : ℕ) (hj : j ≤ n) :
    ∑ a ∈ Ico i j, Q R (a + 1) j ≤ 2 * (w : ℝ) := by
  by_cases h : i + w ≤ j
  · have ih := backward_sum hR hw win i (j - w) (by omega)
    have he : j - w + w = j := by omega
    have hb : Q R (j - w) j ≤ 1 / 2 := by
      simpa only [he] using win (j - w) (by omega)
    have hc : i ≤ j - w := by omega
    rw [← sum_Ico_consecutive _ hc (Nat.sub_le j w)]
    have hs : ∑ a ∈ Ico (j - w) j, Q R (a + 1) j ≤ (w : ℝ) :=
      short_sum (by omega) fun _ _ => Q_le_one hR hj
    have ht : ∑ a ∈ Ico i (j - w), Q R (a + 1) j ≤ (2 * w) * (1 / 2 : ℝ) := by
      calc
        _ = (∑ a ∈ Ico i (j - w), Q R (a + 1) (j - w)) * Q R (j - w) j := by
          rw [sum_mul]
          exact sum_congr rfl fun a ha =>
            (Q_mul R (mem_Ico.mp ha).2 (Nat.sub_le j w)).symm
        _ ≤ _ := mul_le_mul ih hb (Q_nonneg hR hj) (by positivity)
    linarith
  · have hs : ∑ a ∈ Ico i j, Q R (a + 1) j ≤ (w : ℝ) :=
      short_sum (by omega) fun _ _ => Q_le_one hR hj
    linarith [Nat.cast_nonneg (α := ℝ) w]
termination_by j - i
decreasing_by omega

/-- Total weight of the first selected index in the interval. -/
theorem forward_mass (R : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    ∑ a ∈ Ico i j, R a * Q R i a = 1 - Q R i j := by
  calc
    _ = ∑ a ∈ Ico i j, ((-Q R i (a + 1)) - (-Q R i a)) := by
      refine sum_congr rfl fun a ha => ?_
      have he : Q R i (a + 1) = Q R i a * (1 - R a) :=
        prod_Ico_succ_top (mem_Ico.mp ha).1 _
      rw [he]
      ring
    _ = -Q R i j - (-Q R i i) := sum_Ico_sub (fun a => -Q R i a) hij
    _ = _ := by rw [show Q R i i = 1 by simp [Q]]; ring

/-- Total weight of the last selected index in the interval. -/
theorem backward_mass (R : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    ∑ a ∈ Ico i j, R a * Q R (a + 1) j = 1 - Q R i j := by
  calc
    _ = ∑ a ∈ Ico i j, (Q R (a + 1) j - Q R a j) := by
      refine sum_congr rfl fun a ha => ?_
      have he : Q R a j = (1 - R a) * Q R (a + 1) j :=
        prod_eq_prod_Ico_succ_bot (mem_Ico.mp ha).2 _
      rw [he]
      ring
    _ = Q R j j - Q R i j := sum_Ico_sub (fun a => Q R a j) hij
    _ = _ := by simp [Q]

private theorem weighted {s : Finset ℕ} {p f : ℕ → ℝ} {B : ℝ}
    (mass : ∑ a ∈ s, p a ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ a ∈ s, f a ≤ p a * B) : ∑ a ∈ s, f a ≤ B := by
  calc
    _ ≤ ∑ a ∈ s, p a * B := sum_le_sum hf
    _ = (∑ a ∈ s, p a) * B := (sum_mul ..).symm
    _ ≤ B := mul_le_of_le_one_left hB mass

private theorem right_bound (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1)
    {h : ℕ} (hh : h ≤ n) {B : ℝ} (hB : 0 ≤ B) (u : ℕ → ℝ)
    (hu : ∀ j < n, ∑ q ∈ Ico (j + 1) n, u q * Q R (j + 1) q ≤ B)
    (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ i j q, f i j q =
      (R i * Q R (i + 1) h) * ((R j * Q R h j) * (u q * Q R (j + 1) q))) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico h n, ∑ q ∈ Ico (j + 1) n, f i j q ≤ B := by
  refine weighted (p := fun i => R i * Q R (i + 1) h) ?_ hB ?_
  · rw [backward_mass R (Nat.zero_le h)]
    exact sub_le_self _ (Q_nonneg hR hh)
  intro i hi
  simp only [hf, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hR i ((mem_Ico.mp hi).2.trans_le hh)).1 (Q_nonneg hR hh))
  refine weighted (p := fun j => R j * Q R h j) ?_ hB ?_
  · rw [forward_mass R hh]
    exact sub_le_self _ (Q_nonneg hR le_rfl)
  intro j hj
  have hjn := (mem_Ico.mp hj).2
  exact mul_le_mul_of_nonneg_left (hu j hjn)
    (mul_nonneg (hR j hjn).1 (Q_nonneg hR hjn.le))

private theorem left_bound (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1)
    {h : ℕ} (hh : h ≤ n) {B : ℝ} (hB : 0 ≤ B) (u : ℕ → ℝ)
    (hu : ∀ j < h, ∑ i ∈ Ico 0 j, u i * Q R (i + 1) j ≤ B)
    (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ i j q, f i j q =
      (R j * Q R (j + 1) h) * ((R q * Q R h q) * (u i * Q R (i + 1) j))) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico (i + 1) h, ∑ q ∈ Ico h n, f i j q ≤ B := by
  rw [sum_Ico_Ico_comm' 0 h (fun i j => ∑ q ∈ Ico h n, f i j q)]
  refine weighted (p := fun j => R j * Q R (j + 1) h) ?_ hB ?_
  · rw [backward_mass R (Nat.zero_le h)]
    exact sub_le_self _ (Q_nonneg hR hh)
  intro j hj
  rw [sum_comm]
  simp only [hf, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hR j ((mem_Ico.mp hj).2.trans_le hh)).1 (Q_nonneg hR hh))
  refine weighted (p := fun q => R q * Q R h q) ?_ hB ?_
  · rw [forward_mass R hh]
    exact sub_le_self _ (Q_nonneg hR le_rfl)
  intro q hq
  have hqn := (mem_Ico.mp hq).2
  exact mul_le_mul_of_nonneg_left (hu j (mem_Ico.mp hj).2)
    (mul_nonneg (hR q hqn).1 (Q_nonneg hR hqn.le))

/-- Cut between the first and second indices, with no factor at the last index. -/
theorem shorter_right (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
    (win : ∀ a, a + w ≤ n → Q R a (a + w) ≤ 1 / 2) {h : ℕ} (hh : h ≤ n) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico h n, ∑ q ∈ Ico (j + 1) n,
      R i * R j * Q R (i + 1) h * Q R h j * Q R (j + 1) q ≤ 2 * (w : ℝ) := by
  refine right_bound hR hh (by positivity) (fun _ => 1) ?_ _ ?_
  · intro j _
    simpa only [one_mul] using forward_sum hR hw win (j + 1) n le_rfl
  · intro i j q
    ring

/-- Cut between the second and third indices, with no factor at the first index. -/
theorem shorter_left (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
    (win : ∀ a, a + w ≤ n → Q R a (a + w) ≤ 1 / 2) {h : ℕ} (hh : h ≤ n) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico (i + 1) h, ∑ q ∈ Ico h n,
      R j * R q * Q R (i + 1) j * Q R (j + 1) h * Q R h q ≤ 2 * (w : ℝ) := by
  refine left_bound hR hh (by positivity) (fun _ => 1) ?_ _ ?_
  · intro j hj
    simpa only [one_mul] using backward_sum hR hw win 0 j (hj.le.trans hh)
  · intro i j q
    ring

/-- All three factors present. No decay assumption is needed. -/
theorem middle_right (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) {h : ℕ} (hh : h ≤ n) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico h n, ∑ q ∈ Ico (j + 1) n,
      R i * R q * Q R (i + 1) h * Q R h j * Q R (j + 1) q * R j ≤ 1 := by
  refine right_bound hR hh zero_le_one R ?_ _ ?_
  · intro j hj
    rw [forward_mass R (Nat.succ_le_of_lt hj)]
    exact sub_le_self _ (Q_nonneg hR le_rfl)
  · intro i j q
    ring

/-- All three factors present, reflected across the cut. -/
theorem middle_left (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) {h : ℕ} (hh : h ≤ n) :
    ∑ i ∈ Ico 0 h, ∑ j ∈ Ico (i + 1) h, ∑ q ∈ Ico h n,
      R i * R q * Q R (i + 1) j * Q R (j + 1) h * Q R h q * R j ≤ 1 := by
  refine left_bound hR hh zero_le_one R ?_ _ ?_
  · intro j hj
    rw [backward_mass R (Nat.zero_le j)]
    exact sub_le_self _ (Q_nonneg hR (hj.le.trans hh))
  · intro i j q
    ring

end
end Traffic.CutProd

#print axioms Traffic.CutProd.shorter_right
#print axioms Traffic.CutProd.shorter_left
#print axioms Traffic.CutProd.middle_right
#print axioms Traffic.CutProd.middle_left
