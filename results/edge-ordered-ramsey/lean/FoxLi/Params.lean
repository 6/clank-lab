import FoxLi.Depth
import FoxLi.Refine

/-! Explicit parameters of the search. All large quantities are real powers of `n`. -/

namespace FoxLi
open Finset

/-- The basic data: degeneracy `d`, a very large number `n` of vertices, and the depths. -/
structure Cx where
  d : ℕ
  n : ℕ
  h : ℕ
  b : ℕ
  D : ℕ
  hD : D = 8 * (d + 1)
  dep : Dep D h b
  hn : D ^ 1000 ≤ n
  D8 : 10 ^ 8 ≤ D

namespace Cx
variable (X : Cx)

noncomputable def e (x : ℝ) : ℝ := Real.exp (Real.log X.n * x)

lemma Dn (k : ℕ) (hk : k ≤ 1000) : (X.D : ℝ) ^ k ≤ X.n := by
  have h1 : X.D ^ k ≤ X.D ^ 1000 := Nat.pow_le_pow_right (by have := X.D8; omega) hk
  exact_mod_cast h1.trans X.hn

lemma D8' : (10:ℝ) ^ 8 ≤ X.D := by exact_mod_cast X.D8

lemma n_big : (10:ℝ) ^ 80 ≤ X.n :=
  calc (10:ℝ) ^ 80 = (10 ^ 8) ^ 10 := by norm_num
    _ ≤ (X.D:ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) X.D8' 10
    _ ≤ _ := X.Dn 10 (by norm_num)

lemma n0 : (0:ℝ) < X.n := lt_of_lt_of_le (by norm_num) X.n_big
lemma n1 : (1:ℝ) ≤ X.n := le_trans (by norm_num) X.n_big
lemma l0 : 0 ≤ Real.log X.n := Real.log_nonneg X.n1

lemma e_pos (x : ℝ) : 0 < X.e x := Real.exp_pos _
lemma e_zero : X.e 0 = 1 := by simp [e]
lemma e_one : X.e 1 = X.n := by simp [e, Real.exp_log X.n0]
lemma e_add (x y : ℝ) : X.e (x + y) = X.e x * X.e y := by simp [e, mul_add, Real.exp_add]
lemma e_pow (x : ℝ) (k : ℕ) : X.e x ^ k = X.e (k * x) := by
  simp only [e]; rw [← Real.exp_nat_mul]; congr 1; ring
lemma e_mono {x y : ℝ} (h : x ≤ y) : X.e x ≤ X.e y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h X.l0)
lemma e_nat (k : ℕ) : X.e k = (X.n:ℝ) ^ k := by
  have := X.e_pow 1 k; rw [mul_one, X.e_one] at this; exact this.symm
lemma e_le_one {x : ℝ} (h : x ≤ 0) : X.e x ≤ 1 := by rw [← X.e_zero]; exact X.e_mono h
lemma one_le_e {x : ℝ} (h : 0 ≤ x) : 1 ≤ X.e x := by rw [← X.e_zero]; exact X.e_mono h
lemma e_neg (x : ℝ) : X.e (-x) = 1 / X.e x := by simp [e, Real.exp_neg]
lemma e_sub (x y : ℝ) : X.e (x - y) = X.e x / X.e y := by
  rw [sub_eq_add_neg, X.e_add, X.e_neg]; ring
/-- Constants are absorbed by one power of `n`. -/
lemma const {c : ℝ} (h : c ≤ 10 ^ 80) (x : ℝ) : c * X.e x ≤ X.e (x + 1) := by
  rw [X.e_add, X.e_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.trans X.n_big) (X.e_pos _).le

lemma h64 : (64:ℝ) ≤ X.h := by exact_mod_cast X.dep.h64

lemma hD4 : (4/3:ℝ) * X.h ^ 4 ≤ X.D := X.dep.big

lemma hleD : (X.h:ℝ) ^ 2 ≤ X.D := by
  have := X.h64; have := X.hD4
  have h2 : (1:ℝ) ≤ X.h ^ 2 := one_le_pow₀ (by linarith)
  nlinarith [sq_nonneg ((X.h:ℝ) ^ 2)]

lemma hleD1 : (X.h:ℝ) ≤ X.D := by
  have := X.h64; have := X.hleD; nlinarith

lemma two_h : (2:ℝ) ^ X.h ≤ X.n := by
  have h1 : (2:ℝ) ^ (X.h - 1) ≤ ((4/3) ^ (X.h - 1)) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : ((4/3 : ℝ) ^ (X.h - 1)) ^ 3 ≤ (X.D:ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) X.dep.hD.le 3
  have h3 : (2:ℝ) ^ X.h = 2 * 2 ^ (X.h - 1) := by
    rw [← pow_succ']; congr 1; have := X.dep.h64; omega
  have h4 := X.Dn 4 (by norm_num)
  have h5 := X.D8'
  rw [h3]
  nlinarith [pow_pos (lt_of_lt_of_le (by norm_num) h5 : (0:ℝ) < X.D) 3]

/-- Size exponents of the tested sets. -/
noncomputable def r (k : ℕ) : ℝ :=
  if k < X.b then 7400 * acap X.D k else if k < X.h then 2500 * X.h * acap X.D k else 0

lemma r0 (k : ℕ) : 0 ≤ X.r k := by unfold r; split_ifs <;> positivity

noncomputable def f (k : ℕ) : ℝ := X.e (-(300 / ((k:ℝ) + 1) ^ 2))

lemma q0 (k : ℕ) : (0:ℝ) < (3/4) ^ k := by positivity
lemma D0 : (0:ℝ) < X.D := lt_of_lt_of_le (by norm_num) X.D8'

lemma r_shallow {k : ℕ} (hk : k < X.b) : X.r k ≤ 14800 * X.D * (3/4) ^ k := by
  have := X.dep.high k (hk.trans X.dep.bh)
  rw [r, if_pos hk]; linarith

lemma r_deep {k : ℕ} (hk : X.b ≤ k) : X.r k ≤ 5000 * X.h * X.D * (3/4) ^ k := by
  rw [r, if_neg (not_lt.mpr hk)]
  split_ifs with h
  · have := X.dep.high k h
    have h0 : (0:ℝ) ≤ 2500 * X.h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  · positivity

lemma sum_shallow (j m : ℕ) (hm : m ≤ X.b) :
    ∑ i ∈ Ico j m, X.r i ≤ 59200 * X.D * (3/4) ^ j := by
  have : ∀ m, m ≤ X.b → j ≤ m → ∑ i ∈ Ico j m, X.r i ≤ 59200 * X.D * ((3/4) ^ j - (3/4) ^ m) := by
    intro m
    induction m with
    | zero => intro _ hj; simp at hj; subst hj; simp
    | succ m ih =>
      intro hm hj
      rcases Nat.lt_or_ge m j with h | h
      · have : j = m + 1 := by omega
        subst this; simp
      · rw [sum_Ico_succ_top h]
        have a := ih (by omega) h
        have b := X.r_shallow (show m < X.b by omega)
        rw [pow_succ]; nlinarith [mul_pos X.D0 (q0 m)]
  rcases Nat.lt_or_ge m j with h | h
  · rw [Ico_eq_empty (by omega)]; have := X.D0; positivity
  · refine (this m hm h).trans ?_
    have := mul_pos X.D0 (q0 m); nlinarith

/-- Cumulative loss of the strong splits. -/
noncomputable def Cj (j : ℕ) : ℝ :=
  236800 * X.D * (1 - (3/4) ^ j) + 5000 * X.D / X.h * j
    + 20000 * X.h * X.D * (if j ≤ X.b then 0 else (3/4) ^ X.b - (3/4) ^ j)

noncomputable def sg (j k : ℕ) : ℝ := X.Cj j + ∑ i ∈ Ico j (min k X.b), X.r i

lemma sg_weak {j k : ℕ} (hj : j ≤ k) (hk : k < X.b) : X.sg j (k+1) = X.sg j k + X.r k := by
  unfold sg
  rw [min_eq_left (by omega), min_eq_left hk.le, sum_Ico_succ_top hj, add_assoc]

lemma sg_strong {j k : ℕ} (hj : j ≤ k) (hk : k ≤ max X.b j) :
    X.sg j k + X.r k ≤ X.sg (j+1) (j+1) := by
  have hh := X.h64
  have D0 := X.D0
  have e1 : ∑ i ∈ Ico (j+1) (min (j+1) X.b), X.r i = 0 := by
    rw [Ico_eq_empty (by omega), sum_empty]
  unfold sg
  rw [e1, add_zero]
  have aux : 0 ≤ 5000 * (X.D:ℝ) / X.h := by positivity
  rcases Nat.lt_or_ge j X.b with h | h
  · have s1 : ∑ i ∈ Ico j (min k X.b), X.r i + X.r k ≤ ∑ i ∈ Ico j X.b, X.r i + X.r X.b := by
      rcases Nat.lt_or_ge k X.b with h' | h'
      · rw [min_eq_left h'.le, ← sum_Ico_succ_top hj]
        have : ∑ i ∈ Ico j (k+1), X.r i ≤ ∑ i ∈ Ico j X.b, X.r i :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h') fun i _ _ => X.r0 i
        linarith [X.r0 X.b]
      · have : k = X.b := by omega
        rw [this, min_self]
    have s2 := X.sum_shallow j X.b le_rfl
    have s3 : X.r X.b ≤ 5000 * X.D / X.h := by
      refine (X.r_deep le_rfl).trans ?_
      rw [le_div_iff₀ (by linarith)]
      have := X.dep.bdeep X.b le_rfl
      nlinarith [mul_le_mul_of_nonneg_left this D0.le]
    have c : X.Cj (j+1) = X.Cj j + 59200 * X.D * (3/4) ^ j + 5000 * X.D / X.h := by
      unfold Cj; rw [if_pos (by omega), if_pos h.le, pow_succ]; push_cast; ring
    rw [c]; linarith
  · have hkj : k = j := by omega
    subst hkj
    rw [Ico_eq_empty (by omega), sum_empty, add_zero]
    have s := X.r_deep h
    have c : X.Cj k + 5000 * X.h * X.D * (3/4) ^ k ≤ X.Cj (k+1) := by
      unfold Cj
      rw [if_neg (show ¬ (k + 1 ≤ X.b) by omega)]
      have p := q0 k
      have : (if k ≤ X.b then (0:ℝ) else (3/4) ^ X.b - (3/4) ^ k) = (3/4) ^ X.b - (3/4) ^ k := by
        split_ifs with h'
        · have : k = X.b := by omega
          rw [this]; ring
        · rfl
      rw [this, pow_succ]; push_cast
      nlinarith [mul_pos D0 p]
    linarith

lemma sg_bound {j : ℕ} (hj : j ≤ X.h) (k : ℕ) : X.sg j k ≤ 330000 * X.D := by
  have hh := X.h64
  have D0 := X.D0
  have s := X.sum_shallow j (min k X.b) (min_le_right _ _)
  have p1 : (3/4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : 5000 * (X.D:ℝ) / X.h * j ≤ 5000 * X.D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  have h2 : (if j ≤ X.b then (0:ℝ) else (3/4) ^ X.b - (3/4) ^ j) ≤ (3/4) ^ X.b := by
    split_ifs
    · exact (q0 _).le
    · linarith [q0 j]
  have h3 : 20000 * X.h * X.D * (3/4 : ℝ) ^ X.b ≤ 20000 * X.D := by
    have := X.dep.bdeep X.b le_rfl
    have h4 : (X.h:ℝ) * (3/4) ^ X.b ≤ 1 := by nlinarith [q0 X.b]
    nlinarith [mul_le_mul_of_nonneg_left h4 D0.le]
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 20000 * X.h * X.D by positivity)
  have h5 := mul_pos D0 (q0 j)
  unfold sg Cj
  nlinarith

lemma sum_inv_sq (m : ℕ) : ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 := by
  have : ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 - 2 / (2 * (m:ℝ) + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have : 1 / ((m:ℝ) + 1) ^ 2 ≤ 2 / (2 * m + 1) - 2 / (2 * (m + 1) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      push_cast; linarith
  have : (0:ℝ) ≤ 2 / (2 * (m:ℝ) + 1) := by positivity
  linarith

lemma f_le (k : ℕ) : X.f k ≤ 1 := X.e_le_one (by simp only [Left.neg_nonpos_iff]; positivity)

lemma prod_f : X.e (-601) ≤ ∏ i ∈ range X.b, X.f i / 2 := by
  rw [prod_div_distrib, prod_const, card_range, le_div_iff₀ (by positivity)]
  have h1 : X.e (-600) ≤ ∏ i ∈ range X.b, X.f i := by
    unfold f e
    rw [← Real.exp_sum, ← mul_sum]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ X.l0)
    rw [sum_neg_distrib]
    have := sum_inv_sq X.b
    have e : ∑ i ∈ range X.b, 300 / ((i:ℝ) + 1) ^ 2 = 300 * ∑ i ∈ range X.b, 1 / ((i:ℝ) + 1) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e]; linarith
  refine le_trans ?_ h1
  have h2 : (2:ℝ) ^ X.b ≤ X.e 1 := by
    rw [X.e_one]
    exact (pow_le_pow_right₀ one_le_two X.dep.bh.le).trans X.two_h
  calc _ ≤ X.e (-601) * X.e 1 := mul_le_mul_of_nonneg_left h2 (X.e_pos _).le
    _ = X.e (-600) := by rw [← X.e_add]; norm_num

noncomputable def ch (k : ℕ) : ℝ := 1 / acap X.D k
lemma ch0 (k : ℕ) : 0 ≤ X.ch k := by unfold ch; positivity
lemma ch_mono {k k' : ℕ} (h : k ≤ k') : X.ch k ≤ X.ch k' := by
  have h1 : (0:ℝ) < acap X.D k' := by exact_mod_cast X.dep.one k'
  exact one_div_le_one_div_of_le h1 (by exact_mod_cast X.dep.anti k k' h)

noncomputable def bon (j : ℕ) : ℝ := if j < X.b then ∑ i ∈ Ico 0 X.b, X.ch i + X.ch X.b else 0

/-- Parameters of the search. -/
noncomputable def sp : Sp where
  b := X.b
  h := X.h
  f := X.f
  θ := X.e (-605)
  gs := X.e (-3)
  ω := X.e (-601)
  ρ k := X.e (-X.r k)
  ϑs := X.e (-(1221 + 1210 * X.h))
  ϑw := X.e (-1222)
  ch := X.ch
  bon := X.bon
  sz j k := X.e (-X.sg j k)
  hb := X.dep.bh
  f0 _ := X.e_pos _
  θ0 := X.e_pos _
  gs0 := X.e_pos _
  ω0 := X.e_pos _
  ρ0 _ := X.e_pos _
  ϑs0 := (X.e_pos _).le
  ϑw0 := (X.e_pos _).le
  ch0 := X.ch0
  bon0 j := by
    unfold bon; split_ifs
    · exact add_nonneg (sum_nonneg fun i _ => X.ch0 i) (X.ch0 _)
    · exact le_rfl
  sz0 _ _ := X.e_pos _
  hω j k hj hk := by
    have f1 : ∀ i, X.f i / 2 ≤ 1 := fun i => by linarith [X.f_le i]
    have f0 : ∀ i, 0 ≤ X.f i / 2 := fun i => by have := X.e_pos (-(300 / ((i:ℝ) + 1) ^ 2)); unfold f; linarith
    rcases Nat.lt_or_ge X.b k with h | h
    · have : k = j := by omega
      rw [this, Ico_self, prod_empty]; exact X.e_le_one (by norm_num)
    · refine X.prod_f.trans ?_
      refine prod_le_prod_of_subset_of_le_one₀ (fun i hi => ?_) (fun i _ => f0 i) fun i _ _ => f1 i
      have := mem_Ico.mp hi; exact mem_range.mpr (by omega)
  hθ := by
    have := X.const (c := 2) (by norm_num) (-605)
    rw [← X.e_add]; norm_num at this ⊢; exact this
  sz_weak j k hj hk := by
    rw [← X.e_add, X.sg_weak hj hk]; exact X.e_mono (by linarith)
  sz_strong j k hj hk := by
    rw [← X.e_add]; exact X.e_mono (by linarith [X.sg_strong hj hk])
  bonus j k hj hk := by
    rcases Nat.lt_or_ge j X.b with h | h
    · rw [max_eq_left h.le] at hk ⊢
      have h1 : ∑ i ∈ Ico j X.b, X.ch i ≤ ∑ i ∈ Ico 0 X.b, X.ch i :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) le_rfl) fun i _ _ => X.ch0 i
      have h2 := X.ch_mono hk
      have h3 := X.ch0 j
      rw [bon, if_pos h]; linarith
    · rw [max_eq_right h] at hk ⊢
      have : k = j := by omega
      rw [this, bon, if_neg (by omega)]; simp

end Cx
end FoxLi
