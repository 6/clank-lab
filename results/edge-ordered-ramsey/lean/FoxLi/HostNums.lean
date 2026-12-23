import FoxLi.Nums2

/-! The host exists for the explicit parameters. -/

namespace FoxLi
open Finset

namespace Cx
variable (X : Cx)

def TT : ℕ := 521 * (X.d + 1)

lemma TT_e : (X.TT : ℝ) = 521 * X.u := by unfold TT u; push_cast; ring

/-- `log N` is at most `n/8`. -/
lemma logN_le : Real.log X.n * (71500000 * X.u) ≤ X.n / 8 := by
  have n0 := X.n0
  set s := Real.sqrt X.n
  have s0 : 0 < s := Real.sqrt_pos.mpr n0
  have ss : s * s = X.n := Real.mul_self_sqrt n0.le
  have h1 : Real.log X.n ≤ 2 * s := by
    have := Real.log_le_sub_one_of_pos s0
    rw [← ss, Real.log_mul s0.ne' s0.ne']; linarith
  have hu := X.u_big
  have h2 : 2000000000 * X.u ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have h5 := X.u_pow 5 (by norm_num)
    have h3 : (10:ℝ) ^ 21 ≤ X.u ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 3)
    calc (2000000000 * X.u) ^ 2 = 4 * 10 ^ 18 * X.u ^ 2 := by ring
      _ ≤ X.u ^ 3 * X.u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = X.u ^ 5 := by ring
      _ ≤ _ := h5
  calc _ ≤ 2 * s * (71500000 * X.u) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ s * s / 8 := by nlinarith
    _ = _ := by rw [ss]

lemma NN_le : (X.NN : ℝ) ≤ Real.exp (X.n / 8) := by
  rw [X.NN_e]; exact Real.exp_le_exp.mpr X.logN_le

lemma T_le : (X.TT : ℝ) + 10 ≤ X.n / 8 := by
  rw [X.TT_e]; have := X.c_u 5000 (by norm_num); have := X.u_big; linarith

lemma cap_labels {l : ℝ} (hl : l = 1 / (X.n:ℝ) ^ 3) :
    ((X.n ^ 3 : ℕ) : ℝ) * (Real.log (2 ^ X.TT * (3 * (X.NN:ℝ) ^ 2)) / l) ≤ ((X.n ^ 7 : ℕ) : ℝ) := by
  have n0 := X.n0
  have NN0 : (0:ℝ) < X.NN := by rw [X.NN_e]; exact X.e_pos _
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h1 : Real.log (2 ^ X.TT * (3 * (X.NN:ℝ) ^ 2)) ≤ X.n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    have a : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log two_pos h2
    have b : Real.log 3 ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (2:ℝ)])
    have c : Real.log X.NN ≤ X.n / 8 := by
      have := Real.log_le_log NN0 X.NN_le
      rwa [Real.log_exp] at this
    have t := X.T_le
    have t0 : (0:ℝ) ≤ X.TT := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left a t0
    push_cast; linarith
  have eq : ((X.n ^ 3 : ℕ) : ℝ) * (Real.log (2 ^ X.TT * (3 * (X.NN:ℝ) ^ 2)) / l)
      = (X.n:ℝ) ^ 6 * Real.log (2 ^ X.TT * (3 * (X.NN:ℝ) ^ 2)) := by
    rw [hl]; push_cast; field_simp
  rw [eq]; push_cast
  calc _ ≤ (X.n:ℝ) ^ 6 * X.n := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma W_big : (X.n:ℝ) ^ 7 ≤ X.Wd := by
  rw [X.Wd_e, ← X.e_nat]; exact X.e_mono (by push_cast; linarith [X.u_big])

lemma W1 : (10:ℝ) ^ 80 ≤ X.Wd :=
  X.n_big.trans ((le_self_pow₀ X.n1 (by norm_num)).trans X.W_big)

lemma NW : (X.NN:ℝ) = (X.Wd:ℝ) ^ 13 := by
  rw [X.NN_e, X.Wd_e, X.e_pow]; congr 1; push_cast; ring

lemma n_exp : (X.n:ℝ) ≤ Real.exp X.n := by linarith [Real.add_one_le_exp (X.n:ℝ)]

/-- Number of nodes and bins. -/
lemma nodes_le : (∑ t ∈ range X.TT, (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ t) * ((X.n ^ 3 : ℕ):ℝ)
    ≤ Real.exp X.Wd := by
  have n1 := X.n1
  have n0 := X.n0
  have q : (1:ℝ) ≤ ((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ) := by
    push_cast; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (one_le_pow₀ n1)
  have T := X.T_le
  have t0 : (0:ℝ) ≤ X.TT := Nat.cast_nonneg _
  have h1 : ∑ t ∈ range X.TT, (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ t
      ≤ X.TT * (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ X.TT := by
    refine (sum_le_sum fun t ht => pow_le_pow_right₀ q (mem_range.mp ht).le).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ X.TT ≤ Real.exp (34 * (X.n:ℝ) ^ 2) := by
    have : ((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ) = (X.n:ℝ) ^ 34 := by push_cast; ring
    rw [this, ← pow_mul]
    refine (pow_le_pow_left₀ n0.le X.n_exp _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast; nlinarith
  have h3 : ((X.n ^ 3 : ℕ):ℝ) ≤ Real.exp (3 * X.n) := by
    push_cast
    refine (pow_le_pow_left₀ n0.le X.n_exp 3).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (X.TT:ℝ) ≤ Real.exp X.n := le_trans (by linarith) X.n_exp
  calc _ ≤ Real.exp X.n * Real.exp (34 * (X.n:ℝ) ^ 2) * Real.exp (3 * X.n) := by
        refine mul_le_mul (h1.trans (mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le)) h3
          (by positivity) (by positivity)
    _ = Real.exp (X.n + 34 * (X.n:ℝ) ^ 2 + 3 * X.n) := by simp only [Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr (le_trans ?_ X.W_big)
        have p1 : (X.n:ℝ) ≤ (X.n:ℝ) ^ 2 := le_self_pow₀ n1 (by norm_num)
        have p2 : (X.n:ℝ) ^ 7 = (X.n:ℝ) ^ 5 * (X.n:ℝ) ^ 2 := by rw [← pow_add]
        have p3 : (38:ℝ) ≤ (X.n:ℝ) ^ 5 :=
          le_trans (le_trans (by norm_num) X.n_big) (le_self_pow₀ n1 (by norm_num))
        rw [p2]; nlinarith [sq_nonneg (X.n:ℝ)]

lemma tests_le : 3 * ((2:ℝ) ^ X.NN * 2 ^ X.NN * 2 ^ (2 * X.Wd ^ 2) * (2 ^ X.NN) ^ (2 * X.Wd ^ 2)
      * ((((X.Wd ^ 3 : ℕ):ℝ) + 1) ^ (2 * X.Wd ^ 2)) ^ X.NN)
    ≤ Real.exp (2 + (X.NN + X.NN + 2 * (X.Wd:ℝ) ^ 2 + X.NN * (2 * (X.Wd:ℝ) ^ 2)
        + (X.Wd:ℝ) ^ 3 * (2 * (X.Wd:ℝ) ^ 2) * X.NN)) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have two : ∀ k : ℕ, (2:ℝ) ^ k ≤ Real.exp k := fun k => by
    refine (pow_le_pow_left₀ zero_le_two h2 k).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_one]
  have a1 := two X.NN
  have a2 : (2:ℝ) ^ (2 * X.Wd ^ 2) ≤ Real.exp (2 * (X.Wd:ℝ) ^ 2) := by
    refine (two _).trans (le_of_eq ?_); push_cast; rfl
  have a3 : ((2:ℝ) ^ X.NN) ^ (2 * X.Wd ^ 2) ≤ Real.exp (X.NN * (2 * (X.Wd:ℝ) ^ 2)) := by
    rw [← pow_mul]; refine (two _).trans (le_of_eq ?_); push_cast; rfl
  have a4 : ((((X.Wd ^ 3 : ℕ):ℝ) + 1) ^ (2 * X.Wd ^ 2)) ^ X.NN
      ≤ Real.exp ((X.Wd:ℝ) ^ 3 * (2 * (X.Wd:ℝ) ^ 2) * X.NN) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [Real.exp_add]
  refine mul_le_mul h3 ?_ (by positivity) (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul a1 a1 (by positivity) (Real.exp_pos _).le) a2
    (by positivity) (by positivity)) a3 (by positivity) (by positivity)) a4 (by positivity)
    (by positivity)

lemma tests_exp : 4 * (1 / (32 * (X.Wd:ℝ) ^ 6)) ^ 2 * (2 * (X.Wd:ℝ) ^ 2) ^ 2 * ((X.n ^ 7 : ℕ):ℝ)
      * (X.NN:ℝ) ^ 2 - 1 / (32 * (X.Wd:ℝ) ^ 6) * X.de ≤ -((X.Wd:ℝ) ^ 19 / 64) := by
  have W0 : (0:ℝ) < X.Wd := lt_of_lt_of_le (by norm_num) X.W1
  have de : X.de = (X.Wd:ℝ) ^ 25 := by
    rw [X.Wd_e, X.e_pow]; unfold de; congr 1; push_cast; ring
  have P : ((X.n ^ 7 : ℕ):ℝ) ≤ X.Wd := by push_cast; exact X.W_big
  rw [de, X.NW]
  have e1 : 4 * (1 / (32 * (X.Wd:ℝ) ^ 6)) ^ 2 * (2 * (X.Wd:ℝ) ^ 2) ^ 2 * ((X.n ^ 7 : ℕ):ℝ)
      * ((X.Wd:ℝ) ^ 13) ^ 2 = (X.Wd:ℝ) ^ 18 / 64 * ((X.n ^ 7 : ℕ):ℝ) := by
    field_simp; ring
  have e2 : 1 / (32 * (X.Wd:ℝ) ^ 6) * (X.Wd:ℝ) ^ 25 = (X.Wd:ℝ) ^ 19 / 32 := by
    field_simp
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left P (show 0 ≤ (X.Wd:ℝ) ^ 18 / 64 by positivity)
  have e3 : (X.Wd:ℝ) ^ 18 / 64 * X.Wd = (X.Wd:ℝ) ^ 19 / 64 := by ring
  linarith

lemma count_ok : (∑ t ∈ range X.TT, (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ t)
      * ((X.n ^ 3 : ℕ):ℝ) *
      (3 * ((2:ℝ) ^ X.NN * 2 ^ X.NN * 2 ^ (2 * X.Wd ^ 2) * (2 ^ X.NN) ^ (2 * X.Wd ^ 2)
      * ((((X.Wd ^ 3 : ℕ):ℝ) + 1) ^ (2 * X.Wd ^ 2)) ^ X.NN))
    * Real.exp (4 * (1 / (32 * (X.Wd:ℝ) ^ 6)) ^ 2 * (2 * (X.Wd:ℝ) ^ 2) ^ 2 * ((X.n ^ 7 : ℕ):ℝ)
      * (X.NN:ℝ) ^ 2 - 1 / (32 * (X.Wd:ℝ) ^ 6) * X.de) < 1 := by
  have p := Real.exp_pos
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul X.nodes_le X.tests_le (by positivity) (p _).le)
    (Real.exp_le_exp.mpr X.tests_exp) (p _).le (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff, X.NW]
  have hW := X.W1
  set W : ℝ := (X.Wd : ℝ)
  have W1 : 1 ≤ W := le_trans (by norm_num) hW
  have W18 : 0 < W ^ 18 := by positivity
  have up : ∀ k ≤ 18, W ^ k ≤ W ^ 18 := fun k hk => pow_le_pow_right₀ W1 hk
  have u0 := up 0 (by norm_num); have u1 := up 1 (by norm_num); have u2 := up 2 (by norm_num)
  have u13 := up 13 (by norm_num); have u15 := up 15 (by norm_num)
  rw [pow_zero] at u0; rw [pow_one] at u1
  have e1 : W ^ 13 * (2 * W ^ 2) = 2 * W ^ 15 := by ring
  have e2 : W ^ 3 * (2 * W ^ 2) * W ^ 13 = 2 * W ^ 18 := by ring
  have e3 : W ^ 19 = W * W ^ 18 := by ring
  rw [e1, e2, e3]
  have : 1000 * W ^ 18 ≤ W * W ^ 18 :=
    mul_le_mul_of_nonneg_right (le_trans (by norm_num) hW) W18.le
  linarith

lemma fail_ok (m : ℕ) (hm : m < X.TT) :
    (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ m * ((X.n ^ 3 : ℕ):ℝ)
      * (2 ^ (X.n ^ 31) * (3 * Real.exp (-(X.n:ℝ) ^ 2) ^ X.a0)) < 1 / 2 := by
  have n0 := X.n0
  have n1 := X.n1
  have nb := X.n_big
  have T := X.T_le
  have nex := X.n_exp
  have a0big : (X.n:ℝ) ^ 40 ≤ X.a0 := by
    rw [X.a0_e, ← X.e_nat]; exact X.e_mono (by push_cast; linarith [X.u_big])
  have hm' : (m:ℝ) ≤ X.n := by
    have : (m:ℝ) ≤ X.TT := by exact_mod_cast hm.le
    linarith
  have b1 : (((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ)) ^ m ≤ Real.exp (34 * (X.n:ℝ) ^ 2) := by
    have : ((X.n ^ 3 : ℕ):ℝ) * ((X.n ^ 31 : ℕ):ℝ) = (X.n:ℝ) ^ 34 := by push_cast; ring
    rw [this, ← pow_mul]
    refine (pow_le_pow_left₀ n0.le nex _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast; nlinarith
  have b2 : ((X.n ^ 3 : ℕ) : ℝ) ≤ Real.exp (3 * X.n) := by
    push_cast
    refine (pow_le_pow_left₀ n0.le nex 3).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; norm_num
  have b3 : (2:ℝ) ^ (X.n ^ 31) ≤ Real.exp ((X.n:ℝ) ^ 31) := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ zero_le_two h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
  have b4 : Real.exp (-(X.n:ℝ) ^ 2) ^ X.a0 ≤ Real.exp (-(X.n:ℝ) ^ 40) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have : (1:ℝ) ≤ (X.n:ℝ) ^ 2 := one_le_pow₀ n1
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) X.a0)]
  have b5 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have p := Real.exp_pos
  calc _ ≤ Real.exp (34 * (X.n:ℝ) ^ 2) * Real.exp (3 * X.n) *
        (Real.exp ((X.n:ℝ) ^ 31) * (Real.exp 2 * Real.exp (-(X.n:ℝ) ^ 40))) := by gcongr
    _ = Real.exp (34 * (X.n:ℝ) ^ 2 + 3 * X.n + ((X.n:ℝ) ^ 31 + (2 + -(X.n:ℝ) ^ 40))) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (-1) := by
        refine Real.exp_le_exp.mpr ?_
        have p1 : (X.n:ℝ) ^ 2 ≤ (X.n:ℝ) ^ 31 := pow_le_pow_right₀ n1 (by norm_num)
        have p2 : (X.n:ℝ) ≤ (X.n:ℝ) ^ 31 := le_self_pow₀ n1 (by norm_num)
        have p3 : (1:ℝ) ≤ (X.n:ℝ) ^ 31 := one_le_pow₀ n1
        have p4 : (X.n:ℝ) ^ 40 = (X.n:ℝ) ^ 9 * (X.n:ℝ) ^ 31 := by rw [← pow_add]
        have p5 : (100:ℝ) ≤ (X.n:ℝ) ^ 9 :=
          le_trans (le_trans (by norm_num) nb) (le_self_pow₀ n1 (by norm_num))
        rw [p4]; nlinarith
    _ < 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt two_pos (by linarith [Real.exp_one_gt_d9])

theorem host_exists : Nonempty (Host (Fin X.NN) (X.n ^ 3) (X.n ^ 31) X.TT (X.n ^ 7) (X.n ^ 26) X.a0
    (X.n ^ 17) (2 * X.Wd ^ 2) (X.Wd ^ 3) (X.e (-3)) X.de X.et X.ka) := by
  have n0 := X.n0
  have n1 := X.n1
  have nb := X.n_big
  have nn : 0 < X.n := by exact_mod_cast n0
  haveI : NeZero (X.n ^ 17) := ⟨(pow_pos nn 17).ne'⟩
  have TT0 : (0:ℝ) ≤ X.TT := Nat.cast_nonneg _
  have T2 : 4 * (X.TT:ℝ) ^ 2 ≤ X.n := by
    rw [X.TT_e]; have h := X.u_pow 3 (by norm_num); have := X.u_big; nlinarith [sq_nonneg X.u]
  have NN0 : (0:ℝ) < X.NN := by rw [X.NN_e]; exact X.e_pos _
  have l3 : (0:ℝ) < 1 / (X.n:ℝ) ^ 3 := by positivity
  have n3 : (X.n:ℝ) ≤ (X.n:ℝ) ^ 3 := le_self_pow₀ n1 (by norm_num)
  have W1 : (1:ℝ) ≤ X.Wd := le_trans (by norm_num) X.W1
  have W0 : (0:ℝ) < X.Wd := lt_of_lt_of_le one_pos W1
  set l : ℝ := 1 / (X.n:ℝ) ^ 3 with hl
  have lT : l * (X.TT:ℝ) ^ 2 * 4 ≤ 1 := by
    rw [hl, one_div, mul_assoc, inv_mul_le_iff₀ (by positivity)]; linarith
  have lT1 : 2 * (X.TT:ℝ) * l ≤ 1 := by
    have h1 : 2 * (X.TT:ℝ) ≤ (X.n:ℝ) ^ 3 := by linarith [X.T_le]
    rw [hl, mul_one_div]; exact div_le_one_of_le₀ h1 (by positivity)
  have cardF : (Fintype.card (Fin X.NN)) = X.NN := Fintype.card_fin _
  refine exists_host (L := X.n ^ 3) (M := X.n ^ 31) (S := X.n ^ 17) (by ring) X.TT
    (l := l) (r := Real.exp (-(X.n:ℝ) ^ 2)) (K := 3 * (X.NN:ℝ) ^ 2)
    (H := 2 * (X.Wd:ℝ) ^ 2) (lam := 1 / (32 * (X.Wd:ℝ) ^ 6))
    (fun j => min (2 * j * l) (2 * X.TT * l)) (X.e_pos _).le (fun j => ?_) l3 (fun j hj => ?_)
    (Real.exp_pos _) ?_ ?_ ?_ X.fail_ok (by positivity) ?_ (pow_pos nn 7) (X.cap_labels hl)
    (X.e_pos _).le (X.e_pos _).le ?_ ?_
    (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos W0 6))) ?_ ?_
  · exact le_min (by positivity) (by positivity)
  · -- the recursion for the exponents
    have hj' : (j:ℝ) + 1 ≤ X.TT := by exact_mod_cast hj
    have h1 : min (2 * (j:ℝ) * l) (2 * X.TT * l) = 2 * j * l :=
      min_eq_left (by nlinarith)
    have h2 : min (2 * ((j + 1 : ℕ):ℝ) * l) (2 * X.TT * l) = 2 * (j + 1) * l := by
      push_cast; exact min_eq_left (by nlinarith)
    rw [h1, h2]
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have y0 : 0 ≤ 2 * (j:ℝ) * l := by positivity
    have sq : (2 * (j:ℝ) * l) ^ 2 ≤ l := by
      have : (j:ℝ) ^ 2 ≤ (X.TT:ℝ) ^ 2 := pow_le_pow_left₀ j0 (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos l3 l3).le, mul_le_mul_of_nonneg_left lT l3.le]
    have y1 : 2 * (j:ℝ) * l ≤ 1 := by nlinarith
    have := exp_quad (z := 2 * (j:ℝ) * l) (by rw [abs_of_nonneg y0]; exact y1)
    linarith
  · exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (X.n:ℝ); linarith)
  · rw [cardF, neg_eq_neg_one_mul, neg_one_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    refine X.NN_le.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  · -- sampling
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have e3 : X.e (-3) = 1 / (X.n:ℝ) ^ 3 := by rw [X.e_neg, ← X.e_nat]; norm_num
    rw [e3]
    have : ((X.n ^ 26 : ℕ) : ℝ) * -((1 / (X.n:ℝ) ^ 3) ^ 2 / (2 * ((X.n ^ 17 : ℕ) : ℝ)))
        = -((X.n:ℝ) ^ 3 / 2) := by
      push_cast; field_simp
    rw [this]; push_cast
    have : 4 * (X.n:ℝ) ^ 2 ≤ (X.n:ℝ) ^ 3 := by
      have h4 : (4:ℝ) ≤ X.n := le_trans (by norm_num) nb
      nlinarith [sq_nonneg (X.n:ℝ)]
    linarith
  · -- start
    rw [cardF, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [min_self]
    exact (Real.exp_le_exp.mpr lT1).trans (by linarith [Real.exp_one_lt_d9])
  · nlinarith
  · -- the bound on the tests
    have : ((2 * X.Wd ^ 2 : ℕ) : ℝ) * (X.et * (X.ka * ((X.Wd ^ 3 : ℕ) : ℝ))) = 2 * (X.Wd:ℝ) ^ 2 := by
      push_cast
      have : X.et * (X.ka * (X.Wd:ℝ) ^ 3) = 1 := by
        rw [X.Wd_e, X.e_pow]; unfold et ka; rw [← X.e_add, ← X.e_add, ← X.e_zero]
        congr 1; push_cast; ring
      rw [this, mul_one]
    exact this.le
  · push_cast
    rw [show 2 * (1 / (32 * (X.Wd:ℝ) ^ 6)) * (2 * (X.Wd:ℝ) ^ 2) * (X.n:ℝ) ^ 7
      = (X.n:ℝ) ^ 7 / (8 * (X.Wd:ℝ) ^ 4) by field_simp; ring]
    refine div_le_one_of_le₀ (X.W_big.trans ?_)
      (mul_nonneg (by norm_num) (pow_pos W0 4).le)
    have := le_self_pow₀ W1 (show 4 ≠ 0 by norm_num); linarith
  · rw [cardF]; exact X.count_ok

end Cx
end FoxLi
