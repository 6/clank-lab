import FoxLi.Params
import FoxLi.Build

/-! The numerical inequalities of the embedding for the explicit parameters. -/

namespace FoxLi
open Finset

namespace Cx
variable (X : Cx)

noncomputable def u : ℝ := X.d + 1

lemma Du : (X.D : ℝ) = 8 * X.u := by rw [X.hD, u]; push_cast; ring
lemma u_big : (10:ℝ) ^ 7 ≤ X.u := by have := X.D8'; rw [X.Du] at this; linarith
lemma u1 : (1:ℝ) ≤ X.u := le_trans (by norm_num) X.u_big

lemma h_le_u : (X.h:ℝ) ≤ X.u / 8 := by
  have h1 := X.hleD; have h2 := X.h64; rw [X.Du] at h1; nlinarith

/-- Capacities at the deep levels are small. -/
lemma ha_deep {k : ℕ} (hk : X.b ≤ k) : (X.h:ℝ) * acap X.D k ≤ X.u / 4 := by
  have h1 := X.dep.high' k
  have h2 := X.dep.bdeep k hk
  have h3 := X.hleD
  have h4 := X.h64
  have D0 := X.D0
  have h5 : (X.h:ℝ) ^ 2 * acap X.D k ≤ 2 * X.D := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (X.h:ℝ))
    have := mul_le_mul_of_nonneg_left h2 D0.le
    nlinarith
  rw [X.Du] at h5
  have h6 : (0:ℝ) ≤ X.h * acap X.D k := by positivity
  nlinarith

lemma a1' (k : ℕ) : (1:ℝ) ≤ acap X.D k := by exact_mod_cast X.dep.one k
lemma aD (k : ℕ) : (acap X.D k : ℝ) ≤ 8 * X.u := by
  rw [← X.Du]; exact_mod_cast X.dep.top k

noncomputable def tk (k : ℕ) : ℕ := acap X.D k / X.h

lemma t_le (k : ℕ) : (X.h:ℝ) * X.tk k ≤ acap X.D k := by
  exact_mod_cast Nat.mul_div_le (acap X.D k) X.h

lemma t_ge (k : ℕ) : (acap X.D k : ℝ) / X.h ≤ X.tk k + 1 := by
  have h4 := X.h64
  rw [div_le_iff₀ (by linarith)]
  have h0 : 0 < X.h := by have := X.dep.h64; omega
  have := (Nat.lt_mul_div_succ (acap X.D k) h0).le
  have h2 : (acap X.D k : ℝ) ≤ X.h * ((acap X.D k / X.h : ℕ) + 1) := by exact_mod_cast this
  unfold tk; linarith

lemma q_shallow {k : ℕ} (hk : k < X.b) : qk X.sp k ≤ X.e 1223 := by
  have : qk X.sp k = 2 * X.e 1222 := by
    rw [qk, if_pos (show k < X.sp.b from hk)]
    show 2 / X.e (-1222) = _
    rw [X.e_neg]; field_simp
  rw [this]
  have := X.const (c := 2) (by norm_num) 1222
  norm_num at this ⊢; exact this

lemma q_deep {k : ℕ} (hk : X.b ≤ k) : qk X.sp k ≤ X.e (1230 * X.h) := by
  have : qk X.sp k = 2 * X.e (1221 + 1210 * X.h) := by
    rw [qk, if_neg (show ¬ k < X.sp.b from not_lt.mpr hk)]
    show 2 / X.e (-(1221 + 1210 * X.h)) = _
    rw [X.e_neg]; field_simp
  rw [this]
  exact (X.const (by norm_num) _).trans (X.e_mono (by linarith [X.h64]))

lemma q0' (k : ℕ) : 0 ≤ qk X.sp k := by
  unfold qk; split_ifs
  · exact div_nonneg zero_le_two (X.e_pos _).le
  · exact div_nonneg zero_le_two (X.e_pos _).le

lemma J_shallow {k : ℕ} (hk : k < X.b) : Jk X.sp k = X.e (1210 * X.h - 1) := by
  rw [Jk, if_pos (show k < X.sp.b from hk)]
  show X.e (-1222) / X.e (-(1221 + 1210 * X.h)) = _
  rw [← X.e_sub]; congr 1; ring

lemma J_deep {k : ℕ} (hk : X.b ≤ k) : Jk X.sp k = 1 := by
  rw [Jk, if_neg (show ¬ k < X.sp.b from not_lt.mpr hk)]

lemma J0' (k : ℕ) : 0 ≤ Jk X.sp k := by
  rcases Nat.lt_or_ge k X.b with h | h
  · rw [X.J_shallow h]; exact (X.e_pos _).le
  · rw [X.J_deep h]; exact zero_le_one

lemma Jt_shallow {k : ℕ} (hk : k < X.b) : Jk X.sp k ^ X.tk k ≤ X.e (1210 * acap X.D k) := by
  rw [X.J_shallow hk, X.e_pow]
  refine X.e_mono ?_
  have := X.t_le k
  have h2 : (0:ℝ) ≤ X.tk k := Nat.cast_nonneg _
  nlinarith

lemma Jt_le (k : ℕ) : Jk X.sp k ^ X.tk k ≤ X.e (9680 * X.u) := by
  have hu := X.u1
  rcases Nat.lt_or_ge k X.b with h | h
  · exact (X.Jt_shallow h).trans (X.e_mono (by linarith [X.aD k]))
  · rw [X.J_deep h, one_pow]; exact X.one_le_e (by linarith)

noncomputable def Xk (k : ℕ) : ℝ := qk X.sp k ^ acap X.D k * Jk X.sp k ^ X.tk k * 2

lemma Xk0 (k : ℕ) : 0 ≤ X.Xk k :=
  mul_nonneg (mul_nonneg (pow_nonneg (X.q0' k) _) (pow_nonneg (X.J0' k) _)) zero_le_two

lemma X_shallow {k : ℕ} (hk : k < X.b) : X.Xk k ≤ X.e (2434 * acap X.D k) := by
  have h1 := pow_le_pow_left₀ (X.q0' k) (X.q_shallow hk) (acap X.D k)
  rw [X.e_pow] at h1
  have h2 := mul_le_mul h1 (X.Jt_shallow hk) (pow_nonneg (X.J0' k) _) (X.e_pos _).le
  rw [← X.e_add] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_two (α := ℝ))
  refine h3.trans ?_
  rw [mul_comm]
  exact (X.const (by norm_num) _).trans (X.e_mono (by linarith [X.a1' k]))

lemma X_deep {k : ℕ} (hk : X.b ≤ k) : X.Xk k ≤ X.e (1231 * (X.h * acap X.D k)) := by
  have h1 := pow_le_pow_left₀ (X.q0' k) (X.q_deep hk) (acap X.D k)
  rw [X.e_pow] at h1
  unfold Xk
  rw [X.J_deep hk, one_pow, mul_one, mul_comm]
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ((X.const (by norm_num) _).trans
    (X.e_mono ?_))
  have := X.a1' k; have := X.h64; nlinarith

lemma X_le (k : ℕ) : X.Xk k ≤ X.e (19472 * X.u) := by
  have hu := X.u1
  rcases Nat.lt_or_ge k X.b with h | h
  · exact (X.X_shallow h).trans (X.e_mono (by linarith [X.aD k]))
  · exact (X.X_deep h).trans (X.e_mono (by linarith [X.ha_deep h]))

noncomputable def lamk (k : ℕ) : ℝ := X.h / acap X.D k * X.e (150 / ((k:ℝ) + 1) ^ 2)
noncomputable def Wkk (k : ℕ) : ℝ := X.e (2500 * X.h) * X.Xk k ^ 2 * X.e 8

lemma lam0 (k : ℕ) : 0 ≤ X.lamk k := mul_nonneg (by positivity) (X.e_pos _).le
lemma Wk0 (k : ℕ) : 0 ≤ X.Wkk k :=
  mul_nonneg (mul_nonneg (X.e_pos _).le (sq_nonneg _)) (X.e_pos _).le

lemma Rm_eq : ((5 * (X.d + 1) + 8 * (X.d + 1) : ℕ) : ℝ) = 13 * X.u := by unfold u; push_cast; ring

lemma u_pow (k : ℕ) (hk : k ≤ 1000) : X.u ^ k ≤ X.n := by
  refine le_trans (pow_le_pow_left₀ (by linarith [X.u1]) ?_ k) (X.Dn k hk)
  rw [X.Du]; linarith [X.u1]

lemma c_u (c : ℝ) (hc : c ≤ 10 ^ 7) : c * X.u ≤ X.n := by
  have h1 := X.u_pow 2 (by norm_num); have h2 := X.u_big; have h3 := X.u1
  nlinarith

/-- `h^5` is at most the square root of `1 / f k` at the shallow depths. -/
lemma h5_le {k : ℕ} (hk : k < X.b) : (X.h:ℝ) ^ 5 ≤ X.e (150 / ((k:ℝ) + 1) ^ 2) := by
  have h0 : (0:ℝ) < X.h := by linarith [X.h64]
  rw [← Real.exp_log (pow_pos h0 5), Real.log_pow]
  exact Real.exp_le_exp.mpr (by have := dep_log X.dep X.hn k hk; push_cast; exact this)

lemma f_eq (k : ℕ) : X.f k * X.e (150 / ((k:ℝ) + 1) ^ 2) * X.e (150 / ((k:ℝ) + 1) ^ 2) = 1 := by
  unfold f
  rw [← X.e_add, ← X.e_add, ← X.e_zero]; congr 1; ring

lemma a_shallow {k : ℕ} (hk : k < X.b) : 8 * X.u ≤ X.h ^ 2 * acap X.D k := by
  have h1 := X.dep.low k; have h2 := X.dep.shallow k hk
  rw [X.Du] at h1
  have hu := X.u1
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (X.h:ℝ))
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * X.u by linarith)
  linarith

/-- The losses of the shallow parts multiply up. -/
lemma prod_loss (r : ℕ) (kf : Fin r → ℕ) (T : Finset (Fin r)) (hT : ∀ i ∈ T, kf i < X.b)
    (h : 5 * (X.d + 1) ≤ ∑ i ∈ T, acap X.D (kf i) + X.d) :
    X.e 2 ≤ ∏ i ∈ T, (1 + X.lamk (kf i) * (X.tk (kf i) + 1)) := by
  have h0 : (0:ℝ) < X.h := by linarith [X.h64]
  have hu := X.u1
  have h1 : 4 * X.u ≤ ∑ i ∈ T, (acap X.D (kf i) : ℝ) := by
    have : (5 * ((X.d:ℝ) + 1)) ≤ ∑ i ∈ T, (acap X.D (kf i) : ℝ) + X.d := by exact_mod_cast h
    unfold u; linarith
  have h2 : X.e (∑ i ∈ T, 150 / ((kf i : ℝ) + 1) ^ 2)
      ≤ ∏ i ∈ T, (1 + X.lamk (kf i) * (X.tk (kf i) + 1)) := by
    unfold e; rw [mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    have a0 := X.a1' (kf i)
    have h3 : 1 ≤ X.h / acap X.D (kf i) * ((X.tk (kf i) : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left (X.t_ge (kf i))
        (show (0:ℝ) ≤ X.h / acap X.D (kf i) by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 := X.e_pos (150 / ((kf i : ℝ) + 1) ^ 2)
    have : X.lamk (kf i) * (X.tk (kf i) + 1)
        = X.h / acap X.D (kf i) * ((X.tk (kf i) : ℝ) + 1) * X.e (150 / ((kf i : ℝ) + 1) ^ 2) := by
      unfold lamk; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h3 h4.le
    unfold e at this h4 ⊢; linarith
  refine le_trans (X.e_mono ?_) h2
  have h3 : ∀ i ∈ T, (acap X.D (kf i) : ℝ) / (2 * X.u) ≤ 150 / ((kf i : ℝ) + 1) ^ 2 := by
    intro i hi
    have a := X.dep.high (kf i) ((hT i hi).trans X.dep.bh)
    have s := sq_pow_le (kf i)
    rw [X.Du] at a
    have p : (0:ℝ) < ((kf i : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by linarith) p]
    have h5 := mul_le_mul_of_nonneg_right a p.le
    have h6 := mul_le_mul_of_nonneg_left s (show 0 ≤ 16 * X.u by linarith)
    nlinarith
  refine le_trans ?_ (sum_le_sum h3)
  rw [← sum_div, le_div_iff₀ (by linarith)]
  linarith

end Cx
end FoxLi
