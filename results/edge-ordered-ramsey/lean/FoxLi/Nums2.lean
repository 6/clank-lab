import FoxLi.NumsProof

/-! The structure `Nums` for the explicit parameters. -/

namespace FoxLi
open Finset

namespace Cx
variable (X : Cx)

/-- Number of vertices of the host, and the other large integers. -/
def NN : ℕ := X.n ^ (71500000 * (X.d + 1))
def Wd : ℕ := X.n ^ (5500000 * (X.d + 1))
def a0 : ℕ := X.n ^ (68850000 * (X.d + 1))

lemma NN_e : (X.NN : ℝ) = X.e (71500000 * X.u) := by
  unfold NN u; push_cast; rw [← X.e_nat]; push_cast; ring_nf
lemma Wd_e : (X.Wd : ℝ) = X.e (5500000 * X.u) := by
  unfold Wd u; push_cast; rw [← X.e_nat]; push_cast; ring_nf
lemma a0_e : (X.a0 : ℝ) = X.e (68850000 * X.u) := by
  unfold a0 u; push_cast; rw [← X.e_nat]; push_cast; ring_nf

noncomputable def al : ℝ := X.e (-(68820000 * X.u))
noncomputable def de : ℝ := X.e (137500000 * X.u)
noncomputable def et : ℝ := X.e (-(5500000 * X.u))
noncomputable def ka : ℝ := X.e (-(11000000 * X.u))

lemma add_le {a b x : ℝ} (ha : a ≤ X.e x) (hb : b ≤ X.e x) : a + b ≤ X.e (x + 1) := by
  have := X.const (c := 2) (by norm_num) x; linarith

lemma mul_e {a b x y : ℝ} (ha : a ≤ X.e x) (hb : b ≤ X.e y) (b0 : 0 ≤ b) : a * b ≤ X.e (x + y) := by
  rw [X.e_add]; exact mul_le_mul ha hb b0 (X.e_pos _).le

lemma small (k : ℕ) (hk : k ≤ 80) : X.e (-1) ≤ 1 / 10 ^ k := by
  rw [X.e_neg, X.e_one]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ X.n_big)
  exact pow_le_pow_right₀ (by norm_num) hk

lemma loss_le : loss X.NN X.al (X.n ^ 7 : ℕ) X.de X.et X.ka (2 * X.Wd ^ 2)
    ≤ X.e (-(100000 * X.u)) := by
  have hu := X.u_big
  have P : (((X.n ^ 7 : ℕ) : ℝ)) = X.e 7 := by push_cast; rw [← X.e_nat]; norm_num
  have P1 : ((X.n ^ 7 : ℕ) : ℝ) + 1 ≤ X.e 8 := by
    rw [P]; have := X.add_le (le_refl (X.e 7)) (X.one_le_e (show (0:ℝ) ≤ 7 by norm_num))
    norm_num at this; exact this
  have P0 : (0:ℝ) ≤ ((X.n ^ 7 : ℕ) : ℝ) + 1 := by positivity
  unfold loss
  have t1 : X.al * (X.al * ((X.n ^ 7 : ℕ) : ℝ)) * (X.et * (X.NN:ℝ) ^ 2) = X.e (7 - 140000 * X.u) := by
    rw [P, X.NN_e, X.e_pow]; unfold al et; simp only [← X.e_add]; congr 1; push_cast; ring
  have t2 : (X.NN : ℝ) * X.al * (((2 * X.Wd ^ 2 : ℕ) : ℝ) * X.et * X.ka) = 2 * X.e (-(2820000 * X.u)) := by
    push_cast
    rw [X.NN_e, X.Wd_e, X.e_pow]; unfold al et ka
    have : ∀ a b c d f : ℝ, a * b * (2 * c * d * f) = 2 * (a * b * c * d * f) := fun a b c d f => by ring
    rw [this]; simp only [← X.e_add]; congr 2; push_cast; ring
  have t3 : X.al * X.al * X.de = X.e (-(140000 * X.u)) := by
    unfold al de; simp only [← X.e_add]; congr 1; ring
  rw [t1, t2, t3]
  have s1 := X.mul_e P1 (le_refl (X.e (7 - 140000 * X.u))) (X.e_pos _).le
  have s2 := X.mul_e P1 (X.const (c := 2) (by norm_num) (-(2820000 * X.u)))
    (mul_nonneg zero_le_two (X.e_pos _).le)
  have m1 := s1.trans (X.e_mono (show 8 + (7 - 140000 * X.u) ≤ -(100000 * X.u) - 2 by linarith))
  have m2 := s2.trans (X.e_mono (show 8 + (-(2820000 * X.u) + 1) ≤ -(100000 * X.u) - 2 by linarith))
  have m3 := X.e_mono (show -(140000 * X.u) ≤ -(100000 * X.u) - 1 by linarith)
  have a1 := X.add_le m1 m2
  have a2 := X.add_le (a1.trans (X.e_mono (show _ ≤ -(100000 * X.u) - 1 by linarith))) m3
  exact a2.trans (X.e_mono (by linarith))

set_option maxHeartbeats 4000000 in
theorem nums : Nums X.sp (acap X.D) X.tk X.lamk X.Wkk X.n X.d
    (5 * (X.d + 1) + 8 * (X.d + 1)) (5 * (X.d + 1) + 8 * (X.d + 1)) (5 * (X.d + 1))
    X.NN (2 * X.Wd ^ 2) (X.Wd ^ 3) (X.n ^ 7 : ℕ) X.de X.et X.ka X.a0 (X.e (-12)) X.al
    (X.e (2500 * X.h)) (X.e (-8)) (X.e (-3)) (X.e (-2)) (1 / (32 * X.n)) (X.e 160)
    (1 / (26 * X.u)) (X.e (40000 * X.u)) := by
  have hu := X.u_big
  have hu1 := X.u1
  have hh := X.h64
  have hhu := X.h_le_u
  have n0 := X.n0
  have n1 := X.n1
  have nb := X.n_big
  have h0 : (0:ℝ) < X.h := by linarith
  have Rm := X.Rm_eq
  have P : (((X.n ^ 7 : ℕ) : ℝ)) = X.e 7 := by push_cast; rw [← X.e_nat]; norm_num
  have Rn : 13 * X.u + 2 ≤ X.n := by have := X.c_u 15 (by norm_num); linarith
  have sm := X.small
  have e3 : X.e (-3) = X.e (-1) ^ 3 := by rw [X.e_pow]; norm_num
  have e2 : X.e (-2) = X.e (-1) ^ 2 := by rw [X.e_pow]; norm_num
  have z0 := X.e_pos (-1)
  have nz : (X.n:ℝ) * X.e (-1) = 1 := by rw [X.e_neg, X.e_one]; field_simp
  have z1 : X.e (-1) ≤ 1 / 1000 := (sm 3 (by norm_num)).trans (by norm_num)
  set z := X.e (-1) with hz
  -- `1/(1-ζ)` is at most `exp (2 ζ)`
  have ζb : 1 / (1 - X.e (-3)) ≤ Real.exp (2 * z ^ 3) := by
    rw [e3]
    have a : z ^ 3 ≤ 1 / 1000 := by nlinarith [pow_pos z0 2]
    have a0 := pow_pos z0 3
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have ζ0 : 0 ≤ 1 / (1 - X.e (-3)) := by
    rw [e3]; have a : z ^ 3 ≤ 1 / 1000 := by nlinarith [pow_pos z0 2]
    exact div_nonneg zero_le_one (by linarith)
  have powb : ∀ k : ℕ, (k:ℝ) ≤ X.n → (1 / (1 - X.e (-3))) ^ k ≤ 1 + 4 * z ^ 2 := by
    intro k hk
    refine (pow_le_pow_left₀ ζ0 ζb k).trans ?_
    rw [← Real.exp_nat_mul]
    have h1 : (k:ℝ) * (2 * z ^ 3) ≤ 2 * z ^ 2 := by
      calc _ ≤ X.n * (2 * z ^ 3) := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = (X.n * z) * (2 * z ^ 2) := by ring
        _ = _ := by rw [nz, one_mul]
    refine (Real.exp_le_exp.mpr h1).trans ?_
    have h2 : 2 * z ^ 2 ≤ 1 := by nlinarith
    have h3 := exp_quad (z := 2 * z ^ 2) (by rw [abs_of_nonneg (by positivity)]; exact h2)
    nlinarith [pow_pos z0 2]
  have z2 : z ^ 2 ≤ z / 1000 := by nlinarith
  refine
    { hn := by exact_mod_cast n1
      hR := by omega
      ϑs0 := X.e_pos _
      ϑsw := X.e_mono (by linarith)
      ϑw1 := X.e_le_one (by norm_num)
      a1 := X.dep.one
      ah := X.dep.deep
      hP := by rw [P]; exact X.one_le_e (by norm_num)
      hδ := (X.e_pos _).le
      hη := X.e_pos _
      hκ := X.e_pos _
      hm := ?_
      hα := (X.e_pos _).le
      hB := ?_
      hW := X.Wk0
      hWm := ?_
      hlam := X.lam0
      hKm := ?_
      hKP := by rw [P]; exact X.e_mono (by linarith)
      hζ := X.e_pos _
      hζ1 := by rw [e3]; nlinarith [pow_pos z0 2]
      hτ := by rw [e2]; nlinarith
      hc1 := by positivity
      s00 := by rw [X.a0_e]; exact X.e_pos _
      hε := (X.e_pos _).le
      atom := ?_
      norm2 := ?_
      norm1 := ?_
      room := ?_
      excl := ?_
      hG1 := X.one_le_e (by norm_num)
      hG := ?_
      errs := ?_
      lossy := ?_
      rem1 := ?_
      rem2 := ?_
      pot1 := ?_
      pot1' := ?_
      e10 := by positivity
      pot1'' := ?_
      pot2 := ?_
      pot3 := ?_ }
  · -- hm
    push_cast
    have : 2 * (X.Wd:ℝ) ^ 2 * X.et ^ 2 = 2 := by
      rw [X.Wd_e]; unfold et; rw [X.e_pow, X.e_pow, mul_assoc, ← X.e_add]
      have : ((2:ℕ):ℝ) * (5500000 * X.u) + ((2:ℕ):ℝ) * -(5500000 * X.u) = 0 := by ring
      rw [this, X.e_zero, mul_one]
    rw [this]; norm_num
  · -- hB
    rw [P]; push_cast
    rw [X.NN_e, X.Wd_e]; unfold al ka
    rw [X.e_pow, ← X.e_add, ← X.e_add, ← X.e_add]
    refine X.e_mono ?_; push_cast; linarith
  · -- hWm
    intro k _
    unfold Wkk
    have h1 := pow_le_pow_left₀ (X.Xk0 k) (X.X_le k) 2
    rw [X.e_pow] at h1
    have h2 := X.mul_e (X.mul_e (le_refl (X.e (2500 * X.h))) h1 (sq_nonneg _)) (le_refl (X.e 8))
      (X.e_pos _).le
    refine h2.trans (X.e_mono ?_); push_cast; linarith
  · -- hKm
    intro k
    rcases Nat.lt_or_ge k X.b with h | h
    · rw [X.J_shallow h]
      have := X.mul_e (X.mul_e (X.q_shallow h) (le_refl (X.e (1210 * X.h - 1))) (X.e_pos _).le)
        (le_refl (X.e (1210 * X.h - 1))) (X.e_pos _).le
      exact this.trans (X.e_mono (by linarith))
    · rw [X.J_deep h, mul_one, mul_one]
      exact (X.q_deep h).trans (X.e_mono (by linarith))
  · -- atom
    intro k _
    have J0 := pow_nonneg (X.J0' k) (X.tk k)
    have s0 : 2 / (X.a0:ℝ) ≤ X.e (-(68850000 * X.u) + 1) := by
      have := X.const (c := 2) (by norm_num) (-(68850000 * X.u))
      rw [X.e_neg, ← X.a0_e] at this
      rw [div_eq_mul_one_div]; exact this
    have Pd : ((X.n ^ 7 : ℕ) : ℝ) ^ X.d ≤ X.e (7 * X.u) := by
      rw [P, X.e_pow]; refine X.e_mono ?_; unfold u; linarith
    have h1 := X.mul_e (X.mul_e (X.mul_e s0 (X.Jt_le k) J0) Pd (by positivity)) (X.X_le k) (X.Xk0 k)
    refine h1.trans (X.e_mono ?_); linarith
  · -- norm2
    refine (powb X.n le_rfl).trans ?_; nlinarith
  · -- norm1
    have h1 := powb (5 * (X.d + 1) + 8 * (X.d + 1) + 2) (by
      rw [Nat.cast_add, Rm]; push_cast; exact Rn)
    have t0 : 0 < 1 - X.e (-2) := by rw [e2]; nlinarith
    have nn : 1 / (4 * (X.n:ℝ)) = z / 4 := by rw [hz, X.e_neg, X.e_one]; ring
    rw [div_le_iff₀ t0, nn]
    refine h1.trans ?_
    rw [e2]; nlinarith [mul_pos z0 (pow_pos z0 2)]
  · -- room
    intro k _
    refine le_of_eq ?_
    have : X.e (-8) * X.e 8 = 1 := by rw [← X.e_add, ← X.e_zero]; norm_num
    show _ = X.e (-8) * (X.e (2500 * X.h) * X.Xk k ^ 2 * X.e 8)
    unfold Xk
    linear_combination (-(X.e (2500 * X.h) * (qk X.sp k ^ acap X.D k * Jk X.sp k ^ X.tk k * 2) ^ 2)) * this
  · -- excl
    rw [Rm]
    have h1 : (X.n:ℝ) * X.al ≤ X.e (-3) := by
      rw [← X.e_one]; unfold al; rw [← X.e_add]; exact X.e_mono (by linarith)
    have d1 : X.e (-8) / X.e (-3) = X.e (-5) := by rw [← X.e_sub]; norm_num
    have d2 : X.al * X.al * X.de / X.e (-3) ≤ X.e (-5) := by
      unfold al de; rw [← X.e_add, ← X.e_add, ← X.e_sub]; exact X.e_mono (by linarith)
    have d3 : X.e (-8) / X.e (-3) + X.al * X.al * X.de / X.e (-3) ≤ 2 * X.e (-5) := by linarith
    have R2 : 26 * X.u ≤ X.e 1 := by rw [X.e_one]; exact X.c_u 26 (by norm_num)
    have h2 : (X.n:ℝ) * (13 * X.u) * (X.e (-8) / X.e (-3) + X.al * X.al * X.de / X.e (-3)) ≤ X.e (-3) := by
      calc _ ≤ (X.n:ℝ) * (13 * X.u) * (2 * X.e (-5)) := mul_le_mul_of_nonneg_left d3 (by positivity)
        _ = X.e 1 * ((26 * X.u) * X.e (-5)) := by rw [X.e_one]; ring
        _ ≤ X.e 1 * (X.e 1 * X.e (-5)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right R2 (X.e_pos _).le) (X.e_pos _).le
        _ = X.e (-3) := by rw [← X.e_add, ← X.e_add]; norm_num
    exact (X.add_le h1 h2).trans (X.e_mono (by norm_num))
  · -- hG
    intro k _
    rw [P]
    have a1 := X.a1' k
    have l1 : X.lamk k ≤ X.e 151 := by
      unfold lamk
      have b1 : (X.h:ℝ) / acap X.D k ≤ X.e 1 := by
        rw [X.e_one, div_le_iff₀ (by linarith)]
        have := X.c_u 1 (by norm_num); nlinarith
      have b2 : X.e (150 / ((k:ℝ) + 1) ^ 2) ≤ X.e 150 := by
        refine X.e_mono (div_le_self (by norm_num) (one_le_pow₀ ?_))
        have := Nat.cast_nonneg (α := ℝ) k; linarith
      exact (X.mul_e b1 b2 (X.e_pos _).le).trans (X.e_mono (by norm_num))
    have l2 := X.mul_e l1 (le_of_eq (show (X.n:ℝ) * X.e 7 = X.e 8 by
      rw [← X.e_one, ← X.e_add]; norm_num)) (by rw [← X.e_one]; exact mul_nonneg (X.e_pos _).le (X.e_pos _).le)
    have l3 := X.add_le (X.one_le_e (show (0:ℝ) ≤ 159 by norm_num)) (l2.trans (X.e_mono (by norm_num)))
    exact l3.trans (X.e_mono (by norm_num))
  · -- errs
    rw [Rm, P]
    have ad : X.al * X.al * X.de = X.e (-(140000 * X.u)) := by
      unfold al de; simp only [← X.e_add]; congr 1; ring
    have GG : X.e 160 ^ (5 * (X.d + 1) + 8 * (X.d + 1) + 2) = X.e (160 * (13 * X.u + 2)) := by
      rw [X.e_pow, Nat.cast_add, Rm]; congr 1; push_cast; ring
    have R1 : 13 * X.u ≤ X.e 1 := by rw [X.e_one]; exact X.c_u 13 (by norm_num)
    have R0 : 0 ≤ 13 * X.u := by linarith
    have n2 : (X.n:ℝ) ^ 2 = X.e 2 := by rw [← X.e_nat]; norm_num
    have t1 : 1 / (32 * (X.n:ℝ)) * (X.n * (13 * X.u * (X.al * X.al
        * X.e 160 ^ (5 * (X.d + 1) + 8 * (X.d + 1) + 2) * X.de))) ≤ X.e (-5) := by
      have eq : 1 / (32 * (X.n:ℝ)) * (X.n * (13 * X.u * (X.al * X.al
        * X.e 160 ^ (5 * (X.d + 1) + 8 * (X.d + 1) + 2) * X.de)))
        = 1 / 32 * ((13 * X.u) * (X.al * X.al * X.de * X.e (160 * (13 * X.u + 2)))) := by
        rw [GG]; field_simp
      rw [eq, ad, ← X.e_add]
      have := X.mul_e R1 (le_refl (X.e (-(140000 * X.u) + 160 * (13 * X.u + 2)))) (X.e_pos _).le
      have h2 := this.trans (X.e_mono (show _ ≤ (-5:ℝ) by linarith))
      have h3 : 0 ≤ (13 * X.u) * X.e (-(140000 * X.u) + 160 * (13 * X.u + 2)) :=
        mul_nonneg R0 (X.e_pos _).le
      linarith
    have t2 : (X.n:ℝ) ^ 2 * (13 * X.u) ^ 2 * (2 * X.e 7 * X.e (2500 * X.h) * (X.al * X.al * X.de))
        ≤ X.e (-5) := by
      rw [n2, ad]
      have h1 := pow_le_pow_left₀ R0 R1 2
      rw [X.e_pow] at h1
      have h2 := X.mul_e (le_refl (X.e 2)) h1 (sq_nonneg _)
      have h3 := X.mul_e h2 (X.mul_e (X.mul_e (X.const (c := 2) (by norm_num) 7)
        (le_refl (X.e (2500 * X.h))) (X.e_pos _).le) (le_refl (X.e (-(140000 * X.u)))) (X.e_pos _).le)
        (by have := X.e_pos 7; have := X.e_pos (2500 * X.h); have := X.e_pos (-(140000 * X.u)); positivity)
      refine h3.trans (X.e_mono ?_); push_cast; linarith
    have t3 : (X.n:ℝ) ^ 2 * (13 * X.u * (X.e (40000 * X.u) * (2 * loss X.NN X.al (X.e 7) X.de X.et X.ka
        (2 * X.Wd ^ 2)))) ≤ X.e (-5) := by
      rw [n2]
      have hl := X.loss_le
      rw [P] at hl
      have l0 : 0 ≤ loss X.NN X.al (X.e 7) X.de X.et X.ka (2 * X.Wd ^ 2) := by
        have := X.e_pos 7
        have : 0 < X.al := X.e_pos _
        have : 0 < X.de := X.e_pos _
        have : 0 < X.et := X.e_pos _
        have : 0 < X.ka := X.e_pos _
        unfold loss; positivity
      have h1 := (mul_le_mul_of_nonneg_left hl (zero_le_two (α := ℝ))).trans
        (X.const (by norm_num) _)
      have p1 : 0 ≤ 2 * loss X.NN X.al (X.e 7) X.de X.et X.ka (2 * X.Wd ^ 2) := by linarith
      have h2 := X.mul_e (le_refl (X.e (40000 * X.u))) h1 p1
      have p2 := mul_nonneg (X.e_pos (40000 * X.u)).le p1
      have h3 := X.mul_e (le_refl (X.e 2)) (X.mul_e R1 h2 p2) (mul_nonneg R0 p2)
      exact h3.trans (X.e_mono (by linarith))
    have fin : 3 * X.e (-5) ≤ 1 / (8 * X.n) := by
      have a : X.e (-5) = z ^ 5 := by rw [hz, X.e_pow]; norm_num
      have b : 1 / (8 * (X.n:ℝ)) = z / 8 := by rw [hz, X.e_neg, X.e_one]; ring
      rw [a, b]
      have c : z ^ 4 ≤ 1 / 1000 := by
        calc z ^ 4 ≤ (1/1000) ^ 4 := pow_le_pow_left₀ z0.le z1 4
          _ ≤ _ := by norm_num
      nlinarith [mul_le_mul_of_nonneg_left c z0.le]
    push_cast at t1 t2 t3 ⊢
    linarith
  · -- lossy
    intro r kf T hT hsum
    have := X.prod_loss r kf T hT hsum
    have e2' : X.e 2 = (X.n:ℝ) ^ 2 := by rw [← X.e_nat]; norm_num
    rw [e2'] at this
    have h1 := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 1 / (32 * X.n) by positivity)
    refine le_trans ?_ h1
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  · -- rem1
    show (X.n:ℝ) ^ 2 * X.e (-3) ≤ _
    rw [e3]
    have : (X.n:ℝ) ^ 2 * z ^ 3 = (X.n * z) ^ 2 * z := by ring
    rw [this, nz]; linarith
  · -- rem2
    intro k hk
    show (X.d:ℝ) * X.f k ≤ _
    have h1 := X.t_ge k
    have h2 := X.a_shallow hk
    have h3 := X.h5_le hk
    have h4 := X.f_eq k
    set E := X.e (150 / ((k:ℝ) + 1) ^ 2)
    have f0 : 0 < X.f k := X.e_pos _
    have E1 : 1 ≤ E := X.one_le_e (by positivity)
    -- `f ≤ 1/h^5`
    have h5 : X.f k * X.h ^ 5 ≤ 1 := by
      calc X.f k * X.h ^ 5 ≤ X.f k * E := mul_le_mul_of_nonneg_left h3 f0.le
        _ ≤ X.f k * E * E := le_mul_of_one_le_right (by positivity) E1
        _ = 1 := h4
    have h6 : 8 * X.u / X.h ^ 3 ≤ X.tk k + 1 := by
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ (by positivity) h0]
      calc 8 * X.u * X.h ≤ X.h ^ 2 * acap X.D k * X.h := mul_le_mul_of_nonneg_right h2 h0.le
        _ = _ := by ring
    have h7 : (X.d:ℝ) ≤ X.u := by unfold u; linarith
    have h8 : X.f k ≤ 1 / X.h ^ 5 := by rw [le_div_iff₀ (by positivity)]; exact h5
    have h9 : (1:ℝ) / X.h ^ 5 ≤ 1 / X.h ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h10 : (X.d:ℝ) * X.f k ≤ X.u * (1 / X.h ^ 3) :=
      mul_le_mul h7 (h8.trans h9) f0.le (by linarith)
    have : X.u * (1 / X.h ^ 3) = (8 * X.u / X.h ^ 3) / 8 := by ring
    have q : (0:ℝ) ≤ X.tk k := Nat.cast_nonneg _
    linarith
  · -- pot1
    intro k hk
    show X.lamk k * (X.d * (2 * X.f k)) ≤ _
    have h2 := X.a_shallow hk
    have h3 := X.h5_le hk
    have h4 := X.f_eq k
    have a1 := X.a1' k
    unfold lamk
    set E := X.e (150 / ((k:ℝ) + 1) ^ 2)
    set a : ℝ := (acap X.D k : ℝ)
    have f0 : 0 < X.f k := X.e_pos _
    have E0 : 0 < E := X.e_pos _
    have a0 : 0 < a := by linarith
    have h5 : X.f k * E * X.h ^ 5 ≤ 1 := by
      calc _ ≤ X.f k * E * E := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 := h4
    have h7 : (X.d:ℝ) ≤ X.u := by unfold u; linarith
    have u0 : 0 < X.u := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ a0 (by positivity)]
    -- multiply by `h^4`
    have h8 : (8 * X.u) ^ 2 ≤ (X.h ^ 2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h9 : X.h * E * (X.d * (2 * X.f k)) * (26 * X.u) * X.h ^ 4 ≤ 52 * X.u ^ 2 := by
      calc _ = (X.f k * E * X.h ^ 5) * (52 * X.u * X.d) := by ring
        _ ≤ 1 * (52 * X.u * X.d) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ ≤ _ := by nlinarith
    have h10 : 0 < (X.h:ℝ) ^ 4 := by positivity
    refine le_of_mul_le_mul_right ?_ h10
    nlinarith
  · -- pot1'
    rw [Rm]; refine le_of_eq ?_; field_simp; norm_num
  · -- pot1''
    refine le_of_eq ?_; field_simp; norm_num
  · -- pot2
    rw [Rm, P]
    have n2 : (X.n:ℝ) ^ 2 = X.e 2 := by rw [← X.e_nat]; norm_num
    have R2 : (13 * X.u) ^ 2 ≤ X.e 1 := by
      rw [X.e_one]
      have h1 := X.u_pow 3 (by norm_num)
      nlinarith [sq_nonneg X.u]
    rw [n2]
    have := X.mul_e (X.mul_e (le_refl (X.e 2)) R2 (sq_nonneg _))
      (X.mul_e (X.const (c := 4) (by norm_num) 7) (le_refl (X.e (-12))) (X.e_pos _).le)
      (by have := X.e_pos 7; have := X.e_pos (-12); positivity)
    refine this.trans ((X.e_mono (show _ ≤ (-1:ℝ) by norm_num)).trans ?_)
    linarith
  · -- pot3
    intro k hk
    have hk' : k < X.h := hk
    rw [Rm]
    show (X.n:ℝ) ^ 2 * (13 * X.u) * (X.e (2500 * X.h) * X.Xk k ^ 2 * X.e 8 *
      ((2 * Jk X.sp k ^ X.tk k) ^ 2 * (16 * X.e (-X.r k)) / X.e (2500 * X.h))) ≤ 1 / 8
    have n2 : (X.n:ℝ) ^ 2 = X.e 2 := by rw [← X.e_nat]; norm_num
    have R1 : 13 * X.u ≤ X.e 1 := by rw [X.e_one]; exact X.c_u 13 (by norm_num)
    have R0 : 0 ≤ 13 * X.u := by linarith
    have K0 := X.e_pos (2500 * X.h)
    have a1 := X.a1' k
    have eq : (X.n:ℝ) ^ 2 * (13 * X.u) * (X.e (2500 * X.h) * X.Xk k ^ 2 * X.e 8 *
      ((2 * Jk X.sp k ^ X.tk k) ^ 2 * (16 * X.e (-X.r k)) / X.e (2500 * X.h)))
      = 64 * (X.e 2 * (13 * X.u) * X.e 8 * X.e (-X.r k) * (X.Xk k ^ 2 * (Jk X.sp k ^ X.tk k) ^ 2)) := by
      rw [n2]; field_simp; ring
    rw [eq]
    have key : X.Xk k ^ 2 * (Jk X.sp k ^ X.tk k) ^ 2 ≤ X.e (X.r k - 30) := by
      rcases Nat.lt_or_ge k X.b with h | h
      · have b1 := pow_le_pow_left₀ (X.Xk0 k) (X.X_shallow h) 2
        have b2 := pow_le_pow_left₀ (pow_nonneg (X.J0' k) _) (X.Jt_shallow h) 2
        rw [X.e_pow] at b1 b2
        refine (X.mul_e b1 b2 (sq_nonneg _)).trans (X.e_mono ?_)
        rw [r, if_pos h]; push_cast; linarith
      · have b1 := pow_le_pow_left₀ (X.Xk0 k) (X.X_deep h) 2
        rw [X.e_pow] at b1
        rw [X.J_deep h, one_pow, one_pow, mul_one]
        refine b1.trans (X.e_mono ?_)
        rw [r, if_neg (not_lt.mpr h), if_pos hk']; push_cast
        have : (64:ℝ) ≤ X.h * acap X.D k := by nlinarith
        linarith
    have m1 := X.mul_e (X.mul_e (X.mul_e (X.mul_e (le_refl (X.e 2)) R1 R0) (le_refl (X.e 8))
      (X.e_pos _).le) (le_refl (X.e (-X.r k))) (X.e_pos _).le) key
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have m2 := m1.trans (X.e_mono (show _ ≤ (-1:ℝ) by linarith))
    have := mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ 64 by norm_num)
    linarith

end Cx
end FoxLi
