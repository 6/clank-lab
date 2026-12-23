import FoxLi.HostNums
import FoxLi.Assemble

/-! The search parameters inserted: one host works for all graphs of the given size. -/

namespace FoxLi
open Finset

namespace Cx
variable (X : Cx)

lemma ch_le {i : ℕ} : X.ch i ≤ (4/3) ^ i / X.D := by
  have D0 := X.D0
  have l := X.dep.low i
  have e : (3/4 : ℝ) ^ i * (4/3) ^ i = 1 := by rw [← mul_pow]; norm_num
  have p : (0:ℝ) < (4/3) ^ i := by positivity
  have a0 : (0:ℝ) < acap X.D i := by linarith [X.a1' i]
  unfold ch
  rw [div_le_div_iff₀ a0 D0]
  calc (1:ℝ) * X.D = (X.D * (3/4) ^ i) * (4/3) ^ i := by rw [mul_assoc, e]; ring
    _ ≤ acap X.D i * (4/3) ^ i := mul_le_mul_of_nonneg_right l p.le
    _ = _ := by ring

lemma sum_ch (m : ℕ) : ∑ i ∈ Ico 0 m, X.ch i ≤ 3 * (4/3) ^ m / X.D := by
  have D0 := X.D0
  have : ∑ i ∈ Ico 0 m, (4/3 : ℝ) ^ i ≤ 3 * (4/3) ^ m := by
    rw [← range_eq_Ico]
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; linarith
  calc _ ≤ ∑ i ∈ Ico 0 m, (4/3 : ℝ) ^ i / X.D := sum_le_sum fun i _ => X.ch_le
    _ = (∑ i ∈ Ico 0 m, (4/3 : ℝ) ^ i) / X.D := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right this D0.le

lemma gain_le : ∑ i ∈ Ico 0 X.sp.h, (X.sp.ch i + X.sp.bon i) ≤ 5 := by
  show ∑ i ∈ Ico 0 X.h, (X.ch i + X.bon i) ≤ 5
  have D0 := X.D0
  have hh := X.h64
  have h1 : ∑ i ∈ Ico 0 X.h, X.ch i ≤ 4 := by
    refine (X.sum_ch X.h).trans ?_
    rw [div_le_iff₀ D0]
    have e : (4/3 : ℝ) ^ X.h = (4/3) ^ (X.h - 1) * (4/3) := by
      rw [← pow_succ]; congr 1; have := X.dep.h64; omega
    rw [e]; linarith [X.dep.hD]
  have h2 : ∑ i ∈ Ico 0 X.h, X.bon i ≤ 1 := by
    rcases Nat.eq_zero_or_pos X.b with hb | hb
    · rw [sum_eq_zero fun i _ => by rw [bon, if_neg (by omega)]]; exact zero_le_one
    · have c : (4/3 : ℝ) ^ (X.b - 1) ≤ X.h ^ 2 := by
        have s := X.dep.shallow (X.b - 1) (by omega)
        have e : (3/4 : ℝ) ^ (X.b - 1) * (4/3) ^ (X.b - 1) = 1 := by rw [← mul_pow]; norm_num
        have p : (0:ℝ) < (4/3) ^ (X.b - 1) := by positivity
        have := mul_le_mul_of_nonneg_right s p.le
        rw [one_mul, mul_assoc, e, mul_one] at this; exact this
      have e : (4/3 : ℝ) ^ (X.b + 1) = (4/3) ^ (X.b - 1) * (16/9) := by
        have : X.b + 1 = (X.b - 1) + 2 := by omega
        rw [this, pow_add]; norm_num
      have s := X.sum_ch (X.b + 1)
      rw [sum_Ico_succ_top (Nat.zero_le _), e] at s
      set K := ∑ i ∈ Ico 0 X.b, X.ch i + X.ch X.b with hK
      have s2 : K * X.D ≤ 6 * X.h ^ 2 := by
        rw [le_div_iff₀ D0] at s; nlinarith [sq_nonneg (X.h:ℝ)]
      have K0 : 0 ≤ K := add_nonneg (sum_nonneg fun i _ => X.ch0 i) (X.ch0 _)
      have t : ∑ i ∈ Ico 0 X.h, X.bon i ≤ X.h * K := by
        calc _ ≤ ∑ _i ∈ Ico 0 X.h, K := sum_le_sum fun i _ => by
              rw [bon]; split_ifs; exacts [le_rfl, K0]
          _ = _ := by simp
      refine t.trans ?_
      have q := X.hD4
      have q2 : 6 * (X.h:ℝ) ^ 3 ≤ X.D := by
        have : (0:ℝ) ≤ X.h ^ 3 := by positivity
        nlinarith
      refine le_of_mul_le_mul_right ?_ D0
      nlinarith
  rw [sum_add_distrib]; linarith

lemma sz00 : X.sp.sz 0 0 = 1 := by
  show X.e (-X.sg 0 0) = 1
  have : X.sg 0 0 = 0 := by unfold sg Cj; simp
  rw [this, neg_zero, X.e_zero]

lemma pw (k : ℕ) : (((X.n ^ k : ℕ)) : ℝ) = X.e k := by push_cast; rw [X.e_nat]

/-- Reciprocal of the sampling rate. -/
lemma c0_le : ((X.n ^ 17 : ℕ):ℝ) / (1 - X.e (-3)) ≤ X.e 18 := by
  have s := X.small 1 (by norm_num)
  have m := X.e_mono (show (-3:ℝ) ≤ -1 by norm_num)
  rw [X.pw 17, div_le_iff₀ (by norm_num at s; linarith)]
  have := X.const (c := 2) (by norm_num) 17
  norm_num at this s
  have p := X.e_pos 18
  rw [Nat.cast_ofNat]
  nlinarith


lemma kap_ok : (((X.n ^ 17 : ℕ):ℝ) / (1 - X.e (-3))) ^ 2 ≤ (1 + X.e (-2)) * ((X.n ^ 3 : ℕ):ℝ)
    * (((X.n ^ 31 : ℕ):ℝ) - 2 ^ X.h * (2 ^ X.b * ((X.n ^ 26 : ℕ):ℝ))) := by
  have n0 := X.n0
  set z := X.e (-1) with hz
  have z0 : 0 < z := X.e_pos _
  have z1 : z ≤ 1 / 1000 := (X.small 3 (by norm_num)).trans (by norm_num)
  have nz : (X.n:ℝ) * z = 1 := by rw [hz, X.e_neg, X.e_one]; field_simp
  have e3 : X.e (-3) = z ^ 3 := by rw [hz, X.e_pow]; norm_num
  have e2 : X.e (-2) = z ^ 2 := by rw [hz, X.e_pow]; norm_num
  have h2 := X.two_h
  have b2 : (2:ℝ) ^ X.b ≤ X.n := (pow_le_pow_right₀ one_le_two X.dep.bh.le).trans h2
  have t : (2:ℝ) ^ X.h * (2 ^ X.b * ((X.n ^ 26 : ℕ):ℝ)) ≤ (X.n:ℝ) ^ 31 * z ^ 3 := by
    have : (X.n:ℝ) ^ 31 * z ^ 3 = X.n * (X.n * (X.n:ℝ) ^ 26) := by
      calc _ = (X.n:ℝ) ^ 28 * (X.n * z) ^ 3 := by ring
        _ = _ := by rw [nz]; ring
    rw [this]; push_cast
    gcongr
  have z3 : z ^ 3 ≤ z ^ 2 / 1000 := by nlinarith [sq_nonneg z]
  have z2 : z ^ 2 ≤ 1 / 1000 := by nlinarith
  have z30 : 0 < z ^ 3 := by positivity
  rw [e3, e2, div_pow, div_le_iff₀ (by have : 0 < 1 - z ^ 3 := by linarith
                                       positivity)]
  push_cast
  have key : 1 ≤ (1 + z ^ 2) * (1 - z ^ 3) ^ 3 := by
    set w := z ^ 3
    have a : 1 - 3 * w ≤ (1 - w) ^ 3 := by nlinarith [sq_nonneg w]
    have b : 1 ≤ (1 + z ^ 2) * (1 - 3 * w) := by nlinarith [sq_nonneg z]
    exact b.trans (mul_le_mul_of_nonneg_left a (by positivity))
  push_cast at t
  have f1 : (X.n:ℝ) ^ 31 * (1 - z ^ 3) ≤ (X.n:ℝ) ^ 31 - 2 ^ X.h * (2 ^ X.b * (X.n:ℝ) ^ 26) := by linarith
  calc ((X.n:ℝ) ^ 17) ^ 2 = 1 * (X.n:ℝ) ^ 34 := by ring
    _ ≤ (1 + z ^ 2) * (1 - z ^ 3) ^ 3 * (X.n:ℝ) ^ 34 := mul_le_mul_of_nonneg_right key (by positivity)
    _ = (1 + z ^ 2) * (X.n:ℝ) ^ 3 * ((X.n:ℝ) ^ 31 * (1 - z ^ 3)) * (1 - z ^ 3) ^ 2 := by ring
    _ ≤ _ := by gcongr

lemma cap_ok (k : ℕ) : (((8 * (X.d + 1) : ℕ)):ℝ) ^ 2 / 2 ^ k ≤ (acap X.D k : ℝ) ^ 2 := by
  rw [← X.hD]
  have D0 := X.D0
  have l := pow_le_pow_left₀ (by positivity) (X.dep.low k) 2
  refine le_trans ?_ l
  rw [mul_pow, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← pow_mul, mul_comm k 2, pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

lemma rate (t : ℕ) (ht : t < X.TT) (j k : ℕ) (hj : j ≤ X.h) :
    (X.a0:ℝ) ≤ X.NN / (((X.n ^ 17 : ℕ):ℝ) / (1 - X.e (-3))) ^ t * X.sp.sz j k := by
  have hu := X.u_big
  have s := X.small 1 (by norm_num)
  have m := X.e_mono (show (-3:ℝ) ≤ -1 by norm_num)
  have c0 : 0 < ((X.n ^ 17 : ℕ):ℝ) / (1 - X.e (-3)) := by
    rw [X.pw]; exact div_pos (X.e_pos _) (by norm_num at s; linarith)
  have ht' : (t:ℝ) ≤ 521 * X.u := by rw [← X.TT_e]; exact_mod_cast ht.le
  have h1 : (((X.n ^ 17 : ℕ):ℝ) / (1 - X.e (-3))) ^ t ≤ X.e (9378 * X.u) := by
    refine (pow_le_pow_left₀ c0.le X.c0_le t).trans ?_
    rw [X.e_pow]; exact X.e_mono (by linarith)
  have h2 : X.e (-(2640000 * X.u)) ≤ X.sp.sz j k := by
    show _ ≤ X.e (-X.sg j k)
    refine X.e_mono ?_
    have := X.sg_bound hj k; rw [X.Du] at this; linarith
  rw [X.a0_e, X.NN_e]
  calc X.e (68850000 * X.u) ≤ X.e (71500000 * X.u - 9378 * X.u) * X.e (-(2640000 * X.u)) := by
        rw [← X.e_add]; exact X.e_mono (by linarith)
    _ ≤ _ := by
        rw [X.e_sub]
        have p1 := X.e_pos (71500000 * X.u); have p2 := X.e_pos (-(2640000 * X.u))
        have p3 := X.e_pos (9378 * X.u)
        gcongr

/-- One host for all graphs: for every colouring one colour serves every order and graph. -/
theorem core : ∃ rk : Sym2 (Fin X.NN) → ℕ, Function.Injective rk ∧ ∀ col : Sym2 (Fin X.NN) → Bool,
    ∃ c : Bool, ∀ (E : Fin X.n → Fin X.n → Prop) (ord : Fin X.n → Fin X.n → ℕ),
      (∀ z y, E z y → z < y) → (∀ y, Set.ncard {z | E z y} ≤ X.d) →
      ∃ φ : Fin X.n → Fin X.NN, Function.Injective φ ∧ (∀ z y, E z y → col s(φ z, φ y) = c) ∧
        ∀ z y z' y', E z y → E z' y' → ord z y < ord z' y' →
          rk s(φ z, φ y) < rk s(φ z', φ y') := by
  classical
  obtain ⟨H⟩ := X.host_exists
  refine ⟨H.rk, H.inj, fun col => ?_⟩
  have hu := X.u_big
  have u0 : 0 < X.u := by linarith
  have nn : 0 < X.n := by exact_mod_cast X.n0
  have hh := X.h64
  have s3 := X.small 3 (by norm_num)
  have m3 := X.e_mono (show (-3:ℝ) ≤ -1 by norm_num)
  have ll : 5 ≤ X.e 1 := by rw [X.e_one]; exact le_trans (by norm_num) X.n_big
  have θh : X.e (-605) ^ X.h = X.e (-(605 * X.h)) := by rw [X.e_pow]; congr 1; ring
  have bb : (2:ℝ) ^ X.b ≤ X.e 1 := by
    rw [X.e_one]; exact (pow_le_pow_right₀ one_le_two X.dep.bh.le).trans X.two_h
  have Lc : ((X.n ^ 3 : ℕ):ℝ) * (2 ^ X.sp.h * X.e (-6)) ≤ X.e (-2) := by
    rw [X.pw]
    have h1 : (2:ℝ) ^ X.h ≤ X.e 1 := by rw [X.e_one]; exact X.two_h
    calc _ ≤ X.e (3:ℕ) * (X.e 1 * X.e (-6)) := by
          have := X.e_pos (3:ℕ); have := X.e_pos (-6)
          show X.e (3:ℕ) * (2 ^ X.h * X.e (-6)) ≤ _
          gcongr
      _ = _ := by rw [← X.e_add, ← X.e_add]; norm_num
  have Nm := X.nums
  have cardF : Fintype.card (Fin X.NN) = X.NN := Fintype.card_fin _
  obtain ⟨c, hc⟩ := assemble H (pow_pos nn 17) (by norm_num at s3; linarith) col X.sp
    (Dn := 8 * (X.d + 1)) (n := X.n) (d := X.d) (by rw [cardF]; exact Nm)
    (x := X.e (1215 + 1210 * X.h)) (y := X.e 1215) (g0 := X.NN) (γ := 1 / (104 * X.u))
    (cost := X.e (-6)) (kap := 1 + X.e (-2)) (Gm := 5)
    (pow_pos nn 3) (by rw [X.NN_e]; exact X.e_pos _) (X.e_pos _) (X.e_pos _) (by positivity)
    (by linarith [X.e_pos (-2)])
    (by show X.e _ * X.e (-(1221 + 1210 * X.h)) ≤ _
        rw [← X.e_add]; exact X.e_mono (by linarith))
    (by show X.e 1215 * (2 ^ X.b * X.e (-1222)) ≤ _
        calc _ ≤ X.e 1215 * (X.e 1 * X.e (-1222)) := by
              have := X.e_pos 1215; have := X.e_pos (-1222); gcongr
          _ = _ := by rw [← X.e_add, ← X.e_add]; norm_num)
    X.gain_le (fun j k hj t ht => X.rate t ht j k hj) X.kap_ok
    (by
      have p2 := X.e_pos (-2)
      have L0 : 0 ≤ ((X.n ^ 3 : ℕ):ℝ) * (2 ^ X.sp.h * X.e (-6)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (X.e_pos _).le)
      have p3 : X.e (-2) ≤ 1 := X.e_le_one (by norm_num)
      have h1 : (1 + X.e (-2) - 1) * (2 * 5 + ((X.n ^ 3 : ℕ):ℝ) * (2 ^ X.sp.h * X.e (-6)))
          + ((X.n ^ 3 : ℕ):ℝ) * (2 ^ X.sp.h * X.e (-6)) ≤ 12 * X.e (-2) := by nlinarith
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have q := X.const (c := 12) (by norm_num) (-2)
      have q2 : 104 * X.u ≤ X.e 1 := by rw [X.e_one]; exact X.c_u 104 (by norm_num)
      calc 12 * X.e (-2) * (104 * X.u) ≤ X.e (-2 + 1) * X.e 1 :=
            mul_le_mul q q2 (by positivity) (X.e_pos _).le
        _ = 1 := by
              rw [← X.e_add, show (-2:ℝ) + 1 + 1 = 0 by norm_num, X.e_zero])
    (by rw [X.sz00, mul_one, cardF])
    (by rw [X.TT_e, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith)
    (fun k => (X.f_le k).trans one_le_two) (X.e_le_one (by norm_num)) X.cap_ok
    (fun k => by rw [← X.hD]; exact X.dep.top k) (by nlinarith) (by positivity)
    (fun k _ => by
      show 1 ≤ 1 / (acap X.D k : ℝ) * acap X.D k
      have := X.a1' k
      rw [one_div_mul_cancel (by linarith)])
    (by show 5 ≤ X.e 1215 * (X.e (-12) * (X.e (-601) * X.e (-601)))
        simp only [← X.e_add]; norm_num; exact ll)
    (by show 5 ≤ X.e (1215 + 1210 * X.h) * (X.e (-12) * (X.e (-605) ^ X.h * X.e (-601)
          * (X.e (-605) ^ X.h * X.e (-601))))
        rw [θh]; simp only [← X.e_add]
        refine ll.trans (X.e_mono (by linarith)))
    (fun k hk => by
      show 1 ≤ (X.a0:ℝ) * X.e (-X.r k)
      rw [X.a0_e, ← X.e_add]
      refine X.one_le_e ?_
      have a := X.aD k
      rcases Nat.lt_or_ge k X.b with h | h
      · rw [r, if_pos h]; linarith
      · have hk' : k < X.h := hk
        rw [r, if_neg (not_lt.mpr h), if_pos hk']; linarith [X.ha_deep h])
    (by rw [X.Rm_eq]; refine le_of_eq ?_; field_simp; norm_num)
    (by have : 2 ≤ X.n := by exact_mod_cast (le_trans (by norm_num) X.n_big : (2:ℝ) ≤ X.n)
        calc 2 * X.n ^ 2 ≤ X.n * X.n ^ 2 := Nat.mul_le_mul_right _ this
          _ = _ := by ring)
  refine ⟨c, fun E ord E_lt hdeg => hc E ord E_lt fun y => ?_⟩
  have := hdeg y
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofFinset] at this

end Cx
end FoxLi
