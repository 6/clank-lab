import MBox
import Mathlib

/-!
# The box checker is sound

`run … = true` implies `0 ≤ G t c q y` for all points of the box that obey the constraint.
-/

namespace TheoremM

/-- An upper bound of `1 / (1 + √(1 - x))` on `[0, 1]`, see `inv_le_P`. -/
noncomputable def P (x : ℝ) : ℝ := 1 / 2 + x / 8 + x ^ 2 / 16 + 5 * x ^ 3 / 16

/-- `(L6(n) - n) / z²`, with `n = z N`. -/
noncomputable def Ser (N n : ℝ) : ℝ := N ^ 2 * (1 + n * (4 / 3 + n * (2 + n * (16 / 5 + n * (16 / 3)))))

/-- `κ = (t (1 - t))²`. -/
noncomputable def kap (t : ℝ) : ℝ := (t * (1 - t)) ^ 2

noncomputable def NN (t c q y : ℝ) : ℝ :=
  t + (1 - t) * (y * (1 - c * (1 + q) / 2) + c / 2 * ((1 + kap t) ^ 2 * q ^ 2 - (2 * kap t + kap t ^ 2)))

/-- The function of the four parameters that has to be `≥ 0`. -/
noncomputable def G (t c q y : ℝ) : ℝ :=
  (1 + kap t) * q ^ 2 * ((1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) +
    kap t * ((1 - y) / c - (1 + kap t / 2)) - y * (1 + q) / 2 + Ser (NN t c q y) (c * (1 - t) * NN t c q y)

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- The real number that `a` stands for. -/
noncomputable def R (a : ℕ) : ℝ := a / 1048576

lemma R_nonneg (a : ℕ) : 0 ≤ R a := by unfold R; positivity
lemma R_one : R 1048576 = 1 := by unfold R; norm_num
lemma R_add (a b : ℕ) : R (a + b) = R a + R b := by unfold R; push_cast; ring
lemma R_mul (a b : ℕ) : R (a * b) = a * R b := by unfold R; push_cast; ring
lemma R_mono {a b : ℕ} (h : a ≤ b) : R a ≤ R b := by
  unfold R; gcongr
lemma R_sub (a b : ℕ) : R a - R b ≤ R (a - b) := by
  have : R a ≤ R ((a - b) + b) := R_mono (by omega)
  rw [R_add] at this; linarith
lemma R_sub' {a b : ℕ} (h : b ≤ a) : R (a - b) = R a - R b := by
  have : R ((a - b) + b) = R a := by rw [Nat.sub_add_cancel h]
  rw [R_add] at this; linarith
lemma R_div (a k : ℕ) : R (a / k) ≤ R a / k := by
  unfold R
  rw [div_right_comm]
  gcongr
  exact Nat.cast_div_le
lemma R_div' (a k : ℕ) (hk : 0 < k) : R a / k ≤ R (a / k + 1) := by
  unfold R
  rw [div_right_comm]
  gcongr
  have h1 : ((a : ℕ) : ℝ) < ((a / k * k + k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_div_mul_add hk
  rw [div_le_iff₀ (by exact_mod_cast hk)]
  push_cast at h1 ⊢
  linarith

lemma dn_le (a b : ℕ) : R (dn a b) ≤ R a * R b := by
  refine (R_div _ _).trans_eq ?_
  unfold R; push_cast; ring
lemma le_up (a b : ℕ) : R a * R b ≤ R (up a b) := by
  refine le_trans (le_of_eq ?_) (R_div' (a * b) 1048576 (by norm_num))
  unfold R; push_cast; ring

lemma dn_le' {a b : ℕ} {x y : ℝ} (ha : R a ≤ x) (hb : R b ≤ y) : R (dn a b) ≤ x * y :=
  (dn_le a b).trans (mul_le_mul ha hb (R_nonneg b) ((R_nonneg a).trans ha))
lemma le_up' {a b : ℕ} {x y : ℝ} (ha : x ≤ R a) (hb : y ≤ R b) (hy : 0 ≤ y) : x * y ≤ R (up a b) :=
  (mul_le_mul ha hb hy (R_nonneg a)).trans (le_up a b)

/-- A product with a difference of either sign. -/
lemma signed {wl wh a b : ℕ} {w d : ℝ} (h1 : R wl ≤ w) (h2 : w ≤ R wh) (h3 : R a - R b ≤ d) :
    R (dn wl (a - b)) - R (up wh (b - a)) ≤ w * d := by
  have w0 : 0 ≤ w := (R_nonneg _).trans h1
  rcases le_total b a with h | h
  · have e1 := dn_le wl (a - b)
    rw [R_sub' h] at e1
    have e2 := R_nonneg (up wh (b - a))
    have e3 : 0 ≤ R a - R b := by linarith [R_mono h]
    nlinarith
  · have e1 : R (dn wl (a - b)) = 0 := by
      rw [Nat.sub_eq_zero_of_le h]; simp [dn, R]
    have e2 := le_up wh (b - a)
    rw [R_sub' h] at e2
    have e3 : 0 ≤ R b - R a := by linarith [R_mono h]
    nlinarith

lemma series_le {N n : ℕ} {x z : ℝ} (hN : R N ≤ x) (hn : R n ≤ z) : R (series N n) ≤ Ser x z := by
  have c1 : R (16 * one / 3) ≤ 16 / 3 := by unfold R one; norm_num
  have c2 : R (16 * one / 5) ≤ 16 / 5 := by unfold R one; norm_num
  have c3 : R (2 * one) ≤ 2 := by unfold R one; norm_num
  have c4 : R (4 * one / 3) ≤ 4 / 3 := by unfold R one; norm_num
  have c5 : R one ≤ 1 := R_one.le
  unfold series Ser
  rw [sq]
  refine dn_le' (dn_le' hN hN) ?_
  rw [R_add]
  refine add_le_add c5 (dn_le' hn ?_)
  rw [R_add]
  refine add_le_add c4 (dn_le' hn ?_)
  rw [R_add]
  refine add_le_add c3 (dn_le' hn ?_)
  rw [R_add]
  exact add_le_add c2 (dn_le' hn c1)

lemma lowN_le {tl i1 i2 : ℕ} {t i : ℝ} (h1 : R tl ≤ t) (ht : t ≤ 1) (hi : R i1 - R i2 ≤ i)
    (h0 : 0 ≤ t + (1 - t) * i) : R (lowN tl i1 i2) ≤ t + (1 - t) * i := by
  have htl : tl ≤ one := by
    have : R tl ≤ R one := by rw [show R one = 1 from R_one]; linarith
    unfold R at this
    have := (div_le_div_iff_of_pos_right (show (0 : ℝ) < 1048576 by norm_num)).1 this
    exact_mod_cast this
  have e0 : R (one - tl) = 1 - R tl := by rw [R_sub' htl, show R one = 1 from R_one]
  unfold lowN
  split_ifs with a b
  · have a := Nat.le_of_ble_eq_true a
    have b := R_mono (Nat.le_of_ble_eq_true b)
    have e1 := dn_le (one - tl) (i1 - i2)
    rw [show R one = 1 from R_one] at b
    rw [R_add]
    rw [e0] at e1
    rw [R_sub' a] at e1 b
    nlinarith
  · have b : one ≤ i1 - i2 := by
      by_contra hc
      exact b (Nat.ble_eq_true_of_le (by omega))
    have a := Nat.le_of_ble_eq_true a
    have b := R_mono b
    rw [show R one = 1 from R_one] at b ⊢
    rw [R_sub' a] at b
    nlinarith
  · have a : i1 ≤ i2 := by
      by_contra hc
      exact a (Nat.ble_eq_true_of_le (by omega))
    rcases le_total (up (one - tl) (i2 - i1)) tl with h | h
    · rw [R_sub' h]
      have e1 := le_up (one - tl) (i2 - i1)
      rw [e0, R_sub' a] at e1
      have := R_mono a
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h]
      simpa [R] using h0

/-- `v` lies between `a` and `b`. -/
def Mem (v : ℝ) (a b : ℕ) : Prop := R a ≤ v ∧ v ≤ R b

lemma kap_bounds {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ kap t ∧ kap t ≤ t ^ 2 ∧ kap t ≤ 1 / 16 := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
  have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h3 : t * (1 - t) ≤ t := by nlinarith
  unfold kap
  refine ⟨by positivity, by gcongr, ?_⟩
  calc _ ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
    _ = _ := by norm_num

lemma NN_nonneg {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) : 0 ≤ NN t c q y := by
  obtain ⟨k0, k1, k2⟩ := kap_bounds t0 t1
  unfold NN
  set k := kap t
  have hB : 0 ≤ 1 - c * (1 + q) / 2 := by nlinarith
  have h1 : -(k + k ^ 2 / 2) ≤ c / 2 * ((1 + k) ^ 2 * q ^ 2 - (2 * k + k ^ 2)) := by
    have : 0 ≤ c / 2 * ((1 + k) ^ 2 * q ^ 2) := by positivity
    have : c * (2 * k + k ^ 2) ≤ 1 * (2 * k + k ^ 2) := by gcongr
    linarith
  have h2 : k ^ 2 ≤ k := by nlinarith
  have h3 : 0 ≤ y * (1 - c * (1 + q) / 2) := mul_nonneg y0 hB
  have h4 : -(3 / 2 * t ^ 2) ≤ y * (1 - c * (1 + q) / 2) + c / 2 * ((1 + k) ^ 2 * q ^ 2 - (2 * k + k ^ 2)) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - t by linarith)
  have h6 : (1 - t) * t ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h7 : (1 - t) * (3 / 2 * t ^ 2) ≤ 3 / 8 * t := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem test_sound {tl th cl ch ql qh yl yh : ℕ} (h : test tl th cl ch ql qh yl yh = true) {t c q y : ℝ}
    (ht : Mem t tl th) (hc : Mem c cl ch) (hq : Mem q ql qh) (hy : Mem y yl yh) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (c0 : 0 < c) (c1 : c ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t) : 0 ≤ G t c q y := by
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hy1, hy2⟩ := hy
  have o : R one = 1 := R_one
  have hB : 0 ≤ 1 - c * (1 + q) / 2 := by nlinarith
  unfold test at h
  simp only [force_eq] at h
  set Bl := one - (up ch (one + qh) / 2 + 1) with hBl
  have rB : R Bl ≤ 1 - c * (1 + q) / 2 := by
    rcases le_total (up ch (one + qh) / 2 + 1) one with a | a
    · rw [hBl, R_sub' a, o]
      have e1 := R_div' (up ch (one + qh)) 2 (by norm_num)
      have e2 := le_up' (a := ch) (b := one + qh) hc2 (show 1 + q ≤ R (one + qh) by rw [R_add, o]; linarith)
        (by linarith)
      push_cast at e1
      linarith
    · rw [hBl, Nat.sub_eq_zero_of_le a]
      simpa [R] using hB
  have rD : R (one - th) ≤ 1 - t := by
    rcases le_total th one with a | a
    · rw [R_sub' a, o]; linarith
    · rw [Nat.sub_eq_zero_of_le a]
      simp only [R, Nat.cast_zero, zero_div]; linarith
  have rD' : 1 - t ≤ R (one - tl) := by have := R_sub one tl; rw [o] at this; linarith
  by_cases hout : Nat.ble (up th th) (2 * dn (dn (dn cl (one - th)) (one - th)) (dn yl Bl)) = true
  · -- outside
    exfalso
    have e1 := R_mono (Nat.le_of_ble_eq_true hout)
    have e2 : t * t < R (up th th) := by
      have : R th * R th < R (up th th) := by
        unfold up R
        rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by norm_num)]
        have := Nat.lt_div_mul_add (a := th * th) (show 0 < 1048576 by norm_num)
        have : ((th * th : ℕ) : ℝ) < ((th * th / 1048576 * 1048576 + 1048576 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      exact (mul_le_mul ht2 ht2 t0 (R_nonneg _)).trans_lt this
    have e3 := dn_le' (dn_le' (dn_le' hc1 rD) rD) (dn_le' hy1 rB)
    rw [R_mul] at e1
    push_cast at e1
    linarith
  rw [ite_eq_right hout] at h
  clear hout
  set ul := min (dn tl (one - tl)) (dn th (one - th)) with hul
  have rul : R ul ≤ t * (1 - t) := by
    have e1 : R ul ≤ R tl * (1 - R tl) := by
      refine (R_mono (min_le_left _ _)).trans ?_
      have a : tl ≤ one := by
        by_contra hc
        have := R_mono (show one + 1 ≤ tl by omega)
        rw [R_add, o] at this
        have : 0 < R 1 := by unfold R; norm_num
        linarith
      have := dn_le tl (one - tl)
      rwa [R_sub' a, o] at this
    rcases le_total th one with a | a
    · have e2 : R ul ≤ R th * (1 - R th) := by
        refine (R_mono (min_le_right _ _)).trans ?_
        have := dn_le th (one - th)
        rwa [R_sub' a, o] at this
      rcases le_total (t + R tl) 1 with b | b
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 b)]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht2) (show 0 ≤ t + R th - 1 by linarith)]
    · have : R ul ≤ 0 := by
        refine (R_mono (min_le_right _ _)).trans ?_
        rw [Nat.sub_eq_zero_of_le a]; simp [dn, R]
      exact this.trans (mul_nonneg t0 (by linarith))
  set uh := (if Nat.ble th 524288 then up th (one - th) else if Nat.ble 524288 tl then up tl (one - tl) else 262144)
    with huh
  have ruh : t * (1 - t) ≤ R uh := by
    have hf : R 524288 = 1 / 2 := by unfold R; norm_num
    rw [huh]
    split_ifs with a b
    · have a' : th ≤ one := (Nat.le_of_ble_eq_true a).trans (by norm_num)
      have a := R_mono (Nat.le_of_ble_eq_true a)
      have := le_up th (one - th)
      rw [R_sub' a', o] at this
      rw [hf] at a
      nlinarith
    · have a := R_mono (Nat.le_of_ble_eq_true b)
      have := le_up tl (one - tl)
      have a' := R_sub one tl
      rw [o] at a'
      rw [hf] at a
      have := R_nonneg tl
      nlinarith
    · have : R 262144 = 1 / 4 := by unfold R; norm_num
      rw [this]; nlinarith [sq_nonneg (t - 1 / 2)]
  clear_value ul uh
  have u0 : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
  set k := kap t with hk
  have hk' : k = t * (1 - t) * (t * (1 - t)) := by rw [hk]; unfold kap; ring
  set kl := dn ul ul with hkl
  set kh := up uh uh with hkh
  have rkl : R kl ≤ k := by rw [hk']; exact dn_le' rul rul
  have rkh : k ≤ R kh := by rw [hk']; exact le_up' ruh ruh u0
  have k0 : 0 ≤ k := (kap_bounds t0 t1).1
  clear_value kl kh
  set a := up ch qh with ha
  have ra : c * q ≤ R a := le_up' hc2 hq2 q0
  set x := up a a with hx
  have rx : (c * q) ^ 2 ≤ R x := by rw [sq]; exact le_up' ra ra (by positivity)
  clear_value a x
  set Pu := 524288 + (x / 8 + 1) + (up x x / 16 + 1) + (5 * up x (up x x) / 16 + 1) with hPu
  have x0 : 0 ≤ (c * q) ^ 2 := by positivity
  have rP : P ((c * q) ^ 2) ≤ R Pu := by
    rw [hPu, R_add, R_add, R_add]
    unfold P
    have e1 := R_div' x 8 (by norm_num)
    have e2 := R_div' (up x x) 16 (by norm_num)
    have e3 := R_div' (5 * up x (up x x)) 16 (by norm_num)
    have e4 := le_up' rx rx x0
    have e5 := le_up' rx e4 (by positivity)
    have e6 : R 524288 = 1 / 2 := by unfold R; norm_num
    rw [R_mul] at e3
    push_cast at e1 e2 e3
    rw [e6]
    have : ((c * q) ^ 2) ^ 3 = (c * q) ^ 2 * ((c * q) ^ 2 * (c * q) ^ 2) := by ring
    rw [this, sq ((c * q) ^ 2)]
    linarith
  have P0 : 0 ≤ P ((c * q) ^ 2) := by unfold P; positivity
  clear_value Pu
  set A := (one + kl) / 2 with hA
  have rA : R A ≤ (1 + k) / 2 := by
    refine (R_div _ _).trans ?_
    rw [R_add, o]; push_cast; linarith
  set B := up (one - yl) (up ch Pu) with hBB
  have rBB : (1 - y) * (c * P ((c * q) ^ 2)) ≤ R B := by
    refine le_up' ?_ (le_up' hc2 rP P0) (by positivity)
    have := R_sub one yl
    rw [o] at this; linarith
  clear_value A B
  set q2 := dn ql ql with hq2'
  have rq2 : R q2 ≤ q ^ 2 := by rw [sq]; exact dn_le' hq1 hq1
  have r1k : R (one + kl) ≤ 1 + k := by rw [R_add, o]; linarith
  have r1k' : 1 + k ≤ R (one + kh) := by rw [R_add, o]; linarith
  have E := signed (wl := dn (one + kl) q2) (wh := up (one + kh) (up qh qh)) (a := A) (b := B)
    (w := (1 + k) * q ^ 2) (d := (1 + k) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) (dn_le' r1k rq2)
    (le_up' r1k' (by rw [sq]; exact le_up' hq2 hq2 q0) (by positivity)) (by linarith)
  have K := signed (wl := kl) (wh := kh) (a := (one - yh) * one / ch) (b := one + kh / 2 + 1)
    (w := k) (d := (1 - y) / c - (1 + k / 2)) rkl rkh (by
      have e1 : R ((one - yh) * one / ch) ≤ (1 - y) / c := by
        have hch : (0 : ℝ) < ch := by
          have : 0 < R ch := c0.trans_le hc2
          unfold R at this
          by_contra hc
          have h0 : (ch : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
          rw [h0] at this; simp at this
        refine (R_div _ _).trans ?_
        have e2 : R ((one - yh) * one) = ((one - yh : ℕ) : ℝ) := by unfold R one; push_cast; ring
        have e3 : ((one - yh : ℕ) : ℝ) = 1048576 * R (one - yh) := by unfold R; ring
        have e4 : (ch : ℝ) = 1048576 * R ch := by unfold R; ring
        have e5 : R (one - yh) ≤ 1 - y := by
          rcases le_total yh one with a | a
          · rw [R_sub' a, o]; linarith
          · rw [Nat.sub_eq_zero_of_le a]
            simp only [R, Nat.cast_zero, zero_div]; linarith
        rw [e2, e3, e4, mul_div_mul_left _ _ (by norm_num)]
        exact div_le_div₀ (by linarith) e5 c0 hc2
      have e2 := R_div' kh 2 (by norm_num)
      rw [Nat.add_assoc, R_add, o]
      push_cast at e2
      linarith)
  set z1 := dn (dn (one + kl) (one + kl)) q2 with hz1
  have rz1 : R z1 ≤ (1 + k) ^ 2 * q ^ 2 := by rw [sq (1 + k)]; exact dn_le' (dn_le' r1k r1k) rq2
  set z2 := 2 * kh + up kh kh with hz2
  have rz2 : 2 * k + k ^ 2 ≤ R z2 := by
    rw [hz2, R_add, R_mul, sq]; push_cast
    linarith [le_up' rkh rkh k0]
  clear_value z1 z2 q2
  have I := signed (wl := cl) (wh := ch) (a := z1) (b := z2) (w := c)
    (d := (1 + k) ^ 2 * q ^ 2 - (2 * k + k ^ 2)) hc1 hc2 (by linarith)
  set i1 := dn yl Bl + dn cl (z1 - z2) / 2 with hi1
  set i2 := up ch (z2 - z1) / 2 + 1 with hi2
  have rI : R i1 - R i2 ≤ y * (1 - c * (1 + q) / 2) + c / 2 * ((1 + k) ^ 2 * q ^ 2 - (2 * k + k ^ 2)) := by
    rw [hi1, hi2, R_add]
    have e1 := R_div (dn cl (z1 - z2)) 2
    have e2 := R_div' (up ch (z2 - z1)) 2 (by norm_num)
    have e3 := dn_le' hy1 rB
    push_cast at e1 e2
    linarith
  have hN0 := NN_nonneg t0 t1 c0.le c1 q1 y0
  have rN : R (lowN tl i1 i2) ≤ NN t c q y := lowN_le ht1 t1 rI hN0
  have rS := series_le rN (dn_le' (dn_le' hc1 rD) rN)
  unfold fin at h
  rw [force_eq] at h
  have hF := R_mono (Nat.le_of_ble_eq_true h)
  simp only [R_add] at hF
  have e1 := R_div' (up yh (one + qh)) 2 (by norm_num)
  have e2 := le_up' hy2 (show 1 + q ≤ R (one + qh) by rw [R_add, o]; linarith) (by linarith)
  rw [R_add] at e1
  push_cast at e1
  unfold G
  rw [← hk]
  linarith

theorem run_sound (f : ℕ) {tl th cl ch ql qh yl yh : ℕ} (h : run f tl th cl ch ql qh yl yh = true) {t c q y : ℝ}
    (ht : Mem t tl th) (hc : Mem c cl ch) (hq : Mem q ql qh) (hy : Mem y yl yh) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (c0 : 0 < c) (c1 : c ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t) : 0 ≤ G t c q y := by
  induction f generalizing tl th cl ch ql qh yl yh with
  | zero => simp [run] at h
  | succ f ih =>
    unfold run at h
    simp only [force_eq] at h
    split_ifs at h with a b c' d
    · exact test_sound a ht hc hq hy t0 t1 c0 c1 q0 q1 y0 y1 hcon
    all_goals
      rw [Bool.and_eq_true] at h
    · rcases le_total t (R ((tl + th) / 2)) with e | e
      · exact ih h.1 ⟨ht.1, e⟩ hc hq hy
      · exact ih h.2 ⟨e, ht.2⟩ hc hq hy
    · rcases le_total c (R ((cl + ch) / 2)) with e | e
      · exact ih h.1 ht ⟨hc.1, e⟩ hq hy
      · exact ih h.2 ht ⟨e, hc.2⟩ hq hy
    · rcases le_total q (R ((ql + qh) / 2)) with e | e
      · exact ih h.1 ht hc ⟨hq.1, e⟩ hy
      · exact ih h.2 ht hc ⟨e, hq.2⟩ hy
    · rcases le_total y (R ((yl + yh) / 2)) with e | e
      · exact ih h.1 ht hc hq ⟨hy.1, e⟩
      · exact ih h.2 ht hc hq ⟨e, hy.2⟩

end TheoremM
