import MBoxRuns

/-!
# The inequalities of Theorem M on real numbers

`G_nonneg`: the function `G` is `≥ 0` everywhere, by hand for `t ≤ 1/16` and by boxes elsewhere.
`leaf`: the bound for one leaf. `core`: the inequality that the limits contradict.
-/

namespace TheoremM

/-! ### Small `t` by hand -/

lemma P_le {x a : ℝ} (x0 : 0 ≤ x) (hx : x ≤ a) : P x ≤ 1 / 2 + x * (1 / 8 + a / 16 + 5 * a ^ 2 / 16) := by
  have h1 : x ^ 2 ≤ a ^ 2 := by gcongr
  have h2 : x * x ≤ x * a := by gcongr
  have h3 : x * x ^ 2 ≤ x * a ^ 2 := by gcongr
  unfold P
  linarith [show x ^ 3 = x * x ^ 2 by ring, show x ^ 2 = x * x by ring]

lemma Ser_ge {N n : ℝ} (hn : 0 ≤ n) : N ^ 2 ≤ Ser N n := by
  unfold Ser
  have : 0 ≤ n * (4 / 3 + n * (2 + n * (16 / 5 + n * (16 / 3)))) := by positivity
  nlinarith [sq_nonneg N]

lemma G_ge {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1) (q1 : q ≤ 1) (y0 : 0 ≤ y) :
    (1 + kap t) * q ^ 2 * ((1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) +
      kap t * ((1 - y) / c - (1 + kap t / 2)) - y * (1 + q) / 2 + NN t c q y ^ 2 ≤ G t c q y := by
  have h1 := NN_nonneg t0 t1 c0.le c1 q1 y0
  have h2 : 0 ≤ c * (1 - t) * NN t c q y := mul_nonneg (mul_nonneg c0.le (by linarith)) h1
  have := Ser_ge (N := NN t c q y) h2
  unfold G
  linarith

lemma small_c_poly {y M : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (h1 : y / 2 ≤ M) (h2 : y - 9 / 2000 ≤ M) :
    0 ≤ 3 / 2 * M * (1 - y) - y / 2 - 2721 / 10000 * y ^ 2 + 99 / 100 * M ^ 2 := by
  rcases le_total y (1 / 5) with h | h
  · have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 y1)
    nlinarith [sq_nonneg M]
  · have a1 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 y1)
    have a2 : (y - 9 / 2000) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 y1)]

set_option maxHeartbeats 800000 in
/-- `t ≤ 1/16`, `c ≤ 1/2`. -/
lemma G_small_c {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 16) (c0 : 0 < c) (c1 : c ≤ 1 / 2) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t) : 0 ≤ G t c q y := by
  refine le_trans ?_ (G_ge t0 (by linarith) c0 (by linarith) q1 y0)
  obtain ⟨k0, k1, -⟩ := kap_bounds t0 (by linarith)
  have hk : kap t = t ^ 2 * (1 - t) ^ 2 := by unfold kap; ring
  have hB : 1 - c ≤ 1 - c * (1 + q) / 2 := by nlinarith
  have tt : t ^ 2 ≤ t / 16 := by nlinarith
  -- the leaves' term
  have e1 : 23 / 100 * q ^ 2 - 1 / 10000 * q ^ 2 ≤
      (1 + kap t) * q ^ 2 * ((1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) := by
    have hcq : c * q ≤ 1 / 2 := by nlinarith
    have hx : (c * q) ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg c0.le q0]
    have h1 := P_le (sq_nonneg (c * q)) hx
    have h2 : P ((c * q) ^ 2) ≤ 5402 / 10000 := by nlinarith
    have h0 : 0 ≤ P ((c * q) ^ 2) := by unfold P; positivity
    have h3 : c * P ((c * q) ^ 2) ≤ 2701 / 10000 := by nlinarith
    have h4 : (1 - y) * (c * P ((c * q) ^ 2)) ≤ 2701 / 10000 := by
      have : 0 ≤ c * P ((c * q) ^ 2) := by positivity
      nlinarith
    have h5 : 2299 / 10000 ≤ (1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2)) := by linarith
    have h6 : q ^ 2 ≤ (1 + kap t) * q ^ 2 := by nlinarith [sq_nonneg q]
    have := mul_le_mul h6 h5 (by norm_num) (by positivity)
    linarith
  -- `N`
  have e2 : t * (1 - 51 / 100 * t) + (1 - t) * (y * (1 - c)) ≤ NN t c q y := by
    unfold NN
    have h1 : y * (1 - c) ≤ y * (1 - c * (1 + q) / 2) := by gcongr
    have h2 : -(51 / 100 * t ^ 2) ≤ c / 2 * ((1 + kap t) ^ 2 * q ^ 2 - (2 * kap t + kap t ^ 2)) := by
      have a1 : 0 ≤ c / 2 * ((1 + kap t) ^ 2 * q ^ 2) := by positivity
      have a2 : c * (2 * kap t + kap t ^ 2) ≤ 1 / 2 * (2 * kap t + kap t ^ 2) := by gcongr
      have a3 : kap t ^ 2 ≤ 1 / 100 * kap t := by nlinarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 1 - t by linarith)
    nlinarith [mul_nonneg t0 (sq_nonneg t)]
  set al := t * (1 - 51 / 100 * t) with hal
  set be := (1 - t) * (y * (1 - c)) with hbe
  have al0 : 0 ≤ al := mul_nonneg t0 (by linarith)
  have be0 : 0 ≤ be := mul_nonneg (by linarith) (mul_nonneg y0 (by linarith))
  have e3 : (al + be) ^ 2 ≤ NN t c q y ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
  -- `al²` pays for `κ + κ²/2`
  have e4 : kap t * (1 + kap t / 2) ≤ al ^ 2 := by
    have a1 : kap t * (1 + kap t / 2) ≤ t ^ 2 * (1 - t) ^ 2 * (1 + t ^ 2 / 2) := by
      rw [← hk]; gcongr
    refine a1.trans ?_
    have a2 : al ^ 2 = t ^ 2 * (1 - 51 / 100 * t) ^ 2 := by rw [hal]; ring
    rw [a2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    nlinarith [mul_nonneg t0 (sq_nonneg t), mul_nonneg t0 t0, mul_nonneg (mul_nonneg t0 (sq_nonneg t)) t0]
  -- the constraint
  have e5 : 2 * (1 - t) ^ 4 * (y * (1 - c)) ≤ kap t / c := by
    rw [le_div_iff₀ c0, hk]
    have a1 : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c))) ≤ t * t := by
      refine le_trans ?_ hcon
      have : 0 ≤ c * (1 - t) * (1 - t) := mul_nonneg (mul_nonneg c0.le (by linarith)) (by linarith)
      gcongr
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg (1 - t))]
  have e6 : 3 / 4 ≤ (1 - t) ^ 4 := by
    have : (15 / 16 : ℝ) ^ 4 ≤ (1 - t) ^ 4 := by gcongr; linarith
    linarith [show (3 : ℝ) / 4 ≤ (15 / 16) ^ 4 by norm_num]
  have e7 : y * c ≤ 9 / 2000 := by
    have a1 : (15 / 16 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by gcongr; linarith
    have a2 : 1 / 2 * (y * c) ≤ y * c * (1 - c * (1 + q) / 2) := by
      have : 0 ≤ y * c := mul_nonneg y0 c0.le
      nlinarith
    have a3 : 0 ≤ y * c * (1 - c * (1 + q) / 2) := le_trans (by positivity) a2
    have a4 := mul_le_mul_of_nonneg_right a1 a3
    have a5 : t * t ≤ 1 / 256 := by nlinarith
    nlinarith
  set m := 1 - c with hm
  have yc : y * m = y - y * c := by rw [hm]; ring
  have ym0 : 0 ≤ y * m := mul_nonneg y0 (by linarith)
  have e8 : 3 / 2 * (y * m) * (1 - y) ≤ kap t * ((1 - y) / c) := by
    have : kap t * ((1 - y) / c) = kap t / c * (1 - y) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    refine le_trans ?_ e5
    nlinarith
  have e9 : 99 / 100 * (y * m) ^ 2 ≤ 2 * al * be + be ^ 2 := by
    have a1 : y * m ≤ 1 := by nlinarith
    have a2 : 2 * al * be + be ^ 2 = (y * m) * (1 - t) * (2 * al + (1 - t) * (y * m)) := by rw [hbe]; ring
    have a3 : 2 * al * (y * m) ≤ 2 * al * 1 := by gcongr
    have a4 : 99 / 100 * (y * m) ≤ (1 - t) * (2 * al + (1 - t) * (y * m)) := by
      have a5 : 99 / 100 ≤ (1 - t) * (2 * al + (1 - t)) := by rw [hal]; nlinarith [mul_nonneg t0 (sq_nonneg t)]
      have a6 : (1 - t) * (2 * al * (y * m) + (1 - t) * (y * m)) ≤ (1 - t) * (2 * al + (1 - t) * (y * m)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a7 := mul_le_mul_of_nonneg_right a5 ym0
      linarith
    rw [a2]
    have := mul_le_mul_of_nonneg_left a4 ym0
    linarith
  have e10 : -(2721 / 10000 * y ^ 2) ≤ 2299 / 10000 * q ^ 2 - y * q / 2 := by
    nlinarith [sq_nonneg (q - 2500 / 2299 * y), sq_nonneg y]
  have e12 : 0 ≤ 3 / 2 * (y * m) * (1 - y) - y / 2 - 2721 / 10000 * y ^ 2 + 99 / 100 * (y * m) ^ 2 := by
    refine small_c_poly y0 y1 ?_ ?_
    · have := mul_nonneg y0 (sub_nonneg.2 c1)
      rw [yc]; linarith
    · rw [yc]; linarith
  have e13 : kap t * ((1 - y) / c - (1 + kap t / 2)) = kap t * ((1 - y) / c) - kap t * (1 + kap t / 2) := by ring
  have e14 : (al + be) ^ 2 = al ^ 2 + (2 * al * be + be ^ 2) := by ring
  rw [e13]
  linarith

set_option maxHeartbeats 800000 in
/-- `t ≤ 1/16`, `c ≥ 1/2`, `q ≤ 3/10`. -/
lemma G_small_q {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 16) (c0 : 1 / 2 ≤ c) (c1 : c ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 3 / 10) (y0 : 0 ≤ y)
    (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t) : 0 ≤ G t c q y := by
  have c0' : 0 < c := by linarith
  refine le_trans ?_ (G_ge t0 (by linarith) c0' c1 (by linarith) y0)
  obtain ⟨k0, k1, -⟩ := kap_bounds t0 (by linarith)
  have hk : kap t = t ^ 2 * (1 - t) ^ 2 := by unfold kap; ring
  have tt : t ^ 2 ≤ 1 / 256 := by nlinarith
  have q2 : 0 ≤ q ^ 2 := sq_nonneg q
  have q3 : q ^ 2 ≤ 9 / 100 := by nlinarith
  have d1 : 87 / 100 ≤ (1 - t) ^ 2 := by nlinarith
  -- `y` is small
  have y2 : c * (1 - q) * y * (87 / 100) ≤ t ^ 2 := by
    have a1 : (1 - q) / 2 ≤ 1 - c * (1 + q) / 2 := by nlinarith
    have a2 : 0 ≤ c * (1 - q) * y := mul_nonneg (mul_nonneg c0'.le (by linarith)) y0
    have a3 := mul_le_mul_of_nonneg_left d1 a2
    have a4 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * (c * (1 - t) ^ 2 * y) by positivity)
    nlinarith
  have y3 : y ≤ 33 / 10 * t ^ 2 := by
    have : 7 / 20 * y ≤ c * (1 - q) * y := by
      refine mul_le_mul_of_nonneg_right ?_ y0
      nlinarith
    linarith
  have y4 : c * (y * (1 + q) / 2) ≤ (17 / 20 + 173 / 50 * q ^ 2) * t ^ 2 := by
    have a1 : (1 + q) * (50 / 87) ≤ (1 - q) * (17 / 20 + 173 / 50 * q ^ 2) := by
      nlinarith [sq_nonneg (q - 147 / 500), mul_nonneg q0 (sub_nonneg.2 q1), mul_nonneg q2 (sub_nonneg.2 q1)]
    have a2 : (1 - q) * (c * (y * (1 + q) / 2)) ≤ (1 - q) * ((17 / 20 + 173 / 50 * q ^ 2) * t ^ 2) := by
      have a3 := mul_le_mul_of_nonneg_right a1 (sq_nonneg t)
      have a4 := mul_le_mul_of_nonneg_right y2 (show 0 ≤ (1 + q) * (50 / 87) by positivity)
      linarith
    exact le_of_mul_le_mul_left a2 (by linarith)
  -- the leaves' term
  have e1 : q ^ 2 * ((1 - c) / 2) - 27 / 200 * q ^ 4 ≤
      (1 + kap t) * q ^ 2 * ((1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) := by
    have hx : (c * q) ^ 2 ≤ q ^ 2 := by gcongr; nlinarith
    have h1 := P_le (sq_nonneg (c * q)) (hx.trans q3)
    have h2 : P ((c * q) ^ 2) ≤ 1 / 2 + 267 / 2000 * q ^ 2 := by linarith
    have h0 : 0 ≤ P ((c * q) ^ 2) := by unfold P; positivity
    have h3 : c * P ((c * q) ^ 2) ≤ c / 2 + 267 / 2000 * q ^ 2 := by nlinarith
    have h4 : (1 - y) * (c * P ((c * q) ^ 2)) ≤ c / 2 + 267 / 2000 * q ^ 2 := by
      have : 0 ≤ c * P ((c * q) ^ 2) := by positivity
      nlinarith
    have h5 : (1 - c) / 2 - 267 / 2000 * q ^ 2 ≤ (1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2)) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (1 + kap t) * q ^ 2 by positivity)
    have h7 : 0 ≤ kap t * q ^ 2 * ((1 - c) / 2) := by
      have : 0 ≤ (1 - c) / 2 := by linarith
      positivity
    have h8 : kap t * (q ^ 2 * q ^ 2) ≤ 1 / 256 * (q ^ 2 * q ^ 2) := by gcongr; linarith
    have h9 : 0 ≤ q ^ 2 * q ^ 2 := by positivity
    have h10 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    rw [h10]
    linarith
  -- `N`
  have e2 : t * (1 - 101 / 100 * t) + (1 - t) * (c * q ^ 2 / 2) ≤ NN t c q y := by
    unfold NN
    have h1 : 0 ≤ y * (1 - c * (1 + q) / 2) := mul_nonneg y0 (by nlinarith)
    have h2 : c * q ^ 2 / 2 - 101 / 100 * t ^ 2 ≤
        c / 2 * ((1 + kap t) ^ 2 * q ^ 2 - (2 * kap t + kap t ^ 2)) := by
      have a1 : c / 2 * q ^ 2 ≤ c / 2 * ((1 + kap t) ^ 2 * q ^ 2) := by
        have : 1 ≤ (1 + kap t) ^ 2 := by nlinarith
        gcongr
        nlinarith
      have a2 : c * (2 * kap t + kap t ^ 2) ≤ 1 * (2 * kap t + kap t ^ 2) := by gcongr
      have a3 : kap t ^ 2 ≤ 1 / 100 * kap t := by nlinarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 1 - t by linarith)
    nlinarith [mul_nonneg t0 (sq_nonneg t)]
  have e3 : 87 / 100 * t ^ 2 + 87 / 100 * t * (c * q ^ 2) + 87 / 400 * (c * q ^ 2) ^ 2 ≤ NN t c q y ^ 2 := by
    have cq : 0 ≤ c * q ^ 2 := by positivity
    have a0 : 0 ≤ t * (1 - 101 / 100 * t) := mul_nonneg t0 (by linarith)
    have a1 := pow_le_pow_left₀ (add_nonneg a0 (mul_nonneg (show 0 ≤ 1 - t by linarith)
      (show 0 ≤ c * q ^ 2 / 2 by positivity))) e2 2
    refine le_trans ?_ a1
    have b1 : 87 / 100 * t ^ 2 ≤ (t * (1 - 101 / 100 * t)) ^ 2 := by
      have : 87 / 100 ≤ (1 - 101 / 100 * t) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    have b2 : 87 / 100 * t ≤ t * (1 - 101 / 100 * t) * (1 - t) := by
      have : 87 / 100 ≤ (1 - 101 / 100 * t) * (1 - t) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this t0]
    have b3 := mul_le_mul_of_nonneg_right b2 cq
    have b4 := mul_le_mul_of_nonneg_right d1 (sq_nonneg (c * q ^ 2))
    nlinarith
  -- together, times `c`
  have key : 0 ≤ c * ((1 + kap t) * q ^ 2 * ((1 + kap t) / 2 - (1 - y) * (c * P ((c * q) ^ 2))) +
      kap t * ((1 - y) / c - (1 + kap t / 2)) - y * (1 + q) / 2 + NN t c q y ^ 2) := by
    have f1 := mul_le_mul_of_nonneg_left e1 c0'.le
    have f2 := mul_le_mul_of_nonneg_left e3 c0'.le
    have f3 : c * (kap t * ((1 - y) / c - (1 + kap t / 2))) = kap t * (1 - y) - kap t * c * (1 + kap t / 2) := by
      field_simp
    have f4 : 87 / 100 * t ^ 2 * (1 - c) - 15 / 1000 * t ^ 2 ≤ kap t * (1 - y) - kap t * c * (1 + kap t / 2) := by
      have g1 : 87 / 100 * t ^ 2 ≤ kap t := by rw [hk]; nlinarith [mul_le_mul_of_nonneg_left d1 (sq_nonneg t)]
      have g2 : kap t * y ≤ t ^ 2 * (33 / 10 * t ^ 2) := by gcongr
      have g3 : t ^ 2 * t ^ 2 ≤ t ^ 2 * (1 / 256) := by gcongr
      have g4 : kap t * kap t ≤ t ^ 2 * t ^ 2 := by gcongr
      have g5 : c * (kap t * kap t) ≤ 1 * (kap t * kap t) := by gcongr
      have g6 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ 1 - c by linarith)
      linarith
    have f5 : 0 ≤ c * (q ^ 2 * ((1 - c) / 2) - 27 / 200 * q ^ 4 + 87 / 400 * (c * q ^ 2) ^ 2) := by
      have : q ^ 2 * ((1 - c) / 2) - 27 / 200 * q ^ 4 + 87 / 400 * (c * q ^ 2) ^ 2 =
        q ^ 2 * ((1 - c) / 2 - 27 / 200 * q ^ 2 + 87 / 400 * c ^ 2 * q ^ 2) := by ring
      rw [this]
      refine mul_nonneg c0'.le (mul_nonneg q2 ?_)
      nlinarith [mul_nonneg q2 (show 0 ≤ 1 - c by linarith)]
    have f6 : 173 / 50 * q ^ 2 * t ^ 2 ≤ c * (87 / 100 * t * (c * q ^ 2)) := by
      have g1 : 16 * t ^ 2 ≤ t := by nlinarith
      have g2 : 1 / 4 ≤ c ^ 2 := by nlinarith
      have g3 := mul_le_mul_of_nonneg_left g1 q2
      have g4 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ t * q ^ 2 by positivity)
      have g5 : 0 ≤ t * q ^ 2 := by positivity
      linarith
    have f7 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  exact nonneg_of_mul_nonneg_right key c0'

/-- **`G ≥ 0`.** -/
theorem G_nonneg {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t) :
    0 ≤ G t c q y := by
  rcases le_total t (1 / 16) with h | h
  · rcases le_total c (1 / 2) with hc | hc
    · exact G_small_c t0 h c0 hc q0 q1 y0 y1 hcon
    · rcases le_total q (3 / 10) with hq | hq
      · exact G_small_q t0 h hc c1 q0 hq y0 hcon
      · exact G_boxes t0 t1 c0 c1 q0 q1 y0 y1 hcon (.inr ⟨hc, hq⟩)
  · exact G_boxes t0 t1 c0 c1 q0 q1 y0 y1 hcon (.inl h)

end TheoremM
