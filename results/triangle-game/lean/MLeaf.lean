import MBoxSound

/-!
# One leaf, and the last inequality, on real numbers

`leaf_bound`: the bound for the need of one leaf, tight in several places.
`core`: what the limits contradict, from `0 ≤ G`.
-/

namespace TheoremM

/-- A concave quadratic that is `≥ 0` at both ends of an interval is `≥ 0` on it. -/
lemma concave_interp {a b c h p : ℝ} (ha : 0 ≤ a) (p0 : 0 ≤ p) (ph : p ≤ h) (h0 : 0 ≤ c)
    (h1 : 0 ≤ -a * h ^ 2 + b * h + c) : 0 ≤ -a * p ^ 2 + b * p + c := by
  rcases p0.eq_or_lt with rfl | pp
  · simpa using h0
  have hh : 0 < h := pp.trans_le ph
  refine nonneg_of_mul_nonneg_right ?_ hh
  have : h * (-a * p ^ 2 + b * p + c) =
      (h - p) * c + p * (-a * h ^ 2 + b * h + c) + a * h * p * (h - p) := by ring
  rw [this]
  have : 0 ≤ h - p := sub_nonneg.2 ph
  positivity

/-- `ε ≤ q`. -/
lemma leaf_a {p X q : ℝ} (p0 : 0 ≤ p) (pX : p ≤ X - 1) (q1 : q ≤ 1) :
    (X ^ 2 - q ^ 2) * p ^ 2 ≤ (p ^ 2 + 2 * p) * (X - 1 / 2 - q / 2) ^ 2 := by
  have hB : 0 ≤ (X - 1 / 2 - q / 2) ^ 2 := sq_nonneg _
  have e1 : 0 ≤ (X + 1) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * (X - 1) := by
    have : (X + 1) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * (X - 1) =
        (1 - q) / 2 * (2 * (X - 1) ^ 2 + (X - 1) * (5 * (1 - q) / 2) + (1 - q)) := by ring
    rw [this]
    have h1 : 0 ≤ 1 - q := by linarith
    have h2 : 0 ≤ X - 1 := by linarith
    positivity
  have e2 : 0 ≤ (p + 2) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * p := by
    have := concave_interp (a := 0) (b := (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2))
      (c := 2 * (X - 1 / 2 - q / 2) ^ 2) le_rfl p0 pX (by positivity) (by linarith)
    linarith
  linarith [mul_nonneg p0 e2]

/-- `ε = q + 2d ≥ q`. -/
lemma leaf_b {p X q d : ℝ} (p0 : 0 ≤ p) (pX : p ≤ X - 1) (q0 : 0 ≤ q) (d0 : 0 ≤ d) (d1 : d ≤ (1 - q) / 2) :
    (X ^ 2 - q ^ 2) * (p + d) ^ 2 ≤ (p ^ 2 + 2 * p + 4 * d * (q + d)) * (X - 1 / 2 - q / 2) ^ 2 := by
  have h2 : 0 ≤ X - 1 := by linarith
  have h3 : 0 ≤ 1 - q := by linarith
  -- at `p = 0`
  have e0 : 0 ≤ 4 * d * (q + d) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * d ^ 2 := by
    have a1 : 0 ≤ 4 * (q + d) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * d := by
      have := concave_interp (a := 0) (b := 4 * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2))
        (c := 4 * q * (X - 1 / 2 - q / 2) ^ 2) le_rfl d0 d1 (by positivity) (by
          have : -0 * ((1 - q) / 2) ^ 2 + (4 * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2)) * ((1 - q) / 2) +
              4 * q * (X - 1 / 2 - q / 2) ^ 2 =
              (X - 1) * ((X - 1) * (3 + 5 * q) + 2 * (1 - q) * (1 + 2 * q)) / 2 := by ring
          rw [this]; positivity)
      linarith
    linarith [mul_nonneg d0 a1]
  -- at `p = X - 1`
  have e1 : 0 ≤ (X ^ 2 - 1 + 4 * d * (q + d)) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * (X - 1 + d) ^ 2 := by
    obtain ⟨g, hg⟩ : ∃ g, d = (1 - q) / 2 - g := ⟨(1 - q) / 2 - d, by ring⟩
    have g0 : 0 ≤ g := by linarith
    have g1 : g ≤ (1 - q) / 2 := by linarith
    have a1 : 0 ≤ (X ^ 2 - q ^ 2) * (2 * (X - 1 / 2 - q / 2) - g) - 4 * (1 - g) * (X - 1 / 2 - q / 2) ^ 2 := by
      have := concave_interp (a := 0) (b := 4 * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2))
        (c := 2 * (X - 1 / 2 - q / 2) * ((X - 1) ^ 2 + q * (1 - q))) le_rfl g0 g1
        (mul_nonneg (by linarith) (by positivity)) (by
          have : -0 * ((1 - q) / 2) ^ 2 + (4 * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2)) * ((1 - q) / 2) +
              2 * (X - 1 / 2 - q / 2) * ((X - 1) ^ 2 + q * (1 - q)) =
              (X - 1) * ((1 - q) + (X - 1) * (5 * (1 - q) / 2) + 2 * (X - 1) ^ 2) := by ring
          rw [this]; positivity)
      linarith
    have : (X ^ 2 - 1 + 4 * d * (q + d)) * (X - 1 / 2 - q / 2) ^ 2 - (X ^ 2 - q ^ 2) * (X - 1 + d) ^ 2 =
        g * ((X ^ 2 - q ^ 2) * (2 * (X - 1 / 2 - q / 2) - g) - 4 * (1 - g) * (X - 1 / 2 - q / 2) ^ 2) := by
      rw [hg]; ring
    rw [this]; exact mul_nonneg g0 a1
  have hA : 0 ≤ (X ^ 2 - q ^ 2) - (X - 1 / 2 - q / 2) ^ 2 := by
    have : (X ^ 2 - q ^ 2) - (X - 1 / 2 - q / 2) ^ 2 =
      (X - 1) * (1 + q) + (1 - q) * (3 + 5 * q) / 4 := by ring
    rw [this]; positivity
  have := concave_interp (b := 2 * (X - 1 / 2 - q / 2) ^ 2 - 2 * d * (X ^ 2 - q ^ 2)) hA p0 pX e0 (by linarith)
  linarith

/-- The bound for one leaf: `z` the weight of the set, `eo`, `ex` the leaf's weight of edges outside and inside,
`Q = zq`. -/
theorem leaf_bound {z D eo ex Q : ℝ} (z0 : 0 < z) (o0 : 0 ≤ eo) (o1 : eo ≤ D - z) (x1 : ex ≤ z)
    (Q0 : 0 ≤ Q) (Q1 : Q ≤ z) :
    √(D ^ 2 - Q ^ 2) * (eo + ex / 2 - Q / 2) ≤
      √(eo ^ 2 + 2 * z * eo + max (ex ^ 2 - Q ^ 2) 0) * (D - z / 2 - Q / 2) := by
  have hB : 0 ≤ D - z / 2 - Q / 2 := by linarith
  have hD : 0 ≤ D ^ 2 - Q ^ 2 := by nlinarith
  rcases le_total (eo + ex / 2 - Q / 2) 0 with hC | hC
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hC).trans (mul_nonneg (Real.sqrt_nonneg _) hB)
  have hm : 0 ≤ max (ex ^ 2 - Q ^ 2) 0 := le_max_right _ _
  have hA : 0 ≤ eo ^ 2 + 2 * z * eo + max (ex ^ 2 - Q ^ 2) 0 := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [mul_pow, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hA]
  have p0 : 0 ≤ eo / z := by positivity
  have pX : eo / z ≤ D / z - 1 := by rw [le_sub_iff_add_le, ← div_self z0.ne', ← add_div]; gcongr; linarith
  have q0 : 0 ≤ Q / z := by positivity
  have q1 : Q / z ≤ 1 := by rwa [div_le_one z0]
  have hz : 0 ≤ z ^ 4 := by positivity
  rcases le_total ex Q with h | h
  · have a1 := mul_le_mul_of_nonneg_left (leaf_a p0 pX q1) hz
    have a2 : z ^ 4 * (((D / z) ^ 2 - (Q / z) ^ 2) * (eo / z) ^ 2) = (D ^ 2 - Q ^ 2) * eo ^ 2 := by field_simp
    have a3 : z ^ 4 * (((eo / z) ^ 2 + 2 * (eo / z)) * (D / z - 1 / 2 - Q / z / 2) ^ 2) =
        (eo ^ 2 + 2 * z * eo) * (D - z / 2 - Q / 2) ^ 2 := by field_simp
    rw [a2, a3] at a1
    have a4 : (eo + ex / 2 - Q / 2) ^ 2 ≤ eo ^ 2 := pow_le_pow_left₀ hC (by linarith) 2
    calc _ ≤ (D ^ 2 - Q ^ 2) * eo ^ 2 := by gcongr
      _ ≤ _ := a1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have d0 : 0 ≤ (ex - Q) / (2 * z) := div_nonneg (by linarith) (by positivity)
    have d1 : (ex - Q) / (2 * z) ≤ (1 - Q / z) / 2 := by
      have : (1 - Q / z) / 2 = (z - Q) / (2 * z) := by field_simp
      rw [this]; gcongr
    have a1 := mul_le_mul_of_nonneg_left (leaf_b p0 pX q0 d0 d1) hz
    have a2 : z ^ 4 * (((D / z) ^ 2 - (Q / z) ^ 2) * (eo / z + (ex - Q) / (2 * z)) ^ 2) =
        (D ^ 2 - Q ^ 2) * (eo + ex / 2 - Q / 2) ^ 2 := by field_simp; ring
    have a3 : z ^ 4 * (((eo / z) ^ 2 + 2 * (eo / z) + 4 * ((ex - Q) / (2 * z)) * (Q / z + (ex - Q) / (2 * z))) *
        (D / z - 1 / 2 - Q / z / 2) ^ 2) =
        (eo ^ 2 + 2 * z * eo + (ex ^ 2 - Q ^ 2)) * (D - z / 2 - Q / 2) ^ 2 := by field_simp; ring
    rw [a2, a3] at a1
    refine a1.trans ?_
    gcongr
    exact le_max_left _ _

lemma P_sqrt {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : 1 - x * P x ≤ √(1 - x) := by
  apply Real.le_sqrt_of_sq_le
  have e : 1 - x - (1 - x * P x) ^ 2 =
      x ^ 4 * (1 - x) * (140 + 56 * x + 35 * x ^ 2 + 25 * x ^ 3) / 256 := by unfold P; ring
  have : 0 ≤ 1 - x := by linarith
  have : 0 ≤ x ^ 4 * (1 - x) * (140 + 56 * x + 35 * x ^ 2 + 25 * x ^ 3) / 256 := by positivity
  linarith

/-- The first six terms of the chance series. -/
noncomputable def L6 (n : ℝ) : ℝ := n + n ^ 2 + 4 / 3 * n ^ 3 + 2 * n ^ 4 + 16 / 5 * n ^ 5 + 16 / 3 * n ^ 6

lemma L6_mono {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) : L6 a ≤ L6 b := by unfold L6; gcongr

lemma L6_lip {x d : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (d0 : 0 ≤ d) (d1 : d ≤ 1 / 100) : L6 (x + d) ≤ L6 x + 10 * d := by
  -- a difference of powers is at most `d·m·(x+d)^(m-1)`
  have y1 : x + d ≤ 51 / 100 := by linarith
  have key : ∀ m : ℕ, (x + d) ^ (m + 1) ≤ x ^ (m + 1) + d * ((m + 1) * (51 / 100) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ x + d by linarith)
      have h2 : x ^ (m + 1) ≤ (51 / 100) ^ (m + 1) := by gcongr; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 d0
      have h4 := mul_le_mul_of_nonneg_left y1 (show 0 ≤ d * ((m + 1) * (51 / 100) ^ m) by positivity)
      push_cast
      calc (x + d) ^ (m + 1 + 1) = (x + d) ^ (m + 1) * (x + d) := pow_succ _ _
        _ ≤ (x ^ (m + 1) + d * ((m + 1) * (51 / 100) ^ m)) * (x + d) := h1
        _ = x ^ (m + 1 + 1) + d * x ^ (m + 1) + d * ((m + 1) * (51 / 100) ^ m) * (x + d) := by ring
        _ ≤ x ^ (m + 1 + 1) + d * (51 / 100) ^ (m + 1) + d * ((m + 1) * (51 / 100) ^ m) * (51 / 100) := by linarith
        _ = _ := by ring
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  have k5 := key 5
  norm_num at k1 k2 k3 k4 k5
  unfold L6
  linarith

theorem core {t z q y : ℝ} (hG : 0 ≤ G t (z / (1 - t)) q y) (t1 : t < 1) (z0 : 0 < z)
    (z1 : z ≤ 1 - t) (q0 : 0 ≤ q) (q1 : q ≤ 1) (y1 : y ≤ 1) :
    z * (1 - (1 + kap t) * √((1 - t) ^ 2 - (z * q) ^ 2) * (1 - y)) ≤
      L6 (z * t + (1 + kap t) ^ 2 * (z * q) ^ 2 / 2 - ((1 + kap t) ^ 2 - 1) * z ^ 2 / 2 +
        y * (z * (1 - t - z * (1 + q) / 2))) := by
  have hD : 0 < 1 - t := by linarith
  set c := z / (1 - t) with hc
  have hz : z = c * (1 - t) := by rw [hc]; field_simp
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 := by rw [hc, div_le_one hD]; exact z1
  have x1 : (c * q) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    ((mul_le_mul c1 q1 q0 zero_le_one).trans_eq (one_mul 1))
  have e1 : √((1 - t) ^ 2 - (z * q) ^ 2) = (1 - t) * √(1 - (c * q) ^ 2) := by
    rw [show (1 - t) ^ 2 - (z * q) ^ 2 = (1 - t) ^ 2 * (1 - (c * q) ^ 2) by rw [hz]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le]
  have e2 := P_sqrt (sq_nonneg (c * q)) x1
  have k0 : 0 ≤ kap t := sq_nonneg _
  have e3 : z * (1 - (1 + kap t) * ((1 - t) * √(1 - (c * q) ^ 2)) * (1 - y)) ≤
      z * (1 - (1 + kap t) * ((1 - t) * (1 - (c * q) ^ 2 * P ((c * q) ^ 2))) * (1 - y)) := by
    have : 0 ≤ 1 - y := by linarith
    gcongr
  have e4 : z * t + (1 + kap t) ^ 2 * (z * q) ^ 2 / 2 - ((1 + kap t) ^ 2 - 1) * z ^ 2 / 2 +
        y * (z * (1 - t - z * (1 + q) / 2)) = c * (1 - t) * NN t c q y := by
    rw [hz]; unfold NN; ring
  rw [e1, e4]
  refine e3.trans ?_
  have e5 : L6 (c * (1 - t) * NN t c q y) -
      z * (1 - (1 + kap t) * ((1 - t) * (1 - (c * q) ^ 2 * P ((c * q) ^ 2))) * (1 - y)) = z ^ 2 * G t c q y := by
    have a1 : L6 (c * (1 - t) * NN t c q y) = c * (1 - t) * NN t c q y +
        z ^ 2 * Ser (NN t c q y) (c * (1 - t) * NN t c q y) := by rw [hz]; unfold L6 Ser; ring
    rw [a1]
    unfold G
    generalize Ser (NN t c q y) (c * (1 - t) * NN t c q y) = V
    generalize P ((c * q) ^ 2) = P'
    rw [hz]; unfold NN
    field_simp
    ring
  have : 0 ≤ z ^ 2 * G t c q y := by positivity
  linarith

end TheoremM
