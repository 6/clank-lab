import Mathlib

/-!
# Real inequalities and the choice of the sizes
-/

namespace DensityShiftD

open Filter Topology

/-- Convexity with a quadratic gain, from Bernoulli's inequality for the exponent `a/2 ≥ 1`. -/
lemma convex_gain {a : ℝ} (ha : 2 ≤ a) {M t : ℝ} (hM : 0 < M) (ht : -M ≤ t)
    (ht2 : 0 ≤ 2 * M + a * t) :
    M ^ a + a * M ^ (a - 1) * t + M ^ (a - 2) * t ^ 2 ≤ (M + t) ^ a := by
  have hx : -1 ≤ t / M := by rw [le_div_iff₀ hM]; linarith
  have h1 : 1 + a / 2 * (t / M) ≤ (1 + t / M) ^ (a / 2) :=
    one_add_mul_self_le_rpow_one_add hx (by linarith)
  have h0 : 0 ≤ 1 + a / 2 * (t / M) := by
    have : 1 + a / 2 * (t / M) = (2 * M + a * t) / (2 * M) := by field_simp
    rw [this]; positivity
  have h2 : (1 + a / 2 * (t / M)) ^ 2 ≤ (1 + t / M) ^ a := by
    calc _ ≤ ((1 + t / M) ^ (a / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (1 + t / M) ^ a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  have h3 : 1 + a * (t / M) + (t / M) ^ 2 ≤ (1 + t / M) ^ a := by
    refine le_trans ?_ h2
    have : 1 ≤ a ^ 2 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (t / M))]
  have h4 : (M + t) ^ a = M ^ a * (1 + t / M) ^ a := by
    rw [← Real.mul_rpow hM.le (by linarith)]; congr 1; field_simp
  have e1 : M ^ (a - 1) = M ^ a / M := by rw [Real.rpow_sub hM, Real.rpow_one]
  have e2 : M ^ (a - 2) = M ^ a / M ^ 2 := by
    rw [Real.rpow_sub hM]; norm_num
  rw [h4, e1, e2]
  have h5 : 0 < M ^ a := Real.rpow_pos_of_pos hM a
  calc _ = M ^ a * (1 + a * (t / M) + (t / M) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5.le

/-- The sizes. -/
lemma exists_sizes (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (h1 : (d : ℝ) - 1 < a) (h2 : a < d)
    (ρ : ℕ) (hρ : 1 ≤ ρ) {θ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (hε : 0 < ε) (T : ℝ) :
    ∃ m Q : ℕ, 3 ≤ m ∧ ∃ E M : ℝ, E = (m : ℝ) ^ d + 1 ∧ M = Q * E ∧ T ≤ M ∧
      E * (1 + θ) ≤ M ^ (d - a) ∧ M ^ (d - a) ≤ E * (1 + 4 * θ) ∧ ρ * E ≤ ε * M ∧
      (4 : ℝ) ^ d * d ^ 2 * ((ρ * E) ^ (d - 3) * ρ) + d + 3 ≤ M ^ (a - 2) ∧
      M ^ (d - 1) ≤ ε * M ^ a := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  set p : ℝ := d - a with hp
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  -- conditions on `M` alone
  set c : ℝ := (4 : ℝ) ^ d * d ^ 2 * (ρ ^ (d - 3) * ρ) with hc
  set r : ℝ := p * (d - 3 : ℕ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hra : r < a - 2 := by
    have h3 : ((d - 3 : ℕ) : ℝ) = d - 3 := by push_cast [Nat.cast_sub hd]; ring
    rw [hr, h3]; nlinarith
  have hc0 : 0 ≤ c := by positivity
  have ev1 : ∀ᶠ M : ℝ in atTop, c + d + 3 ≤ M ^ (a - 2 - r) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have ev2 : ∀ᶠ M : ℝ in atTop, 1 / ε ≤ M ^ (a - (d - 1)) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (ev1.and (ev2.and (eventually_ge_atTop (1 : ℝ))))
  -- conditions on `E`
  set δ : ℝ := min (θ / 2) (ε / (2 * ρ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have ev3 : ∀ᶠ E : ℝ in atTop, 1 / δ ≤ E ^ (1 / p - 1) :=
    (tendsto_rpow_atTop (by rw [sub_pos, lt_div_iff₀ hp0]; linarith)).eventually_ge_atTop _
  obtain ⟨E0, hE0⟩ := eventually_atTop.1 ev3
  obtain ⟨m, hm⟩ := exists_nat_ge (max 3 (max E0 (max (2 * M0) (2 * T))))
  have hm3 : (3 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hmE : E0 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmM : 2 * M0 ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hmT : 2 * T ≤ m :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  set E : ℝ := (m : ℝ) ^ d + 1 with hE
  have hEm : (m : ℝ) ≤ E := by
    have : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ d := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at this; linarith
  have hE1 : 1 ≤ E := by linarith
  have hEpos : 0 < E := by linarith
  set X : ℝ := ((1 + 2 * θ) * E) ^ (1 / p) with hX
  have hXp : X ^ p = (1 + 2 * θ) * E := by
    rw [hX, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hX0 : 0 < X := by positivity
  have hEX : E ≤ δ * X := by
    have a1 := hE0 E (hmE.trans hEm)
    have a2 : E ^ (1 / p) ≤ X := by
      have : 0 ≤ 2 * θ * E := by positivity
      rw [hX]; exact Real.rpow_le_rpow hEpos.le (by linarith) (by positivity)
    have a3 : E ^ (1 / p) = E ^ (1 / p - 1) * E := by
      rw [Real.rpow_sub_one hEpos.ne']; field_simp
    have a4 : 1 / δ * E ≤ X := by
      refine le_trans ?_ a2; rw [a3]; exact mul_le_mul_of_nonneg_right a1 hEpos.le
    calc E = δ * (1 / δ * E) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a4 hδ0.le
  have hδ1 : δ ≤ θ / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * ρ) := min_le_right _ _
  set Q : ℕ := ⌊X / E⌋₊ with hQ
  set M : ℝ := Q * E with hM
  have hMX : M ≤ X := by
    have := Nat.floor_le (show 0 ≤ X / E by positivity)
    rwa [le_div_iff₀ hEpos] at this
  have hXM : X ≤ M + E := by
    have := (Nat.lt_floor_add_one (X / E)).le
    rw [div_le_iff₀ hEpos] at this
    rw [hM, hQ]; linarith
  have hMX2 : X * (1 - δ) ≤ M := by
    have : X * (1 - δ) = X - δ * X := by ring
    linarith
  have hδX : δ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right (by linarith) hX0.le
  have hM2 : X / 2 ≤ M := by linarith
  have hME : E / 2 ≤ M := by
    have : E ≤ X := by linarith
    linarith
  have hMpos : 0 < M := by linarith
  have hMM0 : M0 ≤ M := by linarith
  obtain ⟨b1, b2, b3⟩ := hM0 M hMM0
  have hup : M ^ p ≤ (1 + 2 * θ) * E := by
    rw [← hXp]; exact Real.rpow_le_rpow hMpos.le hMX hp0.le
  have hlow : E * (1 + θ) ≤ M ^ p := by
    have c1 : (X * (1 - δ)) ^ p ≤ M ^ p :=
      Real.rpow_le_rpow (mul_nonneg hX0.le (by linarith)) hMX2 hp0.le
    have c2 : 1 - δ ≤ (1 - δ) ^ p := by
      have := Real.rpow_le_rpow_of_exponent_ge (x := 1 - δ) (by linarith) (by linarith) hp1.le
      rwa [Real.rpow_one] at this
    rw [Real.mul_rpow hX0.le (by linarith), hXp] at c1
    refine le_trans ?_ c1
    have c3 : (1 + 2 * θ) * E * (1 - θ / 2) ≤ (1 + 2 * θ) * E * (1 - δ) ^ p :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans ?_ c3
    have : 0 ≤ E * (θ * (1 / 2 - θ)) := by
      have : 0 ≤ θ * (1 / 2 - θ) := mul_nonneg hθ.le (by linarith)
      positivity
    have e : (1 + 2 * θ) * E * (1 - θ / 2) = E * (1 + θ) + E * (θ * (1 / 2 - θ)) := by ring
    linarith
  have hθE : 0 ≤ θ * E := by positivity
  refine ⟨m, Q, by exact_mod_cast hm3, E, M, rfl, rfl, by linarith, hlow, ?_, ?_, ?_, ?_⟩
  · linarith
  · have : ρ * E ≤ ρ * (ε / (2 * ρ) * X) := by
      refine mul_le_mul_of_nonneg_left (hEX.trans ?_) (by linarith)
      exact mul_le_mul_of_nonneg_right hδ2 hX0.le
    refine this.trans ?_
    have h3 : ρ * (ε / (2 * ρ) * X) = ε * (X / 2) := by field_simp
    rw [h3]; exact mul_le_mul_of_nonneg_left hM2 hε.le
  · have hEp : E ≤ M ^ p := by linarith
    have g1 : E ^ (d - 3) ≤ M ^ r := by
      calc E ^ (d - 3) ≤ (M ^ p) ^ (d - 3) := pow_le_pow_left₀ hEpos.le hEp _
        _ = M ^ r := by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    have g2 : 1 ≤ M ^ r := Real.one_le_rpow b3 hr0
    have g3 : M ^ (a - 2) = M ^ (a - 2 - r) * M ^ r := by
      rw [← Real.rpow_add hMpos]; congr 1; ring
    rw [g3, mul_pow]
    calc (4 : ℝ) ^ d * d ^ 2 * ((ρ ^ (d - 3) * E ^ (d - 3)) * ρ) + d + 3
        = c * E ^ (d - 3) + (d + 3) * 1 := by rw [hc]; ring
      _ ≤ c * M ^ r + (d + 3) * M ^ r := by gcongr
      _ = (c + d + 3) * M ^ r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b1 (by positivity)
  · have g1 : M ^ a = M ^ (a - (d - 1)) * M ^ (d - 1) := by
      rw [← Real.rpow_natCast M (d - 1), ← Real.rpow_add hMpos]
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [g1, ← mul_assoc]
    have g2 : 1 ≤ ε * M ^ (a - (d - 1)) := by
      rw [div_le_iff₀ hε] at b2; linarith
    have g3 : 0 < M ^ (d - 1) := by positivity
    exact le_mul_of_one_le_left g3.le g2

end DensityShiftD
