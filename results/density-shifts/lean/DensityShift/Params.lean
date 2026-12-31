import DensityShift.Numeric

/-!
# Choice of the constants
-/

namespace DensityShift

open Finset

/-- `E^(a-1)` is within the factor window `[1-2δ, 1-δ]` of `r^(2-a)`, with `r` as large as we
like. -/
lemma exists_mr {a δ : ℝ} (h1 : 1 < a) (h2 : a < 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (r0 : ℝ) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ r0 ≤ r ∧
      (1 - 2 * δ) * (r : ℝ) ^ (2 - a) ≤ ((m : ℝ) ^ 2 + 1) ^ (a - 1) ∧
      ((m : ℝ) ^ 2 + 1) ^ (a - 1) ≤ (1 - δ) * (r : ℝ) ^ (2 - a) := by
  have ha : 0 < a - 1 := by linarith
  have hb : 0 < 2 - a := by linarith
  let X : ℝ := max (max r0 (1 / δ)) 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hXr : r0 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have hXδ : 1 / δ ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hX0 : 0 < X := by linarith
  obtain ⟨m0, hm0⟩ := exists_nat_ge ((X ^ (2 - a)) ^ (1 / (a - 1)))
  let m := m0 + 1
  let e : ℝ := ((m : ℝ) ^ 2 + 1) ^ (a - 1)
  have he : X ^ (2 - a) ≤ e := by
    have h3 : (X ^ (2 - a)) ^ (1 / (a - 1)) ≤ (m : ℝ) ^ 2 + 1 := by
      refine hm0.trans ?_
      have : (m : ℝ) = m0 + 1 := by simp [m]
      rw [this]; have : (0 : ℝ) ≤ m0 := by positivity
      nlinarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 ha.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one] at h4
  have he0 : 0 < e := by positivity
  let x : ℝ := (e / (1 - δ)) ^ (1 / (2 - a))
  have hd : 0 < 1 - δ := by linarith
  have hx : x ^ (2 - a) = e / (1 - δ) := by
    simp only [x]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb.ne', Real.rpow_one]
  have hxX : X ≤ x := by
    have h3 : X ^ (2 - a) ≤ e / (1 - δ) := by
      rw [le_div_iff₀ hd]
      have : 0 < X ^ (2 - a) := by positivity
      nlinarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / (2 - a))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hb.ne', Real.rpow_one] at h4
  have hx0 : 0 < x := by linarith
  have hr1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hr2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨m, ⌈x⌉₊, Nat.succ_pos _, Nat.ceil_pos.2 hx0, by linarith, ?_, ?_⟩
  · have h3 : ((⌈x⌉₊ : ℕ) : ℝ) ^ (2 - a) ≤ (x * (1 + δ)) ^ (2 - a) := by
      refine Real.rpow_le_rpow (by positivity) ?_ hb.le
      have : 1 ≤ δ * x := by
        have := hXδ.trans hxX
        rwa [div_le_iff₀ hδ, mul_comm] at this
      linarith
    rw [Real.mul_rpow hx0.le (by linarith), hx] at h3
    have h4 : (1 + δ) ^ (2 - a) ≤ 1 + δ := by
      calc (1 + δ) ^ (2 - a) ≤ (1 + δ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = _ := Real.rpow_one _
    have h5 : (1 - 2 * δ) * ((⌈x⌉₊ : ℕ) : ℝ) ^ (2 - a) ≤
        (1 - 2 * δ) * (e / (1 - δ) * (1 + δ)) :=
      mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
        (by linarith)
    refine h5.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hd]
    change _ ≤ e * (1 - δ)
    nlinarith [mul_pos he0 (mul_pos hδ hδ)]
  · have h3 : x ^ (2 - a) ≤ ((⌈x⌉₊ : ℕ) : ℝ) ^ (2 - a) := Real.rpow_le_rpow hx0.le hr1 hb.le
    rw [hx, div_le_iff₀ hd] at h3
    change e ≤ _
    linarith

lemma real_F1 {c d r τ e E Fl S : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hd2 : d < (1 - 2 * τ) * r + 1)
    (hel : 1 - τ ≤ e) (hB : 2 * c + 7 ≤ τ * r) (hE1 : 1 ≤ E) (hr1 : 1 ≤ r)
    (hF : e * E * r ^ 2 < Fl + 1) (hS : S ≤ c * E * r) :
    ((r - c) * E) * d ≤ Fl - 5 - 2 * S := by
  have h4 : (r - c) * E * d ≤ r * E * ((1 - 2 * τ) * r + 1) := by
    apply mul_le_mul _ hd2.le hd (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : (1 - τ) * (E * r ^ 2) ≤ e * (E * r ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h6 : (2 * c + 7) * (E * r) ≤ (τ * r) * (E * r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h7 : 1 ≤ E * r := one_le_mul_of_one_le_of_one_le hE1 hr1
  linarith

lemma real_F2 {c r ρ δ e E Fl S : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (heu : e ≤ 1 - δ) (hB : 2 * c + c * (6 * (ρ + 1)) ≤ δ * r) (hE1 : 1 ≤ E) (hr1 : 1 ≤ r)
    (hF : Fl ≤ e * E * r ^ 2) (hS : 0 ≤ S) :
    Fl - 5 - 2 * S + c * E * (6 * (ρ + 1)) ≤ ((r - c) * E) * (r - c) := by
  have h5 : e * (E * r ^ 2) ≤ (1 - δ) * (E * r ^ 2) :=
    mul_le_mul_of_nonneg_right heu (by positivity)
  have h6 : (2 * c + c * (6 * (ρ + 1))) * (E * r) ≤ (δ * r) * (E * r) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have h7 : c * (6 * (ρ + 1)) * E * 1 ≤ c * (6 * (ρ + 1)) * E * r :=
    mul_le_mul_of_nonneg_left hr1 (by positivity)
  have h8 : 0 ≤ E * c ^ 2 := by positivity
  linarith

/-- Squares of side at most `(1 - τ/2) M`. -/
lemma small_mid {a τ γ c1 B e E M : ℝ} {ρ m r k : ℕ} (ha : 0 < a - 1) (hb : 0 < 2 - a)
    (hm : 0 < m) (hrR : (0 : ℝ) < r) (hE0 : 0 < E) (hEm : E ≤ 2 * (m : ℝ) ^ 2) (hM : 0 < M)
    (hMd : M = E * r) (hMe : M ^ (a - 1) = e * r) (hM2 : M ^ (a - 2) * E = e) (he : 1 / 2 ≤ e)
    (hc1 : 0 < c1) (hc1' : c1 ^ (2 - a) = 1 / 16) (hγ : 0 < γ)
    (hγd : (1 - τ / 2) ^ (2 - a) = 1 - γ) (heγ : 1 - γ / 2 ≤ e)
    (hBc : B ≤ c1 ^ (a - 1) * (γ / 2) * r) (hBρ : 12 * (ρ : ℝ) + 13 ≤ B)
    (hk : τ * r / 2 ≤ k) {s : ℤ} (hs1 : 1 ≤ s) (hs2 : (s : ℝ) ≤ M - k * E) :
    (∃ k : ℕ, s ≤ (k + 1) * (m : ℤ) ∧ ((k : ℝ) + 1) ^ 2 ≤ (s : ℝ) ^ a) ∨
    (s : ℝ) * (s + E * (12 * ρ + 13)) ≤ E * (s : ℝ) ^ a := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hsm : (s : ℝ) ≤ c1 * M
  · left
    by_cases hs3 : s ≤ m
    · refine ⟨0, by simpa using hs3, ?_⟩
      simpa using Real.one_le_rpow hs1' (by linarith)
    · have hs4 : (m : ℝ) < s := by exact_mod_cast not_le.1 hs3
      have hpos : 0 < (s : ℝ) / m := by positivity
      have hcp : 0 < ⌈(s : ℝ) / m⌉₊ := Nat.ceil_pos.2 hpos
      have hcast : (((⌈(s : ℝ) / m⌉₊ - 1 : ℕ) : ℝ) + 1) = ⌈(s : ℝ) / m⌉₊ := by
        exact_mod_cast Nat.sub_add_cancel hcp
      refine ⟨⌈(s : ℝ) / m⌉₊ - 1, ?_, ?_⟩
      · have h3 : (s : ℝ) ≤ (((⌈(s : ℝ) / m⌉₊ - 1 : ℕ) : ℝ) + 1) * m := by
          rw [hcast, ← div_le_iff₀ hmR]; exact Nat.le_ceil _
        exact_mod_cast h3
      · rw [hcast]
        have h3 : (⌈(s : ℝ) / m⌉₊ : ℝ) ≤ 2 * (s / m) := by
          have h4 := Nat.ceil_lt_add_one hpos.le
          have : 1 ≤ (s : ℝ) / m := by rw [le_div_iff₀ hmR]; linarith
          linarith
        have h4 : (s : ℝ) ^ (2 - a) ≤ (m : ℝ) ^ 2 / 4 := by
          have h5 := Real.rpow_le_rpow hs0.le hsm hb.le
          rw [Real.mul_rpow hc1.le hM.le, hc1'] at h5
          have h6 : M ^ (2 - a) * e = E := by
            rw [← hM2, ← mul_assoc, ← Real.rpow_add hM]; simp
          have h7 : 0 < M ^ (2 - a) := by positivity
          have h8 : M ^ (2 - a) * (1 / 2) ≤ M ^ (2 - a) * e :=
            mul_le_mul_of_nonneg_left (by linarith) h7.le
          linarith
        have h5 : (s : ℝ) ^ (2 - a) * (s : ℝ) ^ a = (s : ℝ) ^ 2 := by
          rw [← Real.rpow_add hs0, sub_add_cancel]; norm_num
        have h6 : 0 < (s : ℝ) ^ a := by positivity
        calc (⌈(s : ℝ) / m⌉₊ : ℝ) ^ 2 ≤ (2 * (s / m)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h3 2
          _ = 4 * (s : ℝ) ^ 2 / m ^ 2 := by field_simp; ring
          _ ≤ (s : ℝ) ^ a := by
            rw [div_le_iff₀ (by positivity), ← h5]
            nlinarith [mul_le_mul_of_nonneg_right h4 h6.le]
  · right
    push Not at hsm
    let σ : ℝ := s / M
    have hσ : c1 < σ := by simp only [σ]; rw [lt_div_iff₀ hM]; exact hsm
    have hσ0 : 0 < σ := hc1.trans hσ
    have hsσ : (s : ℝ) = σ * M := by simp only [σ]; field_simp
    have hσ1 : σ ≤ 1 - τ / 2 := by
      simp only [σ]; rw [div_le_iff₀ hM]
      have h3 : (s : ℝ) ≤ M - k * E := hs2
      have h4 : (τ * r / 2) * E ≤ k * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
      rw [hMd] at h3 ⊢; nlinarith
    have h3 : σ ^ (2 - a) ≤ 1 - γ := by
      have := Real.rpow_le_rpow hσ0.le hσ1 hb.le
      linarith
    have h4 : c1 ^ (a - 1) ≤ σ ^ (a - 1) := Real.rpow_le_rpow hc1.le hσ.le ha.le
    have h5 : σ ^ (a - 1) * σ ^ (2 - a) = σ := by
      rw [← Real.rpow_add hσ0, show a - 1 + (2 - a) = 1 by ring, Real.rpow_one]
    have h6 : 0 < σ ^ (a - 1) := by positivity
    have h7 : c1 ^ (a - 1) * (γ / 2) ≤ σ ^ (a - 1) * e - σ := by
      have : σ ^ (a - 1) * (γ / 2) ≤ σ ^ (a - 1) * (e - σ ^ (2 - a)) :=
        mul_le_mul_of_nonneg_left (by linarith) h6.le
      have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ γ / 2)
      rw [mul_sub, h5] at *; linarith
    have h8 : 12 * (ρ : ℝ) + 13 ≤ (σ ^ (a - 1) * e - σ) * r :=
      le_trans (by linarith) (hBc.trans (mul_le_mul_of_nonneg_right h7 hrR.le))
    have h9 : (s : ℝ) ^ (a - 1) = σ ^ (a - 1) * (e * r) := by
      rw [hsσ, Real.mul_rpow hσ0.le hM.le, hMe]
    have h10 : (s : ℝ) ^ a = s * (s : ℝ) ^ (a - 1) := by
      rw [← Real.rpow_one_add' hs0.le (by linarith)]; ring_nf
    change (s : ℝ) * (s + E * (12 * (ρ : ℝ) + 13)) ≤ E * (s : ℝ) ^ a
    rw [h10, h9]
    have h11 : (s : ℝ) + E * (12 * (ρ : ℝ) + 13) ≤ E * (σ ^ (a - 1) * (e * r)) := by
      have := mul_le_mul_of_nonneg_left h8 hE0.le
      have h12 : (s : ℝ) = E * (σ * r) := by rw [hsσ]; rw [hMd]; ring
      rw [h12]; nlinarith
    have := mul_le_mul_of_nonneg_left h11 hs0.le
    linarith

set_option maxHeartbeats 1000000 in
-- one long bookkeeping lemma, many small `linarith` calls
/-- From large `r` to admissible sizes. -/
lemma exists_good {a τ γ δ c1 B e E M b : ℝ} {l ρ c m r : ℕ} (h1 : 1 < a) (h2 : a < 2)
    (hl8 : 8 ≤ l) (hl : 432 ≤ (a - 1) ^ 2 * (l : ℝ) ^ 2) (hcd : c = 4 * l ^ 2 * ρ + 4 * l)
    (hτ : 0 < τ) (hτ1 : τ < 1 / 8) (hτa : a / 2 = 1 - 4 * τ) (hγ : 0 < γ)
    (hγd : (1 - τ / 2) ^ (2 - a) = 1 - γ) (hδ : 0 < δ) (hδτ : 2 * δ ≤ τ) (hδγ : 4 * δ ≤ γ)
    (hc1 : 0 < c1) (hc1' : c1 ^ (2 - a) = 1 / 16)
    (hBd : 20 * (c : ℝ) * ρ + 40 * c + 20 * ρ + 40 = B) (hm : 0 < m) (hr : 0 < r)
    (hBδ : B ≤ δ * r) (hBc : B ≤ c1 ^ (a - 1) * (γ / 2) * r)
    (hEd : E = (m : ℝ) ^ 2 + 1) (hel : 1 - 2 * δ ≤ e) (heu : e ≤ 1 - δ) (hMd : M = E * r)
    (hMe : M ^ (a - 1) = e * r) (hbd : b = a * (e * r) / 2) :
    ∃ (P : Sizes) (T K : ℤ), Good a P b T K ∧ P.w = c * ((m : ℤ) ^ 2 + 1) ∧
      P.n = ρ * (l * m) := by
  have ha : 0 < a - 1 := by linarith
  have hb : 0 < 2 - a := by linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ0 : (0 : ℝ) ≤ ρ := by positivity
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hcρ : (0 : ℝ) ≤ c * ρ := by positivity
  have hBτ : B ≤ τ * r := hBδ.trans (mul_le_mul_of_nonneg_right (by linarith) hrR.le)
  have hE1 : 1 ≤ E := by rw [hEd]; nlinarith [sq_nonneg (m : ℝ)]
  have hE0 : 0 < E := by linarith
  have hEm : E ≤ 2 * (m : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hEd]; nlinarith
  have hM : 0 < M := by rw [hMd]; positivity
  have hMa : M ^ a = e * E * r ^ 2 := by
    have : M ^ a = M * M ^ (a - 1) := by rw [← Real.rpow_one_add' hM.le (by linarith)]; ring_nf
    rw [this, hMe, hMd]; ring
  have hM2 : M ^ (a - 2) * E = e := by
    have : M ^ (a - 2) * M = M ^ (a - 1) := by
      rw [← Real.rpow_add_one hM.ne']; ring_nf
    rw [hMe] at this
    have h3 : (M ^ (a - 2) * E) * r = e * r := by
      rw [← this]; nth_rewrite 3 [hMd]; ring
    exact mul_right_cancel₀ hrR.ne' h3
  have her : 0 < e * r := mul_pos (by linarith) hrR
  have hb0 : 0 < b := by rw [hbd]; positivity
  have hbl : r / 4 ≤ b := by
    have : (1 : ℝ) / 2 * r ≤ e * r := mul_le_mul_of_nonneg_right (by linarith) hrR.le
    rw [hbd]; nlinarith
  have hbu : b ≤ (1 - 4 * τ) * r := by
    have : e * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hrR.le
    rw [← hτa, hbd]; nlinarith
  have hτr : τ * r ≤ r / 8 := by
    have := mul_le_mul_of_nonneg_right hτ1.le hrR.le; linarith
  have hcrn : c < r := by
    have : (c : ℝ) < r := by linarith
    exact_mod_cast this
  obtain ⟨d, hd1, hd2⟩ : ∃ d : ℕ, (1 - 2 * τ) * r ≤ d ∧ (d : ℝ) < (1 - 2 * τ) * r + 1 :=
    ⟨⌈(1 - 2 * τ) * r⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by linarith) hrR.le)⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k : ℝ) ≤ τ * r ∧ τ * r < k + 1 :=
    ⟨⌊τ * r⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ → ℤ, ∀ y, R y = ⌊((y + 1 : ℤ) : ℝ) * b⌋ - ⌊(y : ℝ) * b⌋ :=
    ⟨_, fun _ => rfl⟩
  have hRl : ∀ y, b - 1 ≤ (R y : ℝ) := by
    intro y; rw [hR]; push_cast
    have := Int.lt_floor_add_one (((y : ℝ) + 1) * b); have := Int.floor_le ((y : ℝ) * b)
    linarith
  have hRu : ∀ y, (R y : ℝ) ≤ b + 1 := by
    intro y; rw [hR]; push_cast
    have := Int.floor_le (((y : ℝ) + 1) * b); have := Int.lt_floor_add_one ((y : ℝ) * b)
    linarith
  obtain ⟨q, hqr⟩ : ∃ q : ℕ, r = c + q := ⟨r - c, by omega⟩
  have hqc : (q : ℝ) = r - c := by rw [hqr]; push_cast; ring
  have hsumR : ∑ y ∈ Ico (0 : ℤ) (c * ((m : ℤ) ^ 2 + 1)), R y = ⌊(c * E) * b⌋ := by
    have := sum_tele (fun y => ⌊(y : ℝ) * b⌋) 0 (t := c * ((m : ℤ) ^ 2 + 1)) (by positivity)
    rw [zero_add] at this
    simp only [hR]; rw [this]
    simp [hEd]
  have hS1 : ((⌊(c * E) * b⌋ : ℤ) : ℝ) ≤ c * E * r := by
    refine (Int.floor_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  have hS0 : (0 : ℝ) ≤ ((⌊(c * E) * b⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have hFl := Int.floor_le (M ^ a)
  have hFu := Int.lt_floor_add_one (M ^ a)
  generalize ⌊(c * E) * b⌋ = S at hsumR hS1 hS0
  have pL : 8 * (m : ℤ) ≤ l * m := by
    have : (8 : ℤ) ≤ l := by exact_mod_cast hl8
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  have pw : 4 * ((l : ℤ) * m) * ((ρ * (l * m) : ℕ) : ℤ) + 4 * (l * m) ≤ c * ((m : ℤ) ^ 2 + 1) := by
    have h3 : (0 : ℤ) ≤ 4 * l ^ 2 * ρ := by positivity
    have h4 : (0 : ℤ) ≤ 4 * l := by positivity
    have h5 : (m : ℤ) ≤ m ^ 2 + 1 := by nlinarith
    rw [hcd]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left h5 h4]
  have pd : d ≤ q := by
    have : (d : ℝ) ≤ q := by rw [hqc]; linarith
    exact_mod_cast this
  have pR1 : ∀ y, 6 * ((ρ : ℤ) + 1) ≤ R y := by
    intro y
    have h3 : ((6 * ((ρ : ℤ) + 1) : ℤ) : ℝ) ≤ (R y : ℝ) := by
      push_cast; have := hRl y; linarith
    exact_mod_cast h3
  have pR2 : ∀ y, R y ≤ q := by
    intro y
    have h3 : (R y : ℝ) ≤ ((q : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hqc]; have := hRu y; linarith
    exact_mod_cast h3
  have pF1 : ((q : ℤ) * ((m : ℤ) ^ 2 + 1)) * d ≤
      (⌊M ^ a⌋ - 5) - 2 * ∑ y ∈ Ico (0 : ℤ) (c * ((m : ℤ) ^ 2 + 1)), R y := by
    rw [hsumR]
    have h3 := real_F1 (S := (S : ℝ)) (τ := τ) (e := e) (r := r) (E := E) (Fl := ((⌊M ^ a⌋ : ℤ) : ℝ)) hc0 (by positivity) hd2 (by linarith)
      (by linarith) hE1 hr1 (by rw [← hMa]; exact hFu) hS1
    rw [← hqc, hEd] at h3
    exact_mod_cast h3
  have pF2 : (⌊M ^ a⌋ - 5) - 2 * (∑ y ∈ Ico (0 : ℤ) (c * ((m : ℤ) ^ 2 + 1)), R y) +
      c * ((m : ℤ) ^ 2 + 1) * (6 * ((ρ : ℤ) + 1)) ≤ ((q : ℤ) * ((m : ℤ) ^ 2 + 1)) * q := by
    rw [hsumR]
    have h3 := real_F2 (S := (S : ℝ)) (e := e) (r := r) (E := E) (Fl := ((⌊M ^ a⌋ : ℤ) : ℝ)) hc0 hρ0 heu
      (by linarith) hE1 hr1 (by rw [← hMa]; exact hFl) hS0
    rw [← hqc, hEd] at h3
    exact_mod_cast h3
  let P : Sizes :=
    { m := m, L := l * m, n := ρ * (l * m), ρ := ρ, c := c, q := q, d := d, R := R
      F := ⌊M ^ a⌋ - 5
      hm := by exact_mod_cast hm
      hL := pL
      hn := by push_cast; exact le_rfl
      hw := pw
      hq := by omega
      hd := pd
      hR1 := fun y _ _ => pR1 y
      hR2 := fun y _ _ => pR2 y
      hF1 := pF1
      hF2 := pF2 }
  have PEz : P.E = (m : ℤ) ^ 2 + 1 := rfl
  have PE : (P.E : ℝ) = E := by rw [PEz, hEd]; push_cast; rfl
  have PMz : P.M = r * ((m : ℤ) ^ 2 + 1) := by
    change ((c : ℤ) + (q : ℤ)) * ((m : ℤ) ^ 2 + 1) = _
    rw [hqr]; push_cast; ring
  have PM : (P.M : ℝ) = M := by rw [PMz, hMd, hEd]; push_cast; ring
  have Pw : P.w = c * ((m : ℤ) ^ 2 + 1) := rfl
  have PL : (P.L : ℝ) = l * m := by
    have : P.L = l * m := rfl
    rw [this]; push_cast; rfl
  have hEz : (0 : ℤ) < (m : ℤ) ^ 2 + 1 := by positivity
  refine ⟨P, k * ((m : ℤ) ^ 2 + 1), k + 1, ?_, Pw, rfl⟩
  refine ⟨h1, h2, ?_, hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PM, hMe, hbd]; ring
  · rw [PM]
  · rw [Pw, PMz, ← add_mul]
    refine mul_lt_mul_of_pos_right ?_ hEz
    have : (c : ℝ) + k < r := by linarith
    exact_mod_cast this
  · rw [PEz]; apply le_of_eq; ring
  · change b + ((k + 1 : ℤ) : ℝ) ≤ ((d : ℕ) : ℝ)
    push_cast; linarith
  · rw [PM, PL]
    have hM2' : 0 < M ^ (a - 2) := by positivity
    have h3 : M ^ (a - 2) * E ≤ M ^ (a - 2) * (2 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hEm hM2'.le
    have h4 : 1 / 4 ≤ M ^ (a - 2) * (m : ℝ) ^ 2 := by rw [hM2] at h3; linarith
    calc (108 : ℝ) = 432 * (1 / 4) := by norm_num
      _ ≤ ((a - 1) ^ 2 * (l : ℝ) ^ 2) * (M ^ (a - 2) * (m : ℝ) ^ 2) :=
        mul_le_mul hl h4 (by norm_num) (by positivity)
      _ = _ := by ring
  · intro s hs1 hs2
    have hs3 : (s : ℝ) ≤ M - k * E := by
      have : (s : ℝ) ≤ ((P.M - k * ((m : ℤ) ^ 2 + 1) : ℤ) : ℝ) := by exact_mod_cast hs2
      rw [Int.cast_sub, PM] at this
      rw [hEd]; push_cast at this; exact this
    rw [PE]
    exact small_mid ha hb hm hrR hE0 hEm hM hMd hMe hM2 (by linarith) hc1 hc1' hγ hγd
      (by linarith) hBc (by linarith) (by linarith) hs1 hs3

/-- The inputs of the reduction hold for every exponent strictly between 1 and 2. -/
theorem inputs_densityShift {a : ℝ} (h1 : 1 < a) (h2 : a < 2) : Inputs (densityShift a) := by
  intro C
  have ha : 0 < a - 1 := by linarith
  have hb : 0 < 2 - a := by linarith
  obtain ⟨l, hl8, hl⟩ : ∃ l : ℕ, 8 ≤ l ∧ 432 ≤ (a - 1) ^ 2 * (l : ℝ) ^ 2 := by
    obtain ⟨l0, hl0⟩ := exists_nat_ge (432 / (a - 1) ^ 2)
    refine ⟨l0 + 8, by omega, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hl0
    have : (l0 : ℝ) ≤ ((l0 + 8 : ℕ) : ℝ) ^ 2 := by
      push_cast; have : (0 : ℝ) ≤ l0 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a - 1))]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 16 * C + 1 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℕ, c = 4 * l ^ 2 * ρ + 4 * l := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = (1 - a / 2) / 4 := ⟨_, rfl⟩
  have hτ : 0 < τ := by linarith
  have hτ1 : τ < 1 / 8 := by linarith
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = 1 - (1 - τ / 2) ^ (2 - a) := ⟨_, rfl⟩
  have hγ : 0 < γ := by
    have : (1 - τ / 2) ^ (2 - a) < 1 := Real.rpow_lt_one (by linarith) (by linarith) hb
    linarith
  obtain ⟨δ, hδ, hδτ, hδγ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ τ / 2 ∧ δ ≤ γ / 4 :=
    ⟨min (τ / 2) (γ / 4), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c1, hc1, hc1'⟩ : ∃ c1 : ℝ, 0 < c1 ∧ c1 ^ (2 - a) = 1 / 16 :=
    ⟨(1 / 16) ^ (1 / (2 - a)), by positivity, by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hb.ne', Real.rpow_one]⟩
  obtain ⟨ε, hε, hεδ, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ c1 ^ (a - 1) * (γ / 2) :=
    ⟨min δ (c1 ^ (a - 1) * (γ / 2)), lt_min hδ (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, 20 * (c : ℝ) * ρ + 40 * c + 20 * ρ + 40 = B := ⟨_, rfl⟩
  obtain ⟨m, r, hm, hr, hr0, he1, he2⟩ := exists_mr h1 h2 hδ (by linarith) (B / ε)
  have hB : B ≤ ε * r := by rw [div_le_iff₀ hε] at hr0; linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = (m : ℝ) ^ 2 + 1 := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEd]; positivity
  rw [← hEd] at he1 he2
  have hrp : 0 < (r : ℝ) ^ (2 - a) := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = E ^ (a - 1) / (r : ℝ) ^ (2 - a) := ⟨_, rfl⟩
  have hel : 1 - 2 * δ ≤ e := by rw [he, le_div_iff₀ hrp]; exact he1
  have heu : e ≤ 1 - δ := by rw [he, div_le_iff₀ hrp]; exact he2
  have hMe : (E * r) ^ (a - 1) = e * r := by
    rw [he, Real.mul_rpow hE0.le hrR.le, div_mul_eq_mul_div, eq_div_iff hrp.ne', mul_assoc,
      ← Real.rpow_add hrR, show a - 1 + (2 - a) = 1 by ring, Real.rpow_one]
  obtain ⟨P, T, K, G, Pw, Pn⟩ := exists_good (b := a * (e * r) / 2) h1 h2 hl8 hl hcd hτ hτ1
    (by linarith) hγ (by linarith) hδ (by linarith) (by linarith) hc1 hc1' hBd hm hr
    (hB.trans (mul_le_mul_of_nonneg_right hεδ hrR.le))
    (hB.trans (mul_le_mul_of_nonneg_right hεc hrR.le)) hEd hel heu rfl hMe rfl
  refine ⟨P.w.toNat, P.Idx, inferInstance, ?_, G.family⟩
  have hcard : Fintype.card P.Idx = (ρ * (l * m)) * (ρ * (l * m)) := by
    simp [Sizes.Idx, Pn]
  have hwn : P.w.toNat = c * (m ^ 2 + 1) := by
    rw [Pw]; exact_mod_cast Int.toNat_natCast (c * (m ^ 2 + 1))
  rw [hcard, hwn]
  have hl1 : 1 ≤ l := by omega
  have hc2 : c ≤ 8 * l ^ 2 * ρ := by
    have : l ≤ l ^ 2 * ρ := by
      calc l = l * 1 * 1 := by ring
        _ ≤ l * l * ρ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hl1) (by omega)
        _ = _ := by ring
    rw [hcd]; nlinarith
  have hm2 : m ^ 2 + 1 ≤ 2 * m ^ 2 := by nlinarith
  calc C * (c * (m ^ 2 + 1)) ≤ C * ((8 * l ^ 2 * ρ) * (2 * m ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hc2 hm2)
    _ = (16 * C) * (ρ * l ^ 2 * m ^ 2) := by ring
    _ < ρ * (ρ * l ^ 2 * m ^ 2) := by
      apply Nat.mul_lt_mul_of_pos_right (by omega)
      have : 0 < ρ := by omega
      positivity
    _ = _ := by ring

end DensityShift
