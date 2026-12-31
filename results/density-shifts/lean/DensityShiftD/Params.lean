import DensityShiftD.Assembly
import DensityShiftD.Ineq

/-!
# The constants, and the inputs of the cut-and-paste step
-/

namespace DensityShiftD

/-- The constraints of `exists_base` in terms of `Y = M^(a-1)` and `V = M^(d-2) Q`. -/
lemma slice_lower {d : ℕ} (P : Par d) {V Y θ : ℝ} (hV : V = (P.M : ℝ) ^ (d - 2) * P.Q)
    (hVY : Y * (1 + θ) ≤ V) (hY : 0 ≤ Y) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw : 2 * d * (P.w : ℝ) ≤ θ * P.M) :
    Y ≤ (((P.M - P.w) ^ (d - 2) * (P.Q - P.ρ) : ℕ) : ℝ) ∧
    Y * P.M ≤ (((P.M - P.w) ^ (d - 1) * (P.Q - P.ρ) : ℕ) : ℝ) := by
  have hd := P.hd
  have hM : (0 : ℝ) < P.M := by exact_mod_cast P.M_pos
  have hE : (0 : ℝ) < P.E := by exact_mod_cast P.E_pos
  set σ : ℝ := P.w / P.M with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one hM]; exact_mod_cast P.w_lt_M.le
  have hdσ : d * σ ≤ θ / 2 := by
    rw [hσ, ← mul_div_assoc, div_le_iff₀ hM]; linarith
  have e1 : ((P.M - P.w : ℕ) : ℝ) = P.M * (1 - σ) := by
    rw [Nat.cast_sub P.w_lt_M.le, hσ]; field_simp
  have hρQ : (P.ρ : ℝ) = P.Q * σ := by
    have h1 : (P.w : ℝ) = P.ρ * P.E := by exact_mod_cast (rfl : P.w = P.ρ * P.E)
    have h2 : (P.M : ℝ) = P.Q * P.E := by exact_mod_cast (rfl : P.M = P.Q * P.E)
    have hQ : (0 : ℝ) < P.Q := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) P.hQ
    rw [hσ, h1, h2]; field_simp
  have e2 : ((P.Q - P.ρ : ℕ) : ℝ) = P.Q * (1 - σ) := by
    rw [Nat.cast_sub P.hQ.le]; linarith
  have b1 : 1 - θ / 2 ≤ (1 - σ) ^ d := le_trans (by linarith) (bern d hσ1)
  have b2 : (1 - σ) ^ d ≤ (1 - σ) ^ (d - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have b3 : Y ≤ V * (1 - θ / 2) := by
    have h1 : Y * (1 + θ) * (1 - θ / 2) ≤ V * (1 - θ / 2) :=
      mul_le_mul_of_nonneg_right hVY (by linarith)
    have h2 : 0 ≤ Y * (θ * (1 - θ)) := mul_nonneg hY (mul_nonneg hθ (by linarith))
    have h3 : Y * (1 + θ) * (1 - θ / 2) = Y + Y * (θ * (1 - θ)) / 2 := by ring
    linarith
  have b4 : Y ≤ V * (1 - σ) ^ d := b3.trans (mul_le_mul_of_nonneg_left b1 hV0)
  constructor
  · push_cast; rw [e1, e2]
    have : ((P.M : ℝ) * (1 - σ)) ^ (d - 2) * (P.Q * (1 - σ)) = V * (1 - σ) ^ (d - 1) := by
      rw [hV, mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    rw [this]; exact b4.trans (mul_le_mul_of_nonneg_left b2 hV0)
  · push_cast; rw [e1, e2]
    have : ((P.M : ℝ) * (1 - σ)) ^ (d - 1) * (P.Q * (1 - σ)) = V * (1 - σ) ^ d * P.M := by
      have e3 : (1 - σ) ^ d = (1 - σ) ^ (d - 2) * (1 - σ) * (1 - σ) := by
        rw [← pow_succ, ← pow_succ]; congr 1; omega
      rw [hV, mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ, pow_succ, e3]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right b4 hM.le

set_option maxHeartbeats 1000000 in
theorem exists_good (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (h1 : (d : ℝ) - 1 < a) (h2 : a < d)
    (ρ : ℕ) (hρ : 1 ≤ ρ) :
    ∃ (P : Par d) (B G : ℕ) (τ : ℝ), P.ρ = ρ ∧ Good P a B G τ ∧
      Nonempty (Base P B G (tot d P.M a)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  -- the constants
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = d - a := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = p / (2 * d) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηd : 2 * d * η = p := by rw [hη]; field_simp
  have hη1 : η ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_right hd' hη0.le; linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = η / (8 * d) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτd : 8 * (τ * d) = η := by rw [hτ]; field_simp
  have hτ1 : τ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hd' hτ0.le; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (η / (100 * d)) (p * τ / 8) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθd : 100 * (d * θ) ≤ η := by
    have : θ ≤ η / (100 * d) := by rw [hθ]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hθp : 8 * θ ≤ p * τ := by
    have : θ ≤ p * τ / 8 := by rw [hθ]; exact min_le_right _ _
    linarith
  have hθ1 : 1800 * θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hd' hθ0.le; linarith
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (1 / (4 * 12 ^ d) : ℝ) ^ (1 / p) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  have hc1p : 4 * 12 ^ d * c1 ^ p ≤ 1 := by
    rw [hc1, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact le_of_eq (by field_simp)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (θ / (2 * d)) (p * τ * c1 ^ a / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεd : 2 * d * ε ≤ θ := by
    have : ε ≤ θ / (2 * d) := by rw [hε]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hεc : 4 * ε ≤ p * τ * c1 ^ a := by
    have : ε ≤ p * τ * c1 ^ a / 4 := by rw [hε]; exact min_le_right _ _
    linarith
  have hε1 : ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hd' hε0.le; linarith
  -- the sizes
  obtain ⟨m, Q, hm, E, M, hE, hM, hMT, hlow, hup, hwM, hsl, hdM⟩ :=
    exists_sizes d hd h1 h2 ρ hρ hθ0 (by linarith) hε0 (max 6 (max (2 / η) (2 / θ)))
  have hM6 : 6 ≤ M := (le_max_left _ _).trans hMT
  have hMη : 2 ≤ η * M := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hMT
    rw [div_le_iff₀ hη0] at this; linarith
  have hMθ : 2 ≤ θ * M := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hMT
    rw [div_le_iff₀ hθ0] at this; linarith
  have hM0 : 0 < M := by linarith
  have hE0 : 0 < E := by rw [hE]; positivity
  have hεM : ε * M ≤ 1 / 4 * M := mul_le_mul_of_nonneg_right hε1 hM0.le
  have hρQ : ρ < Q := by
    have h3 : (ρ : ℝ) * E < Q * E := by
      rw [← hM]; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h3 hE0.le
  let P : Par d := ⟨m, ρ, Q, hd, hm, hρ, hρQ⟩
  have hPE : (P.E : ℝ) = E := by
    rw [hE]; change ((modE d m : ℕ) : ℝ) = _; unfold modE; push_cast; rfl
  have hPM : (P.M : ℝ) = M := by
    rw [hM, ← hPE]; change ((Q * P.E : ℕ) : ℝ) = _; push_cast; rfl
  have hPw : (P.w : ℝ) = ρ * E := by
    rw [← hPE]; change ((ρ * P.E : ℕ) : ℝ) = _; push_cast; rfl
  have hPρ : P.ρ = ρ := rfl
  have hPQ : P.Q = Q := rfl
  have hPm : P.m = m := rfl
  clear_value P
  have hw : (P.w : ℝ) ≤ ε * M := by rw [hPw]; exact hwM
  have hw0 : (0 : ℝ) ≤ P.w := by positivity
  rw [← hPw] at hsl
  -- powers of `M`
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = M ^ (a - 1) := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hMa : M ^ a = Y * M := by rw [hY, Real.rpow_sub_one hM0.ne']; field_simp
  have hMa2 : M ^ (a - 2) = Y / M := by
    rw [hY, ← Real.rpow_sub_one hM0.ne']; congr 1; ring
  have hYM : M ≤ Y := by
    have := Real.rpow_le_rpow_of_exponent_le (x := M) (by linarith)
      (show (1 : ℝ) ≤ a - 1 by linarith)
    rwa [Real.rpow_one, ← hY] at this
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = M ^ (d - 2) * Q := ⟨_, rfl⟩
  have hVE : V * E = Y * M ^ p := by
    have e1 : M ^ (d - 2) * Q * E = M ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_assoc, ← hM]
    rw [hV, e1, hY, ← Real.rpow_add hM0, ← Real.rpow_natCast]
    congr 1; rw [Nat.cast_sub (by omega), hp]; push_cast; ring
  rw [← hp] at hlow hup
  have hV1 : Y * (1 + θ) ≤ V := by
    refine le_of_mul_le_mul_right ?_ hE0
    rw [hVE]
    calc Y * (1 + θ) * E = Y * (E * (1 + θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hY0.le
  have hV2 : V ≤ Y * (1 + 4 * θ) := by
    refine le_of_mul_le_mul_right ?_ hE0
    rw [hVE]
    calc Y * M ^ p ≤ Y * (E * (1 + 4 * θ)) := mul_le_mul_of_nonneg_left hup hY0.le
      _ = _ := by ring
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hθY : 0 < θ * Y := by positivity
  have hV3 : V ≤ 11 / 10 * Y := by
    have := mul_le_mul_of_nonneg_right hθ1 hY0.le; linarith
  have hVM1 : M ^ (d - 1) * Q = V * M := by
    rw [hV, show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
  have hVM3 : M ^ (d - 3) * Q * M = V := by
    rw [hV, show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
  obtain ⟨hS1, hS2⟩ := slice_lower P (V := V) (Y := Y) (θ := θ) (by rw [hPM, hPQ]; exact hV)
    hV1 hY0.le hθ0.le (by linarith) (by
      rw [hPM]
      calc 2 * d * (P.w : ℝ) ≤ 2 * d * (ε * M) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 2 * d * ε * M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hεd hM0.le)
  rw [hPM] at hS2
  -- the slice counts
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌊a * Y / d⌋₊ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = ⌊η * Y⌋₊ := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hBu : (B : ℝ) ≤ a * Y / d := by rw [hB]; exact Nat.floor_le (by positivity)
  have hBl : a * Y / d < B + 1 := by rw [hB]; exact Nat.lt_floor_add_one _
  have hGu : (G : ℝ) ≤ η * Y := by rw [hG]; exact Nat.floor_le (by positivity)
  have hGl : η * Y < G + 1 := by rw [hG]; exact Nat.lt_floor_add_one _
  have hηY : 2 ≤ η * Y := hMη.trans (mul_le_mul_of_nonneg_left hYM hη0.le)
  have hBu' : d * (B : ℝ) ≤ a * Y := by rw [le_div_iff₀ hd0] at hBu; linarith
  have hBl' : a * Y ≤ d * B + d := by rw [div_lt_iff₀ hd0] at hBl; linarith
  have haY : a * Y / d = Y - 2 * η * Y := by
    have : a = d - 2 * d * η := by linarith
    rw [this]; field_simp
  -- the total
  have hYM36 : 6 * M ≤ Y * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = tot d P.M a := ⟨_, rfl⟩
  have hfl := floor_pos P (a := a) ha0.le
  have hFu : (F : ℝ) ≤ Y * M := by
    rw [hF, ← hMa, ← hPM]; exact tot_le hfl
  have hFl : Y * M ≤ F + 2 := by
    have e1 := Nat.lt_floor_add_one ((P.M : ℝ) ^ a)
    have e2 : ⌊(P.M : ℝ) ^ a⌋₊ ≤ F + 1 := by rw [hF]; unfold tot; omega
    have e3 : ((⌊(P.M : ℝ) ^ a⌋₊ : ℕ) : ℝ) ≤ F + 1 := by exact_mod_cast e2
    rw [hPM, hMa] at e1; rw [hPM, hMa] at e3; linarith
  -- the switches are few
  have hKM : (4 : ℝ) ^ d * d ^ 2 * ((P.w : ℝ) ^ (d - 3) * ρ) * M ≤ Y := by
    rw [hMa2, le_div_iff₀ hM0] at hsl
    have : 0 ≤ ((d : ℝ) + 3) * M := by positivity
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (P.w : ℝ) ^ (d - 3) * ρ := ⟨_, rfl⟩
  rw [← hK] at hKM
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h4K : (4 : ℝ) ^ d * K * M ≤ Y := by
    refine le_trans ?_ hKM
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have : 0 ≤ (4 : ℝ) ^ d * K * M := by positivity
    calc (4 : ℝ) ^ d * K * M = 4 ^ d * K * M * 1 := by ring
      _ ≤ 4 ^ d * K * M * d ^ 2 := mul_le_mul_of_nonneg_left hd2 this
      _ = _ := by ring
  have h4w : (4 : ℝ) ^ d * (K * P.w) ≤ ε * Y := by
    calc (4 : ℝ) ^ d * (K * P.w) ≤ 4 ^ d * (K * (ε * M)) := by gcongr
      _ = ε * (4 ^ d * K * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4K hε0.le
  have hKw2 : (P.w : ℝ) ^ (d - 2) * ρ = K * P.w := by
    rw [hK, show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
  have hKw1 : (P.w : ℝ) ^ (d - 1) * ρ = K * P.w * P.w := by
    rw [hK, show d - 1 = (d - 3) + 1 + 1 by omega, pow_succ, pow_succ]; ring
  have hwB : d * ((P.w : ℝ) * B) ≤ θ / 2 * (Y * M) := by
    calc d * ((P.w : ℝ) * B) = P.w * (d * B) := by ring
      _ ≤ ε * M * (a * Y) := by gcongr
      _ ≤ ε * M * (d * Y) := by gcongr
      _ = 2 * d * ε / 2 * (Y * M) := by ring
      _ ≤ _ := by gcongr
  have hYM0 : 0 < Y * M := by positivity
  refine ⟨P, B, G, τ, hPρ, ?_, ?_⟩
  · -- the counting conditions
    refine ⟨h1.le, h2.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPM, hPρ]; exact hsl
    · rw [hPM, ← hY]; exact hBu'
    · rw [hPM, ← hY]; exact hBl'
    · linarith
    · have : τ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hτ1 hM0.le
      rw [hPM]; linarith
    · intro t ht
      rw [hPM] at ht
      have e1 : (2 * d * (M ^ (d - 3) * Q * t) : ℝ) ≤ G := by
        calc (2 * d * (M ^ (d - 3) * Q * t) : ℝ) ≤ 2 * d * (M ^ (d - 3) * Q * (τ * M)) := by
              gcongr
          _ = 2 * (τ * d) * (M ^ (d - 3) * Q * M) := by ring
          _ = η / 4 * V := by rw [hVM3, ← hτd]; ring
          _ ≤ η / 4 * (11 / 10 * Y) := by gcongr
          _ ≤ G := by linarith
      rw [← hPM, ← hPQ] at e1; exact_mod_cast e1
    · intro n hn1 hn2
      rw [hPM] at hn2
      by_cases hc : (n : ℝ) ≤ c1 * M
      · left
        have hPmE : E = (P.m : ℝ) ^ d + 1 := by rw [hPm]; exact hE
        exact small_ineq (by omega) (by rw [hPm]; omega) hn1 hM0 hPmE (by linarith) hc10
          (by rw [← hp]; exact hc1p) (by
            have := mul_le_mul_of_nonneg_right hθ1 hE0.le
            rw [← hp]; linarith) hc
      · right
        push Not at hc
        refine mid_ineq (M := M) (τ := τ) (θ := θ) (ε := ε) hd hM0 ha0 (by linarith)
          (by linarith) hc10 hτ0 (by linarith) P.E_pos (by rw [hPE, ← hp]; exact hup) hθ0
          (by rw [← hp]; exact hθp) hc.le hn2.le ?_ hdM (by rw [← hp]; exact hεc)
        rw [hPρ, hKw1, hMa]
        calc (4 : ℝ) ^ d * (K * P.w * P.w) = 4 ^ d * (K * P.w) * P.w := by ring
          _ ≤ ε * Y * (ε * M) := by gcongr
          _ ≤ ε * Y * (1 * M) := by gcongr; linarith
          _ = _ := by ring
  · -- the periodic set
    rw [← hF]
    have hd1 : ((P.M ^ (d - 1) * P.Q : ℕ) : ℝ) = V * M := by push_cast; rw [hPM, hPQ, hVM1]
    have hd2 : ((P.M ^ (d - 2) * P.Q : ℕ) : ℝ) = V := by push_cast; rw [hPM, hPQ, ← hV]
    have hFV : F ≤ P.M ^ (d - 1) * P.Q := by
      have : (F : ℝ) ≤ ((P.M ^ (d - 1) * P.Q : ℕ) : ℝ) := by
        rw [hd1]; refine hFu.trans (mul_le_mul_of_nonneg_right ?_ hM0.le)
        linarith
      exact_mod_cast this
    obtain ⟨Rm, hRm⟩ : ∃ Rm, F + Rm = P.M ^ (d - 1) * P.Q + d * (P.w * B) :=
      ⟨P.M ^ (d - 1) * P.Q + d * (P.w * B) - F, by omega⟩
    have hRmR : (F : ℝ) + Rm = V * M + d * (P.w * B) := by
      rw [← hd1]; exact_mod_cast hRm
    have hRm6 : (Rm : ℝ) ≤ 6 * θ * (Y * M) := by
      have e1 : V * M ≤ Y * (1 + 4 * θ) * M := mul_le_mul_of_nonneg_right hV2 hM0.le
      have e2 : 2 ≤ θ * (Y * M) := by
        refine hMθ.trans (mul_le_mul_of_nonneg_left ?_ hθ0.le)
        exact le_mul_of_one_le_left hM0.le (by linarith)
      linarith
    refine exists_base P B G F G Rm ?_ ?_ ?_ ?_ hRm.ge ?_
    · have : ((2 ^ d * (P.w ^ (d - 2) * P.ρ) : ℕ) : ℝ) ≤ B := by
        push_cast; rw [hPρ, hKw2]
        have e9 : (2 : ℝ) ^ d ≤ 4 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        have e10 : (2 : ℝ) ^ d * (K * P.w) ≤ 4 ^ d * (K * P.w) :=
          mul_le_mul_of_nonneg_right e9 (by positivity)
        have e11 : ε * Y ≤ 1 / 4 * Y := mul_le_mul_of_nonneg_right hε1 hY0.le
        have e12 : η * Y ≤ 1 / 6 * Y := mul_le_mul_of_nonneg_right hη1 hY0.le
        linarith
      exact_mod_cast this
    · have : ((B + G + G : ℕ) : ℝ) ≤ (((P.M - P.w) ^ (d - 2) * (P.Q - P.ρ) : ℕ) : ℝ) := by
        refine le_trans ?_ hS1
        push_cast; linarith
      exact_mod_cast this
    · have : ((d * (P.w * B) : ℕ) : ℝ) ≤ F := by
        push_cast
        have : θ / 2 * (Y * M) ≤ 1 / 2 * (Y * M) :=
          mul_le_mul_of_nonneg_right (by linarith) hYM0.le
        linarith
      exact_mod_cast this
    · have := hFu.trans hS2
      exact_mod_cast this
    · have hGpos : 1 / 2 * (η * Y) ≤ G := by linarith
      have hYMη : 0 < η * Y * (Y * M) := by positivity
      have g1 : V * (d * Rm) ≤ 11 / 10 * Y * (d * (6 * θ * (Y * M))) := by gcongr
      have g2 : (G : ℝ) * Rm ≤ η * Y * (6 * θ * (Y * M)) := by gcongr
      have g3 : 1 / 2 * (η * Y) * (Y * M) ≤
          G * (((P.M - P.w) ^ (d - 1) * (P.Q - P.ρ) : ℕ) : ℝ) :=
        mul_le_mul hGpos hS2 hYM0.le (by positivity)
      have g4 : 11 / 10 * Y * (d * (6 * θ * (Y * M))) ≤ 66 / 1000 * (η * Y * (Y * M)) := by
        calc _ = 66 / 1000 * (100 * (d * θ)) * (Y * (Y * M)) := by ring
          _ ≤ 66 / 1000 * η * (Y * (Y * M)) := by gcongr
          _ = _ := by ring
      have g5 : η * Y * (6 * θ * (Y * M)) ≤ 1 / 300 * (η * Y * (Y * M)) := by
        calc _ = 6 * θ * (η * Y * (Y * M)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hYMη.le
      have : ((P.M ^ (d - 2) * P.Q * (d * Rm) + G * Rm : ℕ) : ℝ) <
          ((G * ((P.M - P.w) ^ (d - 1) * (P.Q - P.ρ)) : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul (P.M ^ (d - 2) * P.Q), hd2, Nat.cast_mul G,
          Nat.cast_mul G, Nat.cast_mul d]
        linarith
      exact_mod_cast this

/-- The construction. -/
theorem inputs_densityShift (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (h1 : (d : ℝ) - 1 < a) (h2 : a < d) :
    Inputs (densityShift d a) := by
  intro C
  obtain ⟨P, B, G, τ, hρ, hgood, ⟨b⟩⟩ := exists_good d hd h1 h2 (C * 2 ^ (d - 1) + 2) (by omega)
  refine ⟨P.w, {X // X ∈ P.I}, inferInstance, ?_, ⟨family hgood b⟩⟩
  rw [Fintype.card_coe]
  refine lt_of_lt_of_le ?_ (card_I_ge P)
  have hw := P.w_ge
  have h3 : P.w ^ (d - 1) ≤ 2 ^ (d - 1) * (P.w - 1) ^ (d - 1) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h4 : 0 < (P.w - 1) ^ (d - 1) := Nat.pow_pos (by omega)
  have h5 : P.ρ - 1 = C * 2 ^ (d - 1) + 1 := by omega
  rw [h5]
  calc C * P.w ^ (d - 1) ≤ C * (2 ^ (d - 1) * (P.w - 1) ^ (d - 1)) := Nat.mul_le_mul_left _ h3
    _ < (P.w - 1) ^ (d - 1) * (C * 2 ^ (d - 1) + 1) := by
      rw [mul_add, mul_one]
      have : C * (2 ^ (d - 1) * (P.w - 1) ^ (d - 1)) =
        (P.w - 1) ^ (d - 1) * (C * 2 ^ (d - 1)) := by ring
      omega

end DensityShiftD
