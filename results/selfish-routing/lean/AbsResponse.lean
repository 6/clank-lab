import Response
import WidthMass

/-! Absolute changes of the two responses weighted by adjacent cell masses. -/
namespace Traffic.V2.AbsResponse
noncomputable section
open Response WidthMass

def A (γ κ c : ℝ) : ℝ := (8 * γ + 8 * κ + 5) / c
def M (γ κ : ℝ) : ℝ := 16 * γ + 4 * κ + 4

variable {ξ c U p τ μ μ' γ κ : ℝ}

private theorem small (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ)
    (hs : 32 * (1 + γ + κ) * τ ≤ ξ) : τ ≤ ξ / 2 := by
  linarith only [hs, ht, mul_pos hγ ht, mul_pos hκ ht]

/-- On the low cells both endpoints of both responses vanish. -/
theorem low (hξ : 0 < ξ) (hc : 0 < c) (hγ : 0 < γ) (hκ : 0 < κ)
    (ht : 0 < τ) (hs : 32 * (1 + γ + κ) * τ ≤ ξ) (hl : p ≤ ξ / 2) :
    R ξ c U p = 0 ∧ R ξ c U (p + τ) = 0 ∧
      θ ξ U p = 0 ∧ θ ξ U (p + τ) = 0 := by
  have hq : p + τ ≤ ξ := by linarith only [hl, small hγ hκ ht hs]
  exact ⟨R_zero_left hc (by linarith), R_zero_left hc hq,
    θ_zero_left hξ (by linarith), θ_zero_left hξ (by linarith)⟩

/-- The falling cap costs at most four steps after scaling by the ramp width. -/
private theorem R_fall (hξ : 0 < ξ) (hc : 0 < c) (hU : 0 < U)
    (ht : 0 < τ) (hp : 0 ≤ p) :
    (R ξ c U p - R ξ c U (p + τ)) * c ≤ 4 * τ := by
  have hr : ramp c (p - ξ) * c ≤ p := by
    apply (le_div_iff₀ hc).mp
    exact min_le_of_right_le (max_le (div_nonneg hp hc.le)
      (div_le_div_of_nonneg_right (sub_le_self _ hξ.le) hc.le))
  have hd := sub_nonneg.mpr (cap_anti hU (le_add_of_nonneg_right ht.le : p ≤ p + τ))
  have hh := (mul_le_mul_of_nonneg_right hr hd).trans (cap_step hU ht.le hp)
  have hm : ramp c (p - ξ) ≤ ramp c (p + τ - ξ) := ramp_mono hc (by linarith)
  unfold R
  linarith only [hh, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (cap_nonneg U (p + τ))) hc.le]

/-- Write θ as price times R. Its rising ramp has saturated by price 3ξ. -/
private theorem θ_rise (hξ : 0 < ξ) (hU : 0 < U) (ht : 0 < τ) (hp : 0 ≤ p) :
    θ ξ U (p + τ) - θ ξ U p ≤ 4 * τ := by
  have hb : p * (R (2 * ξ) ξ U (p + τ) - R (2 * ξ) ξ U p) ≤ 3 * τ := by
    rcases le_total p (3 * ξ) with hl | hh
    · have hr := R_step (ξ := 2 * ξ) (p := p + τ) hξ hU ht.le
      rw [add_sub_cancel_right] at hr
      rcases le_total (R (2 * ξ) ξ U (p + τ)) (R (2 * ξ) ξ U p) with hd | hd
      · exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hd)).trans (by positivity)
      exact (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hd)).trans (by linarith only [hr])
    · unfold R
      rw [ramp_one hξ (by linarith : ξ ≤ p + τ - 2 * ξ),
          ramp_one hξ (by linarith : ξ ≤ p - 2 * ξ), one_mul, one_mul]
      exact (mul_nonpos_of_nonneg_of_nonpos hp
        (sub_nonpos.mpr (cap_anti hU (le_add_of_nonneg_right ht.le)))).trans (by positivity)
  have ha := mul_le_of_le_one_right ht.le (R_le_one (2 * ξ) ξ U (p + τ))
  unfold R at ha hb
  unfold θ
  linarith only [ha, hb]

/-- Only the lower comparison is needed, and only when p reaches ξ. -/
theorem abs_R (hξ : 0 < ξ) (hc : 0 < c) (hcU : c ≤ U)
    (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ) (hp : 0 ≤ p) (hm' : 0 ≤ μ')
    (hx : p * μ - (p + τ) * μ' ≤ 4 * κ * τ * μ)
    (hd : (p + τ) * (μ' - μ) ≤ 8 * γ * τ * μ')
    (hcomp : ξ ≤ p → μ / 2 ≤ μ') :
    |μ' * R ξ c U (p + τ) - μ * R ξ c U p| ≤ A γ κ c * τ * μ' := by
  have hU := hc.trans_le hcU
  unfold A
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [neg_le, neg_sub]
    apply (le_div_iff₀ hc).mpr
    rcases le_total p ξ with hl | hh
    · rw [R_zero_left hc hl, mul_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mul_nonneg hm' (R_nonneg _ _ _ _))) hc.le).trans (by positivity)
    have hb : p * (μ - μ') ≤ (8 * κ + 1) * τ * μ' := by
      linarith only [hx, mul_le_mul_of_nonneg_left (hcomp hh)
        (by positivity : 0 ≤ κ * τ)]
    have ha : R ξ c U p * c * (μ - μ') ≤ (8 * κ + 1) * τ * μ' := by
      rcases le_total μ μ' with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (R_nonneg _ _ _ _) hc.le) (sub_nonpos.mpr h)).trans (by positivity)
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mp (R_le_div hξ.le hc hp))
        (sub_nonneg.mpr h)).trans hb
    have hf := mul_le_mul_of_nonneg_left (R_fall hξ hc hU ht hp) hm'
    linarith only [ha, hf, show 0 ≤ γ * τ * μ' by positivity]
  · have hu := outer hξ.le hc hU ht.le (add_nonneg hp ht.le) hm' hγ.le hd
    rw [add_sub_cancel_right] at hu
    exact hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hκ]) ht.le) hm') hc.le)

/-- Only the upper comparison is needed above ξ. -/
theorem abs_θ (hξ : 0 < ξ) (hU : 0 < U)
    (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ) (hs : 32 * (1 + γ + κ) * τ ≤ ξ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hx : p * μ - (p + τ) * μ' ≤ 4 * κ * τ * μ)
    (hd : (p + τ) * (μ' - μ) ≤ 8 * γ * τ * μ')
    (hcomp : ξ ≤ p → μ' ≤ 2 * μ) :
    |μ * θ ξ U p - μ' * θ ξ U (p + τ)| ≤ M γ κ * τ * μ := by
  unfold M
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [neg_le, neg_sub]
    rcases le_total p ξ with hl | hh
    · have hq : p + τ ≤ 2 * ξ := by linarith only [hl, hξ, small hγ hκ ht hs]
      rw [θ_zero_left hξ hq, θ_zero_left hξ (by linarith : p ≤ 2 * ξ),
        mul_zero, mul_zero, sub_zero]
      positivity
    have hb : (p + τ) * (μ' - μ) ≤ 16 * γ * τ * μ := by
      linarith only [hd, mul_le_mul_of_nonneg_left (hcomp hh)
        (by positivity : 0 ≤ γ * τ)]
    have ha : θ ξ U (p + τ) * (μ' - μ) ≤ 16 * γ * τ * μ := by
      have hq := add_nonneg hp ht.le
      rcases le_total μ' μ with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (θ_nonneg hq)
          (sub_nonpos.mpr h)).trans (by positivity)
      exact (mul_le_mul_of_nonneg_right (θ_le_p hq) (sub_nonneg.mpr h)).trans hb
    have hr := mul_le_mul_of_nonneg_left (θ_rise hξ hU ht hp) hm
    linarith only [ha, hr, show 0 ≤ κ * τ * μ by positivity]
  · exact (middle hξ hU ht.le hp hm hκ.le hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hγ]) ht.le) hm)

/-- Joint estimate for arbitrary successive masses with comparison from ξ/2. -/
theorem abs_pair (hξ : 0 < ξ) (hc : 0 < c) (hcU : c ≤ U)
    (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ) (hs : 32 * (1 + γ + κ) * τ ≤ ξ)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hm' : 0 ≤ μ')
    (hx : p * μ - (p + τ) * μ' ≤ 4 * κ * τ * μ)
    (hd : (p + τ) * (μ' - μ) ≤ 8 * γ * τ * μ')
    (hcomp : ξ / 2 ≤ p → μ / 2 ≤ μ' ∧ μ' ≤ 2 * μ) :
    |μ' * R ξ c U (p + τ) - μ * R ξ c U p| ≤ A γ κ c * τ * μ' ∧
    |μ * θ ξ U p - μ' * θ ξ U (p + τ)| ≤ M γ κ * τ * μ := by
  have hh : ξ ≤ p → μ / 2 ≤ μ' ∧ μ' ≤ 2 * μ :=
    fun h => hcomp (by linarith only [hξ, h])
  exact ⟨abs_R hξ hc hcU hγ hκ ht hp hm' hx hd (fun h => (hh h).1),
    abs_θ hξ (hc.trans_le hcU) hγ hκ ht hs hp hm hx hd (fun h => (hh h).2)⟩

variable {m T ν : ℝ} {l : ℕ}

/-- The exact adjacent masses at a common time, using the next mass for R. -/
theorem mass_R (b : Bounds γ κ m T τ ν l)
    (hξ : 0 < ξ) (hc : 0 < c) (hcU : c ≤ U)
    (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ) (hs : 32 * (1 + γ + κ) * τ ≤ ξ) :
    |mass γ κ m T τ ν (l + 1) * R ξ c U ((l : ℝ) * τ + τ) -
      mass γ κ m T τ ν l * R ξ c U ((l : ℝ) * τ)| ≤
        A γ κ c * τ * mass γ κ m T τ ν (l + 1) :=
  abs_R hξ hc hcU hγ hκ ht (by positivity) b.next_nonneg b.excess b.drop
    (fun h => (b.comparable hγ hκ ht hs h).1)

/-- The exact adjacent masses at a common time, using the current mass for θ. -/
theorem mass_θ (b : Bounds γ κ m T τ ν l)
    (hξ : 0 < ξ) (hU : 0 < U)
    (hγ : 0 < γ) (hκ : 0 < κ) (ht : 0 < τ) (hs : 32 * (1 + γ + κ) * τ ≤ ξ) :
    |mass γ κ m T τ ν l * θ ξ U ((l : ℝ) * τ) -
      mass γ κ m T τ ν (l + 1) * θ ξ U ((l : ℝ) * τ + τ)| ≤
        M γ κ * τ * mass γ κ m T τ ν l :=
  abs_θ hξ hU hγ hκ ht hs (by positivity) b.nonneg b.excess b.drop
    (fun h => (b.comparable hγ hκ ht hs h).2)

end
end Traffic.V2.AbsResponse

#print axioms Traffic.V2.AbsResponse.low
#print axioms Traffic.V2.AbsResponse.abs_R
#print axioms Traffic.V2.AbsResponse.abs_θ
#print axioms Traffic.V2.AbsResponse.abs_pair
#print axioms Traffic.V2.AbsResponse.mass_R
#print axioms Traffic.V2.AbsResponse.mass_θ
