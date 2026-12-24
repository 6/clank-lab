import DetachedShock.Main

/-! # The incident shock in the units `ρ₁ = c₁ = 1`

`k = ρ₀`, `a = γ - 1`; `u₁` and `ξ₁⁰` as functions of `k`. -/

open Set Filter Topology Complex

namespace DetachedShock.Data

variable (D : Data)

/-- `u₁ = (1 - k) ξ₁⁰`. -/
theorem u₁_eq (h1 : D.ρ₁ = 1) : D.u₁ = (1 - D.ρ₀) * D.ξ₀ := by
  have := D.mass; rw [h1] at this; linarith

theorem ρ₀_lt_one (h1 : D.ρ₁ = 1) : D.ρ₀ < 1 := h1 ▸ D.ρ₀_lt

/-- `(a/2)(1 - k²)(ξ₁⁰)² = 1 - k^a`. -/
theorem ξ₀_sq (h1 : D.ρ₁ = 1) :
    (D.γ - 1) / 2 * ((1 - D.ρ₀ ^ 2) * D.ξ₀ ^ 2) = 1 - D.ρ₀ ^ (D.γ - 1) := by
  have h := D.bernoulli
  rw [h1, Real.one_rpow, D.u₁_eq h1] at h
  linear_combination -h

/-- `(a/2) u₁² (1 + k) = (1 - k^a)(1 - k)`. -/
theorem u₁_sq (h1 : D.ρ₁ = 1) :
    (D.γ - 1) / 2 * D.u₁ ^ 2 * (1 + D.ρ₀) = (1 - D.ρ₀ ^ (D.γ - 1)) * (1 - D.ρ₀) := by
  rw [← D.ξ₀_sq h1, D.u₁_eq h1]; ring

/-- `u₁² < 2/(γ - 1)` in these units. -/
theorem u₁_sq_lt (h1 : D.ρ₁ = 1) : (D.γ - 1) / 2 * D.u₁ ^ 2 < 1 := by
  have h0 := D.ρ₀_pos
  have h2 := D.ρ₀_lt_one h1
  have h3 := Real.rpow_pos_of_pos h0 (D.γ - 1)
  have h4 := D.u₁_sq h1
  have h5 : (1 - D.ρ₀ ^ (D.γ - 1)) * (1 - D.ρ₀) < 1 * (1 + D.ρ₀) := by nlinarith
  rw [← h4] at h5
  exact lt_of_mul_lt_mul_right h5 (by linarith)

end DetachedShock.Data
