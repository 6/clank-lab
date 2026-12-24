import Mathlib

/-! # Data, densities and steady shocks

The plane is `ℂ` (`ξ = ξ₁ + i ξ₂`). `[B]` is Chen–Feldman, *The Mathematics of Shock
Reflection-Diffraction and von Neumann's Conjectures*, numbered as in the authors' PDF of
8 December 2017. -/

open Set Filter Topology Complex

namespace DetachedShock

/-- Euclidean inner product on the plane. -/
def dot (p q : ℂ) : ℝ := p.re * q.re + p.im * q.im

/-- `dot p` as a continuous linear functional. -/
noncomputable def dotL (p : ℂ) : ℂ →L[ℝ] ℝ := p.re • reCLM + p.im • imCLM

@[simp] theorem dotL_apply (p e : ℂ) : dotL p e = dot p e := by simp [dotL, dot]

/-- The unit vector along the wedge, `(cos θ, sin θ)`. -/
noncomputable def wedgeDir (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

/-- The unit normal of the wedge pointing into the gas, `(-sin θ, cos θ)`. -/
noncomputable def wedgeNormal (θ : ℝ) : ℂ := ⟨-Real.sin θ, Real.cos θ⟩

/-- The constants of the problem: `γ > 1`, the densities `ρ₁ > ρ₀ > 0` behind and ahead of the
incident shock, the speed `u₁ > 0` behind it and its position `ξ₀ = ξ₁⁰` ([B] Problem 2.6.1,
(2.2.16)–(2.2.18)). `bernoulli` says that states (0) and (1) have the same Bernoulli constant,
`mass` that mass is conserved across the incident shock; together they are (2.2.18). -/
structure Data where
  γ : ℝ
  ρ₀ : ℝ
  ρ₁ : ℝ
  u₁ : ℝ
  ξ₀ : ℝ
  one_lt_γ : 1 < γ
  ρ₀_pos : 0 < ρ₀
  ρ₀_lt : ρ₀ < ρ₁
  u₁_pos : 0 < u₁
  bernoulli : ρ₁ ^ (γ - 1) + (γ - 1) * (u₁ ^ 2 / 2 - u₁ * ξ₀) = ρ₀ ^ (γ - 1)
  mass : ρ₁ * (u₁ - ξ₀) = -(ρ₀ * ξ₀)

namespace Data

variable (D : Data)

/-- `c₁² = ρ₁^(γ-1)`, the squared sound speed of state (1). -/
noncomputable def c₁sq : ℝ := D.ρ₁ ^ (D.γ - 1)

/-- The potential of state (1), [B] (2.2.17). -/
noncomputable def φ₁ (x : ℂ) : ℝ := -(normSq x / 2) + D.u₁ * (x.re - D.ξ₀)

/-- `c²(|Dφ|², φ)`, the squared sound speed as a function of `s = |Dφ|²` and `z = φ`,
[B] (2.2.9) with `c² = ρ^(γ-1)`. -/
noncomputable def cSq (s z : ℝ) : ℝ := D.ρ₀ ^ (D.γ - 1) - (D.γ - 1) * (z + s / 2)

/-- `ρ(|Dφ|², φ)`, [B] (2.2.9). -/
noncomputable def ρ (s z : ℝ) : ℝ := D.cSq s z ^ (1 / (D.γ - 1))

/-- Density of a *steady* flow with velocity `q` and the Bernoulli constant of the uniform stream
`(u₁, 0)` of density `ρ₁`. -/
noncomputable def ρSteady (q : ℂ) : ℝ :=
  (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q)) ^ (1 / (D.γ - 1))

/-- `q` is the velocity behind a steady shock with state (1) upstream: for some unit
normal `ν` the velocity jump is parallel to `ν` (the tangential velocity is continuous), the mass
flux is conserved, the density is given by Bernoulli's law with a positive `c²`, and it
increases. -/
def IsShockState (q : ℂ) : Prop :=
  ∃ ν : ℂ, normSq ν = 1 ∧ (∃ a : ℝ, q - (D.u₁ : ℂ) = a * ν) ∧
    D.ρSteady q * dot q ν = D.ρ₁ * dot (D.u₁ : ℂ) ν ∧ D.ρ₁ < D.ρSteady q ∧
    0 < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q)

theorem ρ₁_pos : 0 < D.ρ₁ := D.ρ₀_pos.trans D.ρ₀_lt

theorem c₁sq_pos : 0 < D.c₁sq := Real.rpow_pos_of_pos D.ρ₁_pos _

theorem γ_sub_pos : 0 < D.γ - 1 := sub_pos.2 D.one_lt_γ

theorem c₁sq_rpow : D.c₁sq ^ (1 / (D.γ - 1)) = D.ρ₁ := by
  rw [c₁sq, ← Real.rpow_mul D.ρ₁_pos.le, mul_one_div_cancel D.γ_sub_pos.ne', Real.rpow_one]

/-- Where `φ = φ₁`, Bernoulli's law relates `c²` to state (1). -/
theorem cSq_of_eq {x : ℂ} (s : ℝ) :
    D.cSq s (D.φ₁ x) = D.c₁sq + (D.γ - 1) / 2 * (normSq ((D.u₁ : ℂ) - x) - s) := by
  have h := D.bernoulli
  simp only [cSq, φ₁, c₁sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  rw [← h]; ring

end Data
end DetachedShock
