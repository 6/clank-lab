import DetachedShock.Shock

/-! # Detached regular reflections

`FlowCore D θ` records the domain, its boundary pieces, the regularity, the equation and the
boundary conditions of [B] Definitions 8.1.1 and 15.1.1–15.1.2 (and Problem 2.6.1), as far as the
proof uses them. `DetachedReflection D θ` adds the straight part of the reflected shock and state
(2). The wedge vertex is `P₃ = 0`. "Weaker" in a docstring means: implied by the source. -/

open Set Filter Topology Complex

namespace DetachedShock

/-- `Λ = {ξ₂ > max(ξ₁ tan θ, 0)}`, the half plane outside the wedge, [B] (2.2.19). -/
def Lam (θ : ℝ) : Set ℂ := {x | 0 < x.im ∧ 0 < dot (wedgeNormal θ) x}

/-- **The part of the definition that does not mention state (2).** -/
structure FlowCore (D : Data) (θ : ℝ) where
  /-- The subsonic region `Ω`. -/
  Ω : Set ℂ
  /-- The curved shock without its endpoints. -/
  Γshock : Set ℂ
  /-- The closed sonic arc `P₁P₄`, or the point `P₀`. -/
  Γsonic : Set ℂ
  /-- Upper end of the curved shock. -/
  P₁ : ℂ
  /-- Foot of the shock on the symmetry axis. -/
  P₂ : ℂ
  /-- Distance from the vertex to `P₄`, the lower end of `Γsonic` on the wedge. -/
  T₄ : ℝ
  /-- A parametrization of the curved shock. -/
  σ : ℝ → ℂ
  /-- The unit normal of the shock, interior to `Ω`. -/
  ν : ℂ → ℂ
  /-- The pseudo-potential `ϕ` (its values outside the closure of `Ω` are irrelevant). -/
  φ : ℂ → ℝ
  /-- Its gradient `Dϕ` on the closure of `Ω`, on the boundary the limit from inside. -/
  V : ℂ → ℂ
  /-- 8.1.1(i), 15.1.2(i): `Ω` is an "open bounded domain". Weaker: connectedness is not asked. -/
  isOpen : IsOpen Ω
  /-- 8.1.1(i), 15.1.2(i): `Ω` is bounded. -/
  bounded : Bornology.IsBounded Ω
  /-- 8.1.1(i), 15.1.2(i): `Ω ⊂ Λ`. -/
  subset_Lam : Ω ⊆ Lam θ
  /-- 8.1.1(i), 15.1.2(i): `∂Ω = Γshock ∪ Γsym ∪ Γwedge ∪ Γsonic`, with `Γwedge = P₃P₄` and
  `Γsym = P₂P₃` closed segments. -/
  frontier_eq : frontier Ω =
    Γshock ∪ Γsonic ∪ segment ℝ 0 (T₄ * wedgeDir θ) ∪ segment ℝ P₂ 0
  /-- `P₂` is on the axis. -/
  P₂_im : P₂.im = 0
  /-- (8.1.1), 15.1.2(i): `ξ₁(P₂) < 0`. **The shock is detached from the vertex.** -/
  P₂_re : P₂.re < 0
  /-- Definition 7.5.7: `P₄` is on the wedge, not at the vertex. -/
  T₄_pos : 0 < T₄
  /-- 8.1.1(i), 15.1.2(i): the shock is a continuous curve with endpoints `P₁` and `P₂`. Weaker: the
  absence of self-intersections is not asked. -/
  σ_cont : ContinuousOn σ (Icc 0 1)
  σ_zero : σ 0 = P₁
  σ_one : σ 1 = P₂
  σ_image : Γshock = σ '' Ioo 0 1
  /-- Definition 7.5.7: `Γsonic` is a closed arc or a point, and contains `P₁`. -/
  sonic_closed : IsClosed Γsonic
  P₁_mem : P₁ ∈ Γsonic
  /-- and `P₄`. -/
  P₄_mem : (T₄ * wedgeDir θ : ℂ) ∈ Γsonic
  /-- 8.1.1(i): `Γsonic` and `Γsym` have no common point. -/
  sonic_sym : Disjoint Γsonic (segment ℝ P₂ 0)
  /-- 8.1.1(i), 15.1.2(i): the open shock curve and `Γsonic` have no common point. -/
  shock_sonic : Disjoint Γshock Γsonic
  /-- (8.1.2), (15.1.1): `Γshock ⊂ Λ`. -/
  shock_Lam : Γshock ⊆ Lam θ
  /-- (8.1.2), (15.1.1): the shock is outside the sonic circle of state (1). Weaker: points on the
  circle are allowed. -/
  shock_outside : ∀ x ∈ Γshock, D.c₁sq ≤ normSq ((D.u₁ : ℂ) - x)
  /-- (8.1.2), (15.1.1): `ξ₁ ≤ ξ₁(P₁)` on the shock. -/
  shock_left : ∀ x ∈ Γshock, x.re ≤ P₁.re
  /-- `ν` is a unit normal. -/
  ν_unit : ∀ x ∈ Γshock, normSq (ν x) = 1
  /-- 8.1.1(i), 15.1.2(i): the shock is `C¹` in its relative interior, and `Ω` is on the side of `ν`.
  In coordinates `T` along the tangent `-iν` and `S` along `ν`, near `x` the shock is a graph
  `S = f(T)` tangent to `S = 0`, and `Ω` is `S > f(T)`. Weaker: `f` is only asked to be differentiable
  at the point; the source has `C²`. -/
  shock_graph : ∀ x ∈ Γshock, ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ f 0 = 0 ∧ HasDerivAt f 0 0 ∧
    ∀ y ∈ Metric.ball x r,
      (y ∈ Ω ↔ f (dot (-I * ν x) (y - x)) < dot (ν x) (y - x)) ∧
      (y ∈ Γshock ↔ dot (ν x) (y - x) = f (dot (-I * ν x) (y - x)))
  /-- 8.1.1(i), 15.1.2(i): the parametrization of the shock is regular in its relative interior, with
  tangent normal to `ν`. Weaker: the source has `C²`; nothing is asked at `P₁` and `P₂`. -/
  σ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ σ' : ℂ, σ' ≠ 0 ∧ HasDerivAt σ σ' t ∧ dot σ' (ν (σ t)) = 0
  /-- 8.1.1(i), 15.1.2(i): the shock with its reflection in the axis is `C¹`, "including `P₂`", so the
  interior normal is continuous up to `P₂`. -/
  ν_cont : ContinuousOn ν (insert P₂ Γshock)
  /-- By the symmetry of the reflected curve, `ν(P₂) = (1,0)` ([B], proof of Lemma 8.1.7). -/
  ν_P₂ : ν P₂ = 1
  /-- 8.1.1(ii), (15.1.2): `ϕ ∈ C¹` up to the boundary of `Ω`, with gradients on the boundary understood as
  limits from inside `Ω` (the authors' corrections of 2023). So: `ϕ` is continuous on the closure, -/
  φ_cont : ContinuousOn φ (closure Ω)
  /-- `V` is its gradient in the open set `Ω`, -/
  hasDeriv : ∀ x ∈ Ω, HasFDerivAt φ (dotL (V x)) x
  /-- and `V` is continuous on the closure. No derivative of `ϕ` at a boundary point is assumed. -/
  V_cont : ContinuousOn V (closure Ω)
  /-- 8.1.1(ii), (15.1.2): `ϕ` is `C²` in `Ω`. Weaker: the source has `C³`. -/
  contDiff : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x
  /-- Problem 2.6.1(i), in the form (2.2.11): with `ϕ + |ξ|²/2` for the potential,
  `(c² - ϕ₁²)(ϕ₁₁ + 1) - 2 ϕ₁ ϕ₂ ϕ₁₂ + (c² - ϕ₂²)(ϕ₂₂ + 1) = 0` in `Ω`. -/
  equation : ∀ x ∈ Ω,
    (D.cSq (normSq (V x)) (φ x) - (V x).re ^ 2) * (fderiv ℝ (fderiv ℝ φ) x 1 1 + 1)
      - 2 * ((V x).re * (V x).im) * fderiv ℝ (fderiv ℝ φ) x 1 I
      + (D.cSq (normSq (V x)) (φ x) - (V x).im ^ 2) * (fderiv ℝ (fderiv ℝ φ) x I I + 1) = 0
  /-- 8.1.1(iii), 15.1.2(iii): `|Dϕ| < c` in the closure of `Ω` without `Γsonic`. -/
  elliptic : ∀ x ∈ closure Ω, x ∉ Γsonic → normSq (V x) < D.cSq (normSq (V x)) (φ x)
  /-- Problem 2.6.1(ii): `ϕ = ϕ₁` on the shock, -/
  shock_eq : ∀ x ∈ Γshock, φ x = D.φ₁ x
  /-- and `ρ Dϕ · ν = ρ₁ Dϕ₁ · ν`, with `Dϕ₁(ξ) = (u₁,0) - ξ`. -/
  shock_mass : ∀ x ∈ Γshock, D.ρ (normSq (V x)) (φ x) * dot (V x) (ν x) =
    D.ρ₁ * dot ((D.u₁ : ℂ) - x) (ν x)
  /-- Problem 2.6.1(iv): slip on the wedge, asked only in the open segment. -/
  slip_wedge : ∀ x ∈ openSegment ℝ 0 (T₄ * wedgeDir θ : ℂ), dot (V x) (wedgeNormal θ) = 0
  /-- Problem 2.6.1(iv): slip on the symmetry axis, asked only in the open segment. -/
  slip_sym : ∀ x ∈ openSegment ℝ P₂ 0, (V x).im = 0

/-- The reflection point `P₀`, where the incident shock meets the wedge. -/
noncomputable def Data.P₀ (D : Data) (θ : ℝ) : ℂ := (D.ξ₀ / Real.cos θ : ℝ) * wedgeDir θ

/-- The potential of state (2) with velocity `q₂ (cos θ, sin θ)`: it equals `ϕ₁` at `P₀`
([B] (2.4.1)). -/
noncomputable def Data.φ₂ (D : Data) (θ q₂ : ℝ) (x : ℂ) : ℝ :=
  -(normSq x / 2) + dot (q₂ * wedgeDir θ) (x - D.P₀ θ)

/-- The point of the sonic circle of state (2) at angle `α` above the wedge direction. -/
noncomputable def sonicPt (θ q₂ c₂ α : ℝ) : ℂ := q₂ * wedgeDir θ + c₂ * wedgeDir (θ + α)

/-- **A regular reflection whose shock does not touch the vertex**: [B] Definition 15.1.1
(supersonic) or 15.1.2 (subsonic or sonic), without the conditions (iv) `ϕ₂ ≤ ϕ ≤ ϕ₁` and (v)
(monotonicity), which are not needed. -/
structure DetachedReflection (D : Data) (θ : ℝ) extends FlowCore D θ where
  /-- State (2): its velocity is `q₂ (cos θ, sin θ)`, along the wedge ([B] Definition 7.5.7).
  Weaker: `q₂ > 0` and the shock relations between states (1) and (2) are not asked. -/
  q₂ : ℝ
  /-- State (2): its sound speed. Weaker: only `c₂ > 0` is asked. -/
  c₂ : ℝ
  c₂_pos : 0 < c₂
  /-- Either state (2) is supersonic at `P₀` (Definitions 8.1.1 and 7.5.7): `Γsonic` is the arc of its
  sonic circle from `P₄` on the wedge up to `P₁`, and `ϕ = ϕ₂`, `Dϕ = Dϕ₂` on `Γsonic`
  (Problem 2.6.1(iii)). The straight part `P₀P₁` of the shock on `{ϕ₁ = ϕ₂}` is not mentioned: that `P₁`
  is on this line follows by continuity of `ϕ`, and the proof doesn't use it.
  Or it is subsonic or sonic at `P₀` (Definition 15.1.2): `Γsonic = {P₀}`
  and `ϕ = ϕ₂` there, (15.1.3). Weaker: `Dϕ(P₀) = Dϕ₂(P₀)` is not asked. That
  `P₄` has the source's position in both cases follows from `P₄_mem`. -/
  state₂ :
    (c₂ < D.ξ₀ / Real.cos θ - q₂ ∧
      (∃ α₁ ∈ Ioo 0 Real.pi, Γsonic = sonicPt θ q₂ c₂ '' Icc 0 α₁ ∧ P₁ = sonicPt θ q₂ c₂ α₁) ∧
      ∀ x ∈ Γsonic, φ x = D.φ₂ θ q₂ x ∧ V x = q₂ * wedgeDir θ - x) ∨
    (Γsonic = {D.P₀ θ} ∧ φ (D.P₀ θ) = D.φ₂ θ q₂ (D.P₀ θ))

end DetachedShock
