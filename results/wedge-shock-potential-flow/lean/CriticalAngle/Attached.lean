import CriticalAngle.Admissible

/-! # Solutions whose shock is attached to the wedge vertex

`AttachedReflection D θ` is "an attached solution ϕ as shown in Fig. 2.5–2.6, i.e., a solution ϕ of Problem 2.6.1 with the
properties as in Theorem 2.6.7 except that P₂ = P₃" ([B] Theorem 2.6.9). It stands in the conclusion of
`Cited.AttachedSolution`, where leaving out a property makes the hypothesis weaker, and in the conclusion of
`attached_at_critical`, which therefore also says nothing about the properties left out. -/

open Set Filter Topology Complex

namespace CriticalAngle

open DetachedShock

/-- **A regular reflection whose shock is attached to the vertex `P₃ = 0`**, for the wedge angle `θ`. Quotations are from
[B], Problem 2.6.1 and Theorems 2.6.3, 2.6.5, 2.6.7 and 2.6.9.

*Read off the figures or the notation, not quoted:* `isOpen`, `connected`, `bounded`, `subset_Lam`, `T₄_pos`, `frontier_eq`, the range `(0, π)` of `α₁`, the parametrization `σ`
of the shock, `shock_sonic`, and the side of the shock on which `Ω` lies. In [B] Definitions 8.1.1 and 15.1.2 they are part of
the definition of an admissible solution, with the axis segment `P₂P₃` as a further piece of the boundary.

*Left out:* the weak formulation and the entropy condition, the structure (2.6.1), (2.6.4) of `ϕ` outside `Ω`, all Hölder
bounds and second derivatives at the boundary, the regularity of the shock at its endpoints, that `P₁` is the point of
Definition 7.5.7 (for a supersonic state (2)), and every statement about `Dϕ` at the vertex, where [B] has only
`ϕ ∈ C^{0,1}`. -/
structure AttachedReflection (D : Data) (θ : ℝ) where
  /-- The subsonic region `Ω`. -/
  Ω : Set ℂ
  /-- The curved shock `P₁P₂` without its endpoints. -/
  Γshock : Set ℂ
  /-- The closed sonic arc `P₁P₄`, or the point `P₀`. -/
  Γsonic : Set ℂ
  /-- Upper end of the curved shock. -/
  P₁ : ℂ
  /-- Distance from the vertex to `P₄`, the lower end of `Γsonic` on the wedge. -/
  T₄ : ℝ
  /-- A parametrization of the curved shock. -/
  σ : ℝ → ℂ
  /-- The unit normal of the shock, interior to `Ω`. -/
  ν : ℂ → ℂ
  /-- The pseudo-potential `ϕ` (its values outside the closure of `Ω` are irrelevant). -/
  φ : ℂ → ℝ
  /-- Its gradient `Dϕ` on the closure of `Ω`, on the boundary the limit from inside. Its value at the vertex is
  irrelevant. -/
  V : ℂ → ℂ
  /-- State (2): its velocity is `q₂ (cos θ, sin θ)`. -/
  q₂ : ℝ
  /-- State (2): its sound speed. -/
  c₂ : ℝ
  isOpen : IsOpen Ω
  connected : IsConnected Ω
  bounded : Bornology.IsBounded Ω
  subset_Lam : Ω ⊆ Lam θ
  T₄_pos : 0 < T₄
  /-- `∂Ω` consists of the shock, `Γsonic` and `Γwedge = P₃P₄`. There is no `Γsym`, since `P₂ = P₃`. -/
  frontier_eq : frontier Ω = Γshock ∪ Γsonic ∪ segment ℝ 0 (T₄ * wedgeDir θ)
  σ_cont : ContinuousOn σ (Icc 0 1)
  σ_zero : σ 0 = P₁
  /-- **"P₂ = P₃": the shock ends at the vertex.** -/
  σ_one : σ 1 = 0
  σ_image : Γshock = σ '' Ioo 0 1
  sonic_closed : IsClosed Γsonic
  P₁_mem : P₁ ∈ Γsonic
  P₄_mem : (T₄ * wedgeDir θ : ℂ) ∈ Γsonic
  shock_sonic : Disjoint Γshock Γsonic
  /-- Theorem 2.6.3 (e), 2.6.7: "The relative interior of the reflected-diffracted shock … lies in
  {ξ₂ > ξ₁ tan θ_w, ξ₂ > 0}". So the shock meets the wedge at the vertex only (and at `P₀`). -/
  shock_Lam : Γshock ⊆ Lam θ
  /-- Problem 2.6.1: "Γshock in region Λ ∩ {ξ₁ < ξ₁P₁}". -/
  shock_left : ∀ x ∈ Γshock, x.re < P₁.re
  ν_unit : ∀ x ∈ Γshock, normSq (ν x) = 1
  /-- Theorems 2.6.5 and 2.6.9: the shock is "C^∞ except points P₁ and P₂": near each of its points it is a smooth graph
  over its tangent, with `Ω` on the side of `ν`. -/
  shock_graph : ∀ x ∈ Γshock, ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ f 0 = 0 ∧ HasDerivAt f 0 0 ∧
    ∀ y ∈ Metric.ball x r,
      (y ∈ Ω ↔ f (dot (-I * ν x) (y - x)) < dot (ν x) (y - x)) ∧
      (y ∈ Γshock ↔ dot (ν x) (y - x) = f (dot (-I * ν x) (y - x)))
  /-- "ϕ ∈ C^∞(Ω)", -/
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω
  /-- "∩ C^{0,1}(Ω̄)": `ϕ` is continuous on the closure and Lipschitz in `Ω`, -/
  φ_cont : ContinuousOn φ (closure Ω)
  lipschitz : ∃ C : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, |φ x - φ y| ≤ C * dist x y
  /-- with the gradient `V`, -/
  hasDeriv : ∀ x ∈ Ω, HasFDerivAt φ (dotL (V x)) x
  /-- "∩ C^{1,α}(Ω̄ ∖ {P₃})", in the supersonic case "∩ C^{1,1}(Ω̄ ∖ {P₂})": continuous on the closure without the vertex. -/
  V_cont : ContinuousOn V (closure Ω \ {0})
  /-- Problem 2.6.1 (i): "Equation (2.2.8) in Ω", in the form (2.2.11) as in `FlowCore`. -/
  equation : ∀ x ∈ Ω,
    (D.cSq (normSq (V x)) (φ x) - (V x).re ^ 2) * (fderiv ℝ (fderiv ℝ φ) x 1 1 + 1)
      - 2 * ((V x).re * (V x).im) * fderiv ℝ (fderiv ℝ φ) x 1 I
      + (D.cSq (normSq (V x)) (φ x) - (V x).im ^ 2) * (fderiv ℝ (fderiv ℝ φ) x I I + 1) = 0
  /-- (2.6.2), (2.6.5): "|Dϕ| < c(|Dϕ|²,ϕ)" in `Ω̄ ∖ Γsonic`; here without the vertex. -/
  elliptic : ∀ x ∈ closure Ω, x ∉ Γsonic → x ≠ 0 → normSq (V x) < D.cSq (normSq (V x)) (φ x)
  /-- Problem 2.6.1 (ii): "ϕ = ϕ₁ -/
  shock_eq : ∀ x ∈ Γshock, φ x = D.φ₁ x
  /-- and ρDϕ·ν = ρ₁Dϕ₁·ν on the free boundary Γshock". -/
  shock_mass : ∀ x ∈ Γshock, D.ρ (normSq (V x)) (φ x) * dot (V x) (ν x) =
    D.ρ₁ * dot ((D.u₁ : ℂ) - x) (ν x)
  /-- Problem 2.6.1 (iv): "Dϕ·ν = 0 on Γwedge", in the open segment. -/
  slip_wedge : ∀ x ∈ openSegment ℝ 0 (T₄ * wedgeDir θ : ℂ), dot (V x) (wedgeNormal θ) = 0
  /-- (2.6.3), (2.6.6): "In Ω, ϕ₂ ≤ ϕ ≤ ϕ₁". -/
  between : ∀ x ∈ Ω, D.φ₂ θ q₂ x ≤ φ x ∧ φ x ≤ D.φ₁ x
  c₂_pos : 0 < c₂
  /-- "ϕ₂ always denotes the *weak* state (2)" (§2.6): `Dϕ₂(P₀)` satisfies (7.1.5)–(7.1.7), -/
  state₂_is : D.IsState₂ θ (q₂ * wedgeDir θ - D.P₀ θ)
  /-- with the smaller of the densities, -/
  state₂_weak : ∀ q, D.IsState₂ θ q →
    D.ρ (normSq (q₂ * wedgeDir θ - D.P₀ θ)) (D.φ₁ (D.P₀ θ)) ≤ D.ρ (normSq q) (D.φ₁ (D.P₀ θ))
  /-- and `c₂` is its sound speed. -/
  c₂_eq : c₂ ^ 2 = D.cSq (normSq (q₂ * wedgeDir θ - D.P₀ θ)) (D.φ₁ (D.P₀ θ))
  /-- The two cases of Theorem 2.6.7, with Problem 2.6.1 (iii), "ϕ = ϕ₂ and Dϕ = Dϕ₂ on Γsonic for the supersonic reflection
  configuration … and at P₀ for the subsonic": "If |Dϕ₂(P₀)| > c₂", then `Γsonic` is the arc of the sonic circle of
  state (2) from `P₄` to `P₁`; "If |Dϕ₂(P₀)| ≤ c₂", it is the point `P₀`. -/
  state₂ :
    (c₂ < D.ξ₀ / Real.cos θ - q₂ ∧
      (∃ α₁ ∈ Ioo 0 Real.pi, Γsonic = sonicPt θ q₂ c₂ '' Icc 0 α₁ ∧ P₁ = sonicPt θ q₂ c₂ α₁) ∧
      ∀ x ∈ Γsonic, φ x = D.φ₂ θ q₂ x ∧ V x = q₂ * wedgeDir θ - x) ∨
    (D.ξ₀ / Real.cos θ - q₂ ≤ c₂ ∧ Γsonic = {D.P₀ θ} ∧ φ (D.P₀ θ) = D.φ₂ θ q₂ (D.P₀ θ) ∧
      V (D.P₀ θ) = q₂ * wedgeDir θ - D.P₀ θ)

end CriticalAngle
