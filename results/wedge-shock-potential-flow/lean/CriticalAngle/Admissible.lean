import CriticalAngle.Example
import CriticalAngle.Corollary

/-! # Admissible solutions, the critical angle, and the passage to the raw data of `Flow`

`Admissible D θ` is [B] Definitions 15.1.1 and 15.1.2 in full: the fields of `DetachedReflection` and
the conditions left out there. `θc` is [B] Definition 15.7.3. `Adm` is the predicate on `Flow`
which `main_of_cited` leaves abstract. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

/-- The unit vector `e_{S₁}` along the line `S₁ = {ϕ₁ = ϕ₂}`, [B] (7.5.8), with
`(u₂, v₂) = q₂ (cos θ, sin θ)`. -/
noncomputable def eS₁ (D : Data) (θ q₂ : ℝ) : ℂ :=
  -(((‖(D.u₁ : ℂ) - q₂ * wedgeDir θ‖⁻¹ : ℝ) : ℂ) *
    ⟨q₂ * Real.sin θ, D.u₁ - q₂ * Real.cos θ⟩)

/-- `D(ϕ₁ - ϕ)` in `Ω`. -/
noncomputable def jump (D : Data) {θ : ℝ} (R : FlowCore D θ) (x : ℂ) : ℂ := (D.u₁ : ℂ) - x - R.V x

/-- **An admissible solution with wedge angle `θ < π/2`**, [B] Definition 15.1.1 (state (2) supersonic
at `P₀`; conditions of Definition 8.1.1) or Definition 15.1.2 (subsonic or sonic). -/
structure Admissible (D : Data) (θ : ℝ) extends DetachedReflection D θ where
  /-- (i) `Ω` is a domain. -/
  connected : IsConnected Ω
  /-- (i) "without self-intersection". -/
  σ_inj : InjOn σ (Icc 0 1)
  /-- (8.1.2), (15.1.1): the shock is outside the closed sonic disc of state (1). -/
  shock_strict : ∀ x ∈ Γshock, D.c₁sq < normSq ((D.u₁ : ℂ) - x)
  /-- (8.1.2), (15.1.1): `ξ₁(P₂) ≤ ξ₁` on the shock. -/
  shock_right : ∀ x ∈ Γshock, P₂.re ≤ x.re
  /-- (8.1.1), in the supersonic case only. -/
  P₂_left : c₂ < D.ξ₀ / Real.cos θ - q₂ → P₂.re < D.u₁ - Real.sqrt D.c₁sq ∧ P₂.re ≤ P₁.re
  /-- "ϕ₂ always denotes the weak state (2)" ([B] §2.6): `Dϕ₂(P₀)` satisfies (7.1.5)–(7.1.7), -/
  state₂_is : D.IsState₂ θ (q₂ * wedgeDir θ - D.P₀ θ)
  /-- with the smaller of the densities, Theorem 7.1.1 (a). -/
  state₂_weak : ∀ q, D.IsState₂ θ q →
    D.ρ (normSq (q₂ * wedgeDir θ - D.P₀ θ)) (D.φ₁ (D.P₀ θ)) ≤ D.ρ (normSq q) (D.φ₁ (D.P₀ θ))
  /-- `c₂` is the sound speed of state (2). -/
  c₂_eq : c₂ ^ 2 = D.cSq (normSq (q₂ * wedgeDir θ - D.P₀ θ)) (D.φ₁ (D.P₀ θ))
  /-- Definition 7.5.7 and Remark 7.5.5: `P₁` is on `S₁`, -/
  P₁_on : D.φ₁ P₁ = D.φ₂ θ q₂ P₁
  /-- and in the supersonic case it is the intersection of `S₁` and the sonic circle nearest to `P₀`. -/
  P₁_near : c₂ < D.ξ₀ / Real.cos θ - q₂ → ∀ y, normSq (y - q₂ * wedgeDir θ) = c₂ ^ 2 →
    D.φ₁ y = D.φ₂ θ q₂ y → dist (D.P₀ θ) P₁ ≤ dist (D.P₀ θ) y
  /-- `Γsonic` is the point `P₀` only for a subsonic or sonic angle (Definition 7.5.7), `|Dϕ₂(P₀)| ≤ c₂`. -/
  regime : Γsonic = {D.P₀ θ} → D.ξ₀ / Real.cos θ - q₂ ≤ c₂
  /-- (15.1.3), with the gradient from inside `Ω` (the authors' corrections of 2023). -/
  grad_P₀ : Γsonic = {D.P₀ θ} → V (D.P₀ θ) = q₂ * wedgeDir θ - D.P₀ θ
  /-- (i) the shock is `C²` in its relative interior: a `C²` graph in some orthonormal frame. -/
  shock_C2 : ∀ x ∈ Γshock, ∃ (e : ℂ) (r : ℝ) (g : ℝ → ℝ), normSq e = 1 ∧ 0 < r ∧ ContDiff ℝ 2 g ∧
    ∀ y ∈ Metric.ball x r, (y ∈ Γshock ↔ dot e y = g (dot (-I * e) y))
  /-- (i) with its mirror image the shock is `C¹` at `P₂`. -/
  shock_C1 : ∃ (e : ℂ) (r : ℝ) (g : ℝ → ℝ), normSq e = 1 ∧ 0 < r ∧ ContDiff ℝ 1 g ∧
    ∀ y ∈ Metric.ball P₂ r, ((y ∈ insert P₂ Γshock ∨ (starRingEnd ℂ) y ∈ Γshock) ↔
      dot e y = g (dot (-I * e) y))
  /-- (8.1.3), (15.1.2): `ϕ ∈ C³` up to the boundary away from `Γsonic`, `P₂` and `P₃`: it is `C³` in `Ω`, -/
  contDiff₃ : ContDiffOn ℝ 3 φ Ω
  /-- and the derivatives of order two and three have limits from inside `Ω` at such boundary points (those of order
  zero and one by `φ_cont` and `V_cont`). No extension beyond the boundary is asked. -/
  smooth : ∀ x ∈ closure Ω, x ∉ Γsonic → x ≠ P₂ → x ≠ 0 →
    (∃ l, Tendsto (fderiv ℝ (fderiv ℝ φ)) (𝓝[Ω] x) (𝓝 l)) ∧
      ∃ l, Tendsto (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) (𝓝[Ω] x) (𝓝 l)
  /-- (iv) (8.1.5), (15.1.5): `ϕ₂ ≤ ϕ ≤ ϕ₁` in `Ω`. -/
  between : ∀ x ∈ Ω, D.φ₂ θ q₂ x ≤ φ x ∧ φ x ≤ D.φ₁ x
  /-- (v) (8.1.6)–(8.1.7), (15.1.6)–(15.1.7). -/
  mono_S₁ : ∀ x ∈ Ω, dot (jump D toFlowCore x) (eS₁ D θ q₂) ≤ 0
  mono_ξ₂ : ∀ x ∈ Ω, (jump D toFlowCore x).im ≤ 0

/-- The upper half plane point with the same `ξ₁` and `|ξ₂|`. -/
def fold (x : ℂ) : ℂ := ⟨x.re, |x.im|⟩

/-- `F` is the raw form of the admissible solution `R`: same angle, `foot = |P₂P₃|`, the shock over
`T(P₂) < T < T(P₁)` in the coordinates of the wedge is the graph of `f`, with its end `P₂`, and `ϕ - ϕ₁(P₃)` is
reflected evenly in the axis (its values off the closure of `Ω` don't matter). -/
structure Unfolds {D : Data} {θ : ℝ} (R : Admissible D θ) (F : Flow) : Prop where
  angle : F.θ = θ
  foot : F.foot = -R.P₂.re
  shock : ∀ x : ℂ, x ∈ R.Γshock ↔ 0 < x.im ∧ coordT θ R.P₂ < coordT θ x ∧
    coordT θ x < coordT θ R.P₁ ∧ coordS θ x = F.f (coordT θ x)
  start : coordS θ R.P₂ = F.f (coordT θ R.P₂)
  potential : ∀ x, F.φ x = R.φ (fold x) - D.φ₁ 0

/-- **The common definition of an admissible flow**: the raw form of an admissible solution, for a wedge
angle in `(θ_d, π/2)` as in Definitions 15.1.1 and 15.1.2. -/
def Adm (D : Data) (F : Flow) : Prop :=
  F.θ ∈ Ioo D.θd (Real.pi / 2) ∧ ∃ R : Admissible D F.θ, Unfolds R F

/-- The hypothesis `unpack` of `corollary5_of_inputs` holds by definition. -/
theorem Adm.unpack {D : Data} {F : Flow} (h : Adm D F) : Nonempty (DetachedReflection D F.θ) := by
  obtain ⟨-, R, -⟩ := h
  exact ⟨R.toDetachedReflection⟩

theorem Adm.foot_pos {D : Data} {F : Flow} (h : Adm D F) : 0 < F.foot := by
  obtain ⟨-, R, hR⟩ := h
  rw [hR.foot]; linarith [R.P₂_re]

/-- The set `A` of [B] Definition 15.7.3, with `r₁` as a parameter (`R = ∞` below). -/
def separationAnglesBelow (D : Data) (r₁ : ℝ) : Set ℝ :=
  {θ' | θ' ∈ Ioc D.θd (Real.pi / 2) ∧ ∀ r ∈ Ioo 0 r₁, ∃ ε > 0, ∀ θ ∈ Ico θ' (Real.pi / 2),
    ∀ R : Admissible D θ, ∀ x ∈ R.Γshock, ∀ y ∈ segment ℝ (0 : ℂ) (R.T₄ * wedgeDir θ),
      r ≤ dist y (D.P₀ θ) → ε ≤ dist x y}

/-- The same set with all radii `r > 0`. -/
def separationAngles (D : Data) : Set ℝ :=
  {θ' | θ' ∈ Ioc D.θd (Real.pi / 2) ∧ ∀ r > 0, ∃ ε > 0, ∀ θ ∈ Ico θ' (Real.pi / 2),
    ∀ R : Admissible D θ, ∀ x ∈ R.Γshock, ∀ y ∈ segment ℝ (0 : ℂ) (R.T₄ * wedgeDir θ),
      r ≤ dist y (D.P₀ θ) → ε ≤ dist x y}

/-- The radius `r₁` of (15.4.2) plays no part: every `r₁ > 0` gives the same set. -/
theorem separationAnglesBelow_eq (D : Data) {r₁ : ℝ} (h : 0 < r₁) :
    separationAnglesBelow D r₁ = separationAngles D := by
  ext θ'
  refine and_congr_right fun _ => ⟨fun H r hr => ?_, fun H r hr => H r hr.1⟩
  obtain ⟨ε, hε, He⟩ := H (min r (r₁ / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by linarith)⟩
  exact ⟨ε, hε, fun θ hθ R x hx y hy hd => He θ hθ R x hx y hy ((min_le_left _ _).trans hd)⟩

/-- **The critical angle**, [B] Definition 15.7.3: "Define the set A := {θ_w* ∈ (θ_w^d, π/2] : For each
r ∈ (0, r₁), there exists ε > 0 such that dist(Γshock, Γwedge ∖ B_r(P₀)) ≥ ε for any admissible
solution with θ_w ∈ [θ_w*, π/2]} … we define the critical angle θ_w^c = inf A".
The normal reflection (`θ_w = π/2`) is left out: it is one solution, and "dist(Γshock, Γwedge) > 0 for the
normal reflection", so it doesn't change the set. -/
noncomputable def θc (D : Data) : ℝ := sInf (separationAngles D)

theorem pi_div_two_mem (D : Data) (h : D.θd < Real.pi / 2) :
    Real.pi / 2 ∈ separationAngles D :=
  ⟨⟨h, le_rfl⟩, fun _ _ => ⟨1, one_pos, fun _ hθ => absurd hθ.2 (not_lt.2 hθ.1)⟩⟩

/-- `θ_d ≤ θ_c`, "directly from this definition". -/
theorem θd_le_θc (D : Data) (h : D.θd < Real.pi / 2) : D.θd ≤ θc D :=
  le_csInf ⟨_, pi_div_two_mem D h⟩ fun _ h => h.1.1.le

end CriticalAngle
