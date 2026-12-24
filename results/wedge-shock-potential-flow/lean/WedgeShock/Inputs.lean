import WedgeShock.Region
import WedgeShock.Weak

/-! # The inputs of Theorem 1, one named hypothesis each

Units: `ρ₁ = c₁ = 1`; `u = u₁/c₁ > 1`. `Adm : Flow → Prop` stands for "is the near-vertex data of
an admissible solution ([B] Definitions 15.1.1–15.1.2), reflected evenly in the axis
([B] Remark 8.1.3)". `[B]` is the Chen–Feldman monograph, numbered as in
the authors' PDF of 8 December 2017. "Cited" says where an input comes from; `CriticalAngle/` proves each one
from the quoted theorems and the definition of an admissible solution. Words in quotation marks after "In the proof"
are the use made of it; `φⁱ` is a sequence of solutions whose angles tend to `θ_c` and whose `P₂ⁱ` tend to `P₃`.
Every estimate is only required uniformly on wedge angles `θ_d + σ ≤ θ < π/2`, for each `σ > 0`,
and only for flows with `P₂ ≠ P₃` (`0 < foot`). -/

open Set Filter Topology Complex

namespace WedgeShock

/-- Square of the sound speed of the pseudo-steady flow, from its Bernoulli law
`ρ^(γ-1) + (γ-1)(φ + |Dφ|²/2) = const`, normalised so that state (1) at `P₃` has `c₁ = 1`:
`s = |Dφ|`, and `z` is the value of `φ - φ₁(P₃)`. For `z = 0` it is `soundSq`. -/
noncomputable def pseudoSoundSq (γ u s z : ℝ) : ℝ := soundSq γ u s - (γ - 1) * z

/-- Density of the pseudo-steady flow. -/
noncomputable def pseudoDens (γ u s z : ℝ) : ℝ := pseudoSoundSq γ u s z ^ (1 / (γ - 1))

/-- The angle range on which an estimate is claimed. -/
def InRange (θd σ : ℝ) (F : Flow) : Prop := θd + σ ≤ F.θ ∧ F.θ < Real.pi / 2 ∧ 0 < F.foot

/-- **Derived from [B] Definition 15.7.3, Proposition 15.4.3, Corollaries 8.2.14 and 9.2.5 (ii),
Propositions 15.2.1 and 15.2.2.** In the proof: "There are admissible φⁱ with angles θⁱ → θ whose shocks approach the wedge,
away from the reflection point P₀, only at P₃", for `θ = θ_c > θ_d`, and "fⁱ → f uniformly,
f(0) = 0". Only the consequence `fⁱ(0) → 0` is stated; it uses the uniform
Lipschitz bound on the graphs, Corollary 9.2.5 (ii). -/
def AttachmentAtCriticalAngle (Adm : Flow → Prop) (θd θc : ℝ) : Prop :=
  θd < θc → ∃ s : ℕ → Flow, (∀ i, Adm (s i) ∧ (s i).θ < Real.pi / 2 ∧ 0 < (s i).foot) ∧
    Tendsto (fun i => (s i).θ) atTop (𝓝 θc) ∧ Tendsto (fun i => (s i).f 0) atTop (𝓝 0)

/-- **Cited, [B] Corollary 9.3.2, extended in §15.3.** In the proof: "P₂ⁱ → P₃: the graph point at
T = 0 has height tending to 0 above the axis, so its distance from P₂ⁱ tends to 0". Uniformly on
the angle range, a small height at `T = 0` forces a small distance `foot = |P₂P₃|`. -/
def FootTendsToVertex (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∀ ε > 0, ∃ η > 0, ∀ F, Adm F → InRange θd σ F → F.f 0 < η → F.foot < ε

/-- **Cited, [B] Proposition 17.1.1 (which names admissibility), with Theorem 2.6.9.** [B] gives admissible solutions
"only for θ_w in (θ_c, π/2) if u₁ > c₁", with `P₂ ≠ P₃`. -/
def ExistenceAboveCriticalAngle (Adm : Flow → Prop) (θc : ℝ) : Prop :=
  ∀ θ, θc < θ → θ < Real.pi / 2 → ∃ F, Adm F ∧ F.θ = θ ∧ 0 < F.foot

/-- **Cited, [B] Corollary 8.2.14 and Corollary 9.2.5, extended by Propositions 15.2.1 and
15.2.2.** In the proof: "Ωⁱ = {max(0, −T tan θⁱ) < S < fⁱ(T)} near P₃, for T > T(P₂ⁱ), with fⁱ
uniformly Lipschitz". The second clause is Corollary 8.2.14 (ii), `P₂ = (f(T(P₂)), T(P₂))`: the
graph starts on the symmetry axis. The last clause is the uniform bound, "uniformly bounded in
C^{0,1}([T(P₂), T(P₁)])" in Corollary 9.2.5 (ii). A uniform `δ` also needs `T(P₁)` bounded below:
`T(P₁) > 0` by (8.2.20), and it depends continuously on the angle by Lemma 7.5.9. -/
def GraphStructure (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∃ K : NNReal, ∀ F, Adm F → InRange θd σ F → GraphAt δ F ∧
    F.f (-(F.foot * Real.cos F.θ)) = F.foot * Real.sin F.θ ∧
    LipschitzOnWith K F.f (Ico (-(F.foot * Real.cos F.θ)) δ)

/-- **Derived from [B] Corollary 9.1.3 and Proposition 15.2.2** (constants depending only on the
data), then even reflection and gluing with the smooth `φ₁` outside the shock: the reflected region
is not convex, and the gluing gives a Lipschitz bound between any two of its points near `P₃`.
In the proof: "φⁱ is Lipschitz", uniformly in `i`. -/
def LipschitzBound (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∃ L ≥ 0, ∀ F, Adm F → InRange θd σ F →
    ∀ x ∈ closure (region F), ‖x‖ < δ → ∀ y ∈ closure (region F), ‖y‖ < δ →
      |F.φ x - F.φ y| ≤ L * ‖x - y‖

/-- **Derived**, in `MachBound/Main.lean`. In the proof: "|Dφⁱ| ≤ (1−μ) c(|Dφⁱ|, φⁱ) near P₃", uniformly in `i`
(squared here). [B] Proposition 15.6.2 states more; it is not used. -/
def UniformEllipticity (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ F, Adm F → InRange θd σ F →
    ∀ x ∈ region F, ‖x‖ < δ → 0 ≤ pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x) ∧
      ‖grad F.φ x‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x)

/-- **Cited, [B] Definitions 15.1.1–15.1.2 and Remark 8.1.3.** The admissible potential is `C²`
in the open flow region, across the axis too after even reflection (8.1.8), and `D²φ` is locally
Lipschitz there. The second clause follows from (8.1.3), (15.1.2): `φ` is `C³` up to the axis and
`φ_ν = 0` on it, so the even reflection has continuous, piecewise `C¹` second derivatives. -/
def InteriorRegularity (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F →
    ∀ x ∈ region F, ‖x‖ < δ → ContDiffAt ℝ 2 F.φ x ∧
      ∃ K : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ (fderiv ℝ F.φ)) U

/-- The part of the plane outside the closed wedge and outside the flow region: near `P₃` the
state there is the uniform state (1). -/
def outer (F : Flow) : Set ℂ := {x | 0 < coordS F.θ x} \ region F

/-- The shock, and its mirror image, as a set of points. -/
def shockSet (F : Flow) : Set ℂ :=
  {x | -(F.foot * Real.cos F.θ) < coordT F.θ x ∧ coordS F.θ x = F.f (coordT F.θ x)}

/-- One flow satisfies the weak equation in the ball of radius `δ`: for every test function,
`∫ ρ(|Dφ|², φ) Dφ·Dη - 2 ρ(|Dφ|², φ) η = 0` over the plane minus the closed wedge, where outside
the flow region `ρ = 1` and `Dφ = Dφ₁ = (u,0) - x`. -/
def WeakAt (γ u δ : ℝ) (F : Flow) : Prop :=
  ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Metric.ball 0 δ →
    (∫ x in region F, pseudoDens γ u ‖grad F.φ x‖ (F.φ x) *
        (dot (grad F.φ x) (grad η x) - 2 * η x)) +
      (∫ x in outer F, (dot ((u : ℂ) - x) (grad η x) - 2 * η x)) = 0

/-- **Cited, [B] Definition 2.3.3 (iii) with (2.2.8), (2.2.9) and Definitions 15.1.1–15.1.2.**
In the proof: "φⁱ is a weak solution across the shock, φ₁ outside it, with slip on the walls."
The test functions need not vanish on the walls, so this contains the slip condition ([B] Remark
2.3.4); on the shock it contains the conservation of mass flux. It is stated after even reflection
in the axis: an even potential satisfies the identity for `η` because the original one satisfies it
for `η(ξ₁,ξ₂) + η(ξ₁,-ξ₂)`. -/
def WeakEquation (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F → WeakAt γ u δ F

/-- `φ = φ₁` on the shock near `P₃`, with `φ₁ - φ₁(P₃) = u ξ₁ - |ξ|²/2`. -/
def TraceAt (u δ : ℝ) (F : Flow) : Prop :=
  ∀ x ∈ shockSet F, ‖x‖ < δ → F.φ x = u * x.re - ‖x‖ ^ 2 / 2

/-- **Cited, [B] Problem 2.6.1 (ii) and Definitions 15.1.1–15.1.2.** The jump condition
"φ = φ₁ on the free boundary Γ_shock"; in the proof: "φ₁ outside it", with `φⁱ` Lipschitz. -/
def ShockTrace (u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F → TraceAt u δ F

/-- **Cited, [B] Definition 15.1.1 (regularity up to `P₃`, slip on both walls).** In Step 4 of the proof:
"Dφⁱ(P₃) = 0, by slip on the axis and the wedge". -/
def VertexIsStagnation (Adm : Flow → Prop) : Prop :=
  ∀ F, Adm F → 0 < F.foot → Tendsto (grad F.φ) (𝓝[region F] 0) (𝓝 0)

/-- **Cited, [B] Definition 15.1.1 (regularity up to `P₂`, the Rankine–Hugoniot conditions).**
In Step 4 of the proof: "Dφⁱ(P₂ⁱ), the velocity behind a normal shock" and "φ₁ outside". With
`φ₁ - φ₁(P₃) = u ξ₁ - |ξ|²/2` and `P₂ = (-foot, 0)`: `φ = φ₁` at `P₂`, the gradient there is
horizontal by symmetry, and mass flux is conserved, the upstream pseudo-velocity being
`u + foot`. -/
def NormalShockAtFoot (γ u : ℝ) (Adm : Flow → Prop) : Prop :=
  ∀ F, Adm F → 0 < F.foot → F.φ (footPt F) = -(u * F.foot) - F.foot ^ 2 / 2 ∧
    ∃ p : ℂ, Tendsto (grad F.φ) (𝓝[region F] (footPt F)) (𝓝 p) ∧ p.im = 0 ∧
      pseudoDens γ u ‖p‖ (F.φ (footPt F)) * p.re = u + F.foot

/-- Coefficients `c² δ_jk - p_j p_k` of the steady potential flow equation. -/
noncomputable def coef (γ u : ℝ) (p : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![soundSq γ u ‖p‖ - p.re ^ 2, -(p.re * p.im); -(p.re * p.im), soundSq γ u ‖p‖ - p.im ^ 2]

/-- A blow-up limit: `G` is the component containing `0` of the limit domain, `ψ` solves the
steady potential flow equation in `G`, and `G` is bounded somewhere by a wedge piece or by a
shock piece, where the boundary condition holds weakly. -/
structure IsBlowUp (γ u θ : ℝ) (G : Set ℂ) (ψ : ℂ → ℝ) : Prop where
  isOpen : IsOpen G
  isConnected : IsConnected G
  zero_mem : (0 : ℂ) ∈ G
  contDiff : ContDiffOn ℝ 2 ψ G
  equation : ∀ y ∈ G, ∑ j, ∑ k, coef γ u (grad ψ y) j k * hess ψ y j k = 0
  piece : HasWedgePiece γ u θ G ψ ∨ HasShockPiece γ u θ G ψ

/-- **Not a hypothesis of `main_of_cited`: proved in `BlowUp.lean`** from the inputs above and
one interior estimate (Step 1 of the proof and the choice of a boundary piece in Step 2).
If `xⁿ → P₃` in the flow regions and `Dφ(xⁿ) → q`, then along a subsequence, with some scales
`Rⁿ → 0`, the gradients at `xⁿ + Rⁿ y` converge for every `y ∈ G` to `Dψ(y)`, where `(G, ψ)` is a
blow-up limit; in particular `Dψ(0) = q`. In the proof: "a subsequence converges in C¹ on compact
subsets of the limit domain to ψ solving the steady, uniformly elliptic equation";
"If Fᵢ(0) stays bounded, … S = F(T) over J is a shock piece of ∂G"; "the shock escapes; a wedge
side is then at distance 1, and an open wedge piece bounds G." It does not say that `q ∈ A ∪ V`. -/
def BlowUpCompactness (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ (s : ℕ → Flow) (θ : ℝ), (∀ i, Adm (s i) ∧ (s i).θ < Real.pi / 2 ∧ 0 < (s i).foot) →
    θd < θ → 0 < θ → θ < Real.pi / 2 → Tendsto (fun i => (s i).θ) atTop (𝓝 θ) →
    Tendsto (fun i => (s i).foot) atTop (𝓝 0) →
    ∀ (i : ℕ → ℕ) (x : ℕ → ℂ) (q : ℂ), Tendsto i atTop atTop → (∀ n, x n ∈ region (s (i n))) →
      Tendsto x atTop (𝓝 0) → Tendsto (fun n => grad (s (i n)).φ (x n)) atTop (𝓝 q) →
      ∃ (G : Set ℂ) (ψ : ℂ → ℝ), IsBlowUp γ u θ G ψ ∧ grad ψ 0 = q ∧
        ∃ (k : ℕ → ℕ) (R : ℕ → ℝ), StrictMono k ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
          ∀ y ∈ G, (∀ᶠ n in atTop, x (k n) + R n * y ∈ region (s (i (k n)))) ∧
            Tendsto (fun n => grad (s (i (k n))).φ (x (k n) + R n * y)) atTop (𝓝 (grad ψ y))

end WedgeShock
