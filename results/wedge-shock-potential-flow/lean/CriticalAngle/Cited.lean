import CriticalAngle.Admissible
import CriticalAngle.Attached
import CriticalAngle.Scale
import CriticalAngle.Quasi

/-! # The cited theorems, one named proposition each

Nothing is assumed here: each definition is the *statement* of a published theorem. The theorems of `Challenge.lean` take the
ones that they use as explicit hypotheses, `critical_angle` eleven of the thirteen; no `axiom` is declared. A theorem says nothing if its
hypotheses contradict each other, and Lean does not show that they don't.

`[B]` is G.-Q. Chen and M. Feldman, *The Mathematics of Shock Reflection-Diffraction and von
Neumann's Conjectures*, Annals of Mathematics Studies 197 (2018), numbered and quoted from the authors'
PDF of 8 December 2017 (SHA-256 starts `c174b172ed0e10ba`), with their corrections of 27 July 2023. `ϕ` is
the pseudo-potential.

This file holds quotations only; what is derived from them is in the later modules. In each
statement about solutions, `Admissible D θ` is [B] Definitions 15.1.1–15.1.2, for wedge angles in
`(θ_d, π/2)`. Constants depend on the data `D` only, as in the source. A change made to a printed statement is
marked **Changed**. -/

open Set Filter Topology Complex

namespace CriticalAngle.Cited

open WedgeShock hiding dot
open DetachedShock

/-! ## Local theory -/

/-- **[B] Theorem 7.1.1 (a), (b), (i), (ii).** "Let ρ₁ > ρ₀ > 0. Then there exists θ_w^d = θ_w^d(ρ₀,ρ₁,γ) ∈
(0, π/2), called the detachment angle, such that (a) For each θ_w ∈ (θ_w^d, π/2), there are exactly two
states (2) satisfying (7.1.5)–(7.1.7): the weak reflection state … and the strong reflection state …, such
that ρ₁ < ρ₂^wk < ρ₂^sg. … (b) For the detachment angle θ_w = θ_w^d, there exists the unique state (2) …
(i) … ρ₂^wk and Dφ₂^wk depend continuously on θ_w ∈ [θ_w^d, π/2]; (ii) lim_{θ_w → π/2−}
(ρ₂^wk, Dφ₂^wk) = (ρ̄₂, 0)". Here `q₂ θ (cos θ, sin θ)` is `Dφ₂^wk = Dϕ₂^wk + ξ`, along the wedge by (7.1.7). -/
def LocalTheory : Prop :=
  ∀ D : Data, ∃ θ', D.LocalTheory θ' ∧
    ∃ q₂ : ℝ → ℝ, ContinuousOn q₂ (Icc θ' (Real.pi / 2)) ∧ q₂ (Real.pi / 2) = 0 ∧
      ∀ θ ∈ Ioo θ' (Real.pi / 2), D.IsState₂ θ (q₂ θ * wedgeDir θ - D.P₀ θ) ∧
        ∀ q, D.IsState₂ θ q → q ≠ q₂ θ * wedgeDir θ - D.P₀ θ →
          D.ρ (normSq (q₂ θ * wedgeDir θ - D.P₀ θ)) (D.φ₁ (D.P₀ θ)) <
            D.ρ (normSq q) (D.φ₁ (D.P₀ θ))

/-- **[B] Lemma 7.5.9 (ii) with (8.2.20).** "P₁ and P₄ continuously depend on θ_w ∈ [θ_w^d, π/2]";
Lemma 8.2.11 (extended by Proposition 15.2.1): "T(P₃) < T(P₁) < T(P₄)" for `θ_w = π/2` and in the
supersonic case, "T(P₃) < T(P₀)" in the subsonic case, where `P₁ = P₀`; `T(P₃) = 0`. -/
def PointP₁ : Prop :=
  ∀ D : Data, ∃ p : ℝ → ℂ, ContinuousOn p (Icc D.θd (Real.pi / 2)) ∧
    (∀ θ ∈ Ioo D.θd (Real.pi / 2), ∀ R : Admissible D θ, R.P₁ = p θ) ∧
    ∀ θ ∈ Ioc D.θd (Real.pi / 2), 0 < dot (wedgeDir θ) (p θ)

/-! ## The critical angle and existence -/

/-- **[B] Lemma 15.7.4 (i).** "Let γ > 1 and ρ₁ > ρ₀ > 0. Then the critical angle θ_w^c has the following
properties: (i) θ_w^c < π/2, i.e., θ_w^c ∈ [θ_w^d, π/2)". -/
def CriticalLt : Prop :=
  ∀ D : Data, θc D < Real.pi / 2

/-- **[B] Lemma 15.7.4 (ii).** "Let γ > 1 and ρ₁ > ρ₀ > 0. Then the critical angle θ_w^c has the following properties: … (ii) If
u₁ ≤ c₁, θ_w^c = θ_w^d". Here `u₁ ≤ c₁` is squared. -/
def CriticalEqOfSubsonic : Prop :=
  ∀ D : Data, D.u₁ ^ 2 ≤ D.c₁sq → θc D = D.θd

/-- **[B] Proposition 17.1.1.** "Let γ > 1 and ρ₁ > ρ₀ > 0. Let θ_w^c ∈ [θ_w^d, π/2) be the corresponding
critical wedge angle, defined in Definition 15.7.4. Then, for any θ_w ∈ (θ_w^c, π/2), there exists an
admissible solution of Problem 2.6.1." ("Definition 15.7.4" is a misprint for Definition 15.7.3.) -/
def Existence : Prop :=
  ∀ (D : Data) {θ : ℝ}, θ ∈ Ioo (θc D) (Real.pi / 2) → Nonempty (Admissible D θ)

/-- **[B] Theorem 2.6.9**, the second assertion. "Consider all (ρ₀,ρ₁,γ) such that u₁ > c₁. Then there are θ_w^c ∈ [θ_w^d, π/2) and
α ∈ (0, 1/2) depending only on (ρ₀,ρ₁,γ) so that the results of Theorem 2.6.7 hold for each wedge angle θ_w ∈ (θ_w^c, π/2). If
θ_w^c > θ_w^d, then, for the wedge angle θ_w = θ_w^c, there exists an attached solution ϕ as shown in Fig. 2.5–2.6, i.e., a
solution ϕ of Problem 2.6.1 with the properties as in Theorem 2.6.7 except that P₂ = P₃." The angle is the critical angle:
§3.3 says "If u₁ > c₁, the wedge angle θ_w^c in Theorem 2.6.9 is defined as follows", and gives Definition 15.7.3.
**Changed:** weaker, since `AttachedReflection` leaves out some of the properties; its docstring says which, and which of its
clauses are not quotations. -/
def AttachedSolution : Prop :=
  ∀ D : Data, D.c₁sq < D.u₁ ^ 2 → D.θd < θc D → Nonempty (AttachedReflection D (θc D))

/-! ## The shape of the shock -/

/-- **[B] Corollary 8.2.14 with `e = ν_w`** (allowed by (8.2.19)), extended by Proposition 15.2.1. In the
coordinates `(S,T)` with basis `{ν_w, τ_w}`, "T_{P₂} < T_{P₁}. Then there exists f_e ∈ C¹(ℝ) such that
(i) Γshock = {S = f_e(T) : T_{P₂} < T < T_{P₁}} …; (ii) P₁ = (f_e(T_{P₁}), T_{P₁}) and
P₂ = (f_e(T_{P₂}), T_{P₂}); … (a) … for any T ∈ (T_{P₂}, T_{P₁}), −∞ < (e_{S₁}·e)/(e_{S₁}·e^⊥) = f_e′(T_{P₁}) ≤
f_e′(T) ≤ f_e′(T_{P₂}) = (e_{ξ₂}·e)/(e_{ξ₂}·e^⊥) < ∞ (8.2.24); (b) … f_{e,sh}(T) > max(L_{e,w}(T),
L_{e,sym}(T)) ≥ 0 for T ∈ [T_{P₂}, T_{P₁}], … (8.2.25) Ω = {T_{P₂} < T < T_{P₄}, −T tan θ_w < S < f(T) for T ∈
(T_{P₂}, 0], 0 < S < f(T) for T ∈ (0, T_{P₁}] …}". `L_{e,w} = 0`, `L_{e,sym}(T) = −T tan θ_w`.
**Changed:** the strict inequality in (b) is stated on the open interval. On the closed one the
two sides are equal at `T_{P₂}`, where `P₂` lies on the axis, and, for subsonic and sonic angles, at `T_{P₁}`, where
`P₁ = P₀` lies on the wedge. -/
def ShockIsGraph : Prop :=
  ∀ (D : Data) {θ : ℝ}, θ ∈ Ioo D.θd (Real.pi / 2) → ∀ (R : Admissible D θ),
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ dot (wedgeDir θ) R.P₂ < dot (wedgeDir θ) R.P₁ ∧
      (∀ x, x ∈ R.Γshock ↔ dot (wedgeDir θ) x ∈ Ioo (dot (wedgeDir θ) R.P₂) (dot (wedgeDir θ) R.P₁) ∧
        dot (wedgeNormal θ) x = f (dot (wedgeDir θ) x)) ∧
      dot (wedgeNormal θ) R.P₁ = f (dot (wedgeDir θ) R.P₁) ∧
      dot (wedgeNormal θ) R.P₂ = f (dot (wedgeDir θ) R.P₂) ∧
      (∀ T ∈ Ioo (dot (wedgeDir θ) R.P₂) (dot (wedgeDir θ) R.P₁),
        dot (eS₁ D θ R.q₂) (wedgeNormal θ) / dot (eS₁ D θ R.q₂) (wedgeDir θ) ≤ deriv f T ∧
        deriv f T ≤ Real.cos θ / Real.sin θ ∧ max 0 (-(T * Real.tan θ)) < f T) ∧
      (∀ x ∈ R.Ω, dot (wedgeDir θ) R.P₂ < dot (wedgeDir θ) x) ∧
      ∀ x, dot (wedgeDir θ) x ∈ Ioo (dot (wedgeDir θ) R.P₂) (dot (wedgeDir θ) R.P₁) →
        (x ∈ R.Ω ↔ max 0 (-(dot (wedgeDir θ) x * Real.tan θ)) < dot (wedgeNormal θ) x ∧
          dot (wedgeNormal θ) x < f (dot (wedgeDir θ) x))

/-- **[B] Corollary 9.3.2**, extended in §15.3. "For any admissible solution ϕ of Problem 2.6.1 with
θ_w ∈ (θ_w^s, π/2), f_sh(ξ₁) ≥ min(c₁/2, μ(ξ₁ − ξ₁P₂)) for all ξ₁ ∈ [ξ₁P₂, min{ξ₁P₁, 0}], where μ > 0 is the
constant in Proposition 9.3.1" ("depending only on the data"). §15.3: "Proposition 9.3.1 and Corollary 9.3.2 hold,
without change in the formulation and the proof, for any subsonic/supersonic admissible solution of Problem
2.6.1 for the wedge angles θ_w ∈ [θ_w^d, π/2)." By (8.2.10) the shock is the graph `ξ₂ = f_sh(ξ₁)`. -/
def ShockAboveAxis : Prop :=
  ∀ D : Data, ∃ μ > 0, ∀ θ ∈ Ioo D.θd (Real.pi / 2), ∀ R : Admissible D θ,
    ∀ x ∈ R.Γshock, x.re ≤ 0 → min (Real.sqrt D.c₁sq / 2) (μ * (x.re - R.P₂.re)) ≤ x.im

/-- **[B] Proposition 15.4.3.** "Fix ρ₁ > ρ₀ > 0 and γ > 1. For every r ∈ (0, r₁/10), there exists C_r > 0
such that dist(Γshock, Γwedge ∖ (B_r(P₀) ∪ B_r(P₃))) ≥ 1/C_r for any subsonic/supersonic admissible solution of
Problem 2.6.1 with the wedge angle θ_w ∈ [θ_w^d, π/2)." `r₁ > 0` is (15.4.2). -/
def ShockOffWedge : Prop :=
  ∀ D : Data, ∃ r₁ > 0, ∀ r ∈ Ioo 0 (r₁ / 10), ∃ C > 0,
    ∀ θ ∈ Ioo D.θd (Real.pi / 2), ∀ R : Admissible D θ, ∀ x ∈ R.Γshock,
      ∀ y ∈ segment ℝ (0 : ℂ) (R.T₄ * wedgeDir θ), r ≤ dist y (D.P₀ θ) → r ≤ dist y 0 → 1 / C ≤ dist x y

/-! ## Estimates in `Ω` -/

/-- **[B] Corollary 9.1.3**, extended by Proposition 15.2.2 ("hold with the constants depending only on the
data"). "There exists C > 0 such that ‖(ϕ, φ, ψ)‖_{C^{0,1}(Ω̄)} ≤ C. (9.1.5)" The Hölder seminorm in (4.1.1)
is a supremum over all `x ≠ y` in `Ω`; only the part for `ϕ` is used. (The printed proof bounds `|Dϕ|`; the
seminorm then follows because `Ω` lies between Lipschitz graphs, Corollary 8.2.14.) -/
def LipschitzEstimate : Prop :=
  ∀ D : Data, ∃ C > 0, ∀ θ ∈ Ioo D.θd (Real.pi / 2), ∀ R : Admissible D θ,
    ∀ x ∈ R.Ω, ∀ y ∈ R.Ω, |R.φ x| ≤ C ∧ |R.φ x - R.φ y| ≤ C * dist x y

/-- **[B] §9.2, after Definition 9.2.3**, with Definitions 2.3.3 (iii) and 2.6.2. "Let ϕ be an admissible
solution of Problem 2.6.1, then ϕ is a weak solution of Problem 2.6.1 in the sense of Definition 9.2.3", that is, its
extension to `Λ` satisfies "For every ζ ∈ C_c^∞(ℝ²), ∫_Λ (ρ(|Dϕ|²,ϕ) Dϕ·Dζ − 2ρ(|Dϕ|²,ϕ)ζ) dξ = 0". By (2.6.1) the
extension is `ϕ₁` in `Λ ∖ Ω` where `T < T(P₁)` and `ξ₁ < ξ₁⁰`; the test functions here are the ones supported there. -/
def WeakSolution : Prop :=
  ∀ (D : Data) {θ : ℝ}, θ ∈ Ioo D.θd (Real.pi / 2) → ∀ (R : Admissible D θ) (ζ : ℂ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ {x | dot (wedgeDir θ) x < dot (wedgeDir θ) R.P₁ ∧ x.re < D.ξ₀} →
    (∫ x in R.Ω, D.ρ (normSq (R.V x)) (R.φ x) * (dot (R.V x) (grad ζ x) - 2 * ζ x)) +
      (∫ x in Lam θ \ R.Ω, D.ρ₁ * (dot ((D.u₁ : ℂ) - x) (grad ζ x) - 2 * ζ x)) = 0

/-! ## General theorems -/

/-- **[B] Theorem 4.2.1, for `r = 1`** (and balls centred at 0). "Consider a quasilinear elliptic equation of the form
N(u) = f(x) (4.2.1) with N(u) := Σ A_ij(Du,u,x) D_ij u + A(Du,u,x) (4.2.2), where A_ij = A_ij(p,z,x) with
A_ij = A_ji, and A = A(p,z,x) with A(0,0,x) = 0 … There exist constants λ > 0 and α ∈ (0,1) such that
λ|μ|² ≤ Σ A_ij(Du(x),u(x),x) μ_i μ_j ≤ λ⁻¹|μ|² (4.2.3) for any x ∈ Ω, μ = (μ₁,μ₂) ∈ ℝ², and
‖(A_ij, D_(p,z)A)(p,z,·)‖_{0,α,Ω} ≤ λ⁻¹ for all (p,z) ∈ ℝ² × ℝ (4.2.4),
‖D_(p,z)A_ij‖_{0,0,ℝ²×ℝ×Ω} ≤ λ⁻¹ (4.2.5), A(0,0,x) ≡ 0 for all x ∈ Ω (4.2.6).
Theorem 4.2.1. Let A_ij(p,z,x), A_i(p,z,x), and f(x) satisfy (4.2.3)–(4.2.6) in Ω = B_2r for r ∈ (0,1]. Then, for any
solution u ∈ C^{2,α}(B_2r) of (4.2.1) in B_2r satisfying ‖u‖_{0,B_2r} + ‖f‖_{0,α,B_2r} ≤ M (4.2.7), there exists C > 0
depending only on (λ,M,α) such that ‖u‖_{2,α,B_r} ≤ C r^{-(2+α)} (‖u‖_{0,B_2r} + r²‖f‖_{0,α,B_2r}) (4.2.8)."
(`A_i` is a misprint for `A`.) For small `r` this is false as printed: rescaling `B_2r` to `B_2` turns a bounded `u` into
one whose gradient terms grow. So only `r = 1` is taken; `interiorEstimate_of_one` proves the version for each fixed
radius, with `C` depending on it. The functions `A_ij`, `A` are asked to be `C¹` in `(p,z)`, a stronger hypothesis. -/
def InteriorEstimateOne : Prop := CriticalAngle.InteriorEstimateOne

/-- **Reshetnyak's theorem**, for `C¹` maps in the plane. I. Holopainen, *Quasiregular mappings and the p-Laplace
operator*, Contemp. Math. 338 (2003), 219–239 (author's copy, SHA-256 starts `9d4f9c4c6f12c494`). "Definition 1.1. Let
U ⊂ ℝⁿ be a domain. We say that a continuous mapping f : U → ℝⁿ is quasiregular (or a mapping of bounded distortion) if
(1) f ∈ W^{1,n}_loc(U;ℝⁿ), and (2) there exists a constant K ≥ 1 such that |f′(x)|ⁿ ≤ K J_f(x) a.e. x ∈ U (1.4)." "Theorem
1.2 (Reshetnyak's theorem). Let f : U → ℝⁿ be quasiregular. Then (1) f is differentiable a.e. and (2) f is either
constant or it is discrete, open, and sense-preserving." `|f′(x)|` is the operator norm, `J_f` the determinant. Here
`n = 2`, `f` is `C¹`, and only "constant or open" is stated. -/
def Reshetnyak : Prop := ReshetnyakPlane

/-! ## The statements used near the vertex, together

A bundle for the proofs inside the package. The final theorems list its fields one by one. -/

structure Near : Prop where
  localTheory : LocalTheory
  point_P₁ : PointP₁
  shock_is_graph : ShockIsGraph
  lipschitz : LipschitzEstimate
  weak_solution : WeakSolution

end CriticalAngle.Cited
