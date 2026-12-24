import WedgeShock.Hessian

/-! # The one cited interior estimate for quasilinear elliptic equations in the plane

[B] = Chen–Feldman, *The Mathematics of Shock Reflection-Diffraction and von Neumann's
Conjectures* (2018), numbered as in the authors' PDF of 8 December 2017. -/

open Set Filter Topology Complex

namespace WedgeShock

/-- `‖w‖_{0,α,Ω} ≤ N`: the supremum of `|w|` plus the Hölder seminorm. -/
def HolderLE {E : Type*} [NormedAddCommGroup E] (α : ℝ) (Ω : Set ℂ) (w : ℂ → E) (N : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ N ∧ (∀ x ∈ Ω, ‖w x‖ ≤ a) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, ‖w x - w y‖ ≤ b * ‖x - y‖ ^ α

/-- `v ∈ C^{2,α}(Ω)` with `‖v‖_{2,α,Ω} ≤ N`, for open `Ω`. -/
def C2HolderLE (α : ℝ) (Ω : Set ℂ) (v : ℂ → ℝ) (N : ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b + c ≤ N ∧ (∀ x ∈ Ω, |v x| ≤ a) ∧
    (∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ b) ∧ HolderLE α Ω (fderiv ℝ (fderiv ℝ v)) c

/-- **[B] Theorem 4.2.1 for one fixed radius**, derived from the case `r = 1` in `CriticalAngle/Scale.lean`. (Its proof there combines Gilbarg–Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Theorem 12.4, the `C^{1,α}` estimate for uniformly
elliptic equations in two variables, with the linear Schauder estimates.) In the source:

"Consider a quasilinear elliptic equation of the form N(u) = f(x) (4.2.1) with
N(u) := Σ A_ij(Du,u,x) D_ij u + A(Du,u,x) (4.2.2), where A_ij = A_ij(p,z,x) with A_ij = A_ji, and
A = A(p,z,x) with A(0,0,x) = 0 … There exist constants λ > 0 and α ∈ (0,1) such that
λ|μ|² ≤ Σ A_ij(Du(x),u(x),x) μ_i μ_j ≤ λ⁻¹|μ|² for any x ∈ Ω, μ ∈ ℝ² (4.2.3), and
‖(A_ij, D_(p,z)A)(p,z,·)‖_{0,α,Ω} ≤ λ⁻¹ for all (p,z) ∈ ℝ² × ℝ (4.2.4),
‖D_(p,z)A_ij‖_{0,0,ℝ²×ℝ×Ω} ≤ λ⁻¹ (4.2.5), A(0,0,x) ≡ 0 for all x ∈ Ω (4.2.6).

Theorem 4.2.1. Let A_ij(p,z,x), A(p,z,x), and f(x) satisfy (4.2.3)–(4.2.6) in Ω = B_2r for
r ∈ (0,1]. Then, for any solution u ∈ C^{2,α}(B_2r) of (4.2.1) in B_2r satisfying
‖u‖_{0,B_2r} + ‖f‖_{0,α,B_2r} ≤ M (4.2.7), there exists C > 0 depending only on (λ,M,α) such that
‖u‖_{2,α,B_r} ≤ C r^{-(2+α)} (‖u‖_{0,B_2r} + r²‖f‖_{0,α,B_2r}) (4.2.8)."

(The print has `A_i(p,z,x)` for `A(p,z,x)` in the statement of the theorem.) Here the balls have
an arbitrary centre `x₀` (translate `x`), and the norms on `ℝ² × ℝ` and on derivatives are
operator norms, which changes only the constants. The hypotheses say nothing about
the flow problem.

**Here `C` may depend on `r`.** With `C` depending only on `(λ,M,α)`, as printed, the statement is
false for small `r`: rescaling `B_2r` to `B_2`
turns a bounded `u` into one whose gradient terms grow. For one fixed `r` it follows from the case
`r = 1` applied to `y ↦ u(x₀ + r y)`, whose structure constants depend on `(λ,r)` only. The proof
of the blow-up uses a fixed ball, so this is enough. "Note that ellipticity (4.2.3) … [is] assumed only on solution u" ([B] Remark
4.2.2). -/
def InteriorEstimate : Prop :=
  ∀ lam M α r : ℝ, 0 < lam → 0 < α → α < 1 → 0 < r → r ≤ 1 → ∃ C > 0,
    ∀ (a : Fin 2 → Fin 2 → ℂ × ℝ → ℂ → ℝ) (b : ℂ × ℝ → ℂ → ℝ) (f v : ℂ → ℝ) (x₀ : ℂ)
      (m₁ m₂ : ℝ),
      (∀ j k q x, a j k q x = a k j q x) →
      (∀ j k, ∀ x ∈ Metric.ball x₀ (2 * r), ContDiff ℝ 1 fun q => a j k q x) →
      (∀ x ∈ Metric.ball x₀ (2 * r), ContDiff ℝ 1 fun q => b q x) →
      (∀ x ∈ Metric.ball x₀ (2 * r), ∀ ξ : Fin 2 → ℝ,
        lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ k, a j k (grad v x, v x) x * ξ j * ξ k ∧
        ∑ j, ∑ k, a j k (grad v x, v x) x * ξ j * ξ k ≤ lam⁻¹ * (ξ 0 ^ 2 + ξ 1 ^ 2)) →
      (∀ j k q, HolderLE α (Metric.ball x₀ (2 * r)) (a j k q) lam⁻¹) →
      (∀ q, HolderLE α (Metric.ball x₀ (2 * r)) (fun x => fderiv ℝ (fun q => b q x) q) lam⁻¹) →
      (∀ j k q, ∀ x ∈ Metric.ball x₀ (2 * r), ‖fderiv ℝ (fun q => a j k q x) q‖ ≤ lam⁻¹) →
      (∀ x ∈ Metric.ball x₀ (2 * r), b 0 x = 0) →
      (∃ N, C2HolderLE α (Metric.ball x₀ (2 * r)) v N) →
      (∀ x ∈ Metric.ball x₀ (2 * r),
        ∑ j, ∑ k, a j k (grad v x, v x) x * hess v x j k + b (grad v x, v x) x = f x) →
      (∀ x ∈ Metric.ball x₀ (2 * r), |v x| ≤ m₁) →
      HolderLE α (Metric.ball x₀ (2 * r)) f m₂ → m₁ + m₂ ≤ M →
      C2HolderLE α (Metric.ball x₀ r) v (C / r ^ (2 + α) * (m₁ + r ^ 2 * m₂))

theorem holderLE_const {E : Type*} [NormedAddCommGroup E] (α : ℝ) (Ω : Set ℂ) (c : E) {N : ℝ}
    (h : ‖c‖ ≤ N) : HolderLE α Ω (fun _ => c) N :=
  ⟨‖c‖, 0, norm_nonneg _, le_rfl, by linarith, fun _ _ => le_rfl, fun _ _ _ _ => by simp⟩

/-- Slices of a smooth compactly supported function are uniformly bounded in `C¹`. -/
theorem slice_bound {Φ : ℝ × ℝ × (ℂ × ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    ∃ B, ∀ m R, ContDiff ℝ 1 (fun q => Φ (m, R, q)) ∧
      ∀ q, |Φ (m, R, q)| ≤ B ∧ ‖fderiv ℝ (fun q => Φ (m, R, q)) q‖ ≤ B := by
  obtain ⟨B₁, h₁⟩ := hc.exists_bound_of_continuous hΦ.continuous
  obtain ⟨B₂, h₂⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hΦ.continuous_fderiv (by norm_num))
  let J : ℂ × ℝ →L[ℝ] ℝ × ℝ × (ℂ × ℝ) :=
    (0 : ℂ × ℝ →L[ℝ] ℝ).prod ((0 : ℂ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℂ × ℝ)))
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun q => by
    simp [J, Prod.norm_def]
  refine ⟨max B₁ B₂, fun m R => ⟨?_, fun q => ⟨(h₁ _).trans (le_max_left _ _), ?_⟩⟩⟩
  · exact hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  · have hj : HasFDerivAt (fun q : ℂ × ℝ => (m, R, q)) J q :=
      (hasFDerivAt_const m q).prodMk ((hasFDerivAt_const R q).prodMk (hasFDerivAt_id q))
    have h3 := ((hΦ.differentiable (by norm_num) (m, R, q)).hasFDerivAt.comp q hj).fderiv
    change ‖fderiv ℝ (Φ ∘ fun q => (m, R, q)) q‖ ≤ _
    rw [h3]
    calc _ ≤ ‖fderiv ℝ Φ (m, R, q)‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (m, R, q)‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact (h₂ _).trans (le_max_right _ _)

end WedgeShock
