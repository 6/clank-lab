import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic

/-! Fields on `ℝ × ℝ × ℝ`: divergence, uniqueness and existence of orbits. -/

open scoped ContDiff Manifold
open Set

namespace Scottish110

/-- Points of space, as nested pairs. -/
abbrev P := ℝ × ℝ × ℝ

lemma hasDerivAt_comps {γ : ℝ → P} {v : P} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).1) v.1 t ∧ HasDerivAt (fun t => (γ t).2.1) v.2.1 t ∧
      HasDerivAt (fun t => (γ t).2.2) v.2.2 t := by
  have a : HasDerivAt (fun t => (γ t).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have b : HasDerivAt (fun t => (γ t).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨a, (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t b,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t b⟩

lemma hasDerivAt_mk {γ : ℝ → P} {v : P} {t : ℝ} (h1 : HasDerivAt (fun t => (γ t).1) v.1 t)
    (h2 : HasDerivAt (fun t => (γ t).2.1) v.2.1 t) (h3 : HasDerivAt (fun t => (γ t).2.2) v.2.2 t) :
    HasDerivAt γ v t := HasDerivAt.prodMk h1 (HasDerivAt.prodMk h2 h3)

/-- Divergence of a field on `ℝ × ℝ × ℝ`. -/
noncomputable def div (V : P → P) (z : P) : ℝ :=
  (fderiv ℝ V z (1, 0, 0)).1 + (fderiv ℝ V z (0, 1, 0)).2.1 + (fderiv ℝ V z (0, 0, 1)).2.2

/-- The divergence from three partial derivatives. -/
lemma div_eq {V : P → P} {z : P} (h : DifferentiableAt ℝ V z) {p q r : ℝ}
    (h1 : HasDerivAt (fun e => (V (z.1 + e, z.2.1, z.2.2)).1) p 0)
    (h2 : HasDerivAt (fun e => (V (z.1, z.2.1 + e, z.2.2)).2.1) q 0)
    (h3 : HasDerivAt (fun e => (V (z.1, z.2.1, z.2.2 + e)).2.2) r 0) : div V z = p + q + r := by
  have key : ∀ e : P, HasDerivAt (fun r : ℝ => V (z + r • e)) (fderiv ℝ V z e) 0 := fun e => by
    have h1 : HasDerivAt (fun r : ℝ => z + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    have h2 : HasFDerivAt V (fderiv ℝ V z) (z + (0 : ℝ) • e) := by simpa using h.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  obtain ⟨p1, -, -⟩ := hasDerivAt_comps (key (1, 0, 0))
  obtain ⟨-, p2, -⟩ := hasDerivAt_comps (key (0, 1, 0))
  obtain ⟨-, -, p3⟩ := hasDerivAt_comps (key (0, 0, 1))
  have e1 : ∀ r : ℝ, z + r • ((1, 0, 0) : P) = (z.1 + r, z.2.1, z.2.2) := fun r => by
    ext <;> simp
  have e2 : ∀ r : ℝ, z + r • ((0, 1, 0) : P) = (z.1, z.2.1 + r, z.2.2) := fun r => by
    ext <;> simp
  have e3 : ∀ r : ℝ, z + r • ((0, 0, 1) : P) = (z.1, z.2.1, z.2.2 + r) := fun r => by
    ext <;> simp
  simp only [e1] at p1
  simp only [e2] at p2
  simp only [e3] at p3
  rw [div, HasDerivAt.unique p1 h1, HasDerivAt.unique p2 h2, HasDerivAt.unique p3 h3]

/-- Derivative of a field along a curve, in terms of its three partial derivatives. -/
lemma along {Y : P → P} (hY : ContDiff ℝ ∞ Y) {c : ℝ → P} {c' w : P} {t : ℝ} (hw : c t = w)
    (h1 : HasDerivAt (fun t => (c t).1) c'.1 t) (h2 : HasDerivAt (fun t => (c t).2.1) c'.2.1 t)
    (h3 : HasDerivAt (fun t => (c t).2.2) c'.2.2 t) :
    HasDerivAt (fun t => Y (c t)) (c'.1 • fderiv ℝ Y w (1, 0, 0) + c'.2.1 • fderiv ℝ Y w (0, 1, 0)
      + c'.2.2 • fderiv ℝ Y w (0, 0, 1)) t := by
  have h := hasDerivAt_mk h1 h2 h3
  have hYw : HasFDerivAt Y (fderiv ℝ Y w) (c t) := by
    rw [hw]; exact ((hY.differentiable (by simp)) w).hasFDerivAt
  refine (hYw.comp_hasDerivAt t h).congr_deriv ?_
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]; congr 1
  simp

lemma shift_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E}
    {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun r => f (x + r)) f' 0 := by
  have h1 : HasDerivAt f f' (x + 0) := by simpa using h
  exact h1.comp_const_add x 0

lemma partials {Y : P → P} (hY : ContDiff ℝ ∞ Y) (w : P) :
    HasDerivAt (fun r : ℝ => Y (w.1 + r, w.2.1, w.2.2)) (fderiv ℝ Y w (1, 0, 0)) 0 ∧
    HasDerivAt (fun r : ℝ => Y (w.1, w.2.1 + r, w.2.2)) (fderiv ℝ Y w (0, 1, 0)) 0 ∧
    HasDerivAt (fun r : ℝ => Y (w.1, w.2.1, w.2.2 + r)) (fderiv ℝ Y w (0, 0, 1)) 0 := by
  have a := fun x : ℝ => shift_deriv (hasDerivAt_id x)
  refine ⟨?_, ?_, ?_⟩
  · simpa using along hY (c := fun r : ℝ => (w.1 + r, w.2.1, w.2.2)) (c' := (1, 0, 0)) (w := w)
      (by simp) (a w.1) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  · simpa using along hY (c := fun r : ℝ => (w.1, w.2.1 + r, w.2.2)) (c' := (0, 1, 0)) (w := w)
      (by simp) (hasDerivAt_const _ _) (a w.2.1) (hasDerivAt_const _ _)
  · simpa using along hY (c := fun r : ℝ => (w.1, w.2.1, w.2.2 + r)) (c' := (0, 0, 1)) (w := w)
      (by simp) (hasDerivAt_const _ _) (hasDerivAt_const _ _) (a w.2.2)

/-- Solutions of a smooth field with the same initial value agree. -/
lemma sol_unique {V : P → P} (hV : ContDiff ℝ ∞ V) {f g : ℝ → P} {a b : ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Ico a b, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ Ico a b, HasDerivAt g (V (g t)) t) (h : f a = g a) : EqOn f g (Icc a b) := by
  set s := f '' Icc a b ∪ g '' Icc a b with hs
  have hc : IsCompact s := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitz V := (hV.of_le (by simp)).locallyLipschitz
  obtain ⟨K, hK⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => s) (K := K)
    (fun _ _ => hK) cf (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) cg
    (fun t ht => (hg t ht).hasDerivWithinAt)
    (fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h

/-- An orbit defined for all time. -/
def Sol (V : P → P) (γ : ℝ → P) : Prop := ∀ t, HasDerivAt γ (V (γ t)) t

lemma Sol.cont {V : P → P} {γ : ℝ → P} (h : Sol V γ) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

/-- An orbit agrees with any solution on an interval that starts at the same point. -/
lemma Sol.follow {V : P → P} (hV : ContDiff ℝ ∞ V) {γ ζ : ℝ → P} (h : Sol V γ) {a b : ℝ}
    (hζ : ∀ t ∈ Icc a b, HasDerivAt ζ (V (ζ t)) t) (h0 : γ a = ζ a) : EqOn γ ζ (Icc a b) :=
  sol_unique hV h.cont.continuousOn (fun t ht => (hζ t ht).continuousAt.continuousWithinAt)
    (fun t _ => h t) (fun t ht => hζ t (Ico_subset_Icc_self ht)) h0

theorem exists_orbit {V : P → P} (hV : ContDiff ℝ ∞ V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (z : P) :
    ∃ γ : ℝ → P, γ 0 = z ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set ε : ℝ := 1 / (M + 1) with hε
  have hε0 : 0 < ε := by positivity
  have loc : ∀ x : P, ∃ γ : ℝ → P, γ 0 = x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, P)) γ (fun p => (V p : TangentSpace 𝓘(ℝ, P) p))
        (Ioo (-ε) ε) := by
    intro x
    have hl : LocallyLipschitz V := (hV.of_le (by simp)).locallyLipschitz
    obtain ⟨K, hK⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x 1)
    have hp : IsPicardLindelof (fun _ => V) (tmin := -ε) (tmax := ε)
        ⟨0, by constructor <;> linarith⟩ x 1 0 ⟨M, hM0⟩ K := by
      refine IsPicardLindelof.of_time_independent (fun p _ => hM p) (by simpa using hK) ?_
      simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero]
      change M * ε ≤ 1
      rw [hε, mul_one_div, div_le_one (by positivity)]; linarith
    obtain ⟨α, h0, h1⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, h0, fun t ht => ?_⟩
    have := (h1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact this.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hs : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P).prod 𝓘(ℝ, P)) 1
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, P) P)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (hV.of_le (by simp))
  obtain ⟨γ, h0, h1⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hs hε0 loc z
  refine ⟨γ, h0, fun t => ?_⟩
  have h2 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1 t)
  exact hasDerivAt_iff_hasFDerivAt.2 (h2.congr_fderiv (by ext <;> simp))

lemma exists_sol {V : P → P} (hV : ContDiff ℝ ∞ V) {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (z : P)
    (t₀ : ℝ) : ∃ γ : ℝ → P, γ t₀ = z ∧ Sol V γ := by
  obtain ⟨γ, h0, h1⟩ := exists_orbit hV hM z
  exact ⟨fun t => γ (t - t₀), by simpa using h0, fun t => (h1 (t - t₀)).comp_sub_const t t₀⟩

end Scottish110
