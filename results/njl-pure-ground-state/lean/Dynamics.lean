import Limit
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Normed.Group.Tannery

/-! Time evolution of an infinite system from finite Hamiltonians.
The hypotheses are that iterated commutators with a dense set of
observables stabilize and grow at most like k! R^k, with R independent
of the observable. -/
namespace NJL.Dynamics
open Filter Topology
noncomputable section
variable {A : Type} [CStarAlgebra A]

/-- X ↦ HX - XH as a bounded map. -/
def ad (H : A) : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A H - (ContinuousLinearMap.mul ℂ A).flip H

theorem ad_apply (H X : A) : ad H X = H * X - X * H := rfl

/-- X ↦ e^{itH} X e^{-itH}. -/
def evolve (H : selfAdjoint A) (t : ℝ) : A ≃⋆ₐ[ℂ] A :=
  Unitary.conjStarAlgAut ℂ A (selfAdjoint.expUnitary (t • H))

theorem evolve_add (H : selfAdjoint A) (s t : ℝ) (X : A) :
    evolve H (s + t) X = evolve H s (evolve H t X) := by
  have c : Commute ((s • H : selfAdjoint A) : A) ((t • H : selfAdjoint A) : A) := by
    simpa using ((Commute.refl (H : A)).smul_left s).smul_right t
  rw [evolve, add_smul, c.expUnitary_add, map_mul]
  rfl

theorem evolve_zero (H : selfAdjoint A) (X : A) : evolve H 0 X = X := by
  simp [evolve]

theorem evolve_symm (H : selfAdjoint A) (t : ℝ) (X : A) :
    (evolve H t).symm X = evolve H (-t) X := by
  rw [StarAlgEquiv.symm_apply_eq, ← evolve_add, add_neg_cancel, evolve_zero]

open Nat in
theorem exp_apply (T : A →L[ℂ] A) (X : A) :
    HasSum (fun n => ((n ! : ℂ)⁻¹) • (T ^ n) X) (NormedSpace.exp T X) := by
  simpa using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ A X)

theorem exp_left (a X : A) :
    NormedSpace.exp (ContinuousLinearMap.mul ℂ A a) X = NormedSpace.exp a * X := by
  refine (exp_apply _ X).unique ?_
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right X).congr_fun fun n => ?_
  have h : (ContinuousLinearMap.mul ℂ A a ^ n) X = a ^ n * X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (ContinuousLinearMap.mul ℂ A a), pow_succ', mul_assoc, ← ih]
      rfl
  rw [h, smul_mul_assoc]

theorem exp_right (a X : A) :
    NormedSpace.exp ((ContinuousLinearMap.mul ℂ A).flip a) X = X * NormedSpace.exp a := by
  refine (exp_apply _ X).unique ?_
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_left X).congr_fun fun n => ?_
  have h : ((ContinuousLinearMap.mul ℂ A).flip a ^ n) X = X * a ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' ((ContinuousLinearMap.mul ℂ A).flip a), pow_succ, ← mul_assoc, ← ih]
      rfl
  rw [h, mul_smul_comm]

/-- The evolution is the exponential of the commutator map. -/
theorem evolve_eq (H : selfAdjoint A) (t : ℝ) (X : A) :
    evolve H t X = NormedSpace.exp ((Complex.I * t) • ad (H : A)) X := by
  have e : (Complex.I * t) • ad (H : A) =
      ContinuousLinearMap.mul ℂ A ((Complex.I * t) • (H : A)) +
        (ContinuousLinearMap.mul ℂ A).flip (-((Complex.I * t) • (H : A))) := by
    ext Y
    simp [ad_apply, sub_eq_add_neg]
  have c : Commute (ContinuousLinearMap.mul ℂ A ((Complex.I * t) • (H : A)))
      ((ContinuousLinearMap.mul ℂ A).flip (-((Complex.I * t) • (H : A)))) := by
    ext Y
    exact (mul_assoc _ _ _).symm
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [e, NormedSpace.exp_add_of_commute c]
  change _ = NormedSpace.exp (ContinuousLinearMap.mul ℂ A ((Complex.I * t) • (H : A)))
    (NormedSpace.exp ((ContinuousLinearMap.mul ℂ A).flip (-((Complex.I * t) • (H : A)))) X)
  rw [exp_right, exp_left, evolve, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  have hu : (selfAdjoint.expUnitary (t • H) : A) = NormedSpace.exp ((Complex.I * t) • (H : A)) := by
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, mul_smul, Complex.coe_smul]
  have hs : ((star (selfAdjoint.expUnitary (t • H)) : unitary A) : A) =
      NormedSpace.exp (-((Complex.I * t) • (H : A))) := by
    rw [Unitary.coe_star, hu, NormedSpace.star_exp]
    simp [star_smul]
  rw [hs, hu, mul_assoc]

theorem smul_pow_apply (c : ℂ) (T : A →L[ℂ] A) (X : A) (n : ℕ) :
    ((c • T) ^ n) X = c ^ n • (T ^ n) X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' T, pow_succ', mul_smul]
    change c • T (((c • T) ^ n) X) = c • c ^ n • T ((T ^ n) X)
    rw [ih, map_smul]

open Nat in
theorem series (H : selfAdjoint A) (t : ℝ) (X : A) :
    HasSum (fun n => ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n) • (ad (H : A) ^ n) X) (evolve H t X) := by
  rw [evolve_eq]
  refine (exp_apply _ X).congr_fun fun n => ?_
  rw [smul_pow_apply, smul_smul]

/-- Commutator bounds for one observable. -/
def Controlled (H : ℕ → selfAdjoint A) (R : ℝ) (X : A) : Prop :=
  ∃ C : ℝ, ∀ k, (∀ n, ‖(ad (H n : A) ^ k) X‖ ≤ C * k.factorial * R ^ k) ∧
    ∃ Y, ∀ᶠ n in atTop, (ad (H n : A) ^ k) X = Y

theorem term_bound {H : selfAdjoint A} {C R t : ℝ} {X : A} {k : ℕ}
    (h : ‖(ad (H : A) ^ k) X‖ ≤ C * k.factorial * R ^ k) :
    ‖((k.factorial : ℂ)⁻¹ * (Complex.I * t) ^ k) • (ad (H : A) ^ k) X‖ ≤ C * (|t| * R) ^ k := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  calc ((k.factorial : ℝ)⁻¹ * |t| ^ k) * ‖(ad (H : A) ^ k) X‖
      ≤ ((k.factorial : ℝ)⁻¹ * |t| ^ k) * (C * k.factorial * R ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (|t| * R) ^ k := by
        rw [mul_pow]
        field_simp

/-- Convergence for a short time that does not depend on the observable. -/
theorem short {H : ℕ → selfAdjoint A} {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : |t| * R < 1)
    {X : A} (h : Controlled H R X) : ∃ Y, Tendsto (fun n => evolve (H n) t X) atTop (𝓝 Y) := by
  obtain ⟨C, hC⟩ := h
  choose hb Y hY using hC
  refine ⟨∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * (Complex.I * t) ^ k) • Y k, ?_⟩
  have eq : (fun n => evolve (H n) t X) = fun n =>
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * (Complex.I * t) ^ k) • (ad (H n : A) ^ k) X :=
    funext fun n => (series (H n) t X).tsum_eq.symm
  rw [eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (|t| * R) ^ k)
    ((summable_geometric_of_lt_one (by positivity) ht).mul_left C) ?_ ?_
  · intro k
    exact tendsto_const_nhds.congr' ((hY k).mono fun n hn => by
      beta_reduce
      rw [hn])
  · exact Eventually.of_forall fun n k => term_bound (hb k n)

/-- Uniformly in the volume, a controlled observable moves little in a short time. -/
theorem near {H : selfAdjoint A} {C R t : ℝ} {X : A} (ht : |t| * R ≤ 1/2)
    (hR : 0 ≤ R) (h : ∀ k, ‖(ad (H : A) ^ k) X‖ ≤ C * k.factorial * R ^ k) :
    ‖evolve H t X - X‖ ≤ 2 * C * (|t| * R) := by
  have hC : 0 ≤ C := (norm_nonneg X).trans (by simpa using h 0)
  have hx : 0 ≤ |t| * R := by positivity
  have tail := (hasSum_nat_add_iff' 1).mpr (series H t X)
  have geo : HasSum (fun k : ℕ => C * (|t| * R) ^ (k + 1)) (C * (|t| * R) * (1 - |t| * R)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hx (by linarith)).mul_left (C * (|t| * R))).congr_fun
      fun k => ?_
    ring
  have b := tail.norm_le_of_bounded geo fun k => term_bound (h (k + 1))
  have inv : (1 - |t| * R)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    one_smul, one_apply_eq_self] at b
  refine b.trans ?_
  nlinarith [mul_nonneg hC hx]

/-- The evolutions converge for all times and all observables to a
one-parameter group of automorphisms with norm-continuous orbits. -/
theorem exists_dynamics {H : ℕ → selfAdjoint A} {R : ℝ} (hR : 0 ≤ R) {D : Set A}
    (dense : Dense D) (h : ∀ X ∈ D, Controlled H R X) :
    ∃ β : ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ t X, Tendsto (fun n => evolve (H n) t X) atTop (𝓝 (β t X))) ∧
      (∀ s t X, β (s + t) X = β s (β t X)) ∧ ∀ X, Continuous fun t => β t X := by
  have all : ∀ t X, ∃ Y, Tendsto (fun n => evolve (H n) t X) atTop (𝓝 Y) := by
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt (|t| * R)
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    have small : |t / m| * R < 1 := by
      rw [abs_div, abs_of_pos hm0, div_mul_eq_mul_div, div_lt_one hm0]
      exact hm
    have base := Limit.converges (T := fun n => evolve (H n) (t / m)) dense
      fun X hX => short hR small (h X hX)
    have step : ∀ k : ℕ, ∀ X, ∃ Y,
        Tendsto (fun n => evolve (H n) (k * (t / m)) X) atTop (𝓝 Y) := by
      intro k
      induction k with
      | zero => exact fun X => ⟨X, by simp [evolve_zero]⟩
      | succ k ih =>
        intro X
        obtain ⟨Y, hY⟩ := ih X
        obtain ⟨Z, hZ⟩ := base Y
        refine ⟨Z, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
        have lim := (tendsto_iff_dist_tendsto_zero.mp hY).add
          (tendsto_iff_dist_tendsto_zero.mp hZ)
        rw [add_zero] at lim
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
        have e : ((k + 1 : ℕ) : ℝ) * (t / m) = t / m + k * (t / m) := by
          push_cast
          ring
        rw [e, evolve_add]
        exact (dist_triangle _ (evolve (H n) (t / m) Y) _).trans_eq
          (by rw [Limit.dist_map])
    intro X
    have e : (m : ℝ) * (t / m) = t := by field_simp
    simpa only [e] using step m X
  have aut : ∀ t, ∃ Φ : A ≃⋆ₐ[ℂ] A,
      ∀ X, Tendsto (fun n => evolve (H n) t X) atTop (𝓝 (Φ X)) := by
    intro t
    obtain ⟨Φ, hΦ, _⟩ := Limit.automorphism (fun n => evolve (H n) t) dense_univ
      (fun X _ => all t X) (fun X _ => by simpa only [evolve_symm] using all (-t) X)
    exact ⟨Φ, hΦ⟩
  choose β hβ using aut
  have group : ∀ s t X, β (s + t) X = β s (β t X) := ?_
  · refine ⟨β, hβ, group, fun X => Metric.continuous_iff.mpr fun t ε hε => ?_⟩
    obtain ⟨Z, hZ, hd⟩ := dense.exists_dist_lt X (show 0 < ε / 3 by linarith)
    obtain ⟨C, hC⟩ := h Z hZ
    have hC0 : 0 ≤ C := (norm_nonneg Z).trans (by simpa using (hC 0).1 0)
    refine ⟨min (1 / (2 * (R + 1))) (ε / (6 * (C + 1) * (R + 1))), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq, lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hs
    have hsR : |s - t| * R ≤ 1/2 := by nlinarith [abs_nonneg (s - t)]
    have move : ‖β (s - t) Z - Z‖ ≤ 2 * C * (|s - t| * R) :=
      le_of_tendsto (((hβ (s - t) Z).sub_const Z).norm)
        (Eventually.of_forall fun n => near hsR hR fun k => (hC k).1 n)
    have e : β s X = β t (β (s - t) X) := by rw [← group, add_sub_cancel]
    rw [e, Limit.dist_map]
    have h1 := Limit.dist_map (β (s - t)) X Z
    have h2 : dist (β (s - t) Z) Z ≤ 2 * C * (|s - t| * R) := by rwa [dist_eq_norm]
    have h3 : 2 * C * (|s - t| * R) ≤ ε / 3 := by
      nlinarith [abs_nonneg (s - t), mul_nonneg (abs_nonneg (s - t)) hR,
        mul_nonneg (abs_nonneg (s - t)) hC0,
        mul_nonneg (mul_nonneg (abs_nonneg (s - t)) hR) hC0]
    have h4 := dist_triangle4 (β (s - t) X) (β (s - t) Z) Z X
    rw [dist_comm Z X] at h4
    linarith
  intro s t X
  refine tendsto_nhds_unique (hβ (s + t) X) ?_
  have lim := (tendsto_iff_dist_tendsto_zero.mp (hβ t X)).add
    (tendsto_iff_dist_tendsto_zero.mp (hβ s (β t X)))
  rw [add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [evolve_add]
  exact (dist_triangle _ (evolve (H n) s (β t X)) _).trans_eq (by rw [Limit.dist_map])

#print axioms exists_dynamics
end
end NJL.Dynamics
