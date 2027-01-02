import Kernel
import PureStates
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! For any norm-continuous action of ℝ on a C*-algebra by automorphisms, a
state that passes the frequency tests of Ground.lean satisfies the local
ground-state inequality φ(A* d) ≥ 0 whenever t ↦ β_t(A) has derivative i d
at 0. -/
namespace NJL.Frequency
open MeasureTheory Filter Topology NJL.Choquet
open scoped ComplexOrder
noncomputable section
variable {E : Type} [CStarAlgebra E]

theorem through {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] (L : F →L[ℂ] G) {c : ℝ → F} {d : F} {t : ℝ} (h : HasDerivAt c d t) :
    HasDerivAt (fun t => L (c t)) (L d) t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- The test condition for a complex functional. -/
def Tested (b : Ground.Motion E) (φ : E →L[ℂ] ℂ) : Prop :=
  ∀ f, Ground.Negative f → ∀ A, φ (Ground.square (Ground.smear b f A)) = 0

/-- A state that vanishes on X* X vanishes on B* X. -/
theorem kernel {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) {X : E} (hX : φ (star X * X) = 0) (B : E) :
    φ (star B * X) = 0 := by
  have key (z : ℂ) : 0 ≤ (φ (star B * B)).re + (z * φ (star B * X)).re +
      (star z * φ (star X * B)).re := by
    have p := (Complex.le_def.mp (h.2 (B + z • X))).1
    have e : star (B + z • X) * (B + z • X) = star B * B + z • (star B * X) +
        star z • (star X * B) + (star z * z) • (star X * X) := by
      rw [star_add, star_smul, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      abel
    rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, hX, smul_zero, add_zero] at p
    simpa using p
  have adj : φ (star X * B) = star (φ (star B * X)) := by
    have hs (a : E) (ha : IsSelfAdjoint a) : (φ a).im = 0 := by
      simpa using (Complex.le_def.mp (state_real h ha)).2
    have h1 := hs _ (show IsSelfAdjoint (star X * B + star B * X) by
      rw [IsSelfAdjoint]; simp [add_comm])
    have h2 := hs _ (show IsSelfAdjoint (Complex.I • (star X * B - star B * X)) by
      rw [IsSelfAdjoint]; simp [← smul_neg])
    simp only [map_add, map_smul, map_sub, Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add, Complex.sub_re] at h1 h2
    refine Complex.ext ?_ ?_
    · rw [RCLike.star_def, Complex.conj_re]; linarith
    · rw [RCLike.star_def, Complex.conj_im]; linarith
  set w := φ (star B * X)
  by_contra ne
  have pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr ne
  let r : ℝ := ((φ (star B * B)).re + 1) / Complex.normSq w
  have := key (-(r:ℂ) * star w)
  rw [adj] at this
  have e1 : (-(r:ℂ) * star w * w).re = -((φ (star B * B)).re + 1) := by
    rw [mul_assoc, RCLike.star_def, mul_comm _ w, Complex.mul_conj, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul, div_mul_cancel₀ _ pos.ne']
  have e2 : (star (-(r:ℂ) * star w) * star w).re = -((φ (star B * B)).re + 1) := by
    rw [← star_mul', RCLike.star_def, Complex.conj_re]
    exact e1
  rw [e1, e2] at this
  have p := (Complex.le_def.mp (h.2 B)).1
  simp only [Complex.zero_re] at p
  linarith

variable {b : Ground.Motion E}

/-- The frequency content of t ↦ φ(B* β_t(A)). -/
theorem free {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (hp : Tested b φ) (A B : E) {f : ℝ → ℂ}
    (hf : Ground.Negative f) : ∫ t, f t * φ (star B * b.act t A) = 0 := by
  have hi : Integrable fun t => f t • b.act t A :=
    (hf.integrable.norm.mul_const ‖A‖).mono' (hf.cont.smul (b.cont A)).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [norm_smul, b.norm])
  let l : E →L[ℂ] ℂ := φ.comp (ContinuousLinearMap.mul ℂ E (star B))
  have h1 : l (Ground.smear b f A) = 0 := kernel h (hp f hf A) B
  rw [Ground.smear, ← l.integral_comp_comm hi] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change _ = φ (star B * (f t • b.act t A))
  rw [mul_smul_comm, map_smul, smul_eq_mul]

theorem state_star {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (X : E) : φ (star X) = star (φ X) := by
  have hs (a : E) (ha : IsSelfAdjoint a) : (φ a).im = 0 := by
    simpa using (Complex.le_def.mp (state_real h ha)).2
  have h1 := hs _ (show IsSelfAdjoint (star X + X) by rw [IsSelfAdjoint]; simp [add_comm])
  have h2 := hs _ (show IsSelfAdjoint (Complex.I • (star X - X)) by
    rw [IsSelfAdjoint]; simp [← smul_neg])
  simp only [map_add, map_smul, map_sub, Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, Complex.sub_re] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [RCLike.star_def, Complex.conj_re]; linarith
  · rw [RCLike.star_def, Complex.conj_im]; linarith

variable {β : ℝ → E ≃⋆ₐ[ℂ] E} (act : ∀ t X, b.act t X = β t X)
  (group : ∀ s t X, β (s + t) X = β s (β t X))

/-- The real part of a state, in the form used by Ground.lean. -/
def real (φ : E →L[ℂ] ℂ) : E →L[ℝ] ℝ := Complex.reCLM.comp (φ.restrictScalars ℝ)

theorem tested_of_passes {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (hp : Ground.Passes b (real φ)) :
    Tested b φ := fun f hf A =>
  Complex.ext (hp f hf A) (Complex.le_def.mp (h.2 (Ground.smear b f A))).2.symm

theorem at_zero (group : ∀ s t X, β (s + t) X = β s (β t X)) (X : E) : β 0 X = X := by
  have := group 0 0 X
  rw [add_zero] at this
  exact ((β 0).injective this).symm

include act

/-- A tested state is stationary to first order. -/
theorem stationary {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (hp : Tested b φ) {X d : E}
    (hd : HasDerivAt (fun t => β t X) d 0) : φ d = 0 := by
  have uc (X : E) : Continuous fun t => φ (b.act t X) := φ.continuous.comp (b.cont X)
  have fr (X : E) {f : ℝ → ℂ} (hf : Ground.Negative f) : ∫ t, f t * φ (b.act t X) = 0 := by
    simpa using free h hp X 1 hf
  refine Kernel.flat (uc X) (M := ‖φ‖ * ‖X‖) (fun t => ?_) (fun f hf => fr X hf) (fun f hf => ?_) ?_
  · exact (φ.le_opNorm _).trans_eq (by rw [b.norm])
  · have h1 := congrArg star (fr (star X) hf)
    have h2 : ∫ t, star (f t * φ (b.act t (star X))) = star (∫ t, f t * φ (b.act t (star X))) :=
      integral_conj
    rw [← h2, star_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [star_mul', act, act, map_star, state_star h, star_star]
  · simp only [act]
    exact through φ hd

include group

/-- A tested state is invariant on differentiable elements. -/
theorem invariant {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (hp : Tested b φ) {X d : E}
    (hd : HasDerivAt (fun t => β t X) d 0) (t : ℝ) : φ (β t X) = φ X := by
  have deriv (s : ℝ) : HasDerivAt (fun t => φ (β t X)) 0 s := by
    let T : E →L[ℂ] E := ⟨(β s : E →ₗ[ℂ] E), by
      have := (b.iso s).continuous
      exact this.congr (act s)⟩
    have h1 : HasDerivAt (fun r => β s (β r X)) (β s d) 0 :=
      through T hd
    have h2 : HasDerivAt (fun t => β t X) (β s d) s := by
      have h3 := HasDerivAt.scomp (g₁ := fun r => β s (β r X)) s (by simpa using h1)
        ((hasDerivAt_id s).sub_const s)
      rw [one_smul] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      change β t X = β s (β (t - s) X)
      rw [← group, add_sub_cancel]
    have z : φ (β s d) = 0 := by
      have hs : φ.comp T ∈ stateSet E := by
        refine ⟨?_, fun A => ?_⟩
        · change φ (β s 1) = 1
          rw [map_one, h.1]
        · change 0 ≤ φ (β s (star A * A))
          rw [map_mul, map_star]
          exact h.2 _
      have ht : Tested b (φ.comp T) := by
        intro f hf A
        have hi : Integrable fun t => f t • b.act t A :=
          (hf.integrable.norm.mul_const ‖A‖).mono' (hf.cont.smul (b.cont A)).aestronglyMeasurable
            (ae_of_all _ fun t => by rw [norm_smul, b.norm])
        have e : T (Ground.smear b f A) = Ground.smear b f (T A) := by
          rw [Ground.smear, ← T.integral_comp_comm hi, Ground.smear]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only
          rw [map_smul, act, act]
          change f t • β s (β t A) = f t • β t (β s A)
          rw [← group, ← group, add_comm]
        change φ (β s (star _ * _)) = 0
        rw [map_mul, map_star]
        change φ (star (T _) * T _) = 0
        rw [e]
        exact hp f hf _
      exact stationary act hs ht hd
    rw [← z]
    exact through φ h2
  have c := is_const_of_deriv_eq_zero (fun s => (deriv s).differentiableAt) (fun s => (deriv s).deriv) t 0
  rw [at_zero group] at c
  exact c

/-- The local ground-state inequality. -/
theorem ground {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (hp : Tested b φ) {A d : E}
    (hd : HasDerivAt (fun t => β t A) (Complex.I • d) 0) : 0 ≤ φ (star A * d) := by
  let u : ℝ → ℂ := fun t => φ (star A * b.act t A)
  have uc : Continuous u := φ.continuous.comp (continuous_const.mul (b.cont A))
  have ub (t : ℝ) : ‖u t‖ ≤ ‖φ‖ * (‖A‖ * ‖A‖) :=
    (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq
      (by rw [norm_star, b.norm])) (norm_nonneg _))
  have u0 : u 0 = φ (star A * A) := by simp only [u]; rw [act, at_zero group]
  have ud : HasDerivAt u (Complex.I * φ (star A * d)) 0 := by
    have h1 : HasDerivAt (fun t => star A * β t A) (star A * (Complex.I • d)) 0 := hd.const_mul _
    have h2 := through φ h1
    rw [mul_smul_comm, map_smul, smul_eq_mul] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [u, act])
  have sq : HasDerivAt (fun t => β t (star A * A))
      (star (Complex.I • d) * A + star A * (Complex.I • d)) 0 := by
    have h1 : HasDerivAt (fun t => star (β t A) * β t A)
        (star (Complex.I • d) * β 0 A + star (β 0 A) * (Complex.I • d)) 0 := hd.star.mul hd
    rw [at_zero group] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [map_mul, map_star])
  have top (t : ℝ) : (u t).re ≤ (u 0).re := by
    have p := (Complex.le_def.mp (h.2 (A - β t A))).1
    have e : star (A - β t A) * (A - β t A) =
        star A * A - star A * β t A - star (star A * β t A) + β t (star A * A) := by
      rw [map_mul, map_star, star_mul, star_star, star_sub, sub_mul, mul_sub, mul_sub]
      abel
    rw [e, map_add, map_sub, map_sub, state_star h, invariant act group h hp sq] at p
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, RCLike.star_def,
      Complex.conj_re] at p
    rw [u0]
    simp only [u, act]
    linarith
  have re := Kernel.upward uc ub (fun f hf => free h hp A A hf) top ud
  have im : (φ (star A * d)).im = 0 := by
    have m : IsLocalMax (fun t => (u t).re) 0 := Eventually.of_forall top
    have d1 : HasDerivAt (fun t => (u t).re) (Complex.I * φ (star A * d)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ud
    have := m.hasDerivAt_eq_zero d1
    simpa using this
  exact Complex.le_def.mpr ⟨re, by simp [im]⟩

#print axioms ground
#print axioms invariant
end
end NJL.Frequency
