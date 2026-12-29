import JetCone

/- Primitives with all initial values fixed at -1. -/
noncomputable section
open Set MeasureTheory Polynomial
open scoped ContDiff
namespace KLPS

abbrev Global (f : Fn) := ContDiff ℝ ∞ f

variable {f g : Fn}

lemma Global.atN (hf : Global f) (j : ℕ) (x : ℝ) : ContDiffAt ℝ j f x :=
  (hf.of_le (by simp)).contDiffAt

lemma Global.step (hf : Global f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast (WithTop.coe_lt_top j)) x).hasDerivAt

lemma Global.jet (hf : Global f) (j : ℕ) : Global (iteratedDeriv j f) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

lemma Global.within (hf : Global f) (j : ℕ) : EqOn (D j f) (iteratedDeriv j f) I :=
  fun x hx => iteratedDerivWithin_eq_iteratedDeriv uniqueI (hf.atN j x) hx

lemma global_val (p : Poly) : Global (val p) := by
  simpa [Global, val] using! (p.contDiff_aeval (𝕜 := ℝ) ∞)

lemma jet_val (j : ℕ) (p : Poly) : EqOn (iteratedDeriv j (val p)) (val (pd j p)) I :=
  ((global_val p).within j).symm.trans (D_val j p)

lemma J_cont (hf : Continuous f) : Continuous (J f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDeriv_J hf x).continuousAt

lemma J_deriv (hf : Continuous f) : deriv (J f) = f :=
  funext fun x => (hasDeriv_J hf x).deriv

lemma Global.J (hf : Global f) : Global (KLPS.J f) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (hasDeriv_J hf.continuous x).differentiableAt,
    by rw [J_deriv hf.continuous]; exact hf⟩

lemma interval_in_I {x : ℝ} (hx : x ∈ I) : uIcc (-1 : ℝ) x ⊆ I := by
  rw [uIcc_of_le hx.1]
  exact Icc_subset_Icc_right hx.2

lemma J_bound {b : ℝ} (h : ∀ x ∈ I, |f x| ≤ b) {x : ℝ} (hx : x ∈ I) :
    |J f x| ≤ 2*b := by
  have hb := (abs_nonneg _).trans (h x hx)
  rw [← Real.norm_eq_abs, J]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := b)
    (fun t ht => by rw [Real.norm_eq_abs]; exact h t (interval_in_I hx (uIoc_subset_uIcc ht)))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1), mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) hb

def prim (j : ℕ) (f : Fn) : Fn := J^[j] f

@[simp] lemma prim_zero (f : Fn) : prim 0 f = f := rfl
lemma prim_succ (j : ℕ) (f : Fn) : prim (j+1) f = J (prim j f) :=
  Function.iterate_succ_apply' _ _ _
lemma prim_succ' (j : ℕ) (f : Fn) : prim (j+1) f = prim j (J f) :=
  Function.iterate_succ_apply _ _ _

lemma prim_cont (hf : Continuous f) (j : ℕ) : Continuous (prim j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [prim_succ]; exact J_cont ih

lemma Global.prim (hf : Global f) (j : ℕ) : Global (KLPS.prim j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [prim_succ]; exact ih.J

lemma prim_sub (hf : Continuous f) (hg : Continuous g) (j : ℕ) :
    prim j (f - g) = prim j f - prim j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prim_succ, prim_succ, prim_succ, ih]
    ext x
    exact intervalIntegral.integral_sub ((prim_cont hf j).intervalIntegrable _ _)
      ((prim_cont hg j).intervalIntegrable _ _)

lemma prim_smul (j : ℕ) (c : ℝ) (f : Fn) : prim j (c • f) = c • prim j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prim_succ, prim_succ, ih]
    ext x
    exact intervalIntegral.integral_const_mul _ _

lemma prim_bound {b : ℝ} (h : ∀ x ∈ I, |f x| ≤ b) (j : ℕ) :
    ∀ x ∈ I, |prim j f x| ≤ 2^j*b := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [prim_succ, pow_succ', mul_assoc]
    exact fun _ hx => J_bound ih hx

lemma prim_cancel (hf : Continuous f) (r q : ℕ) :
    iteratedDeriv r (prim (r+q) f) = prim q f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_add, prim_succ, iteratedDeriv_succ', J_deriv (prim_cont hf _), ih]

lemma prim_low (hf : Continuous f) {r q : ℕ} (h : r ≤ q) :
    iteratedDeriv r (prim q f) = prim (q-r) f := by
  simpa [Nat.add_sub_of_le h] using prim_cancel hf r (q-r)

lemma prim_high (hf : Continuous f) {r q : ℕ} (h : q ≤ r) :
    iteratedDeriv r (prim q f) = iteratedDeriv (r-q) f := by
  conv_lhs => rw [← Nat.sub_add_cancel h, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, prim_low hf le_rfl, Nat.sub_self, prim_zero]

end KLPS
