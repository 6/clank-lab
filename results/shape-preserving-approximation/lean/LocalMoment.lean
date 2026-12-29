import Reduction

/- The local functional. All derivatives are within the closed interval,
   including at its endpoints. -/
noncomputable section
open Set MeasureTheory Polynomial
namespace KLPS

lemma ends : (-1 : ℝ) ≤ 1 := by norm_num
lemma box : uIcc (-1 : ℝ) 1 = I := uIcc_of_le ends
lemma uniqueI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)

lemma intI {f : Fn} (h : ContinuousOn f I) : IntervalIntegrable f volume (-1) 1 :=
  ContinuousOn.intervalIntegrable (box.symm ▸ h : ContinuousOn f (uIcc (-1) 1))

lemma Smooth.cont {f : Fn} (hf : Smooth f) (j : ℕ) : ContinuousOn (D j f) I :=
  (hf j).continuousOn_iteratedDerivWithin le_rfl uniqueI

lemma Smooth.step {f : Fn} (hf : Smooth f) (j : ℕ) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (D j f) (D (j+1) f x) I x := by
  unfold D
  rw [iteratedDerivWithin_succ]
  exact ((hf (j+1)).differentiableOn_iteratedDerivWithin
    (m := j) (by exact_mod_cast Nat.lt_succ_self j) uniqueI x hx).hasDerivWithinAt

lemma smooth_val (p : Poly) : Smooth (val p) := by
  intro j
  simpa [val] using! (p.contDiff_aeval (𝕜 := ℝ) j).contDiffOn (s := I)

def pd (q : ℕ) : Poly →ₗ[ℝ] Poly := (derivative (R := ℝ)) ^ q

lemma pd_eq (q : ℕ) (p : Poly) : pd q p = derivative^[q] p := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', ← ih]
    unfold pd
    rw [pow_succ']
    rfl

lemma deg_pd {n r : ℕ} {p : Poly} (hp : p.natDegree < n) (hr : r < n) :
    (pd r p).natDegree < n - r := by
  rw [pd_eq]
  exact (natDegree_iterate_derivative p r).trans_lt (by omega)

lemma D_val (q : ℕ) (p : Poly) : EqOn (D q (val p)) (val (pd q p)) I := by
  induction q with
  | zero => intro x _; simp [D, pd_eq]
  | succ q ih =>
    intro x hx
    have h : HasDerivWithinAt (D q (val p)) (val (derivative (pd q p)) x) I x :=
      ((pd q p).hasDerivAt x).hasDerivWithinAt.congr ih (ih hx)
    rw [D, iteratedDerivWithin_succ, pd_eq (q+1), Function.iterate_succ_apply', ← pd_eq]
    exact h.derivWithin (uniqueI _ hx)

/-- The endpoint conditions needed for all integrations by parts. -/
structure Window (w : Fn) : Prop where
  smooth : Smooth w
  left : ∀ i, D i w (-1) = 0
  right : ∀ i, D i w 1 = 0

variable {w f : Fn}

lemma Window.parts (hw : Window w) (hf : Smooth f) (i j : ℕ) :
    (∫ x in (-1 : ℝ)..1, D i w x * D j f x) =
      (-1 : ℝ)^j * ∫ x in (-1 : ℝ)..1, D (i+j) w x * f x := by
  induction j generalizing i with
  | zero => simp [D]
  | succ j ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := (-1 : ℝ)) (b := 1) (u := D i w) (v := D j f)
      (u' := D (i+1) w) (v' := D (j+1) f)
      (by rw [box]; exact hw.smooth.step i) (by rw [box]; exact hf.step j)
      (intI (hw.smooth.cont _)) (intI (hf.cont _))
    rw [h, hw.right, hw.left, ih, show i+1+j = i+(j+1) by omega, pow_succ]
    ring

def mass (w : Fn) (i : ℕ) := ∫ x in (-1 : ℝ)..1, |D i w x|

lemma mass_nonneg (w : Fn) (i : ℕ) : 0 ≤ mass w i :=
  intervalIntegral.integral_nonneg ends fun _ _ => abs_nonneg _

lemma Window.bound (hw : Window w) {g : Fn} (hg : ContinuousOn g I) (i : ℕ)
    {e : ℝ} (he : ∀ x ∈ I, |g x| ≤ e) :
    |∫ x in (-1 : ℝ)..1, D i w x * g x| ≤ mass w i * e := by
  have hi := hw.smooth.cont i
  rw [mass, ← intervalIntegral.integral_mul_const]
  simp only [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ends).trans
    (intervalIntegral.integral_mono_on ends (intI (hi.mul hg).norm)
      (intI (hi.norm.mul continuousOn_const)) ?_)
  intro x hx
  rw [norm_mul, Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)

/-- Integration against a continuous density as a linear map on real polynomials. -/
def testPoly (v : Fn) (hv : ContinuousOn v I) : Poly →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-1 : ℝ)..1, v x * val p x
  map_add' p r := by
    simp only [val, eval_add, mul_add]
    exact intervalIntegral.integral_add (intI (hv.mul p.continuous.continuousOn))
      (intI (hv.mul r.continuous.continuousOn))
  map_smul' c p := by
    simp only [val, eval_smul, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (v _) c]
    exact intervalIntegral.integral_const_mul _ _

def moment (hw : Window w) {t : Fn} (ht : ContinuousOn t I) (q : ℕ) : Poly →ₗ[ℝ] ℝ :=
  (testPoly (fun x => w x * t x) ((hw.smooth 0).continuousOn.mul ht)).comp (pd q)

lemma moment_apply (hw : Window w) {t : Fn} (ht : ContinuousOn t I) (q : ℕ) (p : Poly) :
    moment hw ht q p = ∫ x in (-1 : ℝ)..1, w x * t x * D q (val p) x := by
  apply intervalIntegral.integral_congr
  rw [box]
  intro x hx
  dsimp only
  rw [D_val q p hx]


def scale (w : Fn) (q : ℕ) : ℝ := 1 / (8 * (1 + mass w q))

lemma scale_pos (w : Fn) (q : ℕ) : 0 < scale w q := by
  have := mass_nonneg w q
  unfold scale
  positivity

lemma scale_le (w : Fn) (q : ℕ) : scale w q ≤ 1 := by
  have := mass_nonneg w q
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + mass w q))).mpr (by linarith)

lemma scale_cost (w : Fn) (q : ℕ) : scale w q * mass w q ≤ 1 / 8 := by
  have := mass_nonneg w q
  rw [scale, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Positivity removes the oscillating factor. Flatness allows the mass left over to
    be transferred to the uniform approximation error. -/
theorem cost (hw : Window w) (hw₀ : ∀ x ∈ I, 0 ≤ w x)
    {t : Fn} (ht : ContinuousOn t I) (ht₁ : ∀ x ∈ I, t x ≤ 1)
    {q : ℕ} (hf : Smooth f) (hflat : ∀ x ∈ I, w x * D q f x = 0)
    {p : Poly} (hshape : Shape q (val p)) {e : ℝ} (he : 0 ≤ e) (hp : Near f p e) :
    (scale w q • moment hw ht q) p ≤ e / 8 := by
  have hc := (hw.smooth 0).continuousOn
  have hv := smooth_val p
  have h₁ : moment hw ht q p ≤ ∫ x in (-1 : ℝ)..1, D 0 w x * D q (val p) x := by
    rw [moment_apply]
    refine intervalIntegral.integral_mono_on ends (intI ((hc.mul ht).mul (hv.cont _)))
      (intI ((hw.smooth.cont 0).mul (hv.cont _))) ?_
    intro x hx
    simp only [D, iteratedDerivWithin_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw₀ x hx) (ht₁ x hx)) (hshape _ hx)
  have h₂ : (∫ x in (-1 : ℝ)..1, D 0 w x * D q f x) = 0 := by
    convert intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := 1) (E := ℝ) (μ := volume) using 1
    apply intervalIntegral.integral_congr
    rw [box]
    intro x hx
    simpa [D] using hflat _ hx
  have h₃ := hw.bound (g := fun x => val p x - f x)
    ((hv 0).continuousOn.sub (hf 0).continuousOn) q (e := e)
    (fun x hx => by rw [abs_sub_comm]; exact hp _ hx)
  simp_rw [mul_sub] at h₃
  rw [intervalIntegral.integral_sub (f := fun x => D q w x * val p x) (g := fun x => D q w x * f x) (intI ((hw.smooth.cont q).mul (hv 0).continuousOn))
    (intI ((hw.smooth.cont q).mul (hf 0).continuousOn))] at h₃
  rw [hw.parts hv, zero_add] at h₁
  rw [hw.parts hf, zero_add] at h₂
  have h₄ : moment hw ht q p ≤ mass w q * e := by
    apply h₁.trans
    rw [← sub_zero ((-1 : ℝ)^q * _), ← h₂, ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h₃
  simp only [LinearMap.smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h₄ (scale_pos w q).le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (scale_cost w q) he).trans (by linarith)


/-- Equation (3) supplies a competitor for the unrestricted infimum even if the
    derivative has become the zero polynomial. -/
theorem free_le_proxy {p : Poly} {n r : ℕ} {b : ℝ} (hp : p.natDegree < n) (hr : r < n)
    (herr : ∀ x ∈ I, |D r f x - D r (val p) x| ≤ b) : free r n f ≤ b := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨P, _, _, h⟩
    exact (abs_nonneg _).trans (h 0 (by norm_num [I]))
  · refine ⟨pd r p, deg_pd hp hr, trivial, fun x hx => ?_⟩
    rw [← D_val r p hx]
    exact herr _ hx

end KLPS

#print axioms KLPS.cost
#print axioms KLPS.free_le_proxy
