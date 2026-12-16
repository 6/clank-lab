import Five
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- One visit of the completed XY walk, including a possible stop.
   Keep the frozen comparison in Five unchanged. Integrate out all
   marks except s. The energy H below includes the marginal weight,
   with no division by the density at zero. -/
namespace Rotor.Five
open Real Set MeasureTheory intervalIntegral

theorem mean_root : (∫ s : ℝ in 0..1, √s) = 2/3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num)), Real.one_rpow,
    Real.zero_rpow (by norm_num)]
  norm_num

/-- A continuous increasing tilt of the uniform law decreases
the mean of 1 - √s. Center at the crossing s = (2/3)^2. -/
theorem tilted_defect (f : ℝ → ℝ) (cf : Continuous f)
    (inc : MonotoneOn f (Icc 0 1)) (unit : (∫ s in (0:ℝ)..1, f s) = 1) :
    (∫ s in (0:ℝ)..1, f s * (1 - √s)) ≤ 1/3 := by
  have bound : (∫ s in (0:ℝ)..1, f s * (1/3) + f (4/9) * (2/3 - √s)) ≥
      ∫ s in (0:ℝ)..1, f s * (1 - √s) := by
    apply integral_mono_on zero_le_one
      ((cf.mul (continuous_const.sub Real.continuous_sqrt)).intervalIntegrable _ _)
      (((cf.mul continuous_const).add (continuous_const.mul
        (continuous_const.sub Real.continuous_sqrt))).intervalIntegrable _ _)
    intro s hs
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    have hc : (4/9 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    rcases le_total s (4/9) with h | h
    · have hroot : √s ≤ 2/3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr (inc hs hc h)) (sub_nonneg.mpr hroot)]
    · have hroot : 2/3 ≤ √s := (Real.le_sqrt (by norm_num) hs.1).mpr (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr (inc hc hs h)) (sub_nonneg.mpr hroot)]
  have u : IntervalIntegrable (fun s => f s * (1/3)) volume 0 1 :=
    (cf.mul continuous_const).intervalIntegrable _ _
  have v : IntervalIntegrable (fun s : ℝ => f (4/9) * (2/3 - √s)) volume 0 1 :=
    (continuous_const.mul (continuous_const.sub Real.continuous_sqrt)).intervalIntegrable _ _
  have z : IntervalIntegrable (fun _ : ℝ => (2/3:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  rw [integral_add u v, intervalIntegral.integral_mul_const, unit, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub z (Real.continuous_sqrt.intervalIntegrable _ _),
      mean_root, intervalIntegral.integral_const, smul_eq_mul] at bound
  linarith

/-- Finite star derivative at one mark, already integrated against
the other marks. The ordered (u,v) sum includes half of the physical
covariance term. Its two Wick pairings have separate majorants. -/
structure Response (g M weight slope : ℝ) where
  n : ℕ
  direct : ℝ
  W : Fin n → Fin n → Fin n → ℝ
  A : Fin n → Fin n → ℝ
  C : Fin n → Fin n → ℝ
  B : Fin n → ℝ
  derivative : slope = direct + ∑ v, ∑ u, ∑ w, W v u w
  incident : direct ≤ 2 * (g * (g - 1)) * weight
  wick : ∀ v u w, W v u w ≤ (A v u * C v w + A u v * C u w) * weight
  left : ∀ v, 0 ≤ ∑ u, A v u
  right : ∀ v, 0 ≤ ∑ w, C v w
  first : ∀ v, ∑ u, A v u ≤ B v
  second : ∀ v, ∑ w, C v w ≤ B v
  bubble : ∑ v, B v ^ 2 ≤ M

theorem Response.bound {g M weight slope : ℝ} (R : Response g M weight slope)
    (hw : 0 ≤ weight) : slope ≤ 2 * (g * (g - 1) + M) * weight := by
  have pair : (∑ v, ∑ u, ∑ w, R.A v u * R.C v w) ≤ M := by
    apply le_trans _ R.bubble
    apply Finset.sum_le_sum
    intro v _
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
    exact mul_le_mul (R.first v) (R.second v) (R.right v) ((R.left v).trans (R.first v))
  have flip : (∑ v, ∑ u, ∑ w, R.A u v * R.C u w) ≤ M := by
    rw [Finset.sum_comm]
    exact pair
  rw [R.derivative]
  have upper : (∑ v, ∑ u, ∑ w, R.W v u w) ≤ 2 * M * weight := by
    calc
      _ ≤ ∑ v, ∑ u, ∑ w, (R.A v u * R.C v w + R.A u v * R.C u w) * weight :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum fun w _ => R.wick v u w
      _ ≤ _ := by
        simp only [← Finset.sum_mul, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_right (by linarith only [pair, flip]) hw
  linarith only [upper, R.incident]

/-- H(s,r) is the integral of the energy with incident bonds
multiplied by r, weighted by the original completed-path density at s.
The derivative comes from the two finite sums above. -/
structure Visit (g M drop defect : ℝ) where
  f : ℝ → ℝ
  H : ℝ → ℝ → ℝ
  density : Continuous f
  increasing : MonotoneOn f (Icc 0 1)
  positive : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ f s
  mass : (∫ s in (0:ℝ)..1, f s) = 1
  integrable : IntervalIntegrable (fun s => H s 1 - H s (√s)) volume 0 1
  response : ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (√s) 1,
    ∃ v, Nonempty (Response g M (f s) v) ∧ HasDerivAt (H s) v r
  energy : drop = ∫ s in (0:ℝ)..1, H s 1 - H s (√s)
  loss : defect = ∫ s in (0:ℝ)..1, f s * (1 - √s)

variable {g M drop defect : ℝ}

theorem Visit.star (V : Visit g M drop defect) : drop ≤ 2 * (g * (g - 1) + M) * defect := by
  conv_lhs => rw [V.energy]
  conv_rhs => rw [V.loss, ← intervalIntegral.integral_const_mul]
  apply integral_mono_on zero_le_one V.integrable
    ((continuous_const.mul (V.density.mul
      (continuous_const.sub Real.continuous_sqrt))).intervalIntegrable _ _)
  intro s hs
  change V.H s 1 - V.H s (√s) ≤ 2 * (g * (g - 1) + M) * (V.f s * (1 - √s))
  have root : √s ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hs.2⟩
  rcases root.eq_or_lt with h | h
  · rw [h]; simp
  have diff (r) (hr : r ∈ Icc (√s) 1) : DifferentiableAt ℝ (V.H s) r := by
    obtain ⟨v, _, hv⟩ := V.response s hs r hr
    exact hv.differentiableAt
  obtain ⟨r, hr, eq⟩ := exists_deriv_eq_slope (V.H s) h
    (fun r hr => (diff r hr).continuousAt.continuousWithinAt)
    (fun r hr => (diff r (Ioo_subset_Icc_self hr)).differentiableWithinAt)
  obtain ⟨v, ⟨R⟩, dv⟩ := V.response s hs r (Ioo_subset_Icc_self hr)
  have bound := R.bound (V.positive s hs)
  rw [dv.deriv] at eq
  rw [← mul_assoc]
  exact (div_le_iff₀ (sub_pos.mpr h)).mp (eq.symm.le.trans bound)

theorem Visit.mark (V : Visit g M drop defect) : defect ≤ 1/3 := by
  rw [V.loss]
  exact tilted_defect V.f V.density V.increasing V.mass

variable {I : Type} (D : Data I)

/-- Supply local densities and responses in place of the two integrated
bounds. The off-diagonal control now uses just the two opposite sites. -/
structure WalkInputs : Prop where
  gap : D.a < D.b
  short : exp (D.b - D.a) ≤ 5/3
  green : 1 ≤ D.g ∧ D.g ≤ 29/25
  bubble : 0 ≤ D.M ∧ D.M ≤ 2/3
  distance : ∀ p, D.r ≤ D.len p
  first : HasSum (fun p => exp (D.logWeight p D.a)) D.A
  last : HasSum (fun p => exp (D.logWeight p D.b)) D.B
  two_sites : 2 * D.B ^ 2 ≤ D.M
  response : ∀ p t, t ∈ Icc D.a D.b →
    HasDerivAt (D.logWeight p)
      ((D.len p : ℝ) - ∑ i ∈ Finset.range (D.len p + 1), D.drop p t i) t
  visits : ∀ p t, t ∈ Ioo D.a D.b → ∀ i ≤ D.len p,
    Nonempty (Visit D.g D.M (D.drop p t i) (D.defect p t i))

theorem comparison_of_visits (h : WalkInputs D) : Claim D := by
  apply main_of_inputs
  refine ⟨h.gap, h.short, h.green, h.bubble, h.distance, h.first, h.last, ?_,
    h.response, ?_, ?_⟩
  · nlinarith [h.two_sites, h.bubble.2]
  · intro p t ht i hi
    obtain ⟨V⟩ := h.visits p t ht i hi
    exact V.star
  · intro p t ht i hi
    obtain ⟨V⟩ := h.visits p t ht i hi
    exact V.mark

#print axioms comparison_of_visits

end Rotor.Five
