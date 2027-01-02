import Common.Basic

/-!
# Jacobi conventions for the departure and visit estimates

The path variables are velocities, while the two terms in the radial
derivative and both angular momenta use reduced momenta.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma triple_inertia (q : Config (Fin n)) :
    m d.i * ‖q d.i‖^2 + m d.j * ‖q d.j‖^2 + m d.k * ‖q d.k‖^2 =
    (d.my hm).total * ‖d.cm hm q‖^2 + d.Ssq hm q := by
  have h₁ := (d.mx hm).jacobi_norm (q d.i) (q d.j)
  have h₂ := (d.my hm).jacobi_norm (d.g hm q) (q d.k)
  change m d.i * _ + m d.j * _ = (d.mx hm).total * ‖d.g hm q‖^2 +
    (d.mx hm).μ * ‖d.x q‖^2 at h₁
  change (d.mx hm).total * _ + m d.k * _ = (d.my hm).total * ‖d.cm hm q‖^2 +
    (d.my hm).μ * ‖d.y hm q‖^2 at h₂
  unfold Triple.Ssq
  linarith

lemma norm_momentum_sq (M : PairMass) (w : Space) :
    ‖M.μ • w‖ ^ 2 / (2 * M.μ) = M.μ / 2 * ‖w‖ ^ 2 := by
  have hp := M.μ_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  field_simp

lemma triple_kinetic (u : Config (Fin n)) :
    m d.i / 2 * ‖u d.i‖^2 + m d.j / 2 * ‖u d.j‖^2 + m d.k / 2 * ‖u d.k‖^2 =
    (d.my hm).total / 2 * ‖d.cm hm u‖^2 +
      ‖d.px hm u‖^2 / (2 * (d.mx hm).μ) + ‖d.p hm u‖^2 / (2 * (d.my hm).μ) := by
  rw [Triple.px, Triple.p, norm_momentum_sq, norm_momentum_sq]
  have h := triple_inertia d hm u
  unfold Triple.Ssq at h
  linarith

lemma sq_pos {q : Config (Fin n)} (hf : Function.Injective q) : 0 < d.Ssq hm q := by
  have hx : 0 < ‖d.x q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne d.hij.symm))
  exact add_pos_of_pos_of_nonneg (mul_pos (d.mx hm).μ_pos (pow_pos hx _))
    (mul_nonneg (d.my hm).μ_pos.le (sq_nonneg _))

def radial (q u : Config (Fin n)) : ℝ :=
  ⟪d.x q, d.px hm u⟫ + ⟪d.y hm q, d.p hm u⟫

variable {q u : ℝ → Config (Fin n)} {I : Set ℝ} {t : ℝ}

lemma x_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun r => d.x (q r)) (d.x (u t)) t :=
  (hasDerivAt_pi.mp (h.position t ht) d.j).fun_sub (hasDerivAt_pi.mp (h.position t ht) d.i)

lemma y_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun r => d.y hm (q r)) (d.y hm (u t)) t :=
  (hasDerivAt_pi.mp (h.position t ht) d.k).fun_sub <|
    (d.mx hm).center_deriv (hasDerivAt_pi.mp (h.position t ht) d.i)
      (hasDerivAt_pi.mp (h.position t ht) d.j)

lemma Ssq_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun r => d.Ssq hm (q r)) (2 * radial d hm (q t) (u t)) t := by
  convert ((x_deriv d h ht).norm_sq.const_mul (d.mx hm).μ).add
    ((y_deriv d hm h ht).norm_sq.const_mul (d.my hm).μ) using 1
  · rfl
  simp only [radial, Triple.px, Triple.p, real_inner_smul_right]
  ring

lemma S_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun r => d.S hm (q r)) (radial d hm (q t) (u t) / d.S hm (q t)) t := by
  convert (Ssq_deriv d hm h ht).sqrt (sq_pos d hm (h.free t ht)).ne' using 1
  · rfl
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

lemma outgoing_iff (h : Regular m q u I) (ht : t ∈ I) :
    0 < deriv (fun r => d.S hm (q r)) t ↔ 0 < radial d hm (q t) (u t) := by
  rw [(S_deriv d hm h ht).deriv]
  exact div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (sq_pos d hm (h.free t ht)))

/-- Newtonian energy in reduced momenta. -/
lemma binding_eq (hα : α = 1) (q u : Config (Fin n)) :
    d.e hm q u = ‖d.px hm u‖^2 / (2 * (d.mx hm).μ) - m d.i * m d.j / ‖d.x q‖ := by
  rw [Triple.px, norm_momentum_sq]
  unfold Triple.e binding PairMass.energy newton
  rw [hα, Real.rpow_neg_one, mul_neg, ← div_eq_mul_inv]
  rfl

/-- Uniform bounds for the hard binary, without a lower bound on its length. -/
lemma hard_pair (hα : α = 1) {q u : Config (Fin n)} (hf : Function.Injective q)
    {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (he : d.e hm q u ≤ -(c * v^2)) :
    ‖d.x q‖ ≤ m d.i * m d.j / (c * v^2) ∧
    ‖d.x q‖ * ‖d.px hm u‖ ≤
      Real.sqrt (2 * (d.mx hm).μ * (m d.i * m d.j)^2 / c) / v := by
  have hx : 0 < ‖d.x q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne d.hij.symm))
  have hμ := (d.mx hm).μ_pos
  have hM := mul_pos (hm d.i) (hm d.j)
  rw [binding_eq d hm hα] at he
  have hk : 0 ≤ ‖d.px hm u‖^2 / (2 * (d.mx hm).μ) := by positivity
  have hx' : ‖d.x q‖ ≤ m d.i * m d.j / (c * v^2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hx).mp (by linarith)
  refine ⟨hx', ?_⟩
  have hp : ‖d.px hm u‖^2 ≤ m d.i * m d.j / ‖d.x q‖ * (2 * (d.mx hm).μ) :=
    (div_le_iff₀ (by positivity)).mp (by linarith [mul_pos hc (sq_pos_of_pos hv)])
  rw [le_div_iff₀ hv, Real.le_sqrt (by positivity) (by positivity)]
  calc
    _ = ‖d.px hm u‖^2 * (‖d.x q‖^2 * v^2) := by ring
    _ ≤ m d.i * m d.j / ‖d.x q‖ * (2 * (d.mx hm).μ) * (‖d.x q‖^2 * v^2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ‖d.x q‖ * (2 * (d.mx hm).μ * (m d.i * m d.j) * v^2) := by field_simp
    _ ≤ (m d.i * m d.j / (c * v^2)) * (2 * (d.mx hm).μ * (m d.i * m d.j) * v^2) :=
      mul_le_mul_of_nonneg_right hx' (by positivity)
    _ = _ := by field_simp

end SixSeven.Flight
