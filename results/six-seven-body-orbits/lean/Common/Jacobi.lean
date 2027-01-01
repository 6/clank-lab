import Common.Visits

/-! Three-body Jacobi identities in the velocity formulation of the
equations. The collapsed triple retains its total momentum. -/
noncomputable section
namespace SixSeven.Triple
open NBody

variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) [Setting]

omit [Setting] in
lemma sum_inside {E : Type*} [AddCommMonoid E] (f : Fin n → E)
    (hf : ∀ l, t.Outside l → f l = 0) :
    ∑ l, f l = f t.i + f t.j + f t.k := by
  have he : ∑ l, f l = ∑ l ∈ ({t.i,t.j,t.k} : Finset (Fin n)), f l := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun l _ h =>
      hf l (by simpa [Outside, not_or] using h)
  rw [he]
  simp [t.hij,t.hik,t.hjk, add_assoc]

lemma center_eq (q : Config (Fin n)) :
    (m t.i + m t.j + m t.k) • t.cm hm q =
      m t.i • q t.i + m t.j • q t.j + m t.k • q t.k := by
  exact ((t.my hm).momentum (t.g hm q) (q t.k)).trans
    (congrArg (· + m t.k • q t.k) ((t.mx hm).momentum (q t.i) (q t.j)))

lemma inertia_eq (q : Config (Fin n)) :
    m t.i * ‖q t.i‖^2 + m t.j * ‖q t.j‖^2 + m t.k * ‖q t.k‖^2 =
      (m t.i + m t.j + m t.k) * ‖t.cm hm q‖^2 + t.Ssq hm q := by
  have h₁ := (t.mx hm).jacobi_norm (q t.i) (q t.j)
  have h₂ := (t.my hm).jacobi_norm (t.g hm q) (q t.k)
  unfold Ssq x y cm
  dsimp [g, my, mx, massesAt, PairMass.total] at h₁ h₂ ⊢
  linarith

lemma S_sq (q : Config (Fin n)) : (t.S hm q)^2 = t.Ssq hm q := by
  refine Real.sq_sqrt (add_nonneg (mul_nonneg (t.mx hm).μ_pos.le (sq_nonneg _))
    (mul_nonneg (t.my hm).μ_pos.le (sq_nonneg _)))

lemma kinetic_eq (u : Config (Fin n)) :
    kinetic m u - kinetic m (t.collapse hm u) = t.Ssq hm u / 2 := by
  unfold kinetic
  rw [← Finset.sum_sub_distrib]
  refine (t.sum_inside _ (fun l hl => ?_)).trans ?_
  · simp [collapse, hl.1, hl.2.1, hl.2.2]
  simp only [collapse, true_or, or_true, ite_true]
  linarith [t.inertia_eq hm u]

lemma canonical_norm (p : PairMass) (x : Space) :
    ‖p.μ • x‖^2 / (2*p.μ) = p.μ/2 * ‖x‖^2 := by
  have hp := p.μ_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  field_simp

lemma kinetic_canonical (u : Config (Fin n)) :
    kinetic m u - kinetic m (t.collapse hm u) =
      ‖t.px hm u‖^2 / (2*(t.mx hm).μ) + ‖t.p hm u‖^2 / (2*(t.my hm).μ) := by
  rw [kinetic_eq, px, p, canonical_norm, canonical_norm, Ssq]
  ring

end SixSeven.Triple
