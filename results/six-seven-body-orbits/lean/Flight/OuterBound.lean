import Flight.OuterEnergy

/-!
# Work estimate with no internal velocity bound

Use conservation of linear momentum to subtract the center velocity from
every summand. Internal forces then occur only multiplied by zero.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {x u : Config (Fin n)} {Q R : ℝ}

lemma triple_moment (w : Config (Fin n)) :
    (m d.i + m d.j + m d.k) • d.cm hm w =
      m d.i • w d.i + m d.j • w d.j + m d.k • w d.k := by
  have he := (d.my hm).momentum (d.g hm w) (w d.k)
  change _ = (d.mx hm).total • (d.mx hm).center (w d.i) (w d.j) + _ at he
  rw [(d.mx hm).momentum] at he
  exact he

lemma moment_collapse (w : Config (Fin n)) : moment m (d.collapse hm w) = moment m w := by
  unfold moment
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_subset
    (Finset.subset_univ {d.i,d.j,d.k})]
  · have h₁ : ¬d.Outside d.i := fun h => h.1 rfl
    have h₂ : ¬d.Outside d.j := fun h => h.2.1 rfl
    have h₃ : ¬d.Outside d.k := fun h => h.2.2 rfl
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, d.hij, d.hik,
      d.hjk, or_self, not_false_eq_true, Finset.sum_singleton, collapse_inside d hm h₁,
      collapse_inside d hm h₂, collapse_inside d hm h₃]
    have he := triple_moment d hm w
    rw [add_smul, add_smul] at he
    rw [← sub_eq_zero] at he
    linear_combination (norm := module) he
  intro i _ hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [collapse_outside d hm hi, sub_self]

omit hm in
lemma mixed_shift {w : Config (Fin n)} (hw : moment m w = 0) (u : Config (Fin n)) (a : Space) :
    mixed m w u = ∑ i, m i * ⟪w i, u i - a⟫ := by
  have h : ⟪moment m w, a⟫ = 0 := by rw [hw, inner_zero_left]
  simp only [moment, sum_inner, real_inner_smul_left] at h
  simp only [mixed, inner_sub_right, mul_sub, Finset.sum_sub_distrib, h, sub_zero]

include hm in
lemma force_bound (hα : α = 1) (hQ : 0 < Q) {i : Fin n}
    (hs : ∀ j, j ≠ i → Q ≤ ‖x j - x i‖) :
    ‖force m x i‖ ≤ (∑ j, m j) * (Q^2)⁻¹ := by
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst j
    rw [sub_self, grav_zero, smul_zero, norm_zero]
    exact mul_nonneg (hm _).le (by positivity)
  have h := source_bound (hm j).le hQ (hs j hj)
  rw [hα, one_mul, Real.rpow_neg hQ.le, one_add_one_eq_two, Real.rpow_two] at h
  exact h

lemma mixed_bound {w : Config (Fin n)} {A : ℝ} (hA : 0 ≤ A)
    (hw : moment m w = 0) (hu : d.OuterBound hm u R)
    (hf : ∀ i, d.Outside i → ‖w i‖ ≤ A) :
    |mixed m w (d.collapse hm u)| ≤ (∑ i, m i) * (A * (2*R)) := by
  rw [mixed_shift hw _ (d.cm hm u), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (hm i)]
  apply mul_le_mul_of_nonneg_left _ (hm i).le
  by_cases hi : d.Outside i
  · rw [collapse_outside d hm hi]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hf i hi) ((norm_sub_le _ _).trans
      (by linarith [hu.1, hu.2 i hi])) (norm_nonneg _) hA
  rw [collapse_inside d hm hi, sub_self, inner_zero_right, abs_zero]
  exact mul_nonneg hA (by linarith [hu.1, norm_nonneg (d.cm hm u)])

theorem outerWork_bound (hα : α = 1) (hQ : 0 < Q) (hs : d.Qge hm x Q)
    (hu : d.OuterBound hm u R) (hx : ∀ j, ¬d.Outside j → ‖x j - d.cm hm x‖ ≤ Q/2) :
    |outerWork d hm x u| ≤ 16 * (∑ i, m i)^2 * R / Q^2 := by
  have hb := half_pos hQ
  have ha : 0 ≤ (∑ i, m i) * ((Q/2)^2)⁻¹ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => (hm i).le) (by positivity)
  unfold outerWork
  refine (abs_sub _ _).trans ((add_le_add
    (mixed_bound d hm ha (internal_force m (d.collapse hm x)) hu ?_)
    (mixed_bound d hm ha (w := d.collapse hm (force m x))
      (by rw [moment_collapse, internal_force]) hu ?_)).trans ?_)
  · intro i hi
    exact force_bound hm hα hb fun j hj => (half_le_self hQ.le).trans
      (collapse_dist d hm hs (Or.inl hi) hj.symm)
  · intro i hi
    rw [collapse_outside d hm hi]
    apply force_bound hm hα hb
    intro j hj
    by_cases hj' : d.Outside j
    · exact (half_le_self hQ.le).trans (hs.2 j i hj' hi hj)
    have he := norm_sub_le (x i - x j) (d.cm hm x - x j)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (x i) (x j), norm_sub_rev (d.cm hm x)] at he
    linarith [hs.1 i hi, hx j hj']

  · exact le_of_eq (by field_simp; ring)
end SixSeven.Flight
