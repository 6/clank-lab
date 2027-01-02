import Flight.Acceleration

/-! # Accelerations and motion of the exterior particles and the triple center -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped Classical

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Config (Fin n)} {Q : ℝ}

lemma cm_accel (q : Config (Fin n)) :
    d.cm hm (force m q) = d.cm hm (force (outerMass d m) q) := by
  have h := internal_force (innerMass d m) q
  rw [moment,d.sum_inside _ (by intro i hi; simp [innerMass,hi])] at h
  simp only [innerMass,Triple.Outside,ne_eq,not_true_eq_false,false_and,and_false,↓reduceIte] at h
  apply smul_right_injective Space (add_pos (add_pos (hm d.i) (hm d.j)) (hm d.k)).ne'
  dsimp only
  rw [triple_moment,triple_moment,split_force d m q d.i,split_force d m q d.j,split_force d m q d.k]
  linear_combination (norm := module) h

lemma external_accel (hα : α = 1) (hp : 0 < Q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2) (i : Fin n) (hi : ¬d.Outside i) :
    ‖force (outerMass d m) q i‖ ≤ (∑ j, m j) * ((Q/2)^2)⁻¹ := by
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold outerMass
  split
  next hj =>
    have h := source_bound (hm j).le (half_pos hp) (outer_distance d hm hs (hx i hi) hj)
    rwa [hα,one_mul,one_add_one_eq_two,Real.rpow_neg (half_pos hp).le,Real.rpow_two] at h
  rw [zero_smul,norm_zero]
  exact mul_nonneg (hm j).le (by positivity)

lemma collapsed_accel (hα : α = 1) (hp : 0 < Q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2) (i : Fin n) :
    ‖d.collapse hm (force m q) i‖ ≤ 4 * (∑ j, m j) / Q^2 := by
  rw [show 4 * (∑ j, m j) / Q^2 = (∑ j, m j) * ((Q/2)^2)⁻¹ by field_simp; ring]
  by_cases hi : d.Outside i
  · rw [collapse_outside d hm hi]
    apply force_bound hm hα (half_pos hp)
    intro j hj
    by_cases hj' : d.Outside j
    · exact (half_le_self hp.le).trans (hs.2 j i hj' hi hj)
    rw [norm_sub_rev]
    exact outer_distance d hm hs (hx j hj') hi
  rw [collapse_inside d hm hi,cm_accel]
  have hb := external_accel d hm hα hp hs hx
  exact center_cap (d.my hm) (center_cap (d.mx hm) (hb _ (by simp [Triple.Outside]))
    (hb _ (by simp [Triple.Outside]))) (hb _ (by simp [Triple.Outside]))

lemma outer_iff {u : Config (Fin n)} {R : ℝ} :
    d.OuterBound hm u R ↔ ∀ i, ‖d.collapse hm u i‖ ≤ R := by
  constructor
  · intro h i
    by_cases hi : d.Outside i
    · rw [collapse_outside d hm hi]; exact h.2 i hi
    rw [collapse_inside d hm hi]; exact h.1
  intro h
  refine ⟨?_,fun i hi => by simpa only [collapse_outside d hm hi] using h i⟩
  simpa only [collapse_inside d hm (i := d.i) (by simp [Triple.Outside])] using h d.i

variable {a b R : ℝ} {x u : ℝ → Config (Fin n)}

lemma outer_displacement (hab : a ≤ b) (hr : Regular m x u (Icc a b))
    (h : ∀ t ∈ Icc a b, d.OuterBound hm (u t) R) (i : Fin n) :
    ‖d.collapse hm (x b) i - d.collapse hm (x a) i‖ ≤ (b-a)*R := by
  exact change_le_const (f := fun t => d.collapse hm (x t) i) hab fun t ht =>
    ⟨_,collapse_deriv d hm (hr.position t ht) i,(outer_iff d hm).mp (h t ht) i⟩

theorem outer_impulse {G : ℝ → ℝ} (hα : α = 1) (hab : a ≤ b)
    (hr : Regular m x u (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hs : ∀ t ∈ Icc a b, ∃ D > 0, d.Qge hm (x t) D ∧
      (∀ i, ¬d.Outside i → ‖x t i-d.cm hm (x t)‖ ≤ D/2) ∧ 4*(∑ j, m j) / D^2 ≤ G t)
    (i : Fin n) :
    ‖d.collapse hm (u b) i - d.collapse hm (u a) i‖ ≤ ∫ t in a..b, G t := by
  apply change_le_integral (f := fun t => d.collapse hm (u t) i) hab hg
  intro t ht
  obtain ⟨D,hD,hs,hx,hg⟩ := hs t ht
  exact ⟨_,collapse_deriv d hm (u := fun t => force m (x t)) (hr.velocity t ht) i,
    (collapsed_accel d hm hα hD hs hx i).trans hg⟩

end SixSeven.Flight
