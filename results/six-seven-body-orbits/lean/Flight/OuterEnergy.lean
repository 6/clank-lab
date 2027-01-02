import Flight.Variation

/-!
# Derivative of the energy with the outer system subtracted

The collapsed positions have permanent coincidences within the triple.
For those pairs the potential along the curve is constant. Only the actual
orbit is assumed regular.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {q u : ℝ → Config (Fin n)} {t : ℝ} {I : Set ℝ} {Q : ℝ}

lemma collapse_inside {i : Fin n} (hi : ¬d.Outside i) (x : Config (Fin n)) :
    d.collapse hm x i = d.cm hm x := by
  unfold Triple.Outside at hi
  simp only [Triple.collapse, ite_eq_left (show i = d.i ∨ i = d.j ∨ i = d.k by tauto)]

lemma collapse_outside {i : Fin n} (hi : d.Outside i) (x : Config (Fin n)) :
    d.collapse hm x i = x i := by
  simp [Triple.collapse, hi.1, hi.2.1, hi.2.2]

lemma collapse_deriv (h : HasDerivAt q (u t) t) (i : Fin n) :
    HasDerivAt (fun τ => d.collapse hm (q τ) i) (d.collapse hm (u t) i) t := by
  by_cases hi : d.Outside i
  · simp only [collapse_outside d hm hi]
    exact hasDerivAt_pi.mp h i
  simp only [collapse_inside d hm hi]
  exact (d.my hm).center_deriv
    ((d.mx hm).center_deriv (hasDerivAt_pi.mp h _) (hasDerivAt_pi.mp h _))
    (hasDerivAt_pi.mp h _)

lemma collapse_dist {x : Config (Fin n)} (hs : d.Qge hm x Q) {i j : Fin n}
    (hi : d.Outside i ∨ d.Outside j) (hne : i ≠ j) :
    Q ≤ ‖d.collapse hm x j - d.collapse hm x i‖ := by
  by_cases h₁ : d.Outside i <;> by_cases h₂ : d.Outside j
  · rw [collapse_outside d hm h₁, collapse_outside d hm h₂]
    exact hs.2 j i h₂ h₁ hne.symm
  · rw [collapse_outside d hm h₁, collapse_inside d hm h₂, norm_sub_rev]
    exact hs.1 i h₁
  · rw [collapse_inside d hm h₁, collapse_outside d hm h₂]
    exact hs.1 j h₂
  exact (hi.elim h₁ h₂).elim

lemma collapsed_pair_deriv (h : HasDerivAt q (u t) t) (hQ : 0 < Q)
    (hs : d.Qge hm (q t) Q) (i j : Fin n) :
    HasDerivAt (fun τ => newton (d.collapse hm (q τ) j - d.collapse hm (q τ) i))
      ⟪grav (d.collapse hm (q t) j - d.collapse hm (q t) i),
        d.collapse hm (u t) j - d.collapse hm (u t) i⟫ t := by
  by_cases he : i = j
  · subst j
    simp only [sub_self, inner_zero_right]
    exact hasDerivAt_const _ _
  by_cases hi : d.Outside i ∨ d.Outside j
  · exact newton_deriv ((collapse_deriv d hm h j).fun_sub (collapse_deriv d hm h i))
      (norm_pos_iff.mp (hQ.trans_le (collapse_dist d hm hs hi he)))
  simp only [collapse_inside d hm (not_or.mp hi).1, collapse_inside d hm (not_or.mp hi).2,
    sub_self, inner_zero_right]
  exact hasDerivAt_const _ _

def outerWork (x w : Config (Fin n)) : ℝ :=
  mixed m (force m (d.collapse hm x)) (d.collapse hm w) -
  mixed m (d.collapse hm (force m x)) (d.collapse hm w)

lemma Hstar_deriv (h : Regular m q u I) (ht : t ∈ I) (hQ : 0 < Q)
    (hs : d.Qge hm (q t) Q) :
    HasDerivAt (fun τ => d.Hstar hm (q τ) (u τ)) (outerWork d hm (q t) (u t)) t := by
  have hp : HasDerivAt (fun τ => potential m (d.collapse hm (q τ)))
      (-mixed m (force m (d.collapse hm (q t))) (d.collapse hm (u t))) t := by
    rw [← internal_work]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
      (u := Finset.univ) fun j _ =>
        (collapsed_pair_deriv d hm (h.position t ht) hQ hs i j).const_mul (m i*m j)).div_const 2
  have hk : HasDerivAt (fun τ => kinetic m (d.collapse hm (u τ)))
      (mixed m (d.collapse hm (force m (q t))) (d.collapse hm (u t))) t := by
    unfold kinetic mixed
    apply HasDerivAt.fun_sum
    intro i _
    convert (collapse_deriv d hm (u := fun τ => force m (q τ))
      (h.velocity t ht) i).norm_sq.const_mul (m i/2) using 1
    rw [real_inner_comm]
    ring
  exact ((h.energy_deriv ht).fun_sub (hk.fun_add hp)).congr_deriv (by unfold outerWork; ring)

end SixSeven.Flight
