import Flight.Exterior

/-! # Binding improvement by energy conservation

It suffices to control the decrease of kinetic energy in the binary
center and the single particles. No bound on the internal speed is used. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped Classical

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  {p : Scene d hm} {a : Plan} {b : ℝ}

lemma kinetic_drop {x y : Config (Fin n)} {C L : ℝ} (hm : ∀ i, 0 < m i)
    (hx : ∀ i, ‖x i‖ ≤ C) (hy : ∀ i, ‖y i-x i‖ ≤ L) :
    kinetic m x - kinetic m y ≤ (∑ i,m i)*C*L := by
  rw [kinetic,kinetic,←Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := norm_sub_norm_le (x i) (y i)
  rw [norm_sub_rev] at h₁
  have h₂ : ‖x i‖^2 - ‖y i‖^2 ≤ 2*C*L := by
    nlinarith only [sq_nonneg (‖x i‖-‖y i‖),mul_le_mul_of_nonneg_left
      (h₁.trans (hy i)) (norm_nonneg (x i)),mul_le_mul_of_nonneg_right (hx i)
        ((norm_nonneg _).trans (hy i))]
  linarith only [mul_le_mul_of_nonneg_left h₂ (hm i).le]

lemma energy_binary (d : Triple n) (hm : ∀ i, 0 < m i) (hα : α = 1)
    (q u : Config (Fin n)) :
    totalEnergy m q u = kinetic m (binaryCollapse d hm u) + d.e hm q u + restPotential d m q := by
  rw [totalEnergy,restPotential,binding_eq d hm hα]
  linarith only [kin_binary d hm u]

namespace Prefix
variable (h : Prefix p a b)
include h

lemma improves_binding : d.e hm (p.q b) (p.u b) < -a.E := by
  have hd := kinetic_drop (x := binaryCollapse d hm (p.u 0)) (y := binaryCollapse d hm (p.u b))
    (C := a.C) (L := a.L) hm (by
      intro i
      obtain ⟨j,hj⟩ := at_node (hm := hm) d i
      rw [hj];exact h.speed j) (by
      intro i
      obtain ⟨j,hj⟩ := at_node (hm := hm) d i
      rw [hj,hj];exact h.raw_change j)
  have he := h.regular.conserve_energy (right_mem_Icc.mpr h.time.1)
  rw [energy_binary d hm h.alpha,energy_binary d hm h.alpha] at he
  have hr := (rest_bounds d hm h.alpha h.sep_pos h.off).1
  have hs := (rest_bounds d hm h.alpha h.sep_pos (h.restrict (left_mem_Icc.mpr h.time.1)).off).2
  linarith only [hd,he,hr,hs,h.energy,h.work]

lemma outer : d.OuterBound hm (p.u b) (3*(a.C+a.L)) := by
  have hg : ‖d.g hm (p.u b)‖ ≤ a.C+a.L := h.raw_cap (.inr false)
  have hk : ‖p.u b d.k‖ ≤ a.C+a.L := h.raw_cap (.inr true)
  constructor
  · rw [Triple.cm,PairMass.center]
    apply (norm_add_le _ _).trans
    linarith [(d.my hm).left_norm (p.u b d.k - d.g hm (p.u b)),
      norm_sub_le (p.u b d.k) (d.g hm (p.u b))]
  intro i hi
  exact (h.raw_cap (.inl ⟨i,hi⟩)).trans (by linarith [norm_nonneg (p.u b d.k)])

end Prefix
end SixSeven.Flight
