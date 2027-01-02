import Flight.OuterMotion

/-! # Energy remaining after removing one binary interaction

Only the omitted pair may be arbitrarily close. The bounds below make
no assumption on the sign of its binding or on the relative momentum. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {D R H : ℝ}

def OffPair (q : Config (Fin n)) (D : ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ (i = d.i ∧ j = d.j) → ¬ (i = d.j ∧ j = d.i) → D ≤ ‖q j-q i‖

def restPotential (m : Fin n → ℝ) (q : Config (Fin n)) :=
  potential m q + m d.i*m d.j / ‖d.x q‖

include hm in
lemma rest_bounds (hα : α = 1) (hD : 0 < D) (h : OffPair d q D) :
    -((∑ i, m i)^2/(2*D)) ≤ restPotential d m q ∧ restPotential d m q ≤ 0 := by
  let c := m d.i*m d.j / ‖d.x q‖
  let f := fun i j => m i*m j * newton (q j-q i) +
    (if i = d.i then if j = d.j then c else 0 else 0) +
    (if i = d.j then if j = d.i then c else 0 else 0)
  have he : ∑ i, ∑ j, f i j = 2 * restPotential d m q := by
    simp only [f,Finset.sum_add_distrib,← Finset.ite_sum_zero,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,restPotential,potential,c]
    ring
  have hh (i j : Fin n) : -(m i*m j/D) ≤ f i j ∧ f i j ≤ 0 := by
    have h₀ : -(m i*m j/D) ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_pos (hm i) (hm j)).le hD.le)
    by_cases h₁ : i = d.i ∧ j = d.j
    · obtain ⟨rfl,rfl⟩ := h₁
      have hf : f d.i d.j = 0 := by
        simp [f,c,d.hij,newton,hα,Real.rpow_neg_one,Triple.x,div_eq_mul_inv]
      rw [hf]; exact ⟨h₀,le_rfl⟩
    by_cases h₂ : i = d.j ∧ j = d.i
    · obtain ⟨rfl,rfl⟩ := h₂
      have hf : f d.j d.i = 0 := by
        simp [f,c,d.hij.symm,newton,hα,Real.rpow_neg_one,Triple.x,div_eq_mul_inv]
        rw [norm_sub_rev,mul_comm (m d.j)]
        ring
      rw [hf]; exact ⟨h₀,le_rfl⟩
    have hf : f i j = m i*m j * newton (q j-q i) := by
      unfold f
      split_ifs <;> first | tauto | simp
    rw [hf]
    by_cases hij : i = j
    · subst j; rw [sub_self,newton_zero,mul_zero]; exact ⟨h₀,le_rfl⟩
    rw [newton,hα,Real.rpow_neg_one,mul_neg,←div_eq_mul_inv]
    exact ⟨neg_le_neg (div_le_div_of_nonneg_left (mul_pos (hm i) (hm j)).le hD (h i j hij h₁ h₂)),
      neg_nonpos.mpr (div_nonneg (mul_pos (hm i) (hm j)).le (norm_nonneg _))⟩
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => (hh i j).1
  have hu := Finset.sum_nonpos (s := Finset.univ) fun i _ =>
    Finset.sum_nonpos (s := Finset.univ) fun j _ => (hh i j).2
  rw [he] at hu hl
  simp only [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul] at hl
  constructor
  · rw [mul_comm 2 D,← div_div,sq]
    linarith
  linarith

lemma total_decomposition (hα : α = 1) (q u : Config (Fin n)) :
    totalEnergy m q u = kinetic m (d.collapse hm u) + d.e hm q u +
      ‖d.p hm u‖^2 / (2*(d.my hm).μ) + restPotential d m q := by
  rw [totalEnergy,restPotential,binding_eq d hm hα]
  linarith only [d.kinetic_canonical hm u]

lemma collapsed_kinetic (hu : d.OuterBound hm u R) :
    0 ≤ kinetic m (d.collapse hm u) ∧
      kinetic m (d.collapse hm u) ≤ (∑ i, m i)*R^2/2 := by
  unfold kinetic
  rw [Finset.sum_mul,Finset.sum_div]
  exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (half_pos (hm i)).le (sq_nonneg _)),
    Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((outer_iff d hm).mp hu i) 2)
      (half_pos (hm i)).le).trans_eq (by ring)⟩

theorem binding_bounds (hα : α = 1) (hD : 0 < D) (h : OffPair d q D)
    (hu : d.OuterBound hm u R) (he : |totalEnergy m q u| ≤ H) :
    -H - (∑ i, m i)*R^2/2 ≤ d.e hm q u + ‖d.p hm u‖^2/(2*(d.my hm).μ) ∧
    d.e hm q u + ‖d.p hm u‖^2/(2*(d.my hm).μ) ≤ H + (∑ i, m i)^2/(2*D) := by
  obtain ⟨hl,hr⟩ := rest_bounds d hm hα hD h
  obtain ⟨hk,hk'⟩ := collapsed_kinetic d hm hu
  rw [total_decomposition d hm hα,abs_le] at he
  constructor <;> linarith

end SixSeven.Flight
