import NBody.NewtonOccupation
import NBody.Volume

/-!
# Conservation of energy, momentum and angular momentum

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

lemma grav_zero : grav 0 = 0 := by simp [grav]

variable {ι : Type*} [Fintype ι]

def moment (m : ι → ℝ) (q : Config ι) := ∑ i, m i • q i
/-- The total angular momentum, evaluated on a pair of vectors. -/
def totalSpin (m : ι → ℝ) (q u : Config ι) (a b : Space) : ℝ :=
  ∑ i, m i * wedge (q i) (u i) a b
def kinetic (m : ι → ℝ) (u : Config ι) := ∑ i, (m i/2)*‖u i‖^2
def potential (m : ι → ℝ) (q : Config ι) :=
  (∑ i, ∑ j, m i * m j * newton (q j-q i))/2
def totalEnergy (m : ι → ℝ) (q u : Config ι) := kinetic m u + potential m q
def inertia (m : ι → ℝ) (q : Config ι) := ∑ i, m i * ‖q i‖^2
def mixed (m : ι → ℝ) (q u : Config ι) := ∑ i, m i * ⟪q i,u i⟫

private lemma antisymmetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → ι → V) (h : ∀ i j, f i j + f j i = 0) : ∑ i, ∑ j, f i j = 0 := by
  have he : (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f j i = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,h,Finset.sum_const_zero]
  rwa [← two_smul ℝ,smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)] at he

lemma internal_force (m : ι → ℝ) (q : Config ι) : moment m (force m q) = 0 := by
  simp only [moment,force,field,Finset.smul_sum]
  apply antisymmetric
  intro i j
  rw [← neg_sub (q j) (q i),grav_neg]
  module

lemma internal_torque (m : ι → ℝ) (q : Config ι) (a b : Space) :
    totalSpin m q (force m q) a b = 0 := by
  have he : totalSpin m q (force m q) a b =
      ∑ i, ∑ j, m i * (m j * wedge (q i) (grav (q j - q i)) a b) := by
    simp only [totalSpin,force,field,wedge,sum_inner,real_inner_smul_left,Finset.mul_sum,
      mul_sub,Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  apply antisymmetric
  intro i j
  rw [← neg_sub (q j) (q i),grav_neg]
  simp only [wedge,grav,inner_neg_left,real_inner_smul_left,inner_sub_left]
  ring

lemma internal_work (m : ι → ℝ) (q u : Config ι) :
    (∑ i, ∑ j, m i * m j * ⟪grav (q j-q i),u j-u i⟫)/2 =
      -mixed m (force m q) u := by
  simp only [mixed,force,field,sum_inner,real_inner_smul_left,Finset.mul_sum]
  let f (i j : ι) := m i * (m j * ⟪grav (q j-q i),u i⟫)
  have he : ∀ i j, m i * m j * ⟪grav (q j-q i),u j-u i⟫ = -(f j i + f i j) := by
    intro i j
    unfold f
    rw [← neg_sub (q j) (q i),grav_neg,inner_neg_left,inner_sub_right]
    ring
  simp only [he,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  unfold f
  ring


section
variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}

namespace Regular

lemma center_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (q s)) (moment m (u t)) t :=
  HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.position t ht) i).const_smul (m i)

lemma momentum_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (u s)) 0 t := by
  rw [← internal_force m (q t)]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.velocity t ht) i).const_smul (m i)

lemma spin_deriv (h : Regular m q u I) (ht : t ∈ I) (a b : Space) :
    HasDerivAt (fun s => totalSpin m (q s) (u s) a b) 0 t := by
  rw [← internal_torque m (q t) a b]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h₁ := hasDerivAt_pi.mp (h.position t ht) i
  have h₂ := hasDerivAt_pi.mp (h.velocity t ht) i
  have hi {f : ℝ → Space} {v : Space} (hf : HasDerivAt f v t) (c : Space) :
      HasDerivAt (fun s => ⟪f s,c⟫) ⟪v,c⟫ t := by
    simpa using hf.inner ℝ (hasDerivAt_const t c)
  have he := (((hi h₁ a).fun_mul (hi h₂ b)).fun_sub ((hi h₁ b).fun_mul (hi h₂ a))).const_mul (m i)
  refine he.congr_deriv ?_
  change _ = m i * (⟪q t i,a⟫ * ⟪force m (q t) i,b⟫ - ⟪q t i,b⟫ * ⟪force m (q t) i,a⟫)
  ring

lemma pair_deriv (h : Regular m q u I) (ht : t ∈ I) (i j : ι) :
    HasDerivAt (fun s => NBody.newton (q s j-q s i)) ⟪grav (q t j-q t i),u t j-u t i⟫ t := by
  by_cases he : j = i
  · subst j
    simp only [sub_self,inner_zero_right]
    exact hasDerivAt_const _ _
  · exact newton_deriv ((hasDerivAt_pi.mp (h.position t ht) j).fun_sub
      (hasDerivAt_pi.mp (h.position t ht) i)) (sub_ne_zero.mpr ((h.free t ht).ne he))

lemma potential_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => potential m (q s)) (-mixed m (force m (q t)) (u t)) t := by
  rw [← internal_work]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun j _ => (h.pair_deriv ht i j).const_mul (m i*m j)).div_const 2

lemma kinetic_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => kinetic m (u s)) (mixed m (force m (q t)) (u t)) t := by
  unfold kinetic mixed
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (h.velocity t ht) i).norm_sq.const_mul (m i/2) using 1
  rw [real_inner_comm]
  ring

lemma energy_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => totalEnergy m (q s) (u s)) 0 t := by
  have he := (h.kinetic_deriv ht).add (h.potential_deriv ht)
  rw [add_neg_cancel] at he
  exact he

end Regular
end

section

lemma stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  have he := change_le_const (f := f) ht (C := 0) fun s hs => ⟨_,h s hs,(norm_zero).le⟩
  rwa [mul_zero,norm_le_zero_iff,sub_eq_zero] at he

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {T t : ℝ}

lemma kinetic_nonneg (hm : ∀ i, 0 < m i) (v : Config ι) : 0 ≤ kinetic m v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (half_pos (hm i)).le (sq_nonneg _)

namespace Regular

lemma conserve_energy (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalEnergy m (q t) (u t) = totalEnergy m (q 0) (u 0) :=
  stationary (f := fun s => totalEnergy m (q s) (u s)) ht.1
    fun _ hs => h.energy_deriv (Icc_subset_Icc_right ht.2 hs)

lemma conserve_spin (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalSpin m (q t) (u t) = totalSpin m (q 0) (u 0) := by
  funext a b
  exact stationary (f := fun s => totalSpin m (q s) (u s) a b) ht.1
    fun _ hs => h.spin_deriv (Icc_subset_Icc_right ht.2 hs) a b

lemma conserve_momentum (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (u t) = moment m (u 0) :=
  stationary (f := fun s => moment m (u s)) ht.1
    fun _ hs => h.momentum_deriv (Icc_subset_Icc_right ht.2 hs)

lemma center_position (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (q t) = t • moment m (u 0) + moment m (q 0) := by
  have he : ‖(t-0) • moment m (u 0) + moment m (q 0) - moment m (q t)‖ ≤ (t-0)*0 := by
    refine Splitting.remainder (x := fun s => moment m (q s)) (u := fun s => moment m (u s))
      ht.1 (fun _ hs => h.center_deriv (Icc_subset_Icc_right ht.2 hs)) ?_
    intro s hs
    rw [h.conserve_momentum (Icc_subset_Icc_right ht.2 hs),sub_self,norm_zero]
  rwa [sub_zero,mul_zero,norm_le_zero_iff,sub_eq_zero,eq_comm] at he

end Regular
end

end NBody
