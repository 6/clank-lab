import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Power-law conservation laws for five particles in the plane

We use the positive pair sum `U`, so the force is its position gradient
and the Hamiltonian is `K - U`. The equations are imposed on a collision-free
open interval. The proofs work for every real exponent and do not require a
choice of center-of-mass frame.

* `fderiv_U_apply` identifies the force through the differential of `U`.
* `Ordinary.energy_conserved` and `Ordinary.angular_momentum_conserved`
  apply on any open convex time set.
* `conserved_on_Ioo` takes the equations directly on a bounded open interval.
-/

set_option autoImplicit false

namespace Planar.Energy

noncomputable section

open Finset

abbrev Five := Fin 5 → ℝ × ℝ

def radius (x : ℝ × ℝ) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

def wedge (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

def CollisionFree (x : Five) : Prop := ∀ i j, i ≠ j → x i ≠ x j

variable (m : Fin 5 → ℝ) (α : ℝ)

/-- Each unordered pair occurs exactly once. -/
def U (x : Five) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (i < ·), m i * m j * radius (x i - x j) ^ (-α)

def K (v : Five) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, m i * ((v i).1 ^ 2 + (v i).2 ^ 2)

def H (x v : Five) : ℝ := K m v - U m α x

def J (x v : Five) : ℝ := ∑ i, m i * wedge (x i) (v i)

/-- Force on particle `i` due to particle `j`. -/
def pairForce (x : Five) (i j : Fin 5) : ℝ × ℝ :=
  (-α * m i * m j * radius (x i - x j) ^ (-α - 2)) • (x i - x j)

def force (x : Five) (i : Fin 5) : ℝ × ℝ :=
  ∑ j ∈ univ.erase i, pairForce m α x i j

/-- Ordinary motion with positive masses on an open interval, possibly unbounded. -/
structure Ordinary (I : Set ℝ) (x v : ℝ → Five) : Prop where
  mass_pos : ∀ i, 0 < m i
  isOpen : IsOpen I
  convex : Convex ℝ I
  free : ∀ t ∈ I, CollisionFree (x t)
  pos_deriv : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => x s i) (v t i) t
  vel_deriv : ∀ t ∈ I, ∀ i,
    HasDerivAt (fun s => v s i) ((m i)⁻¹ • force m α (x t) i) t

/-! ## Pairwise identities -/

private theorem sum_pairs (f : Fin 5 → Fin 5 → ℝ) :
    (∑ i, ∑ j ∈ univ.erase i, f i j) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), (f i j + f j i) := by
  simp only [sum_add_distrib]
  conv_rhs =>
    rhs
    simp only [sum_filter]
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_ne', sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', h.not_gt]
  · subst j
    simp
  · simp [h, h.ne, h.not_gt]

theorem pairForce_swap (x : Five) (i j : Fin 5) :
    pairForce m α x j i = - pairForce m α x i j := by
  have r : radius (x j - x i) = radius (x i - x j) := by
    simp only [radius, Prod.fst_sub, Prod.snd_sub]
    congr 1
    ring
  unfold pairForce
  rw [r, ← neg_sub (x i) (x j), smul_neg, mul_right_comm (-α) (m j) (m i)]

theorem total_torque_zero (x : Five) :
    (∑ i, wedge (x i) (force m α x i)) = 0 := by
  simp only [force, wedge, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_sub_distrib]
  rw [sum_pairs]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [pairForce_swap m α x i j]
  simp only [pairForce, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem total_work (x v : Five) :
    (∑ i, dot (v i) (force m α x i)) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), dot (v i - v j) (pairForce m α x i j) := by
  simp only [force, dot, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_add_distrib]
  rw [sum_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pairForce_swap m α x i j]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  ring

/-! ## Differentiating along planar curves -/

private theorem components {f : ℝ → ℝ × ℝ} {u : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f u t) :
    HasDerivAt (fun s => (f s).1) u.1 t ∧ HasDerivAt (fun s => (f s).2) u.2 t := by
  constructor
  · simpa using h.hasFDerivAt.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.hasDerivAt

private theorem sq_deriv {f : ℝ → ℝ × ℝ} {u : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f u t) :
    HasDerivAt (fun s => (f s).1 ^ 2 + (f s).2 ^ 2) (2 * dot u (f t)) t := by
  obtain ⟨h₁, h₂⟩ := components h
  refine ((h₁.fun_pow 2).fun_add (h₂.fun_pow 2)).congr_deriv ?_
  simp [dot]
  ring

private theorem sq_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem hasDerivAt_radius_rpow {f : ℝ → ℝ × ℝ} {u : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f u t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => radius (f s) ^ (-α))
      (-α * radius (f t) ^ (-α - 2) * dot u (f t)) t := by
  have hp := sq_pos hne
  have hr : 0 < radius (f t) := Real.sqrt_pos_of_pos hp
  have hs : HasDerivAt (fun s => radius (f s)) (2 * dot u (f t) / (2 * radius (f t))) t :=
    (sq_deriv h).sqrt hp.ne'
  refine (hs.rpow_const (p := -α) (Or.inl hr.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne', Real.rpow_sub hr, Real.rpow_two]
  field_simp

/-- The derivative of the full interaction sum along any collision-free
position curve is the power of the forces against the tangent velocities. -/
theorem hasDerivAt_U {x : ℝ → Five} {v : Five} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (hf : CollisionFree (x t)) :
    HasDerivAt (fun s => U m α (x s)) (∑ i, dot (v i) (force m α (x t) i)) t := by
  rw [total_work]
  unfold U
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
  have hij : i < j := (mem_filter.mp hj).2
  have hd := hasDerivAt_radius_rpow α ((hx i).fun_sub (hx j))
    (sub_ne_zero.mpr (hf i j hij.ne))
  refine (hd.const_mul (m i * m j)).congr_deriv ?_
  simp only [dot, pairForce, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem differentiableAt_U {x : Five} (hf : CollisionFree x) :
    DifferentiableAt ℝ (U m α) x := by
  unfold U
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j hj => ?_
  have hij : i < j := (mem_filter.mp hj).2
  have hp := sq_pos (sub_ne_zero.mpr (hf i j hij.ne))
  have hd : DifferentiableAt ℝ (fun y : Five => y i - y j) x :=
    (differentiableAt_apply i x).fun_sub (differentiableAt_apply j x)
  have hr := ((hd.fst.fun_pow 2).fun_add (hd.snd.fun_pow 2)).sqrt hp.ne'
  exact (hr.rpow_const (Or.inl (Real.sqrt_pos_of_pos hp).ne')).const_mul (m i * m j)

/-- The coordinate gradient of the paper's potential is precisely the stated
sum of forces, as tested against an arbitrary displacement of all particles. -/
theorem fderiv_U_apply {x : Five} (hf : CollisionFree x) (v : Five) :
    fderiv ℝ (U m α) x v = ∑ i, dot (v i) (force m α x i) := by
  let p : ℝ → Five := fun s => x + s • v
  have hp : p 0 = x := by simp [p]
  have hd : HasDerivAt p v 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hi : ∀ i, HasDerivAt (fun s => p s i) (v i) 0 := by
    intro i
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v i)).const_add (x i)
  have hf' : CollisionFree (p 0) := hp.symm ▸ hf
  have h := (differentiableAt_U m α hf').hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [hp] using h.unique (hasDerivAt_U m α hi hf')

variable {m α} {I : Set ℝ} {x v : ℝ → Five} {t : ℝ}

namespace Ordinary

theorem hasDerivAt_K (h : Ordinary m α I x v) (ht : t ∈ I) :
    HasDerivAt (fun s => K m (v s)) (∑ i, dot (v t i) (force m α (x t) i)) t := by
  unfold K
  simp only [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd := sq_deriv (h.vel_deriv t ht i)
  refine ((hd.const_mul (m i)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hm := (h.mass_pos i).ne'
  field_simp

theorem hasDerivAt_H (h : Ordinary m α I x v) (ht : t ∈ I) :
    HasDerivAt (fun s => H m α (x s) (v s)) 0 t := by
  exact ((h.hasDerivAt_K ht).fun_sub
    (hasDerivAt_U m α (h.pos_deriv t ht) (h.free t ht))).congr_deriv (sub_self _)

theorem hasDerivAt_J (h : Ordinary m α I x v) (ht : t ∈ I) :
    HasDerivAt (fun s => J m (x s) (v s)) 0 t := by
  rw [← total_torque_zero m α (x t)]
  unfold J
  refine HasDerivAt.fun_sum fun i _ => ?_
  obtain ⟨hx₁, hx₂⟩ := components (h.pos_deriv t ht i)
  obtain ⟨hv₁, hv₂⟩ := components (h.vel_deriv t ht i)
  have hd := (hx₁.fun_mul hv₂).fun_sub (hx₂.fun_mul hv₁)
  refine (hd.const_mul (m i)).congr_deriv ?_
  simp only [wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hm := (h.mass_pos i).ne'
  field_simp
  ring

private theorem constant_on {f : ℝ → ℝ} (ho : IsOpen I) (hc : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t :=
  ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) hs ht

/-- Energy is constant between any two ordinary times in the interval. -/
theorem energy_conserved (h : Ordinary m α I x v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    H m α (x s) (v s) = H m α (x t) (v t) :=
  constant_on h.isOpen h.convex (fun _ hu => h.hasDerivAt_H hu) hs ht

/-- Angular momentum is constant between any two ordinary times in the interval. -/
theorem angular_momentum_conserved (h : Ordinary m α I x v) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : J m (x s) (v s) = J m (x t) (v t) :=
  constant_on h.isOpen h.convex (fun _ hu => h.hasDerivAt_J hu) hs ht

end Ordinary

/-- Both integrals on a bounded open interval, with acceleration supplied
separately and Newton's equation written as mass times acceleration. -/
theorem conserved_on_Ioo {l r : ℝ} {a : ℝ → Five}
    (hm : ∀ i, 0 < m i)
    (hf : ∀ t ∈ Set.Ioo l r, CollisionFree (x t))
    (hx : ∀ t ∈ Set.Ioo l r, ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hv : ∀ t ∈ Set.Ioo l r, ∀ i, HasDerivAt (fun s => v s i) (a t i) t)
    (ha : ∀ t ∈ Set.Ioo l r, ∀ i, m i • a t i = force m α (x t) i)
    {s t : ℝ} (hs : s ∈ Set.Ioo l r) (ht : t ∈ Set.Ioo l r) :
    H m α (x s) (v s) = H m α (x t) (v t) ∧ J m (x s) (v s) = J m (x t) (v t) := by
  have h : Ordinary m α (Set.Ioo l r) x v := by
    refine ⟨hm, isOpen_Ioo, convex_Ioo l r, hf, hx, ?_⟩
    intro u hu i
    rw [← ha u hu i, inv_smul_smul₀ (hm i).ne']
    exact hv u hu i
  exact ⟨h.energy_conserved hs ht, h.angular_momentum_conserved hs ht⟩

end

end Planar.Energy
