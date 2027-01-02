import RankThreshold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace RankThreshold

variable {n d : ℕ}

/-- Full kinetic energy, including the motion of the mass centre. -/
def kinetic (m : Fin n → ℝ) (z : State n d) : ℝ :=
  ∑ i, m i * ‖z.2 i‖ ^ 2 / 2

/-- Sum of the potential magnitudes for positive masses, with each pair counted once. -/
def potential (m : Fin n → ℝ) (z : State n d) : ℝ :=
  ∑ i, ∑ j with i < j, m i * m j / ‖z.1 i - z.1 j‖

def energy (m : Fin n → ℝ) (z : State n d) : ℝ :=
  kinetic m z - potential m z

variable {m : Fin n → ℝ} {x : ℝ → State n d} {t T : ℝ} {z : State n d}

/-- Group opposite orientations of a double sum by the smaller index. -/
private theorem pair_sum (f : Fin n → Fin n → ℝ) (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j with i < j, (f i j + f j i) := by
  have h (i j : Fin n) :
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst j
      simp [hf]
    · simp [h, h.not_gt]
  calc
    _ = (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]
      simp only [Finset.sum_add_distrib, Finset.sum_filter]

/-- Test all mass-weighted accelerations against body-dependent linear forms. -/
private theorem force_pairs (m : Fin n → ℝ) (z : State n d)
    (L : Fin n → Vec d →ₗ[ℝ] ℝ) :
    (∑ i, m i * L i (force m z i)) =
      ∑ i, ∑ j with i < j, (m i * m j / ‖z.1 i - z.1 j‖ ^ 3) *
        (L j (z.1 i - z.1 j) - L i (z.1 i - z.1 j)) := by
  let f (i j : Fin n) := m i * L i ((m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i))
  calc
    _ = ∑ i, ∑ j, f i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [force, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [f]
      · simp [h, f]
    _ = _ := by
      rw [pair_sum f (by intro i; simp [f])]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [norm_sub_rev (z.1 j), ← neg_sub (z.1 i) (z.1 j)]
      simp only [map_smul, map_neg, smul_eq_mul]
      ring

private theorem pos_deriv (h : Solves m x t) (i : Fin n) :
    HasDerivAt (fun s => (x s).1 i) ((x t).2 i) t :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (Points n d) (Points n d)).hasFDerivAt.comp_hasDerivAt
    t h.2) i

private theorem vel_deriv (h : Solves m x t) (i : Fin n) :
    HasDerivAt (fun s => (x s).2 i) (force m (x t) i) t :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (Points n d) (Points n d)).hasFDerivAt.comp_hasDerivAt
    t h.2) i

private theorem coord_deriv {u : ℝ → Vec d} {v : Vec d}
    (hu : HasDerivAt u v t) (a : Fin d) :
    HasDerivAt (fun s => u s a) (v a) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t hu

theorem Solves.hasDerivAt_center (h : Solves m x t) :
    HasDerivAt (fun s => center m (x s).1) (center m (x t).2) t := by
  unfold center
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (pos_deriv h i).const_smul (m i)).const_smul (∑ i, m i)⁻¹

private def wedge (a b : Fin d) (q : Vec d) : Vec d →ₗ[ℝ] ℝ where
  toFun v := q a * v b - q b * v a
  map_add' v w := by simp only [PiLp.add_apply]; ring
  map_smul' c v := by simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

private theorem wedge_apply (a b : Fin d) (q v : Vec d) :
    wedge a b q v = q a * v b - q b * v a := rfl

private theorem torque_zero (m : Fin n → ℝ) (z : State n d) (a b : Fin d) :
    (∑ i, m i * wedge a b (z.1 i - center m z.1) (force m z i)) = 0 := by
  rw [force_pairs m z (fun i => wedge a b (z.1 i - center m z.1))]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [wedge_apply, PiLp.sub_apply]
  ring

/-- The centre velocity is proportional to total momentum, so their wedge vanishes. -/
private theorem drift_zero (m : Fin n → ℝ) (v : Points n d) (a b : Fin d) :
    (∑ i, m i * wedge a b (v i - center m v) (v i)) = 0 := by
  let L := wedge a b (center m v)
  have h (i : Fin n) : m i * wedge a b (v i - center m v) (v i) =
      -L (m i • v i) := by
    simp only [L, map_smul, smul_eq_mul, wedge_apply, PiLp.sub_apply]
    ring
  simp only [h, Finset.sum_neg_distrib, ← map_sum]
  simp only [L, center, wedge_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Solves.hasDerivAt_angular (h : Solves m x t) (a b : Fin d) :
    HasDerivAt (fun s => angular m (x s) a b) 0 t := by
  let q (s : ℝ) (i : Fin n) := (x s).1 i - center m (x s).1
  let v (s : ℝ) (i : Fin n) := (x s).2 i
  let w (i : Fin n) := v t i - center m (x t).2
  have hi (i : Fin n) :
      HasDerivAt (fun s => m i * (q s i a * v s i b - q s i b * v s i a))
        (m i * wedge a b (w i) (v t i) + m i * wedge a b (q t i) (force m (x t) i)) t := by
    have hq : HasDerivAt (fun s => q s i) (w i) t :=
      (pos_deriv h i).sub h.hasDerivAt_center
    have hv : HasDerivAt (fun s => v s i) (force m (x t) i) t := vel_deriv h i
    refine ((((coord_deriv hq a).fun_mul (coord_deriv hv b)).fun_sub
      ((coord_deriv hq b).fun_mul (coord_deriv hv a))).const_mul (m i)).congr_deriv ?_
    simp only [wedge_apply]
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  unfold w v q at hs
  rw [Finset.sum_add_distrib, drift_zero m (x t).2 a b, torque_zero m (x t) a b, add_zero] at hs
  exact hs

/-- Common derivative of the full kinetic energy and the positive potential sum. -/
private def power (m : Fin n → ℝ) (z : State n d) : ℝ :=
  ∑ i, ∑ j with i < j, (m i * m j / ‖z.1 i - z.1 j‖ ^ 3) *
    (⟪z.2 j, z.1 i - z.1 j⟫ - ⟪z.2 i, z.1 i - z.1 j⟫)

private theorem kinetic_deriv (h : Solves m x t) :
    HasDerivAt (fun s => kinetic m (x s)) (power m (x t)) t := by
  have he : (∑ i, m i * ⟪(x t).2 i, force m (x t) i⟫) = power m (x t) :=
    force_pairs m (x t) (fun i => (innerSL ℝ ((x t).2 i)).toLinearMap)
  rw [← he]
  unfold kinetic
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine ((((vel_deriv h i).norm_sq).const_mul (m i)).div_const 2).congr_deriv ?_
  ring

private theorem potential_deriv (h : Solves m x t) :
    HasDerivAt (fun s => potential m (x s)) (power m (x t)) t := by
  unfold potential power
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hq : (x t).1 i - (x t).1 j ≠ 0 :=
    sub_ne_zero.mpr (fun he => hij.ne (h.1 he))
  have hn := norm_ne_zero_iff.mpr hq
  have hd := ((pos_deriv h i).fun_sub (pos_deriv h j)).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  rw [real_inner_comm] at hd
  refine ((hasDerivAt_const t (m i * m j)).fun_div hd hn).congr_deriv ?_
  rw [inner_sub_left]
  field_simp
  ring

theorem Solves.hasDerivAt_energy (h : Solves m x t) :
    HasDerivAt (fun s => energy m (x s)) 0 t := by
  exact ((kinetic_deriv h).fun_sub (potential_deriv h)).congr_deriv (sub_self _)

private theorem eq_initial {f : ℝ → ℝ} (hT : T ≠ 0)
    (hf : ∀ s ∈ uIcc 0 T \ {T}, HasDerivAt f 0 s) (ht : t ∈ uIcc 0 T \ {T}) :
    f t = f 0 := by
  have hc : Convex ℝ (uIcc 0 T \ {T}) := by
    rcases lt_or_gt_of_ne hT with h | h
    · rw [uIcc_of_ge h.le, Icc_sdiff_left]
      exact convex_Ioc _ _
    · rw [uIcc_of_le h.le, Icc_sdiff_right]
      exact convex_Ico _ _
  have h0 : (0 : ℝ) ∈ uIcc 0 T \ {T} := ⟨left_mem_uIcc, hT.symm⟩
  have hb := hc.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0)
    (fun s hs => (hf s hs).differentiableAt)
    (fun s hs => by rw [(hf s hs).deriv, norm_zero]) h0 ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb

/-- Conservation about the moving centre, in either time direction. -/
theorem FiniteEnd.angular_eq (h : FiniteEnd m z x T) (ht : t ∈ uIcc 0 T \ {T}) :
    angular m (x t) = angular m z := by
  rw [← h.1]
  ext a b
  exact eq_initial (f := fun s => angular m (x s) a b) h.2.1
    (fun s hs => (h.2.2.1 s hs).hasDerivAt_angular a b) ht

/-- Conservation of the full energy up to the excluded endpoint. -/
theorem FiniteEnd.energy_eq (h : FiniteEnd m z x T) (ht : t ∈ uIcc 0 T \ {T}) :
    energy m (x t) = energy m z := by
  rw [← h.1]
  exact eq_initial (f := fun s => energy m (x s)) h.2.1
    (fun s hs => (h.2.2.1 s hs).hasDerivAt_energy) ht

end RankThreshold
