import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar free shear

Local identities and estimates for §2.4 and the two-edge coordinates of Appendix B.
Positions are independent planar coordinates, for instance Jacobi coordinates.
Volume is the product of the coordinate Lebesgue measures. We use a separate
Euclidean length since the default norm on a product is the maximum norm.
-/

set_option autoImplicit false

namespace Planar.Shear

noncomputable section

open MeasureTheory

abbrev Vec := ℝ × ℝ
abbrev Config (n : ℕ) := Fin n → Vec
abbrev Phase (n : ℕ) := Config n × Config n

def dot (x y : Vec) : ℝ := x.1 * y.1 + x.2 * y.2

def wedge (x y : Vec) : ℝ := x.1 * y.2 - x.2 * y.1

def len (x : Vec) : ℝ := Real.sqrt (dot x x)

theorem len_nonneg (x : Vec) : 0 ≤ len x := Real.sqrt_nonneg _

theorem len_sq (x : Vec) : len x ^ 2 = dot x x :=
  Real.sq_sqrt (by unfold dot; nlinarith [sq_nonneg x.1, sq_nonneg x.2])

theorem dot_sq_add_wedge_sq (x y : Vec) :
    dot x y ^ 2 + wedge x y ^ 2 = len x ^ 2 * len y ^ 2 := by
  rw [len_sq, len_sq]
  unfold dot wedge
  ring

theorem dot_le (x y : Vec) : dot x y ≤ len x * len y := by
  have h := dot_sq_add_wedge_sq x y
  rw [← mul_pow] at h
  nlinarith [sq_nonneg (wedge x y), mul_nonneg (len_nonneg x) (len_nonneg y)]

theorem len_smul (t : ℝ) (x : Vec) : len (t • x) = |t| * len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (abs_nonneg _) (len_nonneg _))).mp
  rw [len_sq, mul_pow, sq_abs, len_sq]
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem wedge_shear (x u : Vec) (t : ℝ) : wedge (x - t • u) u = wedge x u := by
  simp only [wedge, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {n : ℕ}

def shear (t : ℝ) (w : Phase n) : Phase n := (w.1 - t • w.2, w.2)

def shiftedShear (h : ℝ) (z : Vec) : Phase n → Phase n := shear (h / len z)

theorem shear_inverse (t : ℝ) (w : Phase n) : shear (-t) (shear t w) = w := by
  simp [shear, neg_smul]

def angular (m : Fin n → ℝ) (w : Phase n) : ℝ :=
  ∑ i, m i * wedge (w.1 i) (w.2 i)

theorem angular_shear (m : Fin n → ℝ) (t : ℝ) (w : Phase n) :
    angular m (shear t w) = angular m w := by
  simp only [angular, shear, Pi.sub_apply, Pi.smul_apply, wedge_shear]

def edge (x : Config n) (i j : Fin n) : Vec := x i - x j

theorem edge_shear (t : ℝ) (w : Phase n) (i j : Fin n) :
    edge (shear t w).1 i j = edge w.1 i j - t • edge w.2 i j := by
  simp only [edge, shear, Pi.sub_apply, Pi.smul_apply, smul_sub]
  exact sub_sub_sub_comm _ _ _ _

theorem edge_area_shear (t : ℝ) (w : Phase n) (i j : Fin n) :
    |wedge (edge (shear t w).1 i j) (edge (shear t w).2 i j)| =
      |wedge (edge w.1 i j) (edge w.2 i j)| := by
  rw [edge_shear]
  exact congrArg (fun a : ℝ => |a|) (wedge_shear _ _ _)

/-- At each velocity, the position map is a translation. Swap the factors
to use the fiberwise product-measure theorem with velocities first. -/
theorem shear_preserving (t : ℝ) :
    MeasurePreserving (shear (n := n) t) (volume.prod volume) (volume.prod volume) := by
  have : Measure.IsAddRightInvariant (volume : Measure Vec) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have aux : MeasurePreserving (fun p : Phase n => (p.1, p.2 - t • p.1))
      (volume.prod volume) (volume.prod volume) := by
    apply MeasurePreserving.skew_product (g := fun v x : Config n => x - t • v)
      (MeasurePreserving.id volume)
    · exact (continuous_snd.sub (continuous_fst.const_smul t)).measurable
    · exact Filter.Eventually.of_forall fun v => map_sub_right_eq_self volume (t • v)
  exact Measure.measurePreserving_swap.comp (aux.comp Measure.measurePreserving_swap)

theorem shiftedShear_preserving (h : ℝ) (z : Vec) :
    MeasurePreserving (shiftedShear (n := n) h z) volume volume :=
  shear_preserving _

/-- The shift may also be integrated against any s-finite measure (e.g.
a weighted Lebesgue measure). At zero speed Lean sets h / 0 to zero.
Only the comparison estimates below require strictly positive speed. -/
theorem joint_shiftedShear_preserving (h : ℝ) (ν : Measure Vec) [SFinite ν] :
    MeasurePreserving (fun p : Vec × Phase n => (p.1, shiftedShear h p.1 p.2))
      (ν.prod volume) (ν.prod volume) := by
  apply MeasurePreserving.skew_product (g := fun z => shiftedShear (n := n) h z)
    (MeasurePreserving.id ν)
  · have hl : Measurable len := by
      unfold len dot
      exact ((continuous_fst.mul continuous_fst).add
        (continuous_snd.mul continuous_snd)).sqrt.measurable
    have ht : Measurable (fun p : Vec × Phase n => h / len p.1) :=
      measurable_const.div (hl.comp measurable_fst)
    exact (measurable_snd.fst.sub (ht.smul measurable_snd.snd)).prodMk measurable_snd.snd
  · exact Filter.Eventually.of_forall fun z => (shiftedShear_preserving h z).map_eq

theorem angular_shiftedShear (m : Fin n → ℝ) (h : ℝ) (z : Vec) (w : Phase n) :
    angular m (shiftedShear h z w) = angular m w := angular_shear _ _ _

/-- The same change of variables works inside a measurable angular slab,
including an interval translated by fixed internal spins. -/
theorem shiftedShear_on_slab (m : Fin n → ℝ) (h : ℝ) (z : Vec)
    {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurePreserving (shiftedShear h z)
      (volume.restrict (angular m ⁻¹' I)) (volume.restrict (angular m ⁻¹' I)) := by
  have hm : Measurable (angular m) := by
    unfold angular wedge
    fun_prop
  have hinv : shiftedShear h z ⁻¹' (angular m ⁻¹' I) = angular m ⁻¹' I := by
    ext w
    simp only [Set.mem_preimage, angular_shiftedShear]
  have hp := (shiftedShear_preserving h z).restrict_preimage (hm hI)
  rwa [hinv] at hp

/-! ## Wide-split comparison -/

theorem len_sub_smul_sq (y z : Vec) (t : ℝ) :
    len (y - t • z) ^ 2 = len y ^ 2 - 2 * t * dot y z + t ^ 2 * len z ^ 2 := by
  simp only [len_sq, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Exact deficit in the squared estimate. Here and below h and q are
the Euclidean lengths of the displacement and the velocity. -/
theorem error_identity (y z : Vec) {h q : ℝ} (hy : len y = h) (hz : len z = q)
    (hq : 0 < q) :
    len (y - (h / q) • z) ^ 2 * q ^ 2 + 2 * dot y z * (h * q - dot y z) =
      2 * wedge y z ^ 2 := by
  have hw := dot_sq_add_wedge_sq y z
  rw [hy, hz] at hw
  rw [len_sub_smul_sq, hy, hz, show wedge y z ^ 2 = h ^ 2 * q ^ 2 - dot y z ^ 2 by
    linarith only [hw]]
  field_simp
  ring

theorem error_bound (y z : Vec) {h q : ℝ} (hy : len y = h) (hz : len z = q)
    (hq : 0 < q) (hout : 0 ≤ dot y z) :
    len (y - (h / q) • z) ≤ Real.sqrt 2 * |wedge y z| / q := by
  have hd := dot_le y z
  rw [hy, hz] at hd
  apply (le_div_iff₀ hq).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
  linarith only [error_identity y z hy hz hq, mul_nonneg hout (sub_nonneg.mpr hd)]

/-- u is the unsplit relative velocity and x the wide, unsheared edge.
The sibling coefficient c is signed. -/
theorem edge_error (x u y z : Vec) (t c : ℝ) :
    (x + c • y) - ((x - t • u) + t • (u + c • z)) = c • (y - t • z) := by
  rw [smul_add, ← add_assoc, sub_add_cancel, add_sub_add_left_eq_sub, smul_sub, smul_comm t c]

theorem edge_error_bound (x u y z : Vec) (c : ℝ) {h q : ℝ} (hy : len y = h)
    (hz : len z = q) (hq : 0 < q) (hout : 0 ≤ dot y z) :
    len ((x + c • y) - ((x - (h / q) • u) + (h / q) • (u + c • z))) ≤
      |c| * (Real.sqrt 2 * |wedge y z| / q) := by
  rw [edge_error, len_smul]
  exact mul_le_mul_of_nonneg_left (error_bound y z hy hz hq hout) (abs_nonneg c)

/-- Consequence of the spin bound in (5), with all constants explicit. -/
theorem edge_error_of_spin (x u y z : Vec) (c : ℝ) {h q μ K M F : ℝ}
    (hy : len y = h) (hz : len z = q) (hq : 0 < q) (hout : 0 ≤ dot y z)
    (hμ : 0 < μ) (hspin : |μ * wedge y z| ≤ K * M * F) :
    len ((x + c • y) - ((x - (h / q) • u) + (h / q) • (u + c • z))) ≤
      (|c| * Real.sqrt 2 * K / μ) * (M * F / q) := by
  rw [abs_mul, abs_of_pos hμ] at hspin
  have hwed : |wedge y z| ≤ K * M * F / μ := (le_div_iff₀' hμ).mpr hspin
  refine (edge_error_bound x u y z c hy hz hq hout).trans ?_
  calc
    _ ≤ |c| * (Real.sqrt 2 * (K * M * F / μ) / q) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwed (Real.sqrt_nonneg _)) hq.le) (abs_nonneg _)
    _ = _ := by ring

/-- Under the shifted distance test in (2), the relative error factor
has an explicit 1/A. The spin estimate (5) is an input. -/
theorem edge_error_of_test (x u y z : Vec) (c : ℝ) {h q μ K M F A d : ℝ}
    (hy : len y = h) (hz : len z = q) (hq : 0 < q) (hout : 0 ≤ dot y z)
    (hμ : 0 < μ) (hK : 0 ≤ K) (hspin : |μ * wedge y z| ≤ K * M * F)
    (hA : 0 < A) (htest : A * F * M / q < d) :
    len ((x + c • y) - ((x - (h / q) • u) + (h / q) • (u + c • z))) ≤
      (|c| * Real.sqrt 2 * K / μ / A) * d := by
  refine (edge_error_of_spin x u y z c hy hz hq hout hμ hspin).trans ?_
  calc
    _ = (|c| * Real.sqrt 2 * K / μ / A) * (A * F * M / q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htest.le (by positivity)

/-- The outgoing sibling line has length comparable to h + s q. -/
theorem sibling_bounds (y z : Vec) {s : ℝ} (hs : 0 ≤ s) (hout : 0 ≤ dot y z) :
    len y + s * len z ≤ Real.sqrt 2 * len (y + s • z) ∧
    len (y + s • z) ≤ len y + s * len z := by
  have e := len_sub_smul_sq y z (-s)
  rw [neg_smul, sub_neg_eq_add] at e
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), e]
    nlinarith only [mul_nonneg hs hout, sq_nonneg (len y - s * len z)]
  · apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (mul_nonneg hs (len_nonneg _)))
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left (dot_le y z) hs]

/-! ## Appendix B. Edges directed from a common vertex of mass a

Write x, y for the edges to the vertices of masses b, c and u, v for
the corresponding velocities. Reversing either orientation changes
both its position and its velocity by the same sign.
-/

theorem triangle_edge (p : Config n) (i j k : Fin n) :
    edge p i j - edge p k j = edge p i k := by
  exact sub_sub_sub_cancel_right _ _ _

theorem triangle_wedge (x y u v : Vec) :
    wedge (x - y) (u - v) = wedge x u - wedge x v - wedge y u + wedge y v := by
  simp only [wedge, Prod.fst_sub, Prod.snd_sub]
  ring

def diagCoeff (a b c : ℝ) : ℝ := b * (a + c) / (a + b + c)
def crossCoeff (a b c : ℝ) : ℝ := -(b * c) / (a + b + c)

def edgeAngular (a b c : ℝ) (x y u v : Vec) : ℝ :=
  diagCoeff a b c * wedge x u + crossCoeff a b c * (wedge x v + wedge y u) +
    diagCoeff a c b * wedge y v

theorem crossCoeff_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    crossCoeff a b c < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb hc)) (by positivity)

/-- Positivity of the coefficient form on real edge coordinates. -/
theorem coeff_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r s : ℝ) (hrs : r ≠ 0 ∨ s ≠ 0) :
    0 < diagCoeff a b c * r ^ 2 + 2 * crossCoeff a b c * r * s +
      diagCoeff a c b * s ^ 2 := by
  have hm : 0 < a + b + c := by positivity
  unfold diagCoeff crossCoeff
  rw [show a + c + b = a + b + c by ring]
  have h : 0 < a * b * r ^ 2 + a * c * s ^ 2 + b * c * (r - s) ^ 2 := by
    rcases hrs with hr | hs <;> positivity
  field_simp
  linarith only [h]

/-- Pairwise formula for total angular momentum less the center-of-mass
contribution, multiplied by the total mass. -/
theorem pairwise_angular (a b c : ℝ) (p₀ p₁ p₂ v₀ v₁ v₂ : Vec) :
    (a + b + c) * (a * wedge p₀ v₀ + b * wedge p₁ v₁ + c * wedge p₂ v₂) -
      wedge (a • p₀ + b • p₁ + c • p₂) (a • v₀ + b • v₁ + c • v₂) =
    a * b * wedge (p₁ - p₀) (v₁ - v₀) + a * c * wedge (p₂ - p₀) (v₂ - v₀) +
      b * c * wedge (p₁ - p₂) (v₁ - v₂) := by
  simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem edgeAngular_pairwise (a b c : ℝ) (x y u v : Vec) :
    edgeAngular a b c x y u v =
      (a * b * wedge x u + a * c * wedge y v + b * c * wedge (x - y) (u - v)) /
        (a + b + c) := by
  unfold edgeAngular diagCoeff crossCoeff
  rw [triangle_wedge, show a + c + b = a + b + c by ring]
  ring

theorem centered_angular (a b c : ℝ) (hm : a + b + c ≠ 0) (p₀ p₁ p₂ v₀ v₁ v₂ : Vec) :
    a * wedge p₀ v₀ + b * wedge p₁ v₁ + c * wedge p₂ v₂ -
      wedge (a • p₀ + b • p₁ + c • p₂) (a • v₀ + b • v₁ + c • v₂) / (a + b + c) =
    edgeAngular a b c (p₁ - p₀) (p₂ - p₀) (v₁ - v₀) (v₂ - v₀) := by
  rw [edgeAngular_pairwise, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    ← pairwise_angular, sub_div, mul_div_cancel_left₀ _ hm]

theorem edgeAngular_shear (a b c t : ℝ) (x y u v : Vec) :
    edgeAngular a b c (x - t • u) (y - t • v) u v = edgeAngular a b c x y u v := by
  rw [edgeAngular_pairwise, edgeAngular_pairwise, wedge_shear, wedge_shear,
    sub_sub_sub_comm x _ y _, ← smul_sub, wedge_shear]

/-- Scalar entries of the product of the coefficient form and the Gram
form of the two difference functionals in mass coordinates. -/
theorem coeff_inverse {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    diagCoeff a b c * (1 / a + 1 / b) + crossCoeff a b c * (1 / a) = 1 ∧
    diagCoeff a b c * (1 / a) + crossCoeff a b c * (1 / a + 1 / c) = 0 ∧
    crossCoeff a b c * (1 / a + 1 / b) + diagCoeff a c b * (1 / a) = 0 ∧
    crossCoeff a b c * (1 / a) + diagCoeff a c b * (1 / a + 1 / c) = 1 := by
  have hm : 0 < a + b + c := by positivity
  unfold diagCoeff crossCoeff
  rw [show a + c + b = a + b + c by ring]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Change each velocity along its own position. Taking r and s to be
the scalar changes divided by the respective lengths gives the two
longitudinal coefficients in the elimination step of Appendix B. -/
theorem edgeAngular_longitudinal (a b c r s : ℝ) (x y u v : Vec) :
    edgeAngular a b c x y (u + r • x) (v + s • y) =
      edgeAngular a b c x y u v + crossCoeff a b c * (s - r) * wedge x y := by
  simp only [edgeAngular, wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

end

end Planar.Shear
