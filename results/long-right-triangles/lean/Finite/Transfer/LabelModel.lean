import Finite.Transfer.Spectral.Ergodicity
import Graham

/-! Appendices D–E.
Constructs the compact avoiding shift space on `E = Graham.Height.plane H`,
an `E`-translation and `K`-rotation invariant probability measure on it,
the continuous-vector projections `P_vec`, and pairwise orthogonality of
the residuals `W_vec` via Part III (`residual_fourier`). -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Graham.Transfer.LabelModel
open OAI OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors

variable [HeightParam]

/-- The real height `H` viewed in `F`. -/
def hF : F := ⟨HeightParam.val, Graham.Height.height HeightParam.val⟩

/-- The vertical height vector `i * H` in `E`. -/
def zH : E := imagUnit * ofF hF

@[simp] lemma coe_zH : (zH : ℂ) = Complex.I * (HeightParam.val : ℂ) := rfl

lemma zH_ne_zero (hh : 0 < HeightParam.val) : zH ≠ 0 := by
  intro h
  have hc : (zH : ℂ) = 0 := congrArg Subtype.val h
  rw [coe_zH] at hc
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') hc

lemma zH_ne_one : zH ≠ 1 := by
  intro h
  have hre := congrArg (fun x : E => (x : ℂ).re) h
  simp [coe_zH] at hre

lemma neg_zH_ne_zero (hh : 0 < HeightParam.val) : -zH ≠ 0 :=
  neg_ne_zero.mpr (zH_ne_zero hh)

lemma neg_zH_ne_one : -zH ≠ 1 := by
  intro h
  have hre := congrArg (fun x : E => (x : ℂ).re) h
  simp [coe_zH] at hre

/-- Avoidance of monochromatic `(1, H, √(1+H²))` right triangles (both orientations) on `E`. -/
def AvoidsOnE (ω : E → Fin 3) : Prop :=
  ∀ (x : E) (t : K) (w : E), (w = zH ∨ w = -zH) →
    ω x = ω (x + kCoeff t) → ω x ≠ ω (x + w * kCoeff t)

/-- The compact subspace of triangle-avoiding 3-colourings of `E`. -/
abbrev AvoidSpace := {ω : E → Fin 3 // AvoidsOnE ω}

lemma closed_avoids : IsClosed {ω : E → Fin 3 | AvoidsOnE ω} := by
  unfold AvoidsOnE
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun w =>
    isClosed_iInter fun _ => ?_
  have hc : Continuous (fun ω : E → Fin 3 => (ω x, ω (x + kCoeff t), ω (x + w * kCoeff t))) :=
    (continuous_apply x).prodMk ((continuous_apply _).prodMk (continuous_apply _))
  exact (isClosed_discrete {p : Fin 3 × Fin 3 × Fin 3 | p.1 = p.2.1 → p.1 ≠ p.2.2}).preimage hc

instance : CompactSpace AvoidSpace :=
  isCompact_iff_compactSpace.mp closed_avoids.isCompact

instance : PolishSpace AvoidSpace := by
  have : Countable E := E_countable
  have : PolishSpace (E → Fin 3) := ⟨⟩
  exact closed_avoids.polishSpace

instance : MeasurableSpace AvoidSpace := borel AvoidSpace
instance : BorelSpace AvoidSpace := ⟨rfl⟩
instance : StandardBorelSpace AvoidSpace := inferInstance

/-- Restrict an avoiding colouring of `Plane ℝ` to a point in `AvoidSpace`. -/
def ofColouring {c : Graham.Colouring ℝ} (hc : Graham.avoids HeightParam.val c) : AvoidSpace :=
  ⟨fun x => c ((x : ℂ).re, (x : ℂ).im), by
    intro x t w hw h1 h2
    have ht_norm : (kCoeff t : ℂ).re * (kCoeff t : ℂ).re +
        (kCoeff t : ℂ).im * (kCoeff t : ℂ).im = 1 := by
      have hsq := Complex.sq_norm (t.val : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hsq
      exact hsq.symm
    have h1' : c ((x : ℂ).re, (x : ℂ).im) =
        c ((x : ℂ).re + (kCoeff t : ℂ).re, (x : ℂ).im + (kCoeff t : ℂ).im) := by
      simpa using h1
    rcases hw with rfl | rfl
    · apply hc ((x : ℂ).re, (x : ℂ).im) (kCoeff t : ℂ).re (kCoeff t : ℂ).im
        HeightParam.val ht_norm (.inl rfl) h1'
      convert h2 using 2
      apply Prod.ext
      · change (x : ℂ).re - HeightParam.val * (kCoeff t : ℂ).im =
          ((x : ℂ) + (zH : ℂ) * (kCoeff t : ℂ)).re
        simp [coe_zH]; ring
      · change (x : ℂ).im + HeightParam.val * (kCoeff t : ℂ).re =
          ((x : ℂ) + (zH : ℂ) * (kCoeff t : ℂ)).im
        simp [coe_zH]
    · apply hc ((x : ℂ).re, (x : ℂ).im) (kCoeff t : ℂ).re (kCoeff t : ℂ).im
        (-HeightParam.val) ht_norm (.inr rfl) h1'
      convert h2 using 2
      apply Prod.ext
      · change (x : ℂ).re - -HeightParam.val * (kCoeff t : ℂ).im =
          ((x : ℂ) + (-(zH : ℂ)) * (kCoeff t : ℂ)).re
        simp [coe_zH]
      · change (x : ℂ).im + -HeightParam.val * (kCoeff t : ℂ).re =
          ((x : ℂ) + (-(zH : ℂ)) * (kCoeff t : ℂ)).im
        simp [coe_zH]⟩

def trans (a : E) (ω : AvoidSpace) : AvoidSpace :=
  ⟨fun x => ω.val (x + a), by
    intro x t w hw h1
    have h1' : ω.val (x + a) = ω.val ((x + a) + kCoeff t) := by
      rwa [show (x + a) + kCoeff t = x + kCoeff t + a by ring]
    have hne := ω.property (x + a) t w hw h1'
    rwa [show (x + a) + w * kCoeff t = x + w * kCoeff t + a by ring] at hne⟩

def rotate (b : K) (ω : AvoidSpace) : AvoidSpace :=
  ⟨fun x => ω.val (kCoeff b * x), by
    intro x t w hw h1
    have h1' : ω.val (kCoeff b * x) = ω.val (kCoeff b * x + kCoeff (b * t)) := by
      rwa [show kCoeff b * x + kCoeff (b * t) = kCoeff b * (x + kCoeff t) by rw [kCoeff_mul]; ring]
    have hne := ω.property (kCoeff b * x) (b * t) w hw h1'
    rwa [show kCoeff b * x + w * kCoeff (b * t) = kCoeff b * (x + w * kCoeff t) by
      rw [kCoeff_mul]; ring] at hne⟩

@[simp] lemma trans_apply (a : E) (ω : AvoidSpace) (x : E) :
    (trans a ω).val x = ω.val (x + a) := rfl

@[simp] lemma rotate_apply (b : K) (ω : AvoidSpace) (x : E) :
    (rotate b ω).val x = ω.val (kCoeff b * x) := rfl

lemma trans_continuous (a : E) : Continuous (trans a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun x => (continuous_apply (x + a)).comp continuous_subtype_val

lemma rotate_continuous (b : K) : Continuous (rotate b) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun x => (continuous_apply (kCoeff b * x)).comp continuous_subtype_val

@[simp] lemma trans_zero (ω : AvoidSpace) : trans 0 ω = ω := by
  apply Subtype.ext; funext x; simp

lemma trans_add (a b : E) (ω : AvoidSpace) : trans a (trans b ω) = trans (a + b) ω := by
  apply Subtype.ext; funext x; simp [add_assoc]

@[simp] lemma rotate_one (ω : AvoidSpace) : rotate 1 ω = ω := by
  apply Subtype.ext; funext x; simp

lemma rotate_mul (a b : K) (ω : AvoidSpace) : rotate a (rotate b ω) = rotate (a * b) ω := by
  apply Subtype.ext; funext x
  change ω.val (kCoeff b * (kCoeff a * x)) = ω.val (kCoeff (a * b) * x)
  rw [kCoeff_mul]; ring_nf

lemma covariance (a : E) (b : K) (ω : AvoidSpace) :
    trans a (rotate b ω) = rotate b (trans (kCoeff b * a) ω) := by
  apply Subtype.ext; funext x
  simp only [trans_apply, rotate_apply, mul_add]

def transHomeo (a : E) : AvoidSpace ≃ₜ AvoidSpace where
  toFun := trans a
  invFun := trans (-a)
  left_inv ω := by rw [trans_add, neg_add_cancel, trans_zero]
  right_inv ω := by rw [trans_add, add_neg_cancel, trans_zero]
  continuous_toFun := trans_continuous a
  continuous_invFun := trans_continuous (-a)

def rotateHomeo (b : K) : AvoidSpace ≃ₜ AvoidSpace where
  toFun := rotate b
  invFun := rotate b⁻¹
  left_inv ω := by rw [rotate_mul, inv_mul_cancel, rotate_one]
  right_inv ω := by rw [rotate_mul, mul_inv_cancel, rotate_one]
  continuous_toFun := rotate_continuous b
  continuous_invFun := rotate_continuous b⁻¹

abbrev Trans := Additive DiscreteE
def tr (a : Trans) : AvoidSpace → AvoidSpace := trans (Multiplicative.toAdd (Additive.toMul a))
def ro (b : Rot) : AvoidSpace → AvoidSpace := rotate (rotMul b)

/-- The `E`-translation and `K`-rotation invariant probability measure on `AvoidSpace`. -/
def avoidMeasure (ω₀ : AvoidSpace) : Measure AvoidSpace :=
  StationaryMean.measure tr ro ω₀

instance (ω₀ : AvoidSpace) : IsProbabilityMeasure (avoidMeasure ω₀) :=
  inferInstanceAs (IsProbabilityMeasure (StationaryMean.measure tr ro ω₀))

lemma trans_preserving (ω₀ : AvoidSpace) (a : E) :
    MeasurePreserving (trans a) (avoidMeasure ω₀) (avoidMeasure ω₀) := by
  apply StationaryMean.preserving_of_average tr ro ω₀ (transHomeo a)
  intro f
  apply StationaryMean.average_translation tr ro ω₀
    (fun _ _ x => trans_add _ _ x)
    (fun b a => Additive.ofMul (Multiplicative.ofAdd (kCoeff (rotMul b) * Multiplicative.toAdd (Additive.toMul a))))
    (fun _ _ x => covariance _ _ x)
    (Additive.ofMul (Multiplicative.ofAdd a)) f (trans_continuous a)

lemma rotate_preserving (ω₀ : AvoidSpace) (b : K) :
    MeasurePreserving (rotate b) (avoidMeasure ω₀) (avoidMeasure ω₀) := by
  apply StationaryMean.preserving_of_average tr ro ω₀ (rotateHomeo b)
  intro f
  exact StationaryMean.average_rotation tr ro ω₀
    (fun _ _ x => rotate_mul _ _ x) (mulRot b) f (rotate_continuous b)

/-! ### Koopman representation and continuous projections -/

variable (ω₀ : AvoidSpace)

abbrev Hilbert := Lp ℂ 2 (avoidMeasure ω₀)

def translation (a : E) : unitary (Hilbert ω₀ →L[ℂ] Hilbert ω₀) :=
  Koopman.unitary (avoidMeasure ω₀) (transHomeo a).toMeasurableEquiv (trans_preserving ω₀ a)

def rotation (b : K) : unitary (Hilbert ω₀ →L[ℂ] Hilbert ω₀) :=
  Koopman.unitary (avoidMeasure ω₀) (rotateHomeo b).toMeasurableEquiv (rotate_preserving ω₀ b)

lemma translation_apply (a : E) (v : Hilbert ω₀) :
    (translation ω₀ a : Hilbert ω₀ →L[ℂ] Hilbert ω₀) v =
      Lp.compMeasurePreserving (trans a) (trans_preserving ω₀ a) v := rfl

lemma rotation_apply (b : K) (v : Hilbert ω₀) :
    (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) v =
      Lp.compMeasurePreserving (rotate b) (rotate_preserving ω₀ b) v := rfl

def representation : DiscreteE →* unitary (Hilbert ω₀ →L[ℂ] Hilbert ω₀) where
  toFun a := translation ω₀ (Multiplicative.toAdd a)
  map_one' := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    change Lp.compMeasurePreserving (trans 0) (trans_preserving ω₀ 0) v = v
    have he : trans (0 : E) = id := funext trans_zero
    simp only [he, Lp.compMeasurePreserving_id_apply]
  map_mul' a b := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    change Lp.compMeasurePreserving (trans (Multiplicative.toAdd a + Multiplicative.toAdd b)) _ v =
      Lp.compMeasurePreserving (trans (Multiplicative.toAdd a)) _
        (Lp.compMeasurePreserving (trans (Multiplicative.toAdd b)) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2; funext x
    exact (congrArg (fun c => trans c x) (add_comm _ _)).trans (trans_add _ _ x).symm

lemma op_apply (a : E) (v : Hilbert ω₀) :
    op (representation ω₀) a v =
      Lp.compMeasurePreserving (trans a) (trans_preserving ω₀ a) v := rfl

lemma rotation_covariance (b : K) (a : E) (v : Hilbert ω₀) :
    (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) (op (representation ω₀) a v) =
      op (representation ω₀) (kCoeff b * a)
        ((rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) v) := by
  simp only [rotation_apply, op_apply, ← Lp.compMeasurePreserving_comp_apply]
  congr 2; funext x; exact covariance a b x

def colorValue (i : Fin 3) (η : AvoidSpace) : ℂ := if η.val 0 = i then 1 else 0

lemma color_memLp (i : Fin 3) : MemLp (colorValue i) 2 (avoidMeasure ω₀) := by
  refine MemLp.of_bound ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_singleton i).preimage
      (((continuous_apply (0 : E)).comp continuous_subtype_val).measurable)
  · exact .of_forall fun η => by dsimp [colorValue]; split_ifs <;> simp

abbrev colorVector (i : Fin 3) : Hilbert ω₀ := (color_memLp ω₀ i).toLp (colorValue i)

lemma color_ae (i : Fin 3) : colorVector ω₀ i =ᵐ[avoidMeasure ω₀] colorValue i :=
  (color_memLp ω₀ i).coeFn_toLp

lemma color_rotation_fixed (i : Fin 3) (b : K) :
    (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) (colorVector ω₀ i) = colorVector ω₀ i := by
  rw [rotation_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (colorVector ω₀ i) (rotate_preserving ω₀ b),
    (rotate_preserving ω₀ b).quasiMeasurePreserving.ae (color_ae ω₀ i),
    color_ae ω₀ i] with η h1 h2 h3
  simp only [Function.comp_apply, h1, h2, h3, colorValue, rotate_apply, mul_zero]

instance continuous_complete : CompleteSpace (space (A := E) (representation ω₀)) :=
  (isClosed_space (A := E) (representation ω₀)).completeSpace_coe

/-- Orthogonal projection of the colour-`i` indicator onto the continuous-orbit subspace. -/
def projected (i : Fin 3) : Hilbert ω₀ :=
  (space (A := E) (representation ω₀)).starProjection (colorVector ω₀ i)

lemma projected_continuous (i : Fin 3) :
    projected ω₀ i ∈ space (A := E) (representation ω₀) :=
  (space (A := E) (representation ω₀)).starProjection_apply_mem _

lemma projected_range (i : Fin 3) : ∀ᵐ η ∂avoidMeasure ω₀,
    ((projected ω₀ i) η).im = 0 ∧ 0 ≤ ((projected ω₀ i) η).re ∧ ((projected ω₀ i) η).re ≤ 1 := by
  apply projection_range (avoidMeasure ω₀) (representation ω₀) trans (trans_preserving ω₀) (op_apply ω₀)
  filter_upwards [color_ae ω₀ i] with η h
  rw [h]; dsimp [colorValue]; split_ifs <;> norm_num

lemma projected_rotation_fixed (i : Fin 3) (b : K) :
    (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) (projected ω₀ i) = projected ω₀ i :=
  projection_covariance_fixed (representation ω₀) (rotation ω₀ b)
    (Homeomorph.mulLeft₀ (kCoeff b) (kCoeff_ne_zero b)) (mul_zero _)
    (rotation_covariance ω₀ b) _ (color_rotation_fixed ω₀ i b)

def oneVector : Hilbert ω₀ := (memLp_const (1 : ℂ)).toLp (fun _ : AvoidSpace => (1 : ℂ))

lemma one_ae : oneVector ω₀ =ᵐ[avoidMeasure ω₀] fun _ => (1 : ℂ) := MemLp.coeFn_toLp _

lemma one_fixed (a : E) : op (representation ω₀) a (oneVector ω₀) = oneVector ω₀ := by
  rw [op_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (oneVector ω₀) (trans_preserving ω₀ a),
    (trans_preserving ω₀ a).quasiMeasurePreserving.ae (one_ae ω₀), one_ae ω₀] with η h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

lemma one_continuous : oneVector ω₀ ∈ space (A := E) (representation ω₀) := by
  change Tendsto (fun a : E => op (representation ω₀) a (oneVector ω₀)) (𝓝 0) (𝓝 (oneVector ω₀))
  simpa only [one_fixed] using tendsto_const_nhds

lemma color_sum : ∑ i : Fin 3, colorVector ω₀ i = oneVector ω₀ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (colorVector ω₀),
    ae_all_iff.mpr (color_ae ω₀), one_ae ω₀] with η h1 h2 h3
  rw [h1, h3]
  simp_rw [h2, colorValue]
  simp

lemma projected_sum : ∑ i : Fin 3, projected ω₀ i = oneVector ω₀ := by
  change ∑ i : Fin 3, (space (A := E) (representation ω₀)).starProjection (colorVector ω₀ i) = _
  rw [← map_sum, color_sum]
  exact (space (A := E) (representation ω₀)).starProjection_eq_self_iff.mpr (one_continuous ω₀)

/-- Indicator of colour `i` at site `x ∈ E`. -/
def I_vec (x : E) (i : Fin 3) : Hilbert ω₀ := op (representation ω₀) x (colorVector ω₀ i)

/-- Local frequency (projected indicator) of colour `i` at site `x ∈ E`. -/
def P_vec (x : E) (i : Fin 3) : Hilbert ω₀ := op (representation ω₀) x (projected ω₀ i)

/-- Residual `I_x - P_x` of colour `i` at site `x ∈ E`. -/
def W_vec (x : E) (i : Fin 3) : Hilbert ω₀ := I_vec ω₀ x i - P_vec ω₀ x i

lemma I_vec_ae (x : E) (i : Fin 3) :
    I_vec ω₀ x i =ᵐ[avoidMeasure ω₀] fun η => if η.val x = i then (1 : ℂ) else 0 := by
  rw [I_vec, op_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving (colorVector ω₀ i) (trans_preserving ω₀ x),
    (trans_preserving ω₀ x).quasiMeasurePreserving.ae (color_ae ω₀ i)] with η h1 h2
  simp only [Function.comp_apply, h1, h2, colorValue, trans_apply, zero_add]

lemma P_vec_continuous (i : Fin 3) : Continuous (fun x : E => P_vec ω₀ x i) :=
  orbit_continuous (representation ω₀) (projected_continuous ω₀ i)

lemma P_vec_range (x : E) (i : Fin 3) : ∀ᵐ η ∂avoidMeasure ω₀,
    ((P_vec ω₀ x i) η).im = 0 ∧ 0 ≤ ((P_vec ω₀ x i) η).re ∧ ((P_vec ω₀ x i) η).re ≤ 1 := by
  rw [P_vec, op_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving (projected ω₀ i) (trans_preserving ω₀ x),
    (trans_preserving ω₀ x).quasiMeasurePreserving.ae (projected_range ω₀ i)] with η h1 h2
  simpa only [Function.comp_apply, h1] using h2

lemma P_vec_sum (x : E) : ∑ i : Fin 3, P_vec ω₀ x i = oneVector ω₀ := by
  simp only [P_vec, ← map_sum, projected_sum, one_fixed]

lemma P_vec_trans (a x : E) (i : Fin 3) :
    op (representation ω₀) a (P_vec ω₀ x i) = P_vec ω₀ (x + a) i := by
  simp only [P_vec, ← op_add (A := E) (representation ω₀), add_comm]

lemma P_vec_rotate (b : K) (x : E) (i : Fin 3) :
    (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) (P_vec ω₀ x i) = P_vec ω₀ (kCoeff b * x) i := by
  rw [P_vec, P_vec, rotation_covariance, projected_rotation_fixed]

lemma W_vec_eq_op (x : E) (i : Fin 3) :
    W_vec ω₀ x i = op (representation ω₀) x (colorVector ω₀ i - projected ω₀ i) := by
  rw [W_vec, I_vec, P_vec, map_sub]

lemma W_vec_norm_eq (x : E) (i : Fin 3) :
    ‖W_vec ω₀ x i‖ = ‖colorVector ω₀ i - projected ω₀ i‖ := by
  rw [W_vec_eq_op, norm_op (A := E) (representation ω₀)]

/-- Key spectral consequence of Part III: residuals at distinct sites in `E` are orthogonal. -/
theorem W_vec_orthogonal (i : Fin 3) {x y : E} (hxy : x ≠ y) :
    ⟪W_vec ω₀ x i, W_vec ω₀ y i⟫_ℂ = 0 := by
  let r := colorVector ω₀ i - projected ω₀ i
  have hr_orth : r ∈ (space (A := E) (representation ω₀))ᗮ :=
    (space (A := E) (representation ω₀)).sub_starProjection_mem_orthogonal (colorVector ω₀ i)
  have hr_fix : ∀ b : K, (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) r = r := fun b => by
    simp only [r, map_sub, color_rotation_fixed, projected_rotation_fixed]
  have hres := residual_fourier (representation ω₀) (rotation ω₀) (rotation_covariance ω₀)
    r hr_orth hr_fix (y - x) (sub_ne_zero.mpr hxy.symm)
  rw [W_vec_eq_op, W_vec_eq_op]
  have hy : y = x + (y - x) := by abel
  conv_lhs => rw [hy, op_add (A := E) (representation ω₀)]
  exact (Unitary.inner_map_map (representation ω₀ (Multiplicative.ofAdd x)) r
    (op (representation ω₀) (y - x) r)).trans hres

/-! ### Measurable array of local probabilities -/

/-- The measurable map sending an avoiding colouring to its array of local probabilities on `E`. -/
def pMap (η : AvoidSpace) (x : E) (i : Fin 3) : ℝ :=
  (P_vec ω₀ x i η).re

lemma measurable_pMap_apply (x : E) (i : Fin 3) : Measurable (fun η => pMap ω₀ η x i) :=
  Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable (P_vec ω₀ x i)).measurable

lemma measurable_pMap_site (x : E) : Measurable (fun η => pMap ω₀ η x) :=
  measurable_pi_iff.mpr fun i => measurable_pMap_apply ω₀ x i

lemma measurable_pMap : Measurable (pMap ω₀) :=
  measurable_pi_iff.mpr fun x => measurable_pMap_site ω₀ x

lemma pMap_ae_P_vec (x : E) (i : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀, ((pMap ω₀ η x i : ℝ) : ℂ) = P_vec ω₀ x i η := by
  filter_upwards [P_vec_range ω₀ x i] with η hη
  apply Complex.ext
  · simp [pMap]
  · simp [hη.1]

lemma pMap_ae_range (x : E) : ∀ᵐ η ∂avoidMeasure ω₀,
    (∀ i : Fin 3, 0 ≤ pMap ω₀ η x i ∧ pMap ω₀ η x i ≤ 1) ∧ ∑ i : Fin 3, pMap ω₀ η x i = 1 := by
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => P_vec ω₀ x i)
  rw [P_vec_sum] at hs
  filter_upwards [ae_all_iff.mpr (P_vec_range ω₀ x), hs, one_ae ω₀] with η hr hsum h1
  refine ⟨fun i => ⟨(hr i).2.1, (hr i).2.2⟩, ?_⟩
  have hre := congrArg Complex.re (hsum.symm.trans h1)
  simpa only [pMap, Complex.re_sum, Complex.one_re] using hre

lemma pMap_trans_ae (a x : E) (i : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀, pMap ω₀ (trans a η) x i = pMap ω₀ η (x + a) i := by
  have h := Lp.coeFn_compMeasurePreserving (P_vec ω₀ x i) (trans_preserving ω₀ a)
  have h' : op (representation ω₀) a (P_vec ω₀ x i) = P_vec ω₀ (x + a) i := P_vec_trans ω₀ a x i
  rw [op_apply] at h'
  rw [h'] at h
  filter_upwards [h] with η hη
  exact congrArg Complex.re hη.symm

lemma pMap_rotate_ae (b : K) (x : E) (i : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀, pMap ω₀ (rotate b η) x i = pMap ω₀ η (kCoeff b * x) i := by
  have h := Lp.coeFn_compMeasurePreserving (P_vec ω₀ x i) (rotate_preserving ω₀ b)
  have h' : (rotation ω₀ b : Hilbert ω₀ →L[ℂ] Hilbert ω₀) (P_vec ω₀ x i) =
      P_vec ω₀ (kCoeff b * x) i := P_vec_rotate ω₀ b x i
  rw [rotation_apply] at h'
  rw [h'] at h
  filter_upwards [h] with η hη
  exact congrArg Complex.re hη.symm

lemma pMap_one_site_law (x : E) :
    (avoidMeasure ω₀).map (fun η => pMap ω₀ η x) =
      (avoidMeasure ω₀).map (fun η => pMap ω₀ η 0) := by
  have hae : (fun η => pMap ω₀ (trans x η) 0) =ᵐ[avoidMeasure ω₀] (fun η => pMap ω₀ η x) := by
    filter_upwards [ae_all_iff.mpr fun i => pMap_trans_ae ω₀ x 0 i] with η hη
    funext i
    simpa only [zero_add] using hη i
  rw [← Measure.map_congr hae]
  change (avoidMeasure ω₀).map ((fun η => pMap ω₀ η 0) ∘ trans x) = _
  rw [← Measure.map_map (measurable_pMap_site ω₀ 0) (trans_continuous x).measurable,
    (trans_preserving ω₀ x).map_eq]

#print axioms W_vec_orthogonal
#print axioms pMap_one_site_law

end Graham.Transfer.LabelModel
