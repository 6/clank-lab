import Finite.Transfer.LabelModel
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Appendices D–E.
Proves conditional pair independence given the local probability array `pMap`
by rotating around a fixed site `x` along rational-coordinate unit vectors
tending to `1`, and disintegrating via `ProbabilityTheory.condDistrib`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Graham.Transfer.Frequencies
open OAI OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
open Graham.Transfer.LabelModel

section Bessel

/-- Bessel-type weak convergence to zero for bounded pairwise orthogonal sequences. -/
lemma bessel_inner_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : ℕ → H) (C : ℝ) (_hC : 0 ≤ C)
    (horth : ∀ m n, m ≠ n → ⟪w m, w n⟫_ℂ = 0)
    (hnorm : ∀ n, ‖w n‖ ≤ C) (v : H) :
    Tendsto (fun n => ⟪v, w n⟫_ℂ) atTop (𝓝 0) := by
  have hsum : ∀ s : Finset ℕ, ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    intro s
    let a : ℕ → ℂ := fun n => ⟪w n, v⟫_ℂ
    let t : H := ∑ n ∈ s, a n • w n
    have ha_norm (n : ℕ) : ‖a n‖ = ‖⟪v, w n⟫_ℂ‖ := by
      dsimp [a]; rw [← inner_conj_symm, Complex.norm_conj]
    have ht_norm : ‖t‖ ^ 2 ≤ C ^ 2 * ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 := by
      have hsq : ‖t‖ ^ 2 = ∑ n ∈ s, ‖a n • w n‖ ^ 2 := by
        dsimp [t]
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s' hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          have hor : ⟪a k • w k, ∑ n ∈ s', a n • w n⟫_ℂ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun n hn => ?_
            rw [inner_smul_left, inner_smul_right, horth k n (fun h => hk (h ▸ hn)),
              mul_zero, mul_zero]
          have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a k • w k)
            (∑ n ∈ s', a n • w n) hor
          rw [← pow_two, ← pow_two, ← pow_two] at hadd
          rw [hadd, ih]
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [norm_smul, mul_pow, ha_norm, mul_comm (C ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm n) 2) (sq_nonneg _)
    have htv : (⟪t, v⟫_ℂ).re = ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 := by
      simp only [t, sum_inner, inner_smul_left, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [a]
      change ((starRingEnd ℂ) (⟪w n, v⟫_ℂ) * ⟪w n, v⟫_ℂ).re = ‖⟪v, w n⟫_ℂ‖ ^ 2
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, ← ha_norm]
    have hcs : (∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2) ^ 2 ≤ ‖t‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 ≤ ‖⟪t, v⟫_ℂ‖ := by
        rw [← htv]; exact Complex.re_le_norm _
      have h2 : ‖⟪t, v⟫_ℂ‖ ≤ ‖t‖ * ‖v‖ := norm_inner_le_norm t v
      have h3 : ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 ≤ ‖t‖ * ‖v‖ := h1.trans h2
      have hnn : 0 ≤ ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [mul_nonneg (norm_nonneg t) (norm_nonneg v)]
    have hbound : (∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2) ^ 2 ≤
        (C ^ 2 * ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2) * ‖v‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right ht_norm (sq_nonneg _))
    by_cases h0 : ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 = 0
    · rw [h0]; positivity
    · have hpos : 0 < ∑ n ∈ s, ‖⟪v, w n⟫_ℂ‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
      nlinarith
  have hs : Summable (fun n => ‖⟪v, w n⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hsum
  have hsq0 : Tendsto (fun n => ‖⟪v, w n⟫_ℂ‖ ^ 2) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun n => ‖⟪v, w n⟫_ℂ‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

end Bessel

section RationalRotations
variable [HeightParam]

/-- Explicit sequence of pairwise distinct rational-coordinate unit vectors in `K` tending to `1`. -/
def ratRotVal (n : ℕ) : ℂ :=
  let q : ℝ := (n : ℝ) + 2
  ⟨(q ^ 2 - 1) / (q ^ 2 + 1), 2 * q / (q ^ 2 + 1)⟩

lemma ratRotVal_mem_E (n : ℕ) : ratRotVal n ∈ E := by
  let q : ℚ := (n : ℚ) + 2
  have hre : (ratRotVal n).re = (((q ^ 2 - 1) / (q ^ 2 + 1) : ℚ) : ℝ) := by
    simp [ratRotVal, q]
  have him : (ratRotVal n).im = ((2 * q / (q ^ 2 + 1) : ℚ) : ℝ) := by
    simp [ratRotVal, q]
  rw [Graham.Height.coordinates]
  rw [hre, him, Complex.ofReal_ratCast, Complex.ofReal_ratCast]
  exact ⟨SubfieldClass.ratCast_mem E _, SubfieldClass.ratCast_mem E _⟩

omit [HeightParam] in
lemma ratRotVal_norm (n : ℕ) : ‖ratRotVal n‖ = 1 := by
  let q : ℝ := (n : ℝ) + 2
  have hd : q ^ 2 + 1 ≠ 0 := by positivity
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : (ratRotVal n).re * (ratRotVal n).re + (ratRotVal n).im * (ratRotVal n).im = 1 := by
    simp only [ratRotVal]
    change ((q ^ 2 - 1) / (q ^ 2 + 1)) * ((q ^ 2 - 1) / (q ^ 2 + 1)) +
      (2 * q / (q ^ 2 + 1)) * (2 * q / (q ^ 2 + 1)) = 1
    field_simp [hd]
    ring
  rw [hsq, Real.sqrt_one]

def ratRot (n : ℕ) : K :=
  ⟨⟨ratRotVal n, mem_sphere_zero_iff_norm.mpr (ratRotVal_norm n)⟩, ratRotVal_mem_E n⟩

@[simp] lemma coe_kCoeff_ratRot (n : ℕ) : (kCoeff (ratRot n) : ℂ) = ratRotVal n := rfl

lemma ratRot_injective : Function.Injective ratRot := by
  intro m n hmn
  have hre := congrArg (fun u : K => (u.val : ℂ).re) hmn
  change (((m : ℝ) + 2) ^ 2 - 1) / (((m : ℝ) + 2) ^ 2 + 1) =
    (((n : ℝ) + 2) ^ 2 - 1) / (((n : ℝ) + 2) ^ 2 + 1) at hre
  have hm : ((m : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
  have hn : ((n : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hm hn] at hre
  have hsq : ((m : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ 2 := by linarith
  have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

lemma ratRot_tendsto : Tendsto (fun n : ℕ => (kCoeff (ratRot n) : ℂ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 2) ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
      (h1.atTop_mul_atTop₀ h1).congr fun n => (pow_two ((n : ℝ) + 2)).symm
    exact hsq.atTop_add tendsto_const_nhds
  have hre : Tendsto (fun n : ℕ => (ratRotVal n).re) atTop (𝓝 1) := by
    have h : (fun n : ℕ => (ratRotVal n).re) =
        fun n : ℕ => 1 - 2 * (((n : ℝ) + 2) ^ 2 + 1)⁻¹ := by
      funext n
      have hd : ((n : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
      simp only [ratRotVal]
      field_simp [hd]
      ring
    rw [h]
    simpa using tendsto_const_nhds.sub (hinv.const_mul 2)
  have him : Tendsto (fun n : ℕ => (ratRotVal n).im) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => 2 * ((n : ℝ) + 2)⁻¹)
    · filter_upwards with n
      have hq : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hd : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 + 1 := by positivity
      change |2 * ((n : ℝ) + 2) / (((n : ℝ) + 2) ^ 2 + 1)| ≤ 2 * ((n : ℝ) + 2)⁻¹
      rw [abs_of_pos (div_pos (by positivity) hd), div_le_iff₀ hd]
      have : 2 * ((n : ℝ) + 2)⁻¹ * (((n : ℝ) + 2) ^ 2 + 1) =
          2 * ((n : ℝ) + 2) + 2 * ((n : ℝ) + 2)⁻¹ := by
        field_simp [hq.ne']
      rw [this]
      have : 0 ≤ 2 * ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    · have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul 2
  have hmk : (fun n => (kCoeff (ratRot n) : ℂ)) =
      fun n => ((ratRotVal n).re : ℂ) + ((ratRotVal n).im : ℂ) * Complex.I := by
    funext n
    simpa only [coe_kCoeff_ratRot] using (Complex.re_add_im (ratRotVal n)).symm
  rw [hmk]
  simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hre).add
    ((Complex.continuous_ofReal.tendsto 0 |>.comp him).mul_const Complex.I)

end RationalRotations

section RotationTest
variable [HeightParam] (ω₀ : AvoidSpace)

/-- Rotation by `u ∈ K` centered at `x ∈ E`. -/
def rotAround (x : E) (u : K) (η : AvoidSpace) : AvoidSpace :=
  trans (-x) (rotate u (trans x η))

@[simp] lemma rotAround_apply (x : E) (u : K) (η : AvoidSpace) (z : E) :
    (rotAround x u η).val z = η.val (x + kCoeff u * (z - x)) := by
  simp only [rotAround, trans_apply, rotate_apply]
  have h : kCoeff u * (z + -x) + x = x + kCoeff u * (z - x) := by ring
  rw [h]

def rotAroundHomeo (x : E) (u : K) : AvoidSpace ≃ₜ AvoidSpace :=
  (transHomeo x).trans ((rotateHomeo u).trans (transHomeo (-x)))

lemma rotAroundHomeo_apply (x : E) (u : K) (η : AvoidSpace) :
    rotAroundHomeo x u η = rotAround x u η := rfl

lemma rotAround_continuous (x : E) (u : K) : Continuous (rotAround x u) :=
  (trans_continuous (-x)).comp ((rotate_continuous u).comp (trans_continuous x))

lemma rotAround_preserving (x : E) (u : K) :
    MeasurePreserving (rotAround x u) (avoidMeasure ω₀) (avoidMeasure ω₀) :=
  (trans_preserving ω₀ (-x)).comp ((rotate_preserving ω₀ u).comp (trans_preserving ω₀ x))

lemma pMap_rotAround_ae (x : E) (u : K) (z : E) (k : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀,
      pMap ω₀ (rotAround x u η) z k = pMap ω₀ η (x + kCoeff u * (z - x)) k := by
  have h1 := ((rotate_preserving ω₀ u).comp (trans_preserving ω₀ x)).quasiMeasurePreserving.ae
    (pMap_trans_ae ω₀ (-x) z k)
  have h2 := (trans_preserving ω₀ x).quasiMeasurePreserving.ae
    (pMap_rotate_ae ω₀ u (z + -x) k)
  have h3 := pMap_trans_ae ω₀ x (kCoeff u * (z + -x)) k
  filter_upwards [h1, h2, h3] with η e1 e2 e3
  change pMap ω₀ (trans (-x) (rotate u (trans x η))) z k = _
  have e1' : pMap ω₀ (trans (-x) (rotate u (trans x η))) z k =
      pMap ω₀ (rotate u (trans x η)) (z + -x) k := e1
  have e2' : pMap ω₀ (rotate u (trans x η)) (z + -x) k =
      pMap ω₀ (trans x η) (kCoeff u * (z + -x)) k := e2
  rw [e1', e2', e3]
  have harg : kCoeff u * (z + -x) + x = x + kCoeff u * (z - x) := by ring
  rw [harg]

lemma W_vec_rotAround_ae (x : E) (u : K) (y : E) (j : Fin 3) :
    ∀ᵐ η ∂avoidMeasure ω₀,
      W_vec ω₀ y j (rotAround x u η) = W_vec ω₀ (x + kCoeff u * (y - x)) j η := by
  have hI : ∀ᵐ η ∂avoidMeasure ω₀,
      I_vec ω₀ y j (rotAround x u η) = I_vec ω₀ (x + kCoeff u * (y - x)) j η := by
    filter_upwards [(rotAround_preserving ω₀ x u).quasiMeasurePreserving.ae (I_vec_ae ω₀ y j),
      I_vec_ae ω₀ (x + kCoeff u * (y - x)) j] with η h1 h2
    rw [h1, h2, rotAround_apply]
  have hP : ∀ᵐ η ∂avoidMeasure ω₀,
      P_vec ω₀ y j (rotAround x u η) = P_vec ω₀ (x + kCoeff u * (y - x)) j η := by
    filter_upwards [(rotAround_preserving ω₀ x u).quasiMeasurePreserving.ae (pMap_ae_P_vec ω₀ y j),
      pMap_ae_P_vec ω₀ (x + kCoeff u * (y - x)) j,
      pMap_rotAround_ae ω₀ x u y j] with η h1 h2 h3
    rw [← h1, ← h2, h3]
  filter_upwards [(rotAround_preserving ω₀ x u).quasiMeasurePreserving.ae
      (Lp.coeFn_sub (I_vec ω₀ y j) (P_vec ω₀ y j)),
    Lp.coeFn_sub (I_vec ω₀ (x + kCoeff u * (y - x)) j) (P_vec ω₀ (x + kCoeff u * (y - x)) j),
    hI, hP] with η hs1 hs2 hi hp
  simp only [W_vec, hs1, hs2, Pi.sub_apply, hi, hp]

set_option maxHeartbeats 800000 in
/-- Core rotation-averaging orthogonality against bounded Lipschitz cylinder functions of `pMap`. -/
lemma integral_W_mul_boundedLip {x y : E} (hxy : x ≠ y) (j : Fin 3)
    (h_val : AvoidSpace → ℂ) (hmh : Measurable h_val) (hbh : ∀ η, ‖h_val η‖ ≤ 1)
    (hinv : ∀ u : K, ∀ᵐ η ∂avoidMeasure ω₀, h_val (rotAround x u η) = h_val η)
    (S : Finset E) (φ : (S → Fin 3 → ℝ) → ℂ) (L M : ℝ) (hL : 0 ≤ L) (_hM : 0 ≤ M)
    (hφm : Measurable φ) (hφb : ∀ v, ‖φ v‖ ≤ M)
    (hφl : ∀ v w, ‖φ v - φ w‖ ≤ L * ∑ z : S, ∑ k : Fin 3, |v z k - w z k|) :
    ∫ η, W_vec ω₀ y j η * (h_val η * φ (fun z : S => pMap ω₀ η z.val)) ∂avoidMeasure ω₀ = 0 := by
  let μ := avoidMeasure ω₀
  let g₀ : AvoidSpace → ℂ := fun η => h_val η * φ (fun z : S => pMap ω₀ η z.val)
  have hgm : Measurable g₀ :=
    hmh.mul (hφm.comp (measurable_pi_iff.mpr fun z => measurable_pMap_site ω₀ z.val))
  have hgb : ∀ η, ‖g₀ η‖ ≤ M := fun η => by
    dsimp [g₀]
    calc
      ‖h_val η * φ _‖ = ‖h_val η‖ * ‖φ _‖ := norm_mul _ _
      _ ≤ 1 * M := mul_le_mul (hbh η) (hφb _) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  let G₀ : Hilbert ω₀ := (MemLp.of_bound hgm.aestronglyMeasurable M (.of_forall hgb)).toLp g₀
  have hG₀_ae : G₀ =ᵐ[μ] g₀ := MemLp.coeFn_toLp _
  let conjG₀ : Hilbert ω₀ :=
    (MemLp.of_bound (Complex.continuous_conj.measurable.comp hgm).aestronglyMeasurable M
      (.of_forall fun η => by simpa using hgb η)).toLp (fun η => conj (g₀ η))
  have hconjG₀_ae : conjG₀ =ᵐ[μ] fun η => conj (g₀ η) := MemLp.coeFn_toLp _
  let yn : ℕ → E := fun n => x + kCoeff (ratRot n) * (y - x)
  have hyn_inj : Function.Injective yn := by
    intro m n hmn
    have hmul : kCoeff (ratRot m) * (y - x) = kCoeff (ratRot n) * (y - x) :=
      add_left_cancel hmn
    have hk : kCoeff (ratRot m) = kCoeff (ratRot n) :=
      mul_right_cancel₀ (sub_ne_zero.mpr hxy.symm) hmul
    apply ratRot_injective
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : E => (z : ℂ)) hk
  have horth : ∀ m n, m ≠ n → ⟪W_vec ω₀ (yn m) j, W_vec ω₀ (yn n) j⟫_ℂ = 0 :=
    fun m n hmn => W_vec_orthogonal ω₀ j (fun h => hmn (hyn_inj h))
  let CW : ℝ := ‖colorVector ω₀ j - projected ω₀ j‖
  have hCW : 0 ≤ CW := norm_nonneg _
  have hwnorm : ∀ n, ‖W_vec ω₀ (yn n) j‖ ≤ CW := fun n => (W_vec_norm_eq ω₀ (yn n) j).le
  have hterm1 : Tendsto (fun n => ⟪conjG₀, W_vec ω₀ (yn n) j⟫_ℂ) atTop (𝓝 0) :=
    bessel_inner_tendsto_zero (fun n => W_vec ω₀ (yn n) j) CW hCW horth hwnorm conjG₀
  have hsite_lim (z : E) (k : Fin 3) :
      Tendsto (fun n => ‖P_vec ω₀ (x + kCoeff (ratRot n) * (z - x)) k - P_vec ω₀ z k‖)
        atTop (𝓝 0) := by
    have hz_tend : Tendsto (fun n : ℕ => x + kCoeff (ratRot n) * (z - x)) atTop (𝓝 z) := by
      rw [tendsto_subtype_rng]
      have h := (tendsto_const_nhds (x := (x : ℂ))).add
        (ratRot_tendsto.mul_const ((z : ℂ) - (x : ℂ)))
      simpa using h
    have hp_tend := ((P_vec_continuous ω₀ k).tendsto z).comp hz_tend
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hp_tend)
  have hsum_lim : Tendsto (fun n => CW * (L * ∑ z : S, ∑ k : Fin 3,
      ‖P_vec ω₀ (x + kCoeff (ratRot n) * (z.val - x)) k - P_vec ω₀ z.val k‖)) atTop (𝓝 0) := by
    have h3 (z : S) : Tendsto (fun n => ∑ k : Fin 3,
        ‖P_vec ω₀ (x + kCoeff (ratRot n) * (z.val - x)) k - P_vec ω₀ z.val k‖) atTop (𝓝 0) := by
      have h := ((hsite_lim z.val 0).add (hsite_lim z.val 1)).add (hsite_lim z.val 2)
      rw [add_zero, add_zero] at h
      refine h.congr fun n => ?_
      rw [Fin.sum_univ_three]
    have hs : Tendsto (fun n => ∑ z : S, ∑ k : Fin 3,
        ‖P_vec ω₀ (x + kCoeff (ratRot n) * (z.val - x)) k - P_vec ω₀ z.val k‖) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset S) (fun z _ => h3 z)
      simpa only [Finset.sum_const_zero] using h
    have h1 := (hs.const_mul L).const_mul CW
    rw [mul_zero, mul_zero] at h1
    exact h1
  let val : ℂ := ∫ η, W_vec ω₀ y j η * g₀ η ∂μ
  have hstep : ∀ n : ℕ, ‖val - ⟪conjG₀, W_vec ω₀ (yn n) j⟫_ℂ‖ ≤
      CW * (L * ∑ z : S, ∑ k : Fin 3,
        ‖P_vec ω₀ (x + kCoeff (ratRot n) * (z.val - x)) k - P_vec ω₀ z.val k‖) := by
    intro n
    let u := ratRot n
    let gn : AvoidSpace → ℂ := fun η =>
      h_val η * φ (fun z : S => pMap ω₀ η (x + kCoeff u * (z.val - x)))
    have hgn_m : Measurable gn :=
      hmh.mul (hφm.comp (measurable_pi_iff.mpr fun z =>
        measurable_pMap_site ω₀ (x + kCoeff u * (z.val - x))))
    have hgn_b : ∀ η, ‖gn η‖ ≤ M := fun η => by
      dsimp [gn]
      calc ‖h_val η * φ _‖ = ‖h_val η‖ * ‖φ _‖ := norm_mul _ _
        _ ≤ 1 * M := mul_le_mul (hbh η) (hφb _) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hval_rot : val = ∫ η, W_vec ω₀ (yn n) j η * gn η ∂μ := by
      have hmp := (rotAround_preserving ω₀ x u).integral_comp
        (rotAroundHomeo x u).toMeasurableEquiv.measurableEmbedding (fun η => W_vec ω₀ y j η * g₀ η)
      dsimp only [val]
      rw [← hmp]
      apply integral_congr_ae
      have hrot_p : ∀ᵐ η ∂μ, (fun z : S => pMap ω₀ (rotAround x u η) z.val) =
          (fun z : S => pMap ω₀ η (x + kCoeff u * (z.val - x))) := by
        have hall : ∀ᵐ η ∂μ, ∀ z : S, ∀ k : Fin 3,
            pMap ω₀ (rotAround x u η) z.val k =
              pMap ω₀ η (x + kCoeff u * (z.val - x)) k :=
          ae_all_iff.mpr fun z => ae_all_iff.mpr fun k => pMap_rotAround_ae ω₀ x u z.val k
        filter_upwards [hall] with η hη
        funext z k; exact hη z k
      filter_upwards [W_vec_rotAround_ae ω₀ x u y j, hinv u, hrot_p] with η hw hh hp
      dsimp only [Function.comp_apply, g₀, gn]
      rw [hw, hh, hp]
    have hinner_eq : ⟪conjG₀, W_vec ω₀ (yn n) j⟫_ℂ = ∫ η, W_vec ω₀ (yn n) j η * g₀ η ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hconjG₀_ae] with η hη
      rw [hη, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    have hint1 : Integrable (fun η => W_vec ω₀ (yn n) j η * gn η) μ :=
      ((Lp.memLp (W_vec ω₀ (yn n) j)).integrable one_le_two).mul_bdd
        hgn_m.aestronglyMeasurable (.of_forall hgn_b)
    have hint2 : Integrable (fun η => W_vec ω₀ (yn n) j η * g₀ η) μ :=
      ((Lp.memLp (W_vec ω₀ (yn n) j)).integrable one_le_two).mul_bdd
        hgm.aestronglyMeasurable (.of_forall hgb)
    rw [hval_rot, hinner_eq, ← integral_sub hint1 hint2]
    have hsub_eq : (fun η => W_vec ω₀ (yn n) j η * gn η - W_vec ω₀ (yn n) j η * g₀ η) =
        fun η => W_vec ω₀ (yn n) j η * (gn η - g₀ η) := by
      funext η; ring
    rw [hsub_eq]
    have hdiff_bound : ∀ η, ‖W_vec ω₀ (yn n) j η * (gn η - g₀ η)‖ ≤
        ∑ z : S, ∑ k : Fin 3,
          L * (‖W_vec ω₀ (yn n) j η‖ *
            ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) := by
      intro η
      rw [norm_mul]
      have hgdiff : ‖gn η - g₀ η‖ ≤ L * ∑ z : S, ∑ k : Fin 3,
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ := by
        have hfac : gn η - g₀ η = h_val η *
            (φ (fun z : S => pMap ω₀ η (x + kCoeff u * (z.val - x))) -
             φ (fun z : S => pMap ω₀ η z.val)) := by dsimp [gn, g₀]; ring
        rw [hfac, norm_mul]
        calc
          ‖h_val η‖ * ‖φ _ - φ _‖ ≤ 1 * (L * ∑ z : S, ∑ k : Fin 3,
              |pMap ω₀ η (x + kCoeff u * (z.val - x)) k - pMap ω₀ η z.val k|) :=
            mul_le_mul (hbh η) (hφl _ _) (norm_nonneg _) zero_le_one
          _ = L * ∑ z : S, ∑ k : Fin 3,
              |pMap ω₀ η (x + kCoeff u * (z.val - x)) k - pMap ω₀ η z.val k| := one_mul _
          _ ≤ L * ∑ z : S, ∑ k : Fin 3,
              ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ := by
            apply mul_le_mul_of_nonneg_left _ hL
            refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun k _ => ?_
            have hre : |pMap ω₀ η (x + kCoeff u * (z.val - x)) k - pMap ω₀ η z.val k| =
                |(P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η).re| := by
              simp [pMap]
            rw [hre]
            exact Complex.abs_re_le_norm _
      calc
        ‖W_vec ω₀ (yn n) j η‖ * ‖gn η - g₀ η‖
            ≤ ‖W_vec ω₀ (yn n) j η‖ * (L * ∑ z : S, ∑ k : Fin 3,
                ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) :=
          mul_le_mul_of_nonneg_left hgdiff (norm_nonneg _)
        _ = ∑ z : S, ∑ k : Fin 3,
              L * (‖W_vec ω₀ (yn n) j η‖ *
                ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) := by
          rw [← mul_assoc, mul_comm ‖W_vec ω₀ (yn n) j η‖ L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    have hcs_term (z : S) (k : Fin 3) :
        Integrable (fun η => ‖W_vec ω₀ (yn n) j η‖ *
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) μ ∧
        (∫ η, ‖W_vec ω₀ (yn n) j η‖ *
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ ∂μ) ≤
          CW * ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k - P_vec ω₀ z.val k‖ := by
      let dLp : Hilbert ω₀ := P_vec ω₀ (x + kCoeff u * (z.val - x)) k - P_vec ω₀ z.val k
      have hd_ae : ∀ᵐ η ∂μ, ‖dLp η‖ =
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ := by
        filter_upwards [Lp.coeFn_sub (P_vec ω₀ (x + kCoeff u * (z.val - x)) k) (P_vec ω₀ z.val k)]
          with η hη
        rw [hη]; rfl
      have hm1 : MemLp (fun η => ‖W_vec ω₀ (yn n) j η‖) 2 μ :=
        (Lp.memLp (W_vec ω₀ (yn n) j)).norm
      have hm2 : MemLp (fun η => ‖dLp η‖) 2 μ := (Lp.memLp dLp).norm
      have hint_prod : Integrable (fun η => ‖W_vec ω₀ (yn n) j η‖ * ‖dLp η‖) μ :=
        hm1.integrable_mul hm2
      have hint_orig : Integrable (fun η => ‖W_vec ω₀ (yn n) j η‖ *
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) μ :=
        hint_prod.congr (hd_ae.mono fun η hη => by dsimp only; rw [hη])
      refine ⟨hint_orig, ?_⟩
      have heq_int : (∫ η, ‖W_vec ω₀ (yn n) j η‖ *
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ ∂μ) =
          ∫ η, ‖W_vec ω₀ (yn n) j η‖ * ‖dLp η‖ ∂μ :=
        integral_congr_ae (hd_ae.mono fun η hη => by dsimp only; rw [hη])
      rw [heq_int]
      -- Use L² Cauchy-Schwarz on real Lp elements
      let aR : Lp ℝ 2 μ := hm1.toLp (fun η => ‖W_vec ω₀ (yn n) j η‖)
      let bR : Lp ℝ 2 μ := hm2.toLp (fun η => ‖dLp η‖)
      have hinner_real : ∫ η, ‖W_vec ω₀ (yn n) j η‖ * ‖dLp η‖ ∂μ = ⟪aR, bR⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with η ha hb
        rw [ha, hb, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner_real]
      have ha_norm : ‖aR‖ = ‖W_vec ω₀ (yn n) j‖ := by
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      have hb_norm : ‖bR‖ = ‖dLp‖ := by
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      calc
        ⟪aR, bR⟫_ℝ ≤ |⟪aR, bR⟫_ℝ| := le_abs_self _
        _ ≤ ‖aR‖ * ‖bR‖ := abs_real_inner_le_norm aR bR
        _ = ‖W_vec ω₀ (yn n) j‖ * ‖dLp‖ := by rw [ha_norm, hb_norm]
        _ ≤ CW * ‖dLp‖ := mul_le_mul_of_nonneg_right (hwnorm n) (norm_nonneg _)
    have hint_rhs : Integrable (fun η => ∑ z : S, ∑ k : Fin 3,
        L * (‖W_vec ω₀ (yn n) j η‖ *
          ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖)) μ :=
      integrable_finsetSum _ fun z _ =>
        integrable_finsetSum _ fun k _ => (hcs_term z k).1.const_mul L
    calc
      ‖∫ η, W_vec ω₀ (yn n) j η * (gn η - g₀ η) ∂μ‖
          ≤ ∫ η, ‖W_vec ω₀ (yn n) j η * (gn η - g₀ η)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ η, ∑ z : S, ∑ k : Fin 3,
            L * (‖W_vec ω₀ (yn n) j η‖ *
              ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖) ∂μ :=
        integral_mono ((hint1.sub hint2).congr (Filter.Eventually.of_forall fun η => by
            dsimp only [Pi.sub_apply]; ring) |>.norm)
          hint_rhs hdiff_bound
      _ = ∑ z : S, ∑ k : Fin 3,
            L * ∫ η, ‖W_vec ω₀ (yn n) j η‖ *
              ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k η - P_vec ω₀ z.val k η‖ ∂μ := by
        rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun k _ => (hcs_term z k).1.const_mul L]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [integral_finsetSum _ fun k _ => (hcs_term z k).1.const_mul L]
        refine Finset.sum_congr rfl fun k _ => integral_const_mul L _
      _ ≤ ∑ z : S, ∑ k : Fin 3,
            L * (CW * ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k - P_vec ω₀ z.val k‖) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hcs_term z k).2 hL
      _ = CW * (L * ∑ z : S, ∑ k : Fin 3,
            ‖P_vec ω₀ (x + kCoeff u * (z.val - x)) k - P_vec ω₀ z.val k‖) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
  have hval_tend : Tendsto (fun _ : ℕ => val) atTop (𝓝 0) := by
    have hdiff0 : Tendsto (fun n => val - ⟪conjG₀, W_vec ω₀ (yn n) j⟫_ℂ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hstep hsum_lim)
    simpa using hdiff0.add hterm1
  exact tendsto_nhds_unique tendsto_const_nhds hval_tend

/-! ### Extending from Lipschitz cylinders to all Borel sets in `E → Fin 3 → ℝ` -/

private def ramp (m : ℕ) (a x : ℝ) : ℝ :=
  min 1 (max 0 ((m : ℝ) * (a - x)))

omit [HeightParam] in
private lemma ramp_nonneg (m : ℕ) (a x : ℝ) : 0 ≤ ramp m a x :=
  le_min zero_le_one (le_max_left _ _)

omit [HeightParam] in
private lemma ramp_le_one (m : ℕ) (a x : ℝ) : ramp m a x ≤ 1 :=
  min_le_left _ _

omit [HeightParam] in
private lemma ramp_lip (m : ℕ) (a x y : ℝ) :
    |ramp m a x - ramp m a y| ≤ (m : ℝ) * |x - y| := by
  have hmin (u v : ℝ) : |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv, sub_self, abs_zero]
    · exact abs_nonneg _
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact le_rfl
  have hmax (u v : ℝ) : |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact abs_nonneg _
  have h3 : |(m : ℝ) * (a - x) - (m : ℝ) * (a - y)| = (m : ℝ) * |x - y| := by
    rw [show (m : ℝ) * (a - x) - (m : ℝ) * (a - y) = (m : ℝ) * (y - x) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_sub_comm]
  exact ((hmin _ _).trans (hmax _ _)).trans h3.le

omit [HeightParam] in
private lemma ramp_tendsto (a x : ℝ) :
    Tendsto (fun m : ℕ => (ramp m a x : ℂ)) atTop (𝓝 (if x < a then (1 : ℂ) else 0)) := by
  by_cases hxa : x < a
  · simp only [hxa, ↓reduceIte]
    have hpos : 0 < a - x := sub_pos.mpr hxa
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (a - x))
    apply tendsto_atTop_of_eventually_const (i₀ := M)
    intro m hm
    have hge : 1 ≤ (m : ℝ) * (a - x) := by
      have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / (a - x) < (m : ℝ) := hM.trans_le hm'
      rw [div_lt_iff₀ hpos] at h1
      linarith
    have hr : ramp m a x = 1 := by
      unfold ramp
      rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
    simp [hr]
  · simp only [hxa, ↓reduceIte]
    apply tendsto_atTop_of_eventually_const (i₀ := 0)
    intro m _
    have hle : (m : ℝ) * (a - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith)
    have hr : ramp m a x = 0 := by
      unfold ramp
      rw [max_eq_left hle, min_eq_right zero_le_one]
    simp [hr]

omit [HeightParam] in
private lemma finset_prod_sub_bound {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hprod_le : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      have haux : ∀ t : Finset ι, (∀ i ∈ t, ‖f i‖ ≤ 1) → ‖∏ i ∈ t, f i‖ ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b t' hb ih' =>
          intro ht
          rw [Finset.prod_insert hb, norm_mul]
          calc ‖f b‖ * ‖∏ i ∈ t', f i‖
              ≤ 1 * 1 := mul_le_mul (ht b (Finset.mem_insert_self b t'))
                (ih' fun i hi => ht i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact haux s hfs
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    calc
      ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖
          ≤ ‖(f a - g a) * ∏ i ∈ s, f i‖ + ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖f a - g a‖ * 1 + 1 * ∑ i ∈ s, ‖f i - g i‖ := by
        gcongr
        exact ih hfs hgs
      _ = ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := by ring

set_option maxHeartbeats 800000 in
/-- Set-integral orthogonality of `W_y * h_val` over EVERY Borel event of the full local
probability array `pMap`. -/
theorem setIntegral_W_mul_eq_zero {x y : E} (hxy : x ≠ y) (j : Fin 3)
    (h_val : AvoidSpace → ℂ) (hmh : Measurable h_val) (hbh : ∀ η, ‖h_val η‖ ≤ 1)
    (hinv : ∀ u : K, ∀ᵐ η ∂avoidMeasure ω₀, h_val (rotAround x u η) = h_val η)
    {A : Set (E → Fin 3 → ℝ)} (hA : MeasurableSet A) :
    ∫ η in pMap ω₀ ⁻¹' A, W_vec ω₀ y j η * h_val η ∂avoidMeasure ω₀ = 0 := by
  classical
  let μ := avoidMeasure ω₀
  have hWh_int : Integrable (fun η => W_vec ω₀ y j η * h_val η) μ :=
    ((Lp.memLp (W_vec ω₀ y j)).integrable one_le_two).mul_bdd
      hmh.aestronglyMeasurable (.of_forall hbh)
  -- Work via the measurable equivalence `E → Fin 3 → ℝ ≃ᵐ (E × Fin 3 → ℝ)`
  let flat : (E → Fin 3 → ℝ) ≃ᵐ (E × Fin 3 → ℝ) :=
    { toFun := fun v p => v p.1 p.2
      invFun := fun v z k => v (z, k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_iff.mpr fun p =>
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := measurable_pi_iff.mpr fun z =>
        measurable_pi_iff.mpr fun k => measurable_pi_apply (z, k) }
  -- Define the π-system of finite intersections of half-open rays `v p < a p`
  let C : Set (Set (E × Fin 3 → ℝ)) :=
    {B | ∃ (T : Finset (E × Fin 3)) (a : E × Fin 3 → ℝ),
      B = {v | ∀ p ∈ T, v p < a p}}
  have hC_pi : IsPiSystem C := by
    rintro B₁ ⟨T₁, a₁, rfl⟩ B₂ ⟨T₂, a₂, rfl⟩ _
    refine ⟨T₁ ∪ T₂, fun p =>
      if p ∈ T₁ then (if p ∈ T₂ then min (a₁ p) (a₂ p) else a₁ p) else a₂ p, ?_⟩
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ p (hp1 | hp2)
      · by_cases h2' : p ∈ T₂
        · simp [hp1, h2', h1 p hp1, h2 p h2']
        · simp [hp1, h2', h1 p hp1]
      · by_cases h1' : p ∈ T₁
        · simp [h1', hp2, h1 p h1', h2 p hp2]
        · simp [h1', h2 p hp2]
    · intro h
      constructor
      · intro p hp1
        have hp := h p (Or.inl hp1)
        by_cases h2' : p ∈ T₂
        · simp only [hp1, h2', ↓reduceIte, lt_min_iff] at hp; exact hp.1
        · simp only [hp1, h2', ↓reduceIte] at hp; exact hp
      · intro p hp2
        have hp := h p (Or.inr hp2)
        by_cases h1' : p ∈ T₁
        · simp only [h1', hp2, ↓reduceIte, lt_min_iff] at hp; exact hp.2
        · simp only [h1', ↓reduceIte] at hp; exact hp
  have hgen : (inferInstance : MeasurableSpace (E × Fin 3 → ℝ)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨p, s, hs, rfl⟩
      have hIio : ∀ a : ℝ, MeasurableSet[MeasurableSpace.generateFrom C]
          (Function.eval p ⁻¹' Set.Iio a) := fun a =>
        MeasurableSpace.measurableSet_generateFrom ⟨{p}, fun _ => a, by ext v; simp⟩
      have hcomap : MeasurableSpace.comap (Function.eval p) (inferInstance : MeasurableSpace ℝ) ≤
          MeasurableSpace.generateFrom C := by
        rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio,
          MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact hIio a
      exact hcomap _ ⟨s, hs, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨T, a, rfl⟩
      have heq : {v : E × Fin 3 → ℝ | ∀ p ∈ T, v p < a p} =
          ⋂ p ∈ T, {v : E × Fin 3 → ℝ | v p < a p} := by ext v; simp
      rw [heq]
      exact Finset.measurableSet_biInter T fun p _ =>
        measurableSet_lt (measurable_pi_apply p) measurable_const
  let P : (B : Set (E × Fin 3 → ℝ)) → MeasurableSet B → Prop :=
    fun B _ => ∫ η in (flat ∘ pMap ω₀) ⁻¹' B, W_vec ω₀ y j η * h_val η ∂μ = 0
  have hP_all : ∀ B (hB : MeasurableSet B), P B hB := by
    refine MeasurableSpace.induction_on_inter hgen hC_pi ?_ ?_ ?_ ?_
    · -- empty
      simp [P]
    · -- basic set in C: approximate indicator by product of ramps
      rintro _ ⟨T, a, rfl⟩
      have hBm : MeasurableSet {v : E × Fin 3 → ℝ | ∀ p ∈ T, v p < a p} := by
        have heq : {v : E × Fin 3 → ℝ | ∀ p ∈ T, v p < a p} =
            ⋂ p ∈ T, {v : E × Fin 3 → ℝ | v p < a p} := by ext v; simp
        rw [heq]
        exact Finset.measurableSet_biInter T fun p _ =>
          measurableSet_lt (measurable_pi_apply p) measurable_const
      dsimp only [P]
      let S : Finset E := T.image Prod.fst
      let φ : ℕ → (S → Fin 3 → ℝ) → ℂ := fun m v =>
        ∏ p ∈ T, ((if hp : p.1 ∈ S then ramp m (a p) (v ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ)
      have hφ_m (m : ℕ) : Measurable (φ m) := by
        refine Finset.measurable_prod T fun p _ => ?_
        by_cases hp : p.1 ∈ S
        · simp only [hp, ↓reduceDIte]
          have hrc : Continuous (fun r : ℝ => (ramp m (a p) r : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_const.min (continuous_const.max
                (continuous_const.mul (continuous_const.sub continuous_id))))
          exact hrc.measurable.comp
            ((measurable_pi_apply p.2).comp (measurable_pi_apply (⟨p.1, hp⟩ : S)))
        · simp [hp]
      have hφ_b (m : ℕ) (v : S → Fin 3 → ℝ) : ‖φ m v‖ ≤ 1 := by
        dsimp [φ]
        have haux : ∀ t : Finset (E × Fin 3),
            ‖∏ p ∈ t, ((if hp : p.1 ∈ S then ramp m (a p) (v ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ)‖ ≤ 1 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert q t' hq ih' =>
            rw [Finset.prod_insert hq, norm_mul]
            have hq_le : ‖((if hp : q.1 ∈ S then ramp m (a q) (v ⟨q.1, hp⟩ q.2) else 1 : ℝ) : ℂ)‖ ≤ 1 := by
              split_ifs with hp
              · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
                exact ramp_le_one _ _ _
              · simp
            calc _ ≤ 1 * 1 := mul_le_mul hq_le ih' (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        exact haux T
      have hφ_lip (m : ℕ) (v w : S → Fin 3 → ℝ) :
          ‖φ m v - φ m w‖ ≤ (m : ℝ) * ∑ z : S, ∑ k : Fin 3, |v z k - w z k| := by
        have h1 := finset_prod_sub_bound T
          (fun p => ((if hp : p.1 ∈ S then ramp m (a p) (v ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ))
          (fun p => ((if hp : p.1 ∈ S then ramp m (a p) (w ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ))
          (fun p _ => by
            split_ifs with hp
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
              exact ramp_le_one _ _ _
            · simp)
          (fun p _ => by
            split_ifs with hp
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
              exact ramp_le_one _ _ _
            · simp)
        calc
          ‖φ m v - φ m w‖
              ≤ ∑ p ∈ T, ‖((if hp : p.1 ∈ S then ramp m (a p) (v ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ) -
                  ((if hp : p.1 ∈ S then ramp m (a p) (w ⟨p.1, hp⟩ p.2) else 1 : ℝ) : ℂ)‖ := h1
          _ ≤ ∑ p ∈ T, (m : ℝ) * |if hp : p.1 ∈ S then v ⟨p.1, hp⟩ p.2 - w ⟨p.1, hp⟩ p.2 else 0| := by
            refine Finset.sum_le_sum fun p hpT => ?_
            have hpS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpT
            simp only [hpS, ↓reduceDIte]
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact ramp_lip m (a p) _ _
          _ = (m : ℝ) * ∑ p ∈ T, |if hp : p.1 ∈ S then v ⟨p.1, hp⟩ p.2 - w ⟨p.1, hp⟩ p.2 else 0| := by
            rw [Finset.mul_sum]
          _ ≤ (m : ℝ) * ∑ z : S, ∑ k : Fin 3, |v z k - w z k| := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
            have hsub : T ⊆ S ×ˢ (Finset.univ : Finset (Fin 3)) := by
              intro p hpT
              exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hpT, Finset.mem_univ _⟩
            calc
              ∑ p ∈ T, |if hp : p.1 ∈ S then v ⟨p.1, hp⟩ p.2 - w ⟨p.1, hp⟩ p.2 else 0|
                  ≤ ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3)),
                      |if hp : p.1 ∈ S then v ⟨p.1, hp⟩ p.2 - w ⟨p.1, hp⟩ p.2 else 0| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
              _ = ∑ z ∈ S.attach, ∑ k : Fin 3, |v z k - w z k| := by
                rw [Finset.sum_product, ← Finset.sum_attach S]
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => ?_
                simp [z.property]
              _ = ∑ z : S, ∑ k : Fin 3, |v z k - w z k| := rfl
      have hzero (m : ℕ) :
          ∫ η, W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val)) ∂μ = 0 :=
        integral_W_mul_boundedLip ω₀ hxy j h_val hmh hbh hinv S (φ m) (m : ℝ) 1
          (Nat.cast_nonneg m) zero_le_one (hφ_m m) (hφ_b m) (hφ_lip m)
      -- Dominated convergence to the indicator of `(flat ∘ pMap ω₀) ⁻¹' {v | ∀ p ∈ T, v p < a p}`
      let ind : AvoidSpace → ℂ :=
        ((flat ∘ pMap ω₀) ⁻¹' {v | ∀ p ∈ T, v p < a p}).indicator (fun η => W_vec ω₀ y j η * h_val η)
      have hlim_pt : ∀ η, Tendsto
          (fun m => W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val)))
          atTop (𝓝 (ind η)) := by
        intro η
        have hprod_lim : Tendsto (fun m => φ m (fun z : S => pMap ω₀ η z.val)) atTop
            (𝓝 (∏ p ∈ T, if pMap ω₀ η p.1 p.2 < a p then (1 : ℂ) else 0)) := by
          refine tendsto_finsetProd T fun p hpT => ?_
          have hpS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpT
          simpa only [hpS, ↓reduceDIte] using ramp_tendsto (a p) (pMap ω₀ η p.1 p.2)
        have hmul := (tendsto_const_nhds (x := W_vec ω₀ y j η)).mul
          ((tendsto_const_nhds (x := h_val η)).mul hprod_lim)
        convert hmul using 1
        dsimp only [ind]
        by_cases hmem : ∀ p ∈ T, pMap ω₀ η p.1 p.2 < a p
        · have hm' : η ∈ (flat ∘ pMap ω₀) ⁻¹' {v | ∀ p ∈ T, v p < a p} := hmem
          rw [Set.indicator_of_mem hm']
          have hp1 : (∏ p ∈ T, if pMap ω₀ η p.1 p.2 < a p then (1 : ℂ) else 0) = 1 :=
            Finset.prod_eq_one fun p hpT => by simp [hmem p hpT]
          rw [hp1, mul_one]
        · have hm' : η ∉ (flat ∘ pMap ω₀) ⁻¹' {v | ∀ p ∈ T, v p < a p} := hmem
          rw [Set.indicator_of_notMem hm']
          push Not at hmem
          obtain ⟨p, hpT, hge⟩ := hmem
          have hp0 : (∏ q ∈ T, if pMap ω₀ η q.1 q.2 < a q then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero hpT (by simp [not_lt.mpr hge])
          rw [hp0, mul_zero, mul_zero]
      have hFm (m : ℕ) : AEStronglyMeasurable
          (fun η => W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val))) μ := by
        have h1 : Measurable (fun η => W_vec ω₀ y j η) :=
          (Lp.stronglyMeasurable (W_vec ω₀ y j)).measurable
        have h2 : Measurable (fun η => φ m (fun z : S => pMap ω₀ η z.val)) :=
          (hφ_m m).comp (measurable_pi_iff.mpr fun z => measurable_pMap_site ω₀ z.val)
        exact (h1.mul (hmh.mul h2)).aestronglyMeasurable
      have hdom_bd : ∀ m, ∀ᵐ η ∂μ,
          ‖W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val))‖ ≤
            ‖W_vec ω₀ y j η * h_val η‖ := fun m => .of_forall fun η => by
        have h1 : ‖W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val))‖ =
            ‖W_vec ω₀ y j η * h_val η‖ * ‖φ m (fun z : S => pMap ω₀ η z.val)‖ := by
          rw [← mul_assoc, norm_mul]
        rw [h1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hφ_b m (fun z : S => pMap ω₀ η z.val))
      have hdom := tendsto_integral_of_dominated_convergence (fun η => ‖W_vec ω₀ y j η * h_val η‖)
        (F := fun m η => W_vec ω₀ y j η * (h_val η * φ m (fun z : S => pMap ω₀ η z.val)))
        hFm hWh_int.norm hdom_bd (.of_forall hlim_pt)
      have hzero_fun : (fun m => ∫ η, W_vec ω₀ y j η *
          (h_val η * φ m (fun z : S => pMap ω₀ η z.val)) ∂μ) = fun _ => 0 := funext hzero
      rw [hzero_fun] at hdom
      have hind_eq : ∫ η, ind η ∂μ =
          ∫ η in (flat ∘ pMap ω₀) ⁻¹' {v | ∀ p ∈ T, v p < a p}, W_vec ω₀ y j η * h_val η ∂μ :=
        integral_indicator ((hBm.preimage (flat.measurable.comp (measurable_pMap ω₀))))
      rw [← hind_eq]
      exact tendsto_nhds_unique hdom tendsto_const_nhds
    · -- complement
      intro B hBm hPB
      dsimp only [P] at hPB ⊢
      have huniv : ∫ η, W_vec ω₀ y j η * h_val η ∂μ = 0 := by
        simpa using integral_W_mul_boundedLip ω₀ hxy j h_val hmh hbh hinv ∅ (fun _ => 1) 0 1
          le_rfl zero_le_one measurable_const (fun _ => by simp) (fun _ _ => by simp)
      have hpre : MeasurableSet ((flat ∘ pMap ω₀) ⁻¹' B) :=
        hBm.preimage (flat.measurable.comp (measurable_pMap ω₀))
      have hadd := integral_add_compl hpre hWh_int
      rw [Set.preimage_compl]
      rw [hPB, zero_add] at hadd
      exact hadd.trans huniv
    · -- pairwise disjoint countable union
      intro f hf_disj hf_meas hf_P
      dsimp only [P] at hf_P ⊢
      rw [Set.preimage_iUnion, integral_iUnion
        (fun n => (hf_meas n).preimage (flat.measurable.comp (measurable_pMap ω₀)))
        (fun m n hmn => (hf_disj hmn).preimage _)
        hWh_int.integrableOn]
      simp [hf_P]
  have hB : MeasurableSet (flat.symm ⁻¹' A) := hA.preimage flat.symm.measurable
  have hres := hP_all (flat.symm ⁻¹' A) hB
  dsimp only [P] at hres
  have hpre : (flat ∘ pMap ω₀) ⁻¹' (flat.symm ⁻¹' A) = pMap ω₀ ⁻¹' A := by
    ext η; simp
  rwa [hpre] at hres

/-! ### Conditional marginals and pairwise independence under `condDistrib` -/

instance : StandardBorelSpace (E → Fin 3 → ℝ) := by
  have : Countable E := E_countable
  have : TopologicalSpace.IsCompletelyMetrizableSpace (E → Fin 3 → ℝ) := inferInstance
  have : SecondCountableTopology (E → Fin 3 → ℝ) := inferInstance
  have : PolishSpace (E → Fin 3 → ℝ) := ⟨⟩
  infer_instance

/-- The law of the local probability array `pMap ω₀` on `E → Fin 3 → ℝ`. -/
abbrev pLaw (ω₀ : AvoidSpace) : Measure (E → Fin 3 → ℝ) :=
  (avoidMeasure ω₀).map (pMap ω₀)

/-- Regular conditional distribution of the avoiding colouring given its local probabilities `pMap`. -/
abbrev pKernel (ω₀ : AvoidSpace) : Kernel (E → Fin 3 → ℝ) AvoidSpace :=
  letI : Nonempty AvoidSpace := ⟨ω₀⟩
  condDistrib id (pMap ω₀) (avoidMeasure ω₀)

instance (ω₀ : AvoidSpace) : IsProbabilityMeasure (pLaw ω₀) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pMap ω₀).aemeasurable).mpr inferInstance

private lemma setIntegral_fiber_real {f : AvoidSpace → ℝ} (hf : Integrable f (avoidMeasure ω₀))
    {A : Set (E → Fin 3 → ℝ)} (hA : MeasurableSet A) :
    ∫ v in A, (∫ η, f η ∂pKernel ω₀ v) ∂pLaw ω₀ =
      ∫ η in pMap ω₀ ⁻¹' A, f η ∂avoidMeasure ω₀ := by
  have : Nonempty AvoidSpace := ⟨ω₀⟩
  have hind : Integrable ((pMap ω₀ ⁻¹' A).indicator f) (avoidMeasure ω₀) :=
    hf.indicator (hA.preimage (measurable_pMap ω₀))
  have hfib := ConditionalFiber.integral_fiber (avoidMeasure ω₀) (pMap ω₀) (measurable_pMap ω₀)
    ((pMap ω₀ ⁻¹' A).indicator f) hind
  rw [integral_indicator (hA.preimage (measurable_pMap ω₀))] at hfib
  rw [← hfib, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [ConditionalFiber.ae_in_own_fiber (avoidMeasure ω₀) (pMap ω₀) (measurable_pMap ω₀)]
    with v hv
  by_cases hvA : v ∈ A
  · rw [Set.indicator_of_mem hvA]
    apply integral_congr_ae
    filter_upwards [hv] with η hη
    exact (Set.indicator_of_mem (show η ∈ pMap ω₀ ⁻¹' A by change pMap ω₀ η ∈ A; rwa [hη]) f).symm
  · rw [Set.indicator_of_notMem hvA]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with η hη
    exact Set.indicator_of_notMem (show η ∉ pMap ω₀ ⁻¹' A by change pMap ω₀ η ∉ A; rwa [hη]) f

lemma condDistrib_one_site (x : E) (i : Fin 3) :
    ∀ᵐ v ∂pLaw ω₀, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i} = v x i := by
  have : Nonempty AvoidSpace := ⟨ω₀⟩
  let μ := avoidMeasure ω₀
  let f₁ : AvoidSpace → ℝ := fun η => if η.val x = i then 1 else 0
  have hf₁m : Measurable f₁ := Measurable.ite
    ((measurableSet_singleton i).preimage ((continuous_apply x).comp continuous_subtype_val).measurable)
    measurable_const measurable_const
  have hf₁_int : Integrable f₁ μ := Integrable.of_bound hf₁m.aestronglyMeasurable 1
    (.of_forall fun η => by dsimp [f₁]; split_ifs <;> norm_num)
  have hm_ev : Measurable (fun v : E → Fin 3 → ℝ => v x i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply x)
  have hf₂_int : Integrable (fun v : E → Fin 3 → ℝ => v x i) (pLaw ω₀) := by
    rw [integrable_map_measure hm_ev.aestronglyMeasurable (measurable_pMap ω₀).aemeasurable]
    exact Complex.reCLM.integrable_comp ((Lp.memLp (P_vec ω₀ x i)).integrable one_le_two)
  have hm_site : MeasurableSet {η : AvoidSpace | η.val x = i} :=
    (measurableSet_singleton i).preimage ((continuous_apply x).comp continuous_subtype_val).measurable
  have hind₁ : f₁ = {η : AvoidSpace | η.val x = i}.indicator (1 : AvoidSpace → ℝ) := by
    funext η; by_cases hη : η.val x = i <;> simp [f₁, Set.indicator, hη]
  have hfib_int : Integrable (fun v => (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i}) (pLaw ω₀) := by
    have h := ConditionalFiber.integrable_fiber_integral μ (pMap ω₀) (measurable_pMap ω₀) f₁ hf₁_int
    refine h.congr (.of_forall fun v => ?_)
    dsimp only
    rw [hind₁, integral_indicator_one hm_site]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := pLaw ω₀)
    (fun _ _ _ => hfib_int.integrableOn) (fun _ _ _ => hf₂_int.integrableOn)
  intro A hA _
  have hlhs : ∫ v in A, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i} ∂pLaw ω₀ =
      ∫ η in pMap ω₀ ⁻¹' A, f₁ η ∂μ := by
    have heq : ∀ v, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i} =
        ∫ η, f₁ η ∂pKernel ω₀ v := fun v => by
      rw [hind₁, integral_indicator_one hm_site]
    simp_rw [heq]
    exact setIntegral_fiber_real ω₀ hf₁_int hA
  have hrhs : ∫ v in A, v x i ∂pLaw ω₀ = ∫ η in pMap ω₀ ⁻¹' A, pMap ω₀ η x i ∂μ := by
    exact setIntegral_map hA hm_ev.aestronglyMeasurable (measurable_pMap ω₀).aemeasurable
  rw [hlhs, hrhs]
  -- Use `setIntegral_W_mul_eq_zero` with `h_val = 1` and a distinct site `x + 1`
  have hW0 := setIntegral_W_mul_eq_zero ω₀ (x := x + 1) (y := x)
    (by intro h; have := sub_eq_zero.mpr h; simp at this) i (fun _ => 1)
    measurable_const (fun _ => by simp) (fun _ => .of_forall fun _ => rfl) hA
  have hre0 := congrArg Complex.re hW0
  have hW_int : Integrable (fun η => W_vec ω₀ x i η) μ :=
    (Lp.memLp (W_vec ω₀ x i)).integrable one_le_two
  have hW_re : (∫ η in pMap ω₀ ⁻¹' A, W_vec ω₀ x i η * 1 ∂μ).re =
      ∫ η in pMap ω₀ ⁻¹' A, (f₁ η - pMap ω₀ η x i) ∂μ := by
    simp_rw [mul_one]
    have hc : (∫ η in pMap ω₀ ⁻¹' A, W_vec ω₀ x i η ∂μ).re =
        ∫ η in pMap ω₀ ⁻¹' A, (W_vec ω₀ x i η).re ∂μ := by
      simpa only [Complex.reCLM_apply] using
        (Complex.reCLM.integral_comp_comm (hW_int.integrableOn (s := pMap ω₀ ⁻¹' A))).symm
    rw [hc]
    apply setIntegral_congr_ae (hA.preimage (measurable_pMap ω₀))
    filter_upwards [Lp.coeFn_sub (I_vec ω₀ x i) (P_vec ω₀ x i), I_vec_ae ω₀ x i,
      pMap_ae_P_vec ω₀ x i] with η hs hI hP _
    rw [W_vec, hs, Pi.sub_apply, hI, ← hP]
    dsimp [f₁]
    split_ifs <;> simp
  rw [hW_re, Complex.zero_re] at hre0
  have hp_int : Integrable (fun η => pMap ω₀ η x i) μ :=
    Complex.reCLM.integrable_comp ((Lp.memLp (P_vec ω₀ x i)).integrable one_le_two)
  rw [integral_sub hf₁_int.integrableOn hp_int.integrableOn] at hre0
  linarith

lemma condDistrib_pair_indep {x y : E} (hxy : x ≠ y) (i j : Fin 3) :
    ∀ᵐ v ∂pLaw ω₀,
      (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j} = v x i * v y j := by
  have : Nonempty AvoidSpace := ⟨ω₀⟩
  let μ := avoidMeasure ω₀
  let fx : AvoidSpace → ℝ := fun η => if η.val x = i then 1 else 0
  let fy : AvoidSpace → ℝ := fun η => if η.val y = j then 1 else 0
  have hfxm : Measurable fx := Measurable.ite
    ((measurableSet_singleton i).preimage ((continuous_apply x).comp continuous_subtype_val).measurable)
    measurable_const measurable_const
  have hfym : Measurable fy := Measurable.ite
    ((measurableSet_singleton j).preimage ((continuous_apply y).comp continuous_subtype_val).measurable)
    measurable_const measurable_const
  have hfxy_int : Integrable (fun η => fx η * fy η) μ :=
    Integrable.of_bound (hfxm.mul hfym).aestronglyMeasurable 1 (.of_forall fun η => by
      dsimp [fx, fy]; split_ifs <;> norm_num)
  have hpair_meas : MeasurableSet {η : AvoidSpace | η.val x = i ∧ η.val y = j} :=
    ((measurableSet_singleton i).preimage ((continuous_apply x).comp continuous_subtype_val).measurable).inter
    ((measurableSet_singleton j).preimage ((continuous_apply y).comp continuous_subtype_val).measurable)
  have hpair_ind : (fun η => fx η * fy η) =
      {η : AvoidSpace | η.val x = i ∧ η.val y = j}.indicator (1 : AvoidSpace → ℝ) := by
    funext η; by_cases hx : η.val x = i <;> by_cases hy : η.val y = j <;>
      simp [fx, fy, Set.indicator, hx, hy]
  have hfib_int : Integrable (fun v => (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j}) (pLaw ω₀) := by
    have h := ConditionalFiber.integrable_fiber_integral μ (pMap ω₀) (measurable_pMap ω₀)
      (fun η => fx η * fy η) hfxy_int
    refine h.congr (.of_forall fun v => ?_)
    dsimp only
    rw [hpair_ind, integral_indicator_one hpair_meas]
  have hm_prod : Measurable (fun v : E → Fin 3 → ℝ => v x i * v y j) :=
    (show Measurable (fun v : E → Fin 3 → ℝ => v x i) from
      (measurable_pi_apply i).comp (measurable_pi_apply x)).mul
    (show Measurable (fun v : E → Fin 3 → ℝ => v y j) from
      (measurable_pi_apply j).comp (measurable_pi_apply y))
  have hprod_int : Integrable (fun v : E → Fin 3 → ℝ => v x i * v y j) (pLaw ω₀) := by
    rw [integrable_map_measure hm_prod.aestronglyMeasurable (measurable_pMap ω₀).aemeasurable]
    refine Integrable.of_bound
      ((measurable_pMap_apply ω₀ x i).mul (measurable_pMap_apply ω₀ y j)).aestronglyMeasurable 1 ?_
    filter_upwards [pMap_ae_range ω₀ x, pMap_ae_range ω₀ y] with η hx hy
    change ‖pMap ω₀ η x i * pMap ω₀ η y j‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hx.1 i).1 (hy.1 j).1)]
    exact (mul_le_mul (hx.1 i).2 (hy.1 j).2 (hy.1 j).1 zero_le_one).trans (by norm_num)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := pLaw ω₀)
    (fun _ _ _ => hfib_int.integrableOn) (fun _ _ _ => hprod_int.integrableOn)
  intro A hA _
  have hlhs : ∫ v in A, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j} ∂pLaw ω₀ =
      ∫ η in pMap ω₀ ⁻¹' A, fx η * fy η ∂μ := by
    have heq : ∀ v, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j} =
        ∫ η, fx η * fy η ∂pKernel ω₀ v := fun v => by
      rw [hpair_ind, integral_indicator_one hpair_meas]
    simp_rw [heq]
    exact setIntegral_fiber_real ω₀ hfxy_int hA
  -- Step 1: replace `fy` by `pMap · y j` using `setIntegral_W_mul_eq_zero` with `h_val = fx`
  have hstep1 : ∫ η in pMap ω₀ ⁻¹' A, fx η * fy η ∂μ =
      ∫ η in pMap ω₀ ⁻¹' A, fx η * pMap ω₀ η y j ∂μ := by
    let hval : AvoidSpace → ℂ := fun η => (fx η : ℂ)
    have hW0 := setIntegral_W_mul_eq_zero ω₀ hxy j hval
      (Complex.continuous_ofReal.measurable.comp hfxm)
      (fun η => by dsimp [hval, fx]; split_ifs <;> norm_num)
      (fun u => .of_forall fun η => by simp [hval, fx, rotAround_apply])
      hA
    have hre0 := congrArg Complex.re hW0
    have hW_int : Integrable (fun η => W_vec ω₀ y j η * hval η) μ :=
      ((Lp.memLp (W_vec ω₀ y j)).integrable one_le_two).mul_bdd (c := 1)
        (Complex.continuous_ofReal.measurable.comp hfxm).aestronglyMeasurable
        (.of_forall fun η => by dsimp [hval, fx]; split_ifs <;> norm_num)
    have hW_re : (∫ η in pMap ω₀ ⁻¹' A, W_vec ω₀ y j η * hval η ∂μ).re =
        ∫ η in pMap ω₀ ⁻¹' A, (fx η * fy η - fx η * pMap ω₀ η y j) ∂μ := by
      have hc : (∫ η in pMap ω₀ ⁻¹' A, W_vec ω₀ y j η * hval η ∂μ).re =
          ∫ η in pMap ω₀ ⁻¹' A, (W_vec ω₀ y j η * hval η).re ∂μ := by
        simpa only [Complex.reCLM_apply] using
          (Complex.reCLM.integral_comp_comm (hW_int.integrableOn (s := pMap ω₀ ⁻¹' A))).symm
      rw [hc]
      apply setIntegral_congr_ae (hA.preimage (measurable_pMap ω₀))
      filter_upwards [Lp.coeFn_sub (I_vec ω₀ y j) (P_vec ω₀ y j), I_vec_ae ω₀ y j,
        pMap_ae_P_vec ω₀ y j] with η hs hI hP _
      change (W_vec ω₀ y j η * (fx η : ℂ)).re = fx η * fy η - fx η * pMap ω₀ η y j
      rw [W_vec, hs, Pi.sub_apply, hI, ← hP]
      dsimp [fx, fy]
      split_ifs <;> simp
    rw [hW_re, Complex.zero_re] at hre0
    have hfxp_int : Integrable (fun η => fx η * pMap ω₀ η y j) μ := by
      have hp_int : Integrable (fun η => pMap ω₀ η y j) μ :=
        Complex.reCLM.integrable_comp ((Lp.memLp (P_vec ω₀ y j)).integrable one_le_two)
      exact hp_int.bdd_mul (c := 1) hfxm.aestronglyMeasurable
        (.of_forall fun η => by dsimp [fx]; split_ifs <;> norm_num)
    rw [integral_sub hfxy_int.integrableOn hfxp_int.integrableOn] at hre0
    linarith
  -- Step 2: disintegrate `fx * pMap · y j` and apply `condDistrib_one_site` at `x`
  have hstep2 : ∫ η in pMap ω₀ ⁻¹' A, fx η * pMap ω₀ η y j ∂μ =
      ∫ v in A, v x i * v y j ∂pLaw ω₀ := by
    have hfxp_int : Integrable (fun η => fx η * pMap ω₀ η y j) μ := by
      have hp_int : Integrable (fun η => pMap ω₀ η y j) μ :=
        Complex.reCLM.integrable_comp ((Lp.memLp (P_vec ω₀ y j)).integrable one_le_two)
      exact hp_int.bdd_mul (c := 1) hfxm.aestronglyMeasurable
        (.of_forall fun η => by dsimp [fx]; split_ifs <;> norm_num)
    rw [← setIntegral_fiber_real ω₀ hfxp_int hA]
    apply setIntegral_congr_ae hA
    filter_upwards [ConditionalFiber.ae_in_own_fiber μ (pMap ω₀) (measurable_pMap ω₀),
      condDistrib_one_site ω₀ x i] with v hv hone _
    have hfib : (∫ η, fx η * pMap ω₀ η y j ∂pKernel ω₀ v) =
        (∫ η, fx η ∂pKernel ω₀ v) * v y j := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hv] with η hη
      rw [hη]
    rw [hfib, ← hone]
    congr 1
    have hm : MeasurableSet {η : AvoidSpace | η.val x = i} :=
      (measurableSet_singleton i).preimage ((continuous_apply x).comp continuous_subtype_val).measurable
    have hind : fx = {η : AvoidSpace | η.val x = i}.indicator (1 : AvoidSpace → ℝ) := by
      funext η; by_cases hx : η.val x = i <;> simp [fx, Set.indicator, hx]
    rw [hind, integral_indicator_one hm]
  rw [hlhs, hstep1, hstep2]

/-- Simultaneous conditional marginals and pairwise independence for all sites in `E` and colours
in `Fin 3`, up to a single `pLaw`-null set. -/
theorem condDistrib_good :
    ∀ᵐ v ∂pLaw ω₀,
      (∀ x : E, ∀ i : Fin 3, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i} = v x i) ∧
      (∀ x y : E, x ≠ y → ∀ i j : Fin 3,
        (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j} = v x i * v y j) := by
  have h1 : ∀ᵐ v ∂pLaw ω₀, ∀ x : E, ∀ i : Fin 3,
      (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i} = v x i :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun i => condDistrib_one_site ω₀ x i
  have h2 : ∀ᵐ v ∂pLaw ω₀, ∀ x : E, ∀ y : E, x ≠ y → ∀ i j : Fin 3,
      (pKernel ω₀ v).real {η : AvoidSpace | η.val x = i ∧ η.val y = j} = v x i * v y j :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun y =>
      if hxy : x = y then .of_forall fun _ h => absurd hxy h
      else (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        condDistrib_pair_indep ω₀ hxy i j).mono fun _ hv _ => hv
  exact h1.and h2

#print axioms condDistrib_good

end RotationTest
end Graham.Transfer.Frequencies
