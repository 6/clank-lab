import NBody.Split

/-!
# The phase volume allowed by an angular momentum constraint

Induction on the dimension. Write the first position as `b e` with `‖e‖ = 1`. The components
of the angular momentum along `e ∧ w`, with `w ⟂ e`, confine the part of the first momentum
orthogonal to `e` to a set of diameter at most `2H/b`. The components orthogonal to `e` give the
same kind of constraint for the remaining vectors in one dimension less. The factor
`b ^ (-(n-1))` is exactly integrable against the volume of the first position.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace

/-- The bivector `x ∧ p` evaluated on a pair of vectors. -/
def wedge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x p u w : E) : ℝ :=
  ⟪x, u⟫ * ⟪p, w⟫ - ⟪x, w⟫ * ⟪p, u⟫

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded positions and momenta whose total angular momentum is within `H` of `a`, as
bilinear forms on unit vectors. Nothing is assumed about `a`. -/
def spinSet {k : ℕ} (R : Fin k → ℝ) (V H : ℝ) (a : E → E → ℝ) : Set (Fin k → E × E) :=
  {z | (∀ i, ‖(z i).1‖ ≤ R i ∧ ‖(z i).2‖ ≤ V) ∧
    ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → |∑ i, wedge (z i).1 (z i).2 u w - a u w| ≤ H}

lemma isClosed_spinSet {k : ℕ} (R : Fin k → ℝ) (V H : ℝ) (a : E → E → ℝ) :
    IsClosed (spinSet R V H a) := by
  simp only [spinSet, wedge, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
  · exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

lemma volume_spinSet_le_box {k n : ℕ} (hn : finrank ℝ E = n) {R : Fin k → ℝ} {V : ℝ}
    (hR : ∀ i, 0 < R i) (hV : 0 < V) (H : ℝ) (a : E → E → ℝ) :
    volume (spinSet R V H a) ≤
      ENNReal.ofReal ((ballVolume n ^ 2) ^ k * ∏ i, (R i * V) ^ n) := by
  have hb := ballVolume_nonneg n
  have hs : spinSet R V H a ⊆
      univ.pi fun i => closedBall (0 : E) (R i) ×ˢ closedBall (0 : E) V := by
    intro z hz i _
    simpa using hz.1 i
  refine (measure_mono hs).trans ?_
  rw [volume_pi_pi]
  have he (i : Fin k) : volume (closedBall (0 : E) (R i) ×ˢ closedBall (0 : E) V) =
      ENNReal.ofReal (ballVolume n ^ 2 * (R i * V) ^ n) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_closed_ball hn _ (hR i).le,
      volume_closed_ball hn _ hV.le, ← ENNReal.ofReal_mul (by have := hR i; positivity)]
    congr 1
    ring
  simp only [he]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by have := hR i; positivity),
    Finset.prod_mul_distrib]
  simp

/-- A vector whose pairings with unit vectors are known up to `H / b` lies in a ball. -/
lemma volume_pairing_le {n : ℕ} (hn : finrank ℝ E = n) {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H)
    (φ : E → ℝ) :
    volume {ξ : E | ∀ w, ‖w‖ = 1 → |b * ⟪ξ, w⟫ - φ w| ≤ H} ≤
      ENNReal.ofReal ((2 * H / b) ^ n * ballVolume n) := by
  rcases eq_empty_or_nonempty {ξ : E | ∀ w, ‖w‖ = 1 → |b * ⟪ξ, w⟫ - φ w| ≤ H} with h | ⟨η, hη⟩
  · simp [h]
  rw [← volume_closed_ball hn η (by positivity)]
  refine measure_mono fun ξ hξ => ?_
  rw [mem_closedBall, dist_eq_norm]
  by_cases h0 : ξ - η = 0
  · rw [h0, norm_zero]; positivity
  have hp := norm_pos_iff.mpr h0
  have hw : ‖(‖ξ - η‖⁻¹ • (ξ - η))‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have h₁ := abs_le.mp (hξ _ hw)
  have h₂ := abs_le.mp (hη _ hw)
  have h₃ : ⟪ξ, ‖ξ - η‖⁻¹ • (ξ - η)⟫ - ⟪η, ‖ξ - η‖⁻¹ • (ξ - η)⟫ = ‖ξ - η‖ := by
    rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [le_div_iff₀ hb]
  nlinarith

end

/-- The constant in the volume bound. -/
def spinConst (H : ℝ) : ℕ → ℕ → ℝ
  | 0, k => (ballVolume 0 ^ 2) ^ k
  | _ + 1, 0 => 1
  | n + 1, k + 1 => 2 * ((2 * H) ^ n * ballVolume n) * 4 ^ k * spinConst H n k *
      ((n + 1) * ballVolume (n + 1))

lemma spinConst_nonneg {H : ℝ} (hH : 0 ≤ H) (n k : ℕ) : 0 ≤ spinConst H n k := by
  induction n generalizing k with
  | zero => unfold spinConst; positivity
  | succ n ih =>
    cases k with
    | zero => simp [spinConst]
    | succ k =>
      have := ih k
      have := ballVolume_nonneg n
      have := ballVolume_nonneg (n + 1)
      unfold spinConst
      positivity


section Step
set_option synthInstance.maxSize 1024
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Split every position and momentum along `e`, collecting the components along `e`. -/
def splitPairs (e : E) {k : ℕ} (z : Fin k → E × E) :
    (Fin k → ℝ × ℝ) × (Fin k → (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ) :=
  (fun i => ((split e (z i).1).1, (split e (z i).2).1),
    fun i => ((split e (z i).1).2, (split e (z i).2).2))

lemma splitPairs_preserving {e : E} (he : ‖e‖ = 1) (k : ℕ) :
    MeasurePreserving (splitPairs e (k := k)) := by
  have h₁ : MeasurePreserving (fun z : E × E =>
      (((split e z.1).1, (split e z.2).1), ((split e z.1).2, (split e z.2).2))) :=
    swizzle_preserving.comp ((split_preserving he).prod (split_preserving he))
  exact (volume_measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ((ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ)
    (Fin k)).comp (volume_preserving_pi fun _ => h₁)

/-- The pairing of the later vectors with `e ∧ w`. -/
def crossTerm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {k : ℕ}
    (r : Fin k → ℝ × ℝ) (z : Fin k → K × K) (w : K) : ℝ :=
  ∑ i, ((r i).1 * ⟪(z i).2, w⟫ - ⟪(z i).1, w⟫ * (r i).2)

/-- The region containing the split variables once the first position `b e` is fixed. -/
def splitSet (e : E) {k : ℕ} (b : ℝ) (R : Fin k → ℝ) (V H : ℝ) (a : E → E → ℝ) :
    Set ((ℝ × (ℝ ∙ e)ᗮ) × ((Fin k → ℝ × ℝ) × (Fin k → (ℝ ∙ e)ᗮ × (ℝ ∙ e)ᗮ))) :=
  {y | |y.1.1| ≤ V ∧ (∀ i, |(y.2.1 i).1| ≤ R i ∧ |(y.2.1 i).2| ≤ V) ∧
    y.2.2 ∈ spinSet (E := (ℝ ∙ e)ᗮ) R V H (fun u w => a u w) ∧
    ∀ w : (ℝ ∙ e)ᗮ, ‖w‖ = 1 → |b * ⟪y.1.2, w⟫ - (a e w - crossTerm y.2.1 y.2.2 w)| ≤ H}

lemma isClosed_splitSet (e : E) {k : ℕ} (b : ℝ) (R : Fin k → ℝ) (V H : ℝ) (a : E → E → ℝ) :
    IsClosed (splitSet e b R V H a) := by
  simp only [splitSet, crossTerm, ofPred_and, ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter ?_
    (((isClosed_spinSet R V H _).preimage (continuous_snd.comp continuous_snd)).inter ?_))
  · exact isClosed_iInter fun i => (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const

lemma volume_splitSet_le {n k : ℕ} {e : E} (hn : finrank ℝ (ℝ ∙ e)ᗮ = n) {b V H P : ℝ}
    (hb : 0 < b) (hV : 0 < V) (hH : 0 ≤ H) {R : Fin k → ℝ} (hR : ∀ i, 0 < R i)
    (a : E → E → ℝ)
    (h : volume (spinSet (E := (ℝ ∙ e)ᗮ) R V H (fun u w => a u w)) ≤ ENNReal.ofReal P) :
    volume (splitSet e b R V H a) ≤ ENNReal.ofReal
      (2 * V * ((2 * H / b) ^ n * ballVolume n) * ((4 ^ k * ∏ i, (R i * V)) * P)) := by
  have hn0 := ballVolume_nonneg n
  let box : Set (Fin k → ℝ × ℝ) := univ.pi fun i => Icc (-R i) (R i) ×ˢ Icc (-V) V
  let W := box ×ˢ spinSet (E := (ℝ ∙ e)ᗮ) R V H (fun u w => a u w)
  have hbox : volume box = ENNReal.ofReal (4 ^ k * ∏ i, (R i * V)) := by
    simp only [box]
    rw [volume_pi_pi]
    have he (i : Fin k) : volume (Icc (-R i) (R i) ×ˢ Icc (-V) V) =
        ENNReal.ofReal (4 * (R i * V)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [hR i])]
      congr 1
      ring
    simp only [he]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by have := hR i; positivity),
      Finset.prod_mul_distrib]
    simp
  have hW : volume W ≤ ENNReal.ofReal ((4 ^ k * ∏ i, (R i * V)) * P) := by
    have hp : 0 ≤ ∏ i, (R i * V) := Finset.prod_nonneg fun i _ => by have := hR i; positivity
    rw [Measure.volume_eq_prod, Measure.prod_prod, hbox,
      ENNReal.ofReal_mul (q := P) (by positivity)]
    exact mul_le_mul_right h _
  have hWm : MeasurableSet W :=
    (MeasurableSet.univ_pi fun i => measurableSet_Icc.prod measurableSet_Icc).prod
      (isClosed_spinSet _ _ _ _).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (isClosed_splitSet e b R V H a).measurableSet]
  calc
    _ ≤ ∫⁻ y, W.indicator (fun _ =>
        ENNReal.ofReal (2 * V * ((2 * H / b) ^ n * ballVolume n))) y := by
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ W
      · rw [indicator_of_mem hy]
        have hs : (fun x => (x, y)) ⁻¹' splitSet e b R V H a ⊆
            Icc (-V) V ×ˢ {ξ : (ℝ ∙ e)ᗮ | ∀ w, ‖w‖ = 1 →
              |b * ⟪ξ, w⟫ - (a e w - crossTerm y.1 y.2 w)| ≤ H} :=
          fun x hx => ⟨abs_le.mp hx.1, hx.2.2.2⟩
        refine (measure_mono hs).trans ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          show V - -V = 2 * V by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * V)]
        gcongr
        exact volume_pairing_le hn hb hH _
      · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
        convert measure_empty (μ := (volume : Measure (ℝ × (ℝ ∙ e)ᗮ)))
        refine eq_empty_of_forall_notMem fun x hx => hy ⟨fun i _ => ?_, hx.2.2.1⟩
        exact ⟨abs_le.mp (hx.2.1 i).1, abs_le.mp (hx.2.1 i).2⟩
    _ ≤ _ := by
      rw [lintegral_indicator hWm, setLIntegral_const,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * V * ((2 * H / b) ^ n * ballVolume n))]
      gcongr

lemma spinSet_split {k : ℕ} {R : Fin (k + 1) → ℝ} {V H : ℝ} {a : E → E → ℝ} {x p : E}
    {z : Fin k → E × E} {e : E} {b : ℝ} (he : ‖e‖ = 1) (hx : x = b • e)
    (h : (Fin.cons (x, p) z : Fin (k + 1) → E × E) ∈ spinSet R V H a) :
    (split e p, splitPairs e z) ∈ splitSet e b (fun i => R i.succ) V H a := by
  obtain ⟨h₁, h₂⟩ := h
  have horth (w : (ℝ ∙ e)ᗮ) : ⟪e, (w : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hz (w : (ℝ ∙ e)ᗮ) : ⟪(split e (b • e)).2, w⟫ = 0 := by
    rw [← split_inner, real_inner_smul_left, horth, mul_zero]
  refine ⟨(split_fst_le he p).trans (h₁ 0).2, fun i => ⟨(split_fst_le he _).trans (h₁ i.succ).1,
    (split_fst_le he _).trans (h₁ i.succ).2⟩, ⟨fun i => ⟨(split_snd_le e _).trans (h₁ i.succ).1,
    (split_snd_le e _).trans (h₁ i.succ).2⟩, ?_⟩, ?_⟩
  · intro u w hu hw
    have h := h₂ u w hu hw
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ, hx, wedge, split_inner, hz,
      zero_mul, sub_zero, zero_add] at h
    exact h
  · intro w hw
    have h := h₂ e w he hw
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ, hx, wedge, real_inner_smul_left,
      zero_mul, sub_zero, real_inner_self_eq_norm_sq, he, one_pow, mul_one, split_inner, hz] at h
    convert h using 2
    simp only [crossTerm, splitPairs, split, real_inner_comm e]
    ring

/-- Integrate over the first position after bounding each fiber. -/
lemma volume_by_first {k : ℕ} {S : Set (Fin (k + 1) → E × E)} (hS : MeasurableSet S)
    {F : E → ℝ≥0∞} (hF : ∀ᵐ x : E, volume {y : E × (Fin k → E × E) |
      (Fin.cons (x, y.1) y.2 : Fin (k + 1) → E × E) ∈ S} ≤ F x) :
    volume S ≤ ∫⁻ x, F x := by
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => E × E) 0
  have h₂ : MeasurePreserving (MeasurableEquiv.prodAssoc : (E × E) × (Fin k → E × E) ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have h := (h₁.trans h₂).symm
  rw [← h.measure_preimage_equiv S, Measure.volume_eq_prod,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hS)]
  refine lintegral_mono_ae (hF.mono fun x hx => le_trans (measure_mono fun y hy => ?_) hx)
  have h' : (Fin.insertNth 0 (x, y.1) y.2 : Fin (k + 1) → E × E) ∈ S := hy
  simpa using h'

end Step

/-- **Angular momentum volume bound**, for bilinear forms on any Euclidean space. -/
theorem volume_spinSet_le {H : ℝ} (hH : 0 ≤ H) (n : ℕ) : ∀ (k : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], finrank ℝ E = n →
    ∀ (R : Fin k → ℝ) (V : ℝ) (a : E → E → ℝ), (∀ i, 0 < R i) → 0 < V →
      volume (spinSet R V H a) ≤
        ENNReal.ofReal (spinConst H n k * ∏ i, (R i * V) ^ min (i.val + 1) n) := by
  induction n with
  | zero =>
    intro k E _ _ _ _ _ hn R V a hR hV
    simpa [spinConst] using volume_spinSet_le_box hn hR hV H a
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      intro E _ _ _ _ _ hn R V a hR hV
      simpa [spinConst] using volume_spinSet_le_box hn hR hV H a
    | succ k =>
      intro E _ _ _ _ _ hn R V a hR hV
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      have hn0 := ballVolume_nonneg n
      have hn1 := ballVolume_nonneg (n + 1)
      have hc := spinConst_nonneg hH n k
      have hR0 := hR 0
      have hp : 0 ≤ ∏ i : Fin k, (R i.succ * V) :=
        Finset.prod_nonneg fun i _ => by have := hR i.succ; positivity
      have hq : 0 ≤ ∏ i : Fin k, (R i.succ * V) ^ min (i.val + 1) n :=
        Finset.prod_nonneg fun i _ => by have := hR i.succ; positivity
      let Q := 2 * V * ((2 * H) ^ n * ballVolume n) * ((4 ^ k * ∏ i : Fin k, (R i.succ * V)) *
        (spinConst H n k * ∏ i : Fin k, (R i.succ * V) ^ min (i.val + 1) n))
      have hQ : 0 ≤ Q := by positivity
      refine (volume_by_first (isClosed_spinSet R V H a).measurableSet
        (F := (closedBall (0 : E) (R 0)).indicator
          fun x => ENNReal.ofReal Q * ENNReal.ofReal ((‖x‖ ^ n)⁻¹)) ?_).trans ?_
      · have h0 : ∀ᵐ x : E, x ≠ 0 := by simp [ae_iff]
        filter_upwards [h0] with x hx
        by_cases hxR : x ∈ closedBall (0 : E) (R 0)
        swap
        · rw [indicator_of_notMem hxR, nonpos_iff_eq_zero]
          convert measure_empty (μ := (volume : Measure (E × (Fin k → E × E))))
          refine eq_empty_of_forall_notMem fun y hy => hxR ?_
          simpa using (hy.1 0).1
        rw [indicator_of_mem hxR]
        have hb := norm_pos_iff.mpr hx
        let e := ‖x‖⁻¹ • x
        have he : ‖e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
        have hxe : x = ‖x‖ • e := by simp [e, smul_smul, hb.ne']
        have : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
        have hd : finrank ℝ (ℝ ∙ e)ᗮ = n :=
          Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by rw [he]; norm_num))
        have hv := volume_splitSet_le hd hb hV hH (fun i => hR i.succ) a
          (ih k (ℝ ∙ e)ᗮ hd (fun i => R i.succ) V (fun u w => a u w) (fun i => hR i.succ) hV)
        have hm := (split_preserving he).prod (splitPairs_preserving he k)
        refine (measure_mono fun y hy => spinSet_split he hxe hy).trans
          ((hm.measure_preimage_le _).trans (hv.trans_eq ?_))
        rw [← ENNReal.ofReal_mul hQ]
        congr 1
        simp only [Q, div_pow]
        ring
      · rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ (by finiteness)]
        have h := lintegral_inv_pow_ball (E := E) (R := R 0)
        rw [hn, Nat.add_sub_cancel, volume_unit_ball hn] at h
        refine (mul_le_mul_right h _).trans_eq ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hQ]
        congr 1
        rw [Fin.prod_univ_succ]
        have he : ∏ i : Fin k, (R i.succ * V) ^ min (i.succ.val + 1) (n + 1) =
            (∏ i : Fin k, (R i.succ * V)) * ∏ i : Fin k, (R i.succ * V) ^ min (i.val + 1) n := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fin.val_succ, Nat.add_min_add_right, pow_succ']
        rw [he]
        simp only [Q, spinConst, Fin.val_zero, zero_add]
        rw [show min 1 (n + 1) = 1 by omega]
        push_cast
        ring

end NBody
