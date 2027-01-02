import RankThreshold

open Filter MeasureTheory Polynomial
noncomputable section

namespace RankThreshold

variable {n d : ℕ}

/-- A polynomial on each line through a nonzero witness is nonzero almost everywhere.
The measure on directions need not be normalized. -/
private theorem ae_ne_of_lines {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ) (hf : Continuous f)
    (w : E) (hw : f w ≠ 0)
    (hp : ∀ z : E, ∃ p : ℝ[X], ∀ t : ℝ, eval t p = f (w + t • z)) :
    ∀ᵐ z ∂μ, f z ≠ 0 := by
  have h : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ, f (w + t • z) ≠ 0 := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨p, he⟩ := hp z
    have pn : p ≠ 0 := by
      intro h
      apply hw
      simpa [h] using (he 0).symm
    rw [ae_iff]
    simpa only [not_not, IsRoot, he] using (finite_setOfPred_isRoot pn).measure_zero volume
  have hm : MeasurableSet {x : E × ℝ | f (w + x.2 • x.1) ≠ 0} :=
    (isOpen_ne_fun (hf.comp (show Continuous (fun x : E × ℝ => w + x.2 • x.1) by
      fun_prop)) continuous_const).measurableSet
  have ht : ∀ᵐ t : ℝ, ∀ᵐ z ∂μ, f (w + t • z) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun z t => f (w + t • z) ≠ 0) hm).mp h
  obtain ⟨t, htz, ht0⟩ := (ht.and (Measure.ae_ne volume 0)).exists
  have hi := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht0)).comp
    (quasiMeasurePreserving_add_left μ (-w))
  filter_upwards [hi.ae htz] with z hz
  simpa [Function.comp_apply, smul_inv_smul₀ ht0] using hz

private lemma center_apply (m : Fin n → ℝ) (q : Points n d) (a : Fin d) :
    center m q a = (∑ i, m i)⁻¹ * ∑ i, m i * q i a := by
  simp [center, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restrict the minor to an affine line and evaluate its polynomial matrix. -/
private theorem ae_minor (m : Fin n → ℝ) (r c : ι → Fin d) (w : State n d)
    (hw : ((angular m w).submatrix r c).det ≠ 0) :
    ∀ᵐ z : State n d, ((angular m z).submatrix r c).det ≠ 0 := by
  let : (volume : Measure (State n d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Points n d)) volume
  refine ae_ne_of_lines volume (fun z => ((angular m z).submatrix r c).det) ?_ w hw ?_
  · apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [Matrix.submatrix_apply, angular, PiLp.sub_apply, center_apply]
    fun_prop
  intro z
  let q (i : Fin n) (a : Fin d) : ℝ[X] := C (w.1 i a) + X * C (z.1 i a)
  let v (i : Fin n) (a : Fin d) : ℝ[X] := C (w.2 i a) + X * C (z.2 i a)
  let u (a : Fin d) := C ((∑ i, m i)⁻¹) * ∑ i, C (m i) * q i a
  let A : Matrix ι ι ℝ[X] := fun a b => ∑ i, C (m i) *
    ((q i (r a) - u (r a)) * v i (c b) - (q i (c b) - u (c b)) * v i (r a))
  refine ⟨A.det, fun t => ?_⟩
  change (evalRingHom t) A.det = _
  rw [RingHom.map_det]
  congr 1
  ext a b
  change eval t (A a b) = _
  simp only [A, q, v, u, angular, center_apply,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, eval_finsetSum, eval_mul, eval_add, eval_sub,
    eval_C, eval_X, Matrix.submatrix_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Use one extra body to cancel all weighted position sums. Swapping the
two column blocks makes the witness minor diagonal with entries ±1. -/
private theorem witness_minor {k : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (u : Option (Fin k) ↪ Fin n) (e : (Fin k ⊕ Fin k) ↪ Fin d) :
    ∃ w : State n d, ((angular m w).submatrix e (e ∘ Sum.swap)).det ≠ 0 := by
  classical
  let q : Points n d := fun i => WithLp.toLp 2 (Function.extend e
    (Sum.elim (fun a => ((if u (some a) = i then 1 else 0) -
      (if u none = i then 1 else 0)) / m i) (fun _ => 0)) (fun _ => 0))
  let v : Points n d := fun i => WithLp.toLp 2 (Function.extend e
    (Sum.elim (fun _ => 0) (fun a => if u (some a) = i then 1 else 0)) (fun _ => 0))
  have ql (i a) : q i (e (.inl a)) = ((if u (some a) = i then 1 else 0) -
      (if u none = i then 1 else 0)) / m i := by
    simp [q, e.injective.extend_apply]
  have qr (i a) : q i (e (.inr a)) = 0 := by simp [q, e.injective.extend_apply]
  have vl (i a) : v i (e (.inl a)) = 0 := by simp [v, e.injective.extend_apply]
  have vr (i a) : v i (e (.inr a)) = if u (some a) = i then 1 else 0 := by
    simp [v, e.injective.extend_apply]
  have cl (a) : center m q (e (.inl a)) = 0 := by
    simp [center_apply, ql, mul_div_cancel₀ _ (hm _).ne', Finset.sum_sub_distrib]
  have cr (a) : center m q (e (.inr a)) = 0 := by simp [center_apply, qr]
  have lr (a b) : angular m (q, v) (e (.inl a)) (e (.inr b)) =
      if a = b then 1 else 0 := by
    simp [angular, PiLp.sub_apply, ql, qr, vl, vr, cl, cr, mul_ite, u.injective.eq_iff,
      mul_div_cancel₀ _ (hm _).ne']
  have rl (a b) : angular m (q, v) (e (.inr a)) (e (.inl b)) =
      -(if b = a then 1 else 0) := by
    rw [← lr]
    simp only [angular, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
  let s : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have he : (angular m (q, v)).submatrix e (e ∘ Sum.swap) = Matrix.diagonal s := by
    ext a b
    cases a <;> cases b
    · simp [Matrix.diagonal_apply, s, lr]
    · simp [angular, PiLp.sub_apply, vl]
    · simp [angular, PiLp.sub_apply, qr, cr]
    · simp [Matrix.diagonal_apply, s, rl, eq_comm]
      split <;> simp
  refine ⟨(q, v), ?_⟩
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by cases i <;> simp [s]

/-- The generic rank bound required by `Inputs.generic` for positive masses. -/
theorem generic (m : Fin n → ℝ) (hn : 3 ≤ n) (hd : 2 * n - 4 ≤ d)
    (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : State n d, 2 * (n - 3) < (angular m z).rank := by
  obtain ⟨u⟩ : Nonempty (Option (Fin (n - 2)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Fin (n - 2) ⊕ Fin (n - 2)) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨w, hw⟩ := witness_minor m hm u e
  filter_upwards [ae_minor m e (e ∘ Sum.swap) w hw] with z hz
  apply lt_of_lt_of_le _ ((angular m z).rank_submatrix_le e (e ∘ Sum.swap))
  rw [Matrix.rank_of_det_ne_zero hz, Fintype.card_sum, Fintype.card_fin]
  omega

#print axioms generic

end RankThreshold
