import Main.SevenJacobi
import NBody.Cover
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Polynomial.Roots

/-! Generic rank in the original position and velocity space.
One nonzero minor suffices. We use univariate polynomials on lines
through a witness, then change variables at one nonzero parameter. -/

noncomputable section
namespace SixSeven.Seven
open NBody MeasureTheory Filter Set Polynomial
open scoped Matrix.Norms.Elementwise Topology

set_option synthInstance.maxSize 4096

variable [Setting]

def Gap (J : Mat) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ E : Mat, (J - E).rank ≤ r → δ ≤ ‖E‖

lemma norm_joint (p : PairMass) (x y v w : Space) :
    ‖joint p x y v w‖ ≤ 2 * (‖y - x‖ * (p.μ * ‖w - v‖)) := by
  have hp := p.μ_pos
  refine (Matrix.norm_le_iff (by positivity)).mpr fun a b => ?_
  rw [joint, Real.norm_eq_abs, biv_apply]
  have h (i) : ‖axis i‖ = 1 := by simp [axis, EuclideanSpace.single]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hp] using
    wedge_bound (y-x) (p.μ • (w-v)) _ _ (h a) (h b)

variable {k : ℕ} (e : (Fin k ⊕ Fin k) ↪ Fin Setting.d)

def minor (J : Mat) := (J.submatrix e e).det

lemma cont_minor : Continuous (minor e) :=
  (continuous_id.matrix_submatrix e e).matrix_det

lemma rank_lower {J : Mat} (h : minor e J ≠ 0) : k + k ≤ J.rank := by
  have hr := J.rank_submatrix_le e e
  rw [Matrix.rank_of_det_ne_zero h] at hr
  simpa using hr

/-- A strict rank inequality yields a positive distance to the lower
rank stratum. Use the fixed change of bases of J on nearby matrices. -/
theorem gap_of_rank {J : Mat} {r : ℕ} (hr : r < J.rank) : ∃ δ > 0, Gap J r δ := by
  obtain ⟨V,U,f,_,_,hf⟩ := J.exists_rank_normal_form
  let σ (i : Fin J.rank) := f.symm (.inl i)
  let F (A : Mat) := ((V * A * U).submatrix σ σ).det
  have hc : Continuous F :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix
      σ σ).matrix_det
  have he : (V * J * U).submatrix σ σ = 1 := by
    rw [hf]
    ext i j
    simp [Matrix.submatrix_apply, σ]
  have hn : F J ≠ 0 := by simp [F, he]
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.eventually_ne hn)
  refine ⟨δ,hδ,fun E hE => le_of_not_gt fun hlt => ?_⟩
  have h : F (J - E) ≠ 0 := hs (by simpa [dist_eq_norm_sub] using hlt)
  have hu := (V * (J - E) * U).rank_submatrix_le σ σ
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hu
  exact hr.not_ge (hu.trans ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans hE)))

omit [Setting] in
private lemma block_det :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 (-1) (0 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0 := by
  have h : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 (-1) (0 : Matrix (Fin k) (Fin k) ℝ) *
      Matrix.fromBlocks 0 (-1) 1 0 = 1 := by
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hs := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hs
  exact left_ne_zero_of_mul (hs ▸ one_ne_zero)

private lemma axes_det :
    minor e (∑ i, biv (axis (e (.inl i))) (axis (e (.inr i)))) ≠ 0 := by
  unfold minor
  convert block_det (k := k) using 2
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.submatrix_apply, Matrix.sum_apply, biv, axis, EuclideanSpace.single,
      PiLp.single_apply, Matrix.one_apply, mul_ite, eq_comm]

variable {m : Fin 7 → ℝ} (hm : ∀ i, 0 < m i)

include hm in
lemma witness (hk : k ≤ 6) :
    ∃ w : FullPhase (Fin 7), minor e (spin m w.1 w.2) ≠ 0 := by
  obtain ⟨j⟩ : Nonempty (Fin k ↪ Fin 6) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let x := Function.extend j (fun i => axis (e (.inl i))) (0 : Fin 6 → Space)
  let y := Function.extend j (fun i => axis (e (.inr i))) (0 : Fin 6 → Space)
  let q : Config (Fin 7) := Fin.cons (0 : Space) x
  let p : Config (Fin 7) := Fin.cons (-∑ i, y i) y
  let u : Config (Fin 7) := fun i => (m i)⁻¹ • p i
  have hu (i) : m i • u i = p i := smul_inv_smul₀ (hm i).ne' _
  have h0 : moment m u = 0 := by simp [moment, hu, Fin.sum_univ_succ, p]
  have hb (a : Space) : biv a 0 = 0 := by ext; simp [biv]
  have hz (a : Space) : biv 0 a = 0 := by ext; simp [biv]
  refine ⟨(q,u),?_⟩
  change minor e (spin m q u) ≠ 0
  simp only [spin, h0, hb, smul_zero, sub_zero, ← biv_smul, hu]
  rw [Fin.sum_univ_succ]
  simp only [q, p,
    Fin.cons_zero, hz, zero_add, Fin.cons_succ]
  have he : (∑ i, biv (axis (e (.inl i))) (axis (e (.inr i)))) =
      ∑ i, biv (x i) (y i) := by
    refine Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) (fun i => ?_)
    · rw [show x i = 0 from Function.extend_apply' _ _ _ hi, hz]
    · simp [x, y, j.injective.extend_apply]
  rw [← he]
  exact axes_det e

lemma cont_spin (m : Fin 7 → ℝ) :
    Continuous fun z : FullPhase (Fin 7) => spin m z.1 z.2 := by
  refine continuous_matrix fun a b => ?_
  simp only [spin, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, biv, Matrix.of_apply,
    smul_eq_mul, moment]
  fun_prop

private lemma line_entry (m : Fin 7 → ℝ) (x y u v : Config (Fin 7)) (a b : Fin Setting.d) :
    ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = spin m (x+t • y) (u+t • v) a b := by
  let f (z w : Space) (i : Fin Setting.d) := C (z i) + X * C (w i)
  let g (z w s r : Space) := f z w a * f s r b - f z w b * f s r a
  have hl (q p : Config (Fin 7)) (t : ℝ) :
      moment m (q + t • p) = moment m q + t • moment m p := by
    unfold moment
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => smul_comm (m i) t (p i))
  refine ⟨(∑ i, C (m i) * g (x i) (y i) (u i) (v i)) -
    C ((∑ i, m i)⁻¹) * g (moment m x) (moment m y) (moment m u) (moment m v), fun t => ?_⟩
  simp [spin, hl, Matrix.sum_apply, biv, eval_finsetSum, f, g, mul_comm t]

lemma line_poly (m : Fin 7 → ℝ) (w z : FullPhase (Fin 7)) :
    ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = minor e (spin m (w + t • z).1 (w + t • z).2) := by
  choose P hP using line_entry m w.1 z.1 w.2 z.2
  let M := Matrix.of fun i j => P (e i) (e j)
  refine ⟨M.det, fun t => ?_⟩
  change (evalRingHom t) M.det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, minor]
  congr 1
  ext i j
  exact hP _ _ t

omit [Setting] in
private lemma ae_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f) {w : E} (hw : f w ≠ 0)
    (hp : ∀ z : E, ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = f (w + t • z)) :
    ∀ᵐ z ∂μ, f z ≠ 0 := by
  have ha : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ, f (w + t • z) ≠ 0 := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨P,he⟩ := hp z
    have hn : P ≠ 0 := by
      intro h
      apply hw
      simpa [h] using (he 0).symm
    rw [ae_iff]
    simpa [Polynomial.IsRoot, he] using (finite_setOfPred_isRoot hn).countable.measure_zero volume
  have hc : Continuous fun p : E × ℝ => f (w + p.2 • p.1) := by fun_prop
  have hb := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ))
    (p := fun z t => f (w + t • z) ≠ 0)
    (isOpen_ne_fun hc continuous_const).measurableSet).mp ha
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  obtain ⟨t,ht,h⟩ := (hz.and hb).exists
  have hy := ((Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht)).comp
    (quasiMeasurePreserving_add_left μ (-w))).ae h
  filter_upwards [hy] with y h'
  change f (w + t • (t⁻¹ • (-w + y))) ≠ 0 at h'
  rwa [smul_inv_smul₀ ht, add_neg_cancel_left] at h'

include hm in
theorem generic_lower (hk : k ≤ 6) (hd : k + k ≤ Setting.d) {r : ℕ} (hr : r < k + k) :
    ∀ᵐ z : FullPhase (Fin 7), k + k ≤ (spin m z.1 z.2).rank ∧
      ∃ δ > 0, Gap (spin m z.1 z.2) r δ := by
  obtain ⟨f⟩ : Nonempty ((Fin k ⊕ Fin k) ↪ Fin Setting.d) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨w,hw⟩ := witness f hm hk
  filter_upwards [ae_poly volume ((cont_minor f).comp (cont_spin m)) (w := w) hw
    (line_poly f m w)] with z hz
  have h := rank_lower f hz
  exact ⟨h, gap_of_rank (hr.trans_le h)⟩


lemma spin_skew (m : Fin 7 → ℝ) (q u : Config (Fin 7)) :
    (spin m q u).transpose = -spin m q u := by
  ext a b
  have h (x p : Space) : biv x p b a = - biv x p a b := by simp [biv]
  simp only [spin, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, h, smul_neg, Finset.sum_neg_distrib]
  abel

lemma ten_upper (hd : Setting.d ≤ 11) (m : Fin 7 → ℝ) (q u : Config (Fin 7)) :
    (spin m q u).rank ≤ 10 := by
  let J := spin m q u
  change J.rank ≤ 10
  have hr := J.rank_le_card_width
  rw [Fintype.card_fin] at hr
  by_contra! h
  have he : J.rank = Fintype.card (Fin Setting.d) := by rw [Fintype.card_fin]; omega
  have hn := (J.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))).ne_zero
  have hs := Matrix.det_transpose J
  have hh : J.transpose = -J := spin_skew m q u
  rw [hh, Matrix.det_neg, show Fintype.card (Fin Setting.d) = 11 by rw [Fintype.card_fin]; omega] at hs
  apply hn
  linarith

include hm in
theorem generic_twelve (hd : 12 ≤ Setting.d) :
    ∀ᵐ z : FullPhase (Fin 7), (spin m z.1 z.2).rank = 12 ∧
      ∃ δ > 0, Gap (spin m z.1 z.2) 10 δ := by
  filter_upwards [generic_lower hm (k := 6) le_rfl hd (r := 10) (by decide)] with z h
  exact ⟨le_antisymm (spin_rank_le hm _ _) h.1, h.2⟩

include hm in
theorem generic_ten (hd : 10 ≤ Setting.d) (hd' : Setting.d ≤ 11) :
    ∀ᵐ z : FullPhase (Fin 7), (spin m z.1 z.2).rank = 10 ∧
      ∃ δ > 0, Gap (spin m z.1 z.2) 8 δ := by
  filter_upwards [generic_lower hm (k := 5) (by decide) hd (r := 8) (by decide)] with z h
  exact ⟨le_antisymm (ten_upper hd' m _ _) h.1, h.2⟩

end SixSeven.Seven
