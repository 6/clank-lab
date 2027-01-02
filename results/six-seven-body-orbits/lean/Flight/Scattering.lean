import Flight.Stability

/-! # A jointly measurable asymptotic momentum and its inverse estimate

Use discrete samples of the same measurable splitting scheme as occupation.
Values off the escaping domain play no role in the change of variables.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set
open scoped Topology RealInnerProductSpace

variable [Setting]

def sample (M : ℝ) (k : ℕ) : FullPhase Bool → FullPhase Bool :=
  LimitVolume.value (fun n z => Splitting.approx (force (fun _ => M/2)) n (z,k))

def terminal (M : ℝ) : FullPhase Bool → Space :=
  LimitVolume.value (fun k z => (sample M k z).2 true - (sample M k z).2 false)

def scatter (b : PairMass) (z : Space × Space) : Space :=
  b.μ • terminal b.total (seed z.1 (initialU b z.2))

lemma measurable_scatter (b : PairMass) : Measurable (scatter b) := by
  have hs (k : ℕ) : Measurable (sample b.total k) :=
    LimitVolume.measurable_value fun n =>
      (Splitting.approx_measurable (measurable_force _) n).comp
        (measurable_id.prodMk measurable_const)
  have ht : Measurable (terminal b.total) := by
    apply LimitVolume.measurable_value
    intro k
    exact ((measurable_pi_apply true).comp (hs k).snd).sub
      ((measurable_pi_apply false).comp (hs k).snd)
  have hz : Measurable (fun z : Space × Space => seed z.1 (initialU b z.2)) := by
    unfold seed initialU
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
      cases i <;> simp <;> fun_prop
  exact (measurable_const (a := b.μ)).smul (ht.comp hz)

lemma sample_eq {M : ℝ} (hM : 0 < M) (k : ℕ) {q w : ℝ → Config Bool}
    (hr : Regular (fun _ => M/2) q w (Ici 0)) : sample M k (q 0,w 0) = (q k,w k) := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  obtain ⟨A,r,hs⟩ := (hr.mono (show Icc 0 (k:ℝ) ⊆ Ici 0 from Icc_subset_Ici_self)).segment
    (fun _ => half_pos hM) hk
  have hl := hs.converges (right_mem_Icc.mpr hk)
  exact tendsto_nhds_unique (LimitVolume.limit ⟨_,hl⟩) hl

lemma scatter_path (hα : α = 1) (b : PairMass) (y p : Space)
    (he : 4*b.total ≤ ‖y‖ * ‖initialU b p‖^2)
    (hc : ‖y‖ * ‖initialU b p‖ / 2 ≤ ⟪y,initialU b p⟫) :
    ∃ (Y U : ℝ → Space) (u : Space), Y 0 = y ∧ U 0 = initialU b p ∧
      Escape b.total Y U ∧ Tendsto U atTop (𝓝 u) ∧ scatter b (y,p) = b.μ • u := by
  obtain ⟨q,w,hz,hr⟩ := seed_forward hα b.total_pos y (initialU b p) he hc
  have hY : rel q 0 = y := by
    have h : q 0 = (seed y (initialU b p)).1 := congrArg Prod.fst hz
    simp [rel,h,seed]
  have hU : rel w 0 = initialU b p := by
    have h : w 0 = (seed y (initialU b p)).2 := congrArg Prod.snd hz
    simp [rel,h,seed]
  have H : Escape b.total (rel q) (rel w) :=
    ⟨ref_of_regular hr,b.total_pos,by rwa [hY,hU],by rwa [hY,hU]⟩
  obtain ⟨u,hu,-⟩ := H.limit hα
  refine ⟨_,_,u,hY,hU,H,hu,?_⟩
  change b.μ • terminal b.total (seed y (initialU b p)) = _
  rw [← hz]
  have hl : Tendsto (fun k : ℕ => (sample b.total k (q 0,w 0)).2 true -
      (sample b.total k (q 0,w 0)).2 false) atTop (𝓝 u) := by
    simp_rw [sample_eq b.total_pos _ hr]
    exact hu.comp tendsto_natCast_atTop_atTop
  exact congrArg (b.μ • ·) (tendsto_nhds_unique (LimitVolume.limit ⟨_,hl⟩) hl)

/-- The cone is cut at a common speed in *velocity* coordinates. -/
def cone (b : PairMass) (y : Space) (w : ℝ) : Set Space :=
  {p | w ≤ ‖initialU b p‖ ∧ ‖y‖ * ‖initialU b p‖ / 2 ≤ ⟪y,initialU b p⟫}

lemma path_of_cone (hα : α = 1) {b : PairMass} {y p : Space} {w : ℝ}
    (hw : 0 < w) (hs : 10240*b.total ≤ ‖y‖ * w^2) (hp : p ∈ cone b y w) :
    ∃ (Y U : ℝ → Space) (u : Space), Y 0 = y ∧ U 0 = initialU b p ∧
      Escape b.total Y U ∧ Tendsto U atTop (𝓝 u) ∧ scatter b (y,p) = b.μ • u := by
  apply scatter_path hα b y p _ hp.2
  exact (show 4*b.total ≤ ‖y‖ * w^2 by linarith [b.total_pos]).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hp.1 _) (norm_nonneg _))

theorem scatter_inverse (hα : α = 1) {b : PairMass} {y p q : Space} {w : ℝ}
    (hw : 0 < w) (hs : 10240*b.total ≤ ‖y‖ * w^2) (hp : p ∈ cone b y w) (hq : q ∈ cone b y w) :
    ‖p - q‖ ≤ 2 * ‖scatter b (y,p) - scatter b (y,q)‖ := by
  obtain ⟨Y,U,u,hY,hU,H,hu,ep⟩ := path_of_cone hα hw hs hp
  obtain ⟨X,V,v,hX,hV,G,hv,eq⟩ := path_of_cone hα hw hs hq
  have hi := inverse_bound H G hα (hX.trans hY.symm) hw (by rw [hU]; exact hp.1)
    (by rw [hV]; exact hq.1) (by rwa [hY]) hu hv
  rw [hU,hV,initialU,initialU,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr b.μ_pos),inv_mul_le_iff₀ b.μ_pos] at hi
  rwa [ep, eq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos b.μ_pos,mul_left_comm]

lemma outgoing_cone {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ z : FullPhase (Fin n), Function.Injective z.1 → outgoing hm c C v d z →
      let b := d.my hm
      let y := d.y hm z.1
      let w := c * speedCut v / b.μ
      0 < w ∧ 10240*b.total ≤ ‖y‖ * w^2 ∧ d.p hm z.2 ∈ cone b y w := by
  let b := d.my hm
  let D := Real.sqrt b.μ
  have hμ := b.μ_pos
  have hD : 0 < D := Real.sqrt_pos.mpr hμ
  filter_upwards [eventual_projection d hm hα hc hC, reference_criteria d hm hα hc hC,
    eventually_gt_atTop 0, fast_impulse n (20480 * D * b.total * b.μ^2 / c^2)]
    with v hp he hv hfast z hf ho
  have hs : 0 < speedCut v := Real.rpow_pos_of_pos hv _
  have hy := (hp z hf ho).1
  refine ⟨div_pos (mul_pos hc hs) hμ,?_,?_,(he z hf ho).2⟩
  · have hk := hfast.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    change 10240*b.total ≤ ‖d.y hm z.1‖ * (c * speedCut v / b.μ)^2
    change _ ≤ 2 * D * ‖d.y hm z.1‖ * _ at hk
    field_simp at hk ⊢
    linarith
  · rw [initialU_norm]
    exact div_le_div_of_nonneg_right ho.2.2.2.2.2.2.2.2.1 hμ.le

end SixSeven.Flight
