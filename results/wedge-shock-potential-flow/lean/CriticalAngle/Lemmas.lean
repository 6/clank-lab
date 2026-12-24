import CriticalAngle.Mach
import CriticalAngle.Units

/-! # Lemmas 4 and 5 of the paper, for any data

The set `E` of limit velocities at the vertex of a sequence of admissible solutions, the velocities `A` behind steady shocks
and the lines `V` along the wedge sides. The proofs are in `WedgeShock/Main.lean` (`frontier_limitSet_subset`) and
`WedgeShock/Polar.lean`, in the units `ρ₁ = c₁ = 1`; here they are carried to any units. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot cj
open DetachedShock

/-- **The set `A`**: the subsonic velocities behind a steady shock with upstream state (1). `|q|² < c²`, where `c²` is given by
Bernoulli's law with the constant of state (1). -/
def shockVelocities (D : Data) : Set ℂ :=
  {q | normSq q < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q) ∧ D.IsShockState q}

/-- **The set `V`**: the two lines through `0` at the angles `θ` and `-θ`, along the sides of the wedge and of its mirror
image. -/
def wedgeLines (θ : ℝ) : Set ℂ := {q | |q.im| * Real.cos θ = |q.re| * Real.sin θ}

/-- The closed disk `K` of radius `r` about `0` consists of steady subsonic velocities (for the Bernoulli constant of
state (1)). -/
def SubsonicDisk (D : Data) (r : ℝ) : Prop := 0 ≤ r ∧ r ^ 2 < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - r ^ 2)

/-- **The set `E`**: the limits of `Dϕⁱ(xⁱ)` along subsequences, where `xⁱ → P₃ = 0` in the flow regions, reflected in the axis.
So `q` is in `E` if `q` or its mirror image is a limit of `Dϕⁱ(xⁱ)` with `xⁱ ∈ Ωⁱ`. -/
def limitVelocities {D : Data} {θ : ℕ → ℝ} (R : ∀ i, Admissible D (θ i)) : Set ℂ :=
  {q | ∃ (i : ℕ → ℕ) (x : ℕ → ℂ), Tendsto i atTop atTop ∧ (∀ n, x n ∈ (R (i n)).Ω) ∧ Tendsto x atTop (𝓝 0) ∧
    (Tendsto (fun n => (R (i n)).V (x n)) atTop (𝓝 q) ∨
      Tendsto (fun n => (R (i n)).V (x n)) atTop (𝓝 ((starRingEnd ℂ) q)))}

variable {D D' : Data} {r k : ℝ}

/-! ### In the units `ρ₁ = c₁ = 1` -/

theorem subsonic_iff_unit (h1 : D.ρ₁ = 1) {s : ℝ} :
    Subsonic D.γ D.u₁ s ↔ s ^ 2 < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - s ^ 2) := by
  rw [D.c₁sq_eq_one h1]; rfl

theorem shockVelocities_unit (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) : shockVelocities D = polarA D.γ D.u₁ := by
  ext q
  have hs : Real.sqrt (normSq q) = ‖q‖ := rfl
  constructor
  · rintro ⟨h2, h3⟩
    have hsub : Subsonic D.γ D.u₁ ‖q‖ := by rw [subsonic_iff_unit h1, Complex.sq_norm]; exact h2
    have hlt : normSq q < D.u₁ ^ 2 := by
      rw [← Complex.sq_norm]; have := hsub.lt D.one_lt_γ hu; gcongr
    rw [mem_polarA_iff D.one_lt_γ hu hsub, ← D.polarX_eq h1, ← hs]
    exact (D.isShockState_iff hlt).1 h3
  · intro h
    have hsub := h.1
    have hlt : normSq q < D.u₁ ^ 2 := by
      rw [← Complex.sq_norm]; have := hsub.lt D.one_lt_γ hu; gcongr
    rw [mem_polarA_iff D.one_lt_γ hu hsub, ← D.polarX_eq h1, ← hs] at h
    refine ⟨?_, (D.isShockState_iff hlt).2 h⟩
    rw [subsonic_iff_unit h1, Complex.sq_norm] at hsub; exact hsub

/-- A point of the closure of `Ω` is replaced by a nearby point of `Ω` with nearly the same velocity. -/
theorem exists_near {θ : ℝ} (R : Admissible D θ) {x : ℂ} (hx : x ∈ closure R.Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ R.Ω, dist y x < ε ∧ dist (R.V y) (R.V x) < ε := by
  have hne : (𝓝[R.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto R.V (𝓝[R.Ω] x) (𝓝 (R.V x)) := (R.V_cont x hx).mono subset_closure
  have h5 : ∀ᶠ y in 𝓝[R.Ω] x, dist y x < ε := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)
  have h6 : ∀ᶠ y in 𝓝[R.Ω] x, dist (R.V y) (R.V x) < ε := h1.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨y, h2, h3, h4⟩ := ((eventually_mem_nhdsWithin (a := x) (s := R.Ω)).and (h5.and h6)).exists
  exact ⟨y, h2, h3, h4⟩

/-- `E`, as the set of limits for the reflected flows. -/
theorem limitVelocities_eq (cited : Cited.Near) {θ : ℝ} {θi : ℕ → ℝ} (hθi : ∀ i, θi i ∈ Ioo D.θd (Real.pi / 2))
    (hθ : D.θd < θ) (hlim : Tendsto θi atTop (𝓝 θ)) (R : ∀ i, Admissible D (θi i)) {F : ℕ → Flow}
    (hF : ∀ i, Unfolds (R i) (F i)) : limitVelocities R = limitSet F := by
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D (σ := (θ - D.θd) / 2) (by linarith)
  have hT : ∀ᶠ j in atTop, m ≤ T₁ (R j) := by
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : D.θd + (θ - D.θd) / 2 < θ))] with j hj
    exact Hm _ hj.le (hθi j).2 _
  choose g hg using fun i => Shape.exists cited (hθi i) (hF i)
  -- the gradient near the vertex
  have hgrad : ∀ j, m ≤ T₁ (R j) → ∀ x ∈ region (F j), ‖x‖ < m →
      fold x ∈ closure (R j).Ω ∧ grad (F j).φ x = reflV (R j) x := fun j hj x hx hxm =>
    ⟨region_closure (hθi j) (hF j) (hg j) (T_lt hxm hj) hx,
      (potential_facts (hθi j) (hF j) (hg j) (T_lt hxm hj) hx).2⟩
  ext q
  constructor
  · rintro ⟨i, x, hi, hx, hx0, hq⟩
    -- points of `Ω` near the vertex are in `region`
    have hreg : ∀ᶠ n in atTop, x n ∈ region (F (i n)) ∧ ‖x n‖ < m ∧ m ≤ T₁ (R (i n)) := by
      have h2 := hx0.norm
      rw [norm_zero] at h2
      filter_upwards [h2.eventually (gt_mem_nhds hm), hi.eventually hT] with n h3 h4
      have him := ((R (i n)).subset_Lam (hx n)).1
      have hfx := fold_of_nonneg him.le
      have hTx := T_lt h3 h4
      refine ⟨(region_iff (hθi _) (hF _) (hg _) hTx).2 ?_, h3, h4⟩
      rw [hfx] at hTx ⊢
      have h5 := (hg (i n)).right _ (hx n)
      obtain ⟨h6, h7⟩ := ((hg (i n)).Om _ ⟨h5, hTx⟩).1 (hx n)
      exact ⟨(le_max_left _ _).trans_lt h6, h5, h7⟩
    rcases hq with hq | hq
    · have hz : Tendsto (fun n => (i n, x n)) atTop (vertexFilter F) :=
        tendsto_vertexFilter.2 ⟨hi, hx0, hreg.mono fun n h => h.1⟩
      refine MapClusterPt.of_comp hz (Tendsto.mapClusterPt (hq.congr' ?_))
      filter_upwards [hreg] with n h
      have him := ((R (i n)).subset_Lam (hx n)).1
      change _ = grad (F (i n)).φ (x n)
      rw [(hgrad _ h.2.2 _ h.1 h.2.1).2, reflV, ite_eq_left him.le, fold_of_nonneg him.le]
    · have hz : Tendsto (fun n => (i n, (starRingEnd ℂ) (x n))) atTop (vertexFilter F) := by
        refine tendsto_vertexFilter.2 ⟨hi, ?_, hreg.mono fun n h => (mem_region_cj _ _).2 h.1⟩
        have := (continuous_conj.tendsto (0 : ℂ)).comp hx0
        rwa [map_zero] at this
      have hq' := (continuous_conj.tendsto _).comp hq
      rw [conj_conj] at hq'
      refine MapClusterPt.of_comp hz (Tendsto.mapClusterPt (hq'.congr' ?_))
      filter_upwards [hreg] with n h
      have him := ((R (i n)).subset_Lam (hx n)).1
      have hf : fold ((starRingEnd ℂ) (x n)) = x n :=
        Complex.ext rfl (by change |(-(x n).im)| = _; rw [abs_neg, abs_of_pos him])
      change (starRingEnd ℂ) ((R (i n)).V (x n)) = grad (F (i n)).φ ((starRingEnd ℂ) (x n))
      have hreg' : (starRingEnd ℂ) (x n) ∈ region (F (i n)) := (mem_region_cj _ _).2 h.1
      rw [(hgrad _ h.2.2 _ hreg' (by rw [RCLike.norm_conj]; exact h.2.1)).2, reflV,
        ite_eq_right (by rw [conj_im]; linarith), hf]
  · intro hq
    obtain ⟨i, x, hi, hx, hx0, hlimq⟩ := mem_limitSet_iff.1 hq
    have h2 := hx0.norm
    rw [norm_zero] at h2
    have hgood := (h2.eventually (gt_mem_nhds hm)).and (hi.eventually hT)
    -- choose the sign of the ordinate along a subsequence
    have key : ∀ (P : ℕ → Prop), (∃ᶠ n in atTop, P n) → ∀ q' : ℂ,
        (∀ κ : ℕ → ℕ, StrictMono κ → (∀ n, P (κ n)) → (∀ n, ‖x (κ n)‖ < m ∧ m ≤ T₁ (R (i (κ n)))) →
          Tendsto (fun n => (R (i (κ n))).V (fold (x (κ n)))) atTop (𝓝 q')) →
        ∃ (i' : ℕ → ℕ) (y : ℕ → ℂ), Tendsto i' atTop atTop ∧ (∀ n, y n ∈ (R (i' n)).Ω) ∧ Tendsto y atTop (𝓝 0) ∧
          Tendsto (fun n => (R (i' n)).V (y n)) atTop (𝓝 q') := by
      intro P hP q' H
      obtain ⟨κ, hκ, hκP⟩ := extraction_of_frequently_atTop (hP.and_eventually hgood)
      have hV := H κ hκ (fun n => (hκP n).1) fun n => (hκP n).2
      have ht := hκ.tendsto_atTop
      choose y hy1 hy2 hy3 using fun n : ℕ => exists_near (R (i (κ n)))
        (hgrad _ (hκP n).2.2 _ (hx _) (hκP n).2.1).1 (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hf0 : Tendsto (fun n => fold (x (κ n))) atTop (𝓝 0) := by
        have := (continuous_fold.tendsto (0 : ℂ)).comp (hx0.comp ht)
        rwa [fold_of_nonneg (by simp)] at this
      refine ⟨i ∘ κ, y, hi.comp ht, hy1, ?_, ?_⟩
      · exact hf0.congr_dist (squeeze_zero (fun _ => dist_nonneg)
          (fun n => by rw [dist_comm]; exact (hy2 n).le) h0)
      · exact hV.congr_dist (squeeze_zero (fun _ => dist_nonneg)
          (fun n => by rw [dist_comm]; exact (hy3 n).le) h0)
    by_cases hup : ∃ᶠ n in atTop, 0 ≤ (x n).im
    · obtain ⟨i', y, a, b, c, d⟩ := key _ hup q fun κ hκ hP hgd => by
        refine (hlimq.comp hκ.tendsto_atTop).congr fun n => ?_
        change grad (F (i (κ n))).φ (x (κ n)) = _
        rw [(hgrad _ (hgd n).2 _ (hx _) (hgd n).1).2, reflV, ite_eq_left (hP n)]
      exact ⟨i', y, a, b, c, Or.inl d⟩
    · have hlow : ∃ᶠ n in atTop, ¬ 0 ≤ (x n).im := (not_frequently.1 hup).frequently
      obtain ⟨i', y, a, b, c, d⟩ := key _ hlow ((starRingEnd ℂ) q) fun κ hκ hP hgd => by
        refine ((continuous_conj.tendsto q).comp (hlimq.comp hκ.tendsto_atTop)).congr fun n => ?_
        change (starRingEnd ℂ) (grad (F (i (κ n))).φ (x (κ n))) = _
        rw [(hgrad _ (hgd n).2 _ (hx _) (hgd n).1).2, reflV, ite_eq_right (hP n), conj_conj]
      exact ⟨i', y, a, b, c, Or.inr d⟩

theorem adm_of_unfolds {θ : ℝ} (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) {R : Admissible D θ} {F : Flow} (h : Unfolds R F)
    (e : F.θ = θ) : Adm D F := by
  subst e; exact ⟨hθ, R, h⟩

/-- **Lemma 4** in the units `ρ₁ = c₁ = 1`. -/
theorem lemma4_unit (cited : Cited.Near) (interiorEstimate_one : Cited.InteriorEstimateOne)
    (reshetnyak : Cited.Reshetnyak) (D : Data) (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) {θ : ℝ}
    (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) {θi : ℕ → ℝ} (hθi : ∀ i, θi i ∈ Ioo D.θd (Real.pi / 2))
    (hlim : Tendsto θi atTop (𝓝 θ)) (R : ∀ i, Admissible D (θi i))
    (hP : Tendsto (fun i => (R i).P₂) atTop (𝓝 0)) :
    ∃ r, SubsonicDisk D r ∧ limitVelocities R ⊆ Metric.closedBall 0 r ∧ IsClosed (limitVelocities R) ∧
      frontier (limitVelocities R) ⊆ shockVelocities D ∪ wedgeLines θ := by
  choose F hF1 hF2 using fun i => exists_unfolds cited (hθi i) (R i)
  have hadm : ∀ i, Adm D (F i) := fun i => adm_of_unfolds (hθi i) (hF2 i) (hF1 i)
  have hs : ∀ i, Adm D (F i) ∧ (F i).θ < Real.pi / 2 ∧ 0 < (F i).foot := fun i =>
    ⟨hadm i, (hadm i).1.2, (hadm i).foot_pos⟩
  have hs2 : Tendsto (fun i => (F i).θ) atTop (𝓝 θ) := hlim.congr fun i => (hF1 i).symm
  have hs3 : Tendsto (fun i => (F i).foot) atTop (𝓝 0) := by
    have := ((continuous_re.tendsto _).comp hP).neg
    rw [zero_re, neg_zero] at this
    exact this.congr fun i => (hF2 i).foot.symm
  have h0 : 0 < θ := pos_of_mem hθ
  have hγ := D.one_lt_γ
  obtain ⟨δ, L, μ, hδ, hμ0, hμ1, hA⟩ := exists_approach (Adm D) (graph_input cited D) (lipschitz_input cited D)
    (ellipticity_input cited D h1 hu) (regularity_input cited D) (vertex_input cited D) (normal_input cited D h1)
    hs hθ.1 hs2 hs3
  have hblow := blowUpCompactness_of_inputs hγ (Adm D) (graph_input cited D) (lipschitz_input cited D)
    (ellipticity_input cited D h1 hu) (regularity_input cited D) (vertex_input cited D) (normal_input cited D h1)
    (weak_input cited D h1) (trace_input cited D) (interiorEstimate_of_one interiorEstimate_one)
    F θ hs hθ.1 h0 hθ.2 hs2 hs3
  obtain ⟨r, hr0, hr, hrad⟩ := exists_radius hγ hu hμ0 hμ1
  have hEr := hA.limitSet_le hδ h0 hrad
  rw [limitVelocities_eq cited hθi hθ.1 hlim R hF2, shockVelocities_unit h1 hu]
  refine ⟨r, ⟨hr0, (subsonic_iff_unit h1).1 hr⟩, fun q hq => mem_closedBall_zero_iff.2 (hEr q hq),
    isClosed_limitSet F, ?_⟩
  exact (frontier_limitSet_subset hγ hu (quasiregular_of_reshetnyak reshetnyak) h0 hθ.2 hr hEr hblow).trans
    inter_subset_left

/-- **Lemma 5** in the units `ρ₁ = c₁ = 1`. -/
theorem lemma5_unit (D : Data) (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) {θ : ℝ} (hs : D.θs < θ) (h2 : θ < Real.pi / 2) :
    Disjoint (shockVelocities D) (wedgeLines θ) ∧ ∀ r, SubsonicDisk D r → ∀ E : Set ℂ, IsClosed E →
      E ⊆ Metric.closedBall 0 r → frontier E ⊆ shockVelocities D ∪ wedgeLines θ →
        E ⊆ shockVelocities D ∪ wedgeLines θ := by
  have hγ := D.one_lt_γ
  rw [D.θs_eq_thetaS h1 hu] at hs
  rw [shockVelocities_unit h1 hu]
  refine ⟨disjoint_polarA_linesV hγ hu hs h2, fun r hr E hE hEr hf => ?_⟩
  have hr' : Subsonic D.γ D.u₁ r := (subsonic_iff_unit h1).2 hr.2
  exact (subset_of_frontier_subset ((isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hE hEr)
    (isCompact_setK hγ hu hr') (isConnected_compl_setK hγ hu hs h2 hr.1 hr')
    fun q hq => ⟨hf hq, hEr (hE.frontier_subset hq)⟩).trans inter_subset_left

/-! ### Change of units -/

theorem mem_shockVelocities_k (S : Scaled D D' r k) {q : ℂ} (h : q ∈ shockVelocities D) :
    (k * q : ℂ) ∈ shockVelocities D' := by
  refine ⟨?_, S.isShockState h.2⟩
  rw [normSq_k, S.c₁sq, S.γ, S.u₁]
  have := mul_lt_mul_of_pos_left h.1 (pow_pos S.k_pos 2)
  linarith

theorem inv_mul_k (S : Scaled D D' r k) (q : ℂ) : ((k⁻¹ : ℝ) : ℂ) * (k * q) = q := by
  rw [ofReal_inv]; exact inv_dil S.k_pos q

theorem shockVelocities_k (S : Scaled D D' r k) {q : ℂ} : (k * q : ℂ) ∈ shockVelocities D' ↔ q ∈ shockVelocities D :=
  ⟨fun h => by have := mem_shockVelocities_k S.symm h; rwa [inv_mul_k S] at this, mem_shockVelocities_k S⟩

theorem wedgeLines_k (hk : 0 < k) {θ : ℝ} {q : ℂ} : (k * q : ℂ) ∈ wedgeLines θ ↔ q ∈ wedgeLines θ := by
  simp only [wedgeLines, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hk, mul_assoc]
  exact mul_right_inj' hk.ne'

theorem union_k (S : Scaled D D' r k) (θ : ℝ) :
    dil S.k_pos '' (shockVelocities D ∪ wedgeLines θ) = shockVelocities D' ∪ wedgeLines θ := by
  ext y
  obtain ⟨q, rfl⟩ := dil_surj S.k_pos y
  rw [mem_dil S.k_pos, mem_union, mem_union, shockVelocities_k S, wedgeLines_k S.k_pos]

theorem subsonicDisk_k (S : Scaled D D' r k) {t : ℝ} (h : SubsonicDisk D t) : SubsonicDisk D' (k * t) := by
  refine ⟨mul_nonneg S.k_pos.le h.1, ?_⟩
  rw [S.c₁sq, S.γ, S.u₁]
  have := mul_lt_mul_of_pos_left h.2 (pow_pos S.k_pos 2)
  linarith

theorem ball_k (hk : 0 < k) {E : Set ℂ} {t : ℝ} (h : E ⊆ Metric.closedBall 0 t) :
    dil hk '' E ⊆ Metric.closedBall 0 (k * t) := by
  rintro _ ⟨q, hq, rfl⟩
  have := mem_closedBall_zero_iff.1 (h hq)
  rw [mem_closedBall_zero_iff, dil_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  gcongr

theorem limitVelocities_k (S : Scaled D D' r k) {θi : ℕ → ℝ} (R : ∀ i, Admissible D (θi i)) :
    limitVelocities (fun i => admMap S (R i)) = dil S.k_pos '' limitVelocities R := by
  have hk := S.k_pos
  have hV : ∀ i (x : ℂ), (admMap S (R i)).V (k * x) = k * (R i).V x := fun i x => by
    change k * (R i).V ((k : ℂ)⁻¹ * (k * x)) = _
    rw [inv_dil hk]
  have hc : ∀ q : ℂ, (starRingEnd ℂ) (k * q : ℂ) = k * (starRingEnd ℂ) q := fun q => by rw [map_mul, conj_ofReal]
  have hiff : ∀ (f : ℕ → ℂ) (q : ℂ), Tendsto (fun n => (k * f n : ℂ)) atTop (𝓝 (k * q)) ↔ Tendsto f atTop (𝓝 q) :=
    fun f q => ((dil hk).isInducing.tendsto_nhds_iff (f := f) (l := atTop) (y := q)).symm
  ext y
  obtain ⟨q, rfl⟩ := dil_surj hk y
  rw [mem_dil hk]
  constructor
  · rintro ⟨i, x, hi, hx, hx0, hq⟩
    choose z hz1 hz2 using hx
    obtain rfl : x = fun n => (k * z n : ℂ) := funext fun n => (hz2 n).symm
    simp only [hV, hc, hiff] at hq
    exact ⟨i, z, hi, hz1, (hiff z 0).1 (by rwa [mul_zero]), hq⟩
  · rintro ⟨i, x, hi, hx, hx0, hq⟩
    refine ⟨i, fun n => k * x n, hi, fun n => ⟨x n, hx n, rfl⟩, ?_, ?_⟩
    · have := (hiff x 0).2 hx0; rwa [mul_zero] at this
    · simp only [hV, hc, hiff]; exact hq

/-- **Lemma 4**, in any units. -/
theorem lemma4 (cited : Cited.Near) (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) {θi : ℕ → ℝ}
    (hθi : ∀ i, θi i ∈ Ioo D.θd (Real.pi / 2)) (hlim : Tendsto θi atTop (𝓝 θ)) (R : ∀ i, Admissible D (θi i))
    (hP : Tendsto (fun i => (R i).P₂) atTop (𝓝 0)) :
    ∃ r, SubsonicDisk D r ∧ limitVelocities R ⊆ Metric.closedBall 0 r ∧ IsClosed (limitVelocities R) ∧
      frontier (limitVelocities R) ⊆ shockVelocities D ∪ wedgeLines θ := by
  have S := scaled_unit D
  have hk := S.k_pos
  rw [← S.θd] at hθ hθi
  obtain ⟨t, h1, h2, h3, h4⟩ := lemma4_unit cited interiorEstimate_one reshetnyak (unitData D) rfl (unit_u₁ D hu) hθ hθi
    hlim (fun i => admMap S (R i)) (by
      have := (tendsto_const_nhds (x := (((Real.sqrt D.c₁sq)⁻¹ : ℝ) : ℂ))).mul hP
      rwa [mul_zero] at this)
  rw [limitVelocities_k S] at h2 h3 h4
  refine ⟨((Real.sqrt D.c₁sq)⁻¹)⁻¹ * t, subsonicDisk_k S.symm h1, ?_, (dil hk).isClosed_image.1 h3, ?_⟩
  · intro q hq
    have := ball_k (inv_pos.2 hk) h2 (mem_image_of_mem _ (mem_image_of_mem (dil hk) hq))
    rwa [dil_apply, dil_apply, inv_mul_k S] at this
  · rwa [← (dil hk).image_frontier, ← union_k S, image_subset_image_iff (dil hk).injective] at h4

/-- **Lemma 5**, in any units. -/
theorem lemma5 (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hs : D.θs < θ) (h2 : θ < Real.pi / 2) :
    Disjoint (shockVelocities D) (wedgeLines θ) ∧ ∀ r, SubsonicDisk D r → ∀ E : Set ℂ, IsClosed E →
      E ⊆ Metric.closedBall 0 r → frontier E ⊆ shockVelocities D ∪ wedgeLines θ →
        E ⊆ shockVelocities D ∪ wedgeLines θ := by
  have S := scaled_unit D
  have hk := S.k_pos
  rw [← S.θs] at hs
  obtain ⟨h3, h4⟩ := lemma5_unit (unitData D) rfl (unit_u₁ D hu) hs h2
  refine ⟨disjoint_left.2 fun q hq hq' =>
    disjoint_left.1 h3 ((shockVelocities_k S).2 hq) ((wedgeLines_k hk).2 hq'), fun t ht E hE hEr hf => ?_⟩
  have h5 := h4 _ (subsonicDisk_k S ht) (dil hk '' E) ((dil hk).isClosed_image.2 hE) (ball_k hk hEr)
    (by rw [← (dil hk).image_frontier, ← union_k S]; exact image_mono hf)
  rwa [← union_k S, image_subset_image_iff (dil hk).injective] at h5

end CriticalAngle
