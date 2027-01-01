import NBody.Shares

/-!
# Every guarded state lies in one of the counted regions
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A Q M L E v : ℝ} {q u : Config ι}

lemma wedge_bound (x p a b : Space) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |wedge x p a b| ≤ 2 * (‖x‖ * ‖p‖) := by
  have h (y c : Space) (hc : ‖c‖ = 1) : |⟪y,c⟫| ≤ ‖y‖ := by
    simpa [hc] using abs_real_inner_le_norm y c
  unfold wedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (h x a ha) (h p b hb) (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (h x b hb) (h p a ha) (abs_nonneg _) (norm_nonneg _)
  linarith

lemma len_le_one (hv : 1 ≤ v) : len v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hv (by have := α_pos; rw [neg_nonpos]; positivity)

/-- A pair at distance `O(1)` with the speed bound has bounded spin. -/
lemma pair_spin {x p : Space} {R K : ℝ} (hx : x ≠ 0) (hR : 1 ≤ R) (hK : 0 ≤ K) (h : ‖x‖ ≤ R)
    (hp : ‖p‖ ≤ K * ‖x‖ ^ (-(α/2))) : ‖x‖ * ‖p‖ ≤ K * R := by
  have hx0 := norm_pos_iff.mpr hx
  have hα := α_pos
  have hα' := α_lt
  calc
    _ ≤ ‖x‖ * (K * ‖x‖ ^ (-(α/2))) := mul_le_mul_of_nonneg_left hp hx0.le
    _ = K * ‖x‖ ^ (1 - α/2) := by
      rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]; ring
    _ ≤ K * R := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      calc
        _ ≤ R ^ (1 - α/2) := Real.rpow_le_rpow hx0.le h (by linarith)
        _ ≤ R ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
        _ = R := Real.rpow_one R

/-- **Coverage.** One constant `K` places every state seen before a stop into a region of the
count, and bounds the speed of the third body by the weight of that region. -/
theorem coverage (hm : ∀ i, 0 < m i) (hQ : MassBound m Q) (hA : 1 ≤ A) (hAE : A ≤ E) (hM : 0 ≤ M)
    (hL : 0 ≤ L) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (v : ℝ) (q u : Config ι), Function.Injective q →
      Seen hm A M L v q u → ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ‖q j - q i‖ ≤ E * len v →
      (∀ b, Tight A v q i b → b = j) → (∀ b, Tight A v q j b → b = i) →
      ∃ μ : Matching ι, μ.i = i ∧ μ.j = j ∧ μ.k = k ∧
        (∀ ρ D : ℝ, ‖q j - q i‖ ≤ ρ → len v ≤ D →
          ‖q k - (massesAt hm i j).center (q i) (q j)‖ ≤ E * D →
            μ.chart hm (q,u) ∈ μ.region hm K v (K*ρ) (K*D)) ∧
        ENNReal.ofReal ‖u k - (massesAt hm i j).center (u i) (u j)‖ ≤
          ENNReal.ofReal (K*v) * μ.gain v (μ.chart hm (q,u)).1 := by
  have hQ1 := hQ.one
  have hE : 1 ≤ E := hA.trans hAE
  let N : ℝ := Fintype.card ι
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let W := energyCap (Fintype.card ι) Q M
  have hW : 1 ≤ W := by
    simp only [W, energyCap]
    have : 0 ≤ (Fintype.card ι : ℝ)^2 * Q := by positivity
    linarith
  let K₁ := √((2 * W * E^α + 2*Q) * Q^α)
  have hK₁ : 0 ≤ K₁ := Real.sqrt_nonneg _
  let Kc := 1 / √(∑ a, m a) * M
  have hKc : 0 ≤ Kc := by positivity
  let K₂ := M + 2 * (Kc * Kc) + (N + 1) * (2 * (K₁ * (Q * E)))
  have hK₂ : 0 ≤ K₂ := by positivity
  let K₃ := √(2 * W)
  have hK₃ : 0 ≤ K₃ := Real.sqrt_nonneg _
  let K₄ := N * Q * L
  have hK₄ : 0 ≤ K₄ := by positivity
  let K₅ := 2 * Q * (E + A)
  have hK₅ : 0 ≤ K₅ := by positivity
  let K₆ := 2 * Q * K₃ + Q
  have hK₆ : 0 ≤ K₆ := by positivity
  have hQE : 1 ≤ Q * E := one_le_mul_of_one_le_of_one_le hQ1 hE
  let K := 1 + W + K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + Kc + Q * E + M
  refine ⟨K, by simp only [K]; linarith, ?_⟩
  have k₀ : W ≤ K := by simp only [K]; linarith
  have k₁ : K₁ ≤ K := by simp only [K]; linarith
  have k₂ : K₂ ≤ K := by simp only [K]; linarith
  have k₃ : K₃ ≤ K := by simp only [K]; linarith
  have k₄ : K₄ ≤ K := by simp only [K]; linarith
  have k₅ : K₅ ≤ K := by simp only [K]; linarith
  have k₆ : K₆ ≤ K := by simp only [K]; linarith
  have kc : Kc ≤ K := by simp only [K]; linarith
  have kq : Q * E ≤ K := by simp only [K]; linarith
  have kQ : Q ≤ K := (le_mul_of_one_le_right (by linarith) hE).trans kq
  have km : M ≤ K := by simp only [K]; linarith
  have k1 : 1 ≤ K := hW.trans k₀
  clear_value K
  intro v q u hinj h i j k hij hik hjk hr hi hj
  have hv1 := h.one
  have hv : 0 < v := by linarith
  have hl := len_pos hv
  have hl1 := len_le_one hv1
  let μ := tightMatching h.safe hij hik hjk
  have hμ : μ.Covers A v q := tightMatching_covers h.safe hij hik hjk hi hj
  obtain ⟨hf, hd, ho⟩ := h.shares hQ hA hM hμ
  refine ⟨μ, rfl, rfl, rfl, ?_⟩
  -- bounds for one pair
  have hX (a b : ι) {R : ℝ} (hab : ‖q b - q a‖ ≤ R) :
      ‖√(m a * m b / (m a + m b)) • (q b - q a)‖ ≤ Q * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (root_pos hm a b)]
    exact mul_le_mul (hQ.root a b) hab (norm_nonneg _) (by linarith)
  have hY (a b : ι) (hab : a ≠ b) (hab' : ‖q b - q a‖ ≤ E * len v)
      (hb : binding hm q u a b ≤ W * v^2) :
      ‖√(m a * m b / (m a + m b)) • (u b - u a)‖ ≤
        K₁ * ‖√(m a * m b / (m a + m b)) • (q b - q a)‖ ^ (-(α/2)) :=
    pair_speed_bound hm hQ (by linarith) (by linarith) hv (hinj.ne hab.symm) hab' hb
  have hS (a b : ι) (hab : a ≠ b) (hab' : ‖q b - q a‖ ≤ E * len v)
      (hb : binding hm q u a b ≤ W * v^2) (c e : Space) (hc : ‖c‖ = 1) (he : ‖e‖ = 1) :
      |wedge (√(m a * m b / (m a + m b)) • (q b - q a))
        (√(m a * m b / (m a + m b)) • (u b - u a)) c e| ≤ 2 * (K₁ * (Q * E)) := by
    refine (wedge_bound _ _ _ _ hc he).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine pair_spin ?_ hQE hK₁ ?_ (hY a b hab hab' hb)
    · exact smul_ne_zero (root_pos hm a b).ne' (sub_ne_zero.mpr (hinj.ne hab.symm))
    · refine (hX a b hab').trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact mul_le_of_le_one_right (by linarith) hl1
  have hft (f : μ.F) : f.1.1 ≠ f.1.2 ∧ ‖q f.1.2 - q f.1.1‖ ≤ E * len v :=
    ⟨(hμ.1 f f.2).1, (hμ.1 f f.2).2.le.trans (mul_le_mul_of_nonneg_right hAE hl.le)⟩
  have hc₁ : ‖μ.comp hm q (.inl (.inr ()))‖ ≤ Kc := by
    rw [μ.comp_center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h.center (by positivity)
  have hc₂ : ‖μ.comp hm u (.inl (.inr ()))‖ ≤ Kc := by
    rw [μ.comp_center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h.momentum (by positivity)
  have hv₃ (r) : ‖μ.comp hm u (.inr (.inl r))‖ ≤ K₃ * v := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ho r
  have hgw := μ.gapWeight_ge hm hQ
  have hgw' := μ.gapWeight_le hm hQ
  have hgp : 0 < μ.gapWeight m := μ.gapWeight_pos hm
  have hmate (x : Config ι) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ f ∈ μ.F, ‖x f.2 - x f.1‖ ≤ R) :
      ‖μ.mateCenter m x - x k‖ ≤ R := by
    refine μ.mateCenter_near hm x ?_
    rintro a (rfl | ⟨f,hfF,⟨h₁,rfl⟩ | ⟨h₁,rfl⟩⟩)
    · rw [show x a - x μ.k = 0 from sub_self _, norm_zero]
      exact hR
    · rw [← h₁]; exact hx f hfF
    · rw [← h₁, norm_sub_rev]; exact hx f hfF
  constructor
  · intro ρ D hρ hD hk
    have hD0 : 0 < D := hl.trans_le hD
    rw [μ.chart_apply]
    refine ⟨⟨fun f => ?_, ⟨hc₁.trans kc, hc₂.trans kc⟩, ?_, ?_, fun r => ?_, ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨h₁,h₂⟩ := hft f
      have hb := hf f f.2
      simp only [Matching.pr, μ.comp_pair hm]
      refine ⟨?_, (hY _ _ h₁ h₂ hb).trans (by gcongr), ?_⟩
      · refine (hX _ _ h₂).trans ?_
        rw [← mul_assoc]
        gcongr
      · simp only [smul_smul, one_div_mul_cancel (root_pos hm f.1.1 f.1.2).ne', one_smul]
        rw [binding_comp hm]
        have hs := h.safe.lower h₁
        have h₃ : W * v^2 ≤ K * v^2 := by gcongr
        have h₄ : v^2 ≤ K * v^2 := le_mul_of_one_le_left (sq_nonneg v) k1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro r
      simp only [Matching.pr]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₄ hv.le)
      refine le_of_sq_le_sq ?_ (by positivity)
      have h₁ := Finset.single_le_sum (f := fun s => ‖μ.comp hm q s‖^2) (fun s _ => sq_nonneg _)
        (Finset.mem_univ (.inr (.inl r.castSucc)))
      refine h₁.trans ((μ.comp_norm hm q).trans_le ?_)
      have h₂ : ∑ a, m a * ‖q a‖^2 ≤ ∑ _a : ι, Q * (L*v)^2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := (norm_le_pi_norm q a).trans h.size
        exact mul_le_mul (hQ.mass a) (pow_le_pow_left₀ (norm_nonneg _) this 2) (by positivity)
          (by linarith)
      refine h₂.trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hN1 : 1 ≤ N := by
        have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
        change (1:ℝ) ≤ (Fintype.card ι : ℝ)
        exact_mod_cast this
      have hNQ : 1 ≤ N * Q := one_le_mul_of_one_le_of_one_le hN1 hQ1
      have h₃ : N * Q * (L*v)^2 ≤ (N*Q) * (N*Q) * (L*v)^2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact le_mul_of_one_le_left (by positivity) hNQ
      calc
        _ = N * Q * (L*v)^2 := by ring
        _ ≤ _ := h₃
        _ = _ := by simp only [K₄]; ring
    · simp only [Matching.pr, μ.comp_gap hm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₅ hD0.le)
      have h₁ : 1 / √(μ.gapWeight m) ≤ 2 * Q := by
        rw [one_div_le (Real.sqrt_pos.mpr hgp) (by positivity)]
        refine Real.le_sqrt_of_sq_le (le_trans ?_ hgw)
        have : 1 / (2*Q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have h0 : 0 ≤ 1 / (2*Q) := by positivity
        nlinarith
      have h₂ := hmate q (R := A * len v) (by positivity) fun f hfF => (hμ.1 f hfF).2.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
      refine mul_le_mul h₁ ?_ (norm_nonneg _) (by positivity)
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (μ.mateCenter m q) (q k)
        ((massesAt hm i j).center (q i) (q j))
      have h₄ : A * len v ≤ A * D := by gcongr
      refine h₃.trans ?_
      linarith
    · exact (hv₃ r).trans (mul_le_mul_of_nonneg_right k₃ hv.le)
    · intro a b ha hb
      have hw := μ.comp_wedge hm q u a b
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit] at hw
      have hL := abs_le.mp (h.angular a b ha hb)
      have h₁ : |∑ f : μ.F, wedge (μ.comp hm q (.inl (.inl f))) (μ.comp hm u (.inl (.inl f))) a b| ≤
          N * (2 * (K₁ * (Q * E))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h' : ∀ f ∈ (Finset.univ : Finset μ.F),
            |wedge (μ.comp hm q (.inl (.inl f))) (μ.comp hm u (.inl (.inl f))) a b| ≤
              2 * (K₁ * (Q * E)) := fun f _ => by
          rw [μ.comp_pair hm, μ.comp_pair hm]
          exact hS _ _ (hft f).1 (hft f).2 (hf f f.2) a b ha hb
        refine (Finset.sum_le_card_nsmul _ _ _ h').trans ?_
        rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        change (μ.F.card : ℝ) ≤ (Fintype.card ι : ℝ)
        exact_mod_cast (show μ.F.card ≤ Fintype.card ι by have := μ.card_le hm; omega)
      have h₂ : |wedge (μ.comp hm q (.inl (.inr ()))) (μ.comp hm u (.inl (.inr ()))) a b| ≤
          2 * (Kc * Kc) := (wedge_bound _ _ _ _ ha hb).trans (by gcongr)
      have h₃ : |wedge (μ.comp hm q (.inr (.inr ()))) (μ.comp hm u (.inr (.inr ()))) a b| ≤
          2 * (K₁ * (Q * E)) := by
        rw [μ.comp_dist hm, μ.comp_dist hm]
        exact hS _ _ hij hr hd a b ha hb
      have g₁ := abs_le.mp h₁
      have g₂ := abs_le.mp h₂
      have g₃ := abs_le.mp h₃
      refine le_trans ?_ k₂
      simp only [Matching.pr, K₂]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [Matching.pr, μ.comp_dist hm]
      have hρ0 := (norm_nonneg _).trans hρ
      exact (hX i j hρ).trans (by gcongr)
    · simp only [Matching.pr, μ.comp_dist hm]
      exact (hY i j hij hr hd).trans
        (mul_le_mul_of_nonneg_right k₁ (Real.rpow_nonneg (norm_nonneg _) _))
    · have he : μ.chartEnergy hm (μ.chart hm (q,u)) = totalEnergy m q u := by
        simp [Matching.chartEnergy]
      rw [← μ.chart_apply, he]
      exact h.energy.trans km
  · let y (f : μ.F) : ℝ := ‖μ.comp hm u (.inl (.inl f))‖ / v
    have hy (f) : 0 ≤ y f := by positivity
    have hys := Finset.sum_nonneg (s := Finset.univ) fun f _ => hy f
    have hg : μ.gain v (μ.chart hm (q,u)).1 = ENNReal.ofReal (∏ f, (1 + y f)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun f _ => by linarith [hy f]]
      refine Finset.prod_congr rfl fun f _ => ?_
      rw [μ.chart_apply]
      simp only [Matching.pairGain, Matching.pr, y, one_div_mul_eq_div]
    have h₁ : ‖μ.mateCenter m u - u k‖ ≤ Q * (v * ∑ f, y f) := by
      refine hmate u (by positivity) fun f hfF => ?_
      have hs := root_pos hm f.1 f.2
      have e₁ : v * y ⟨f,hfF⟩ = √(m f.1 * m f.2 / (m f.1 + m f.2)) * ‖u f.2 - u f.1‖ := by
        simp only [y, μ.comp_pair hm]
        rw [mul_div_cancel₀ _ hv.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have e₂ := Finset.single_le_sum (fun f _ => hy f) (Finset.mem_univ (⟨f,hfF⟩ : μ.F))
      have e₃ := hQ.rootInv f.1 f.2
      rw [div_le_iff₀ hs] at e₃
      calc
        ‖u f.2 - u f.1‖ ≤ (Q * √(m f.1 * m f.2 / (m f.1 + m f.2))) * ‖u f.2 - u f.1‖ :=
          le_mul_of_one_le_left (norm_nonneg _) e₃
        _ = Q * (v * y ⟨f,hfF⟩) := by rw [e₁]; ring
        _ ≤ _ := by gcongr
    have h₂ : ‖μ.mateCenter m u - (massesAt hm i j).center (u i) (u j)‖ ≤ 2 * Q * (K₃ * v) := by
      have h := hv₃ (Fin.last _)
      rw [μ.comp_gap hm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hgp)] at h
      refine h.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hgw'.trans ?_⟩
      nlinarith
    rw [hg, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (u k) (μ.mateCenter m u)
      ((massesAt hm i j).center (u i) (u j))
    rw [norm_sub_rev (u k) (μ.mateCenter m u)] at h₃
    have h₄ := one_add_sum_le Finset.univ y hy
    calc
      _ ≤ Q * (v * ∑ f, y f) + 2 * Q * (K₃ * v) := h₃.trans (add_le_add h₁ h₂)
      _ ≤ K₆ * v * (1 + ∑ f, y f) := by
        simp only [K₆]
        have t₁ : 0 ≤ 2 * Q * K₃ * v * ∑ f, y f := by positivity
        have t₂ : 0 ≤ Q * v := by positivity
        linarith
      _ ≤ _ := by gcongr

end NBody
