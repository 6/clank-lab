import Flight.Wide

/-! # From ordinary bounds to matching coordinates

Adaptation of NBody.Cover.coverage. Keep all other tight pairs at
the binary scale. Only the selected pair and gap are allowed up to
E h. The selected pair's spin stays bounded even after enlargement. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] {m : ι → ℝ} {A E v M L Q : ℝ}

lemma relax_pair (hm : ∀ i, 0 < m i) (hQ : MassBound m Q) (hα : α = 1)
    {q u : Config ι} {i j : ι} {W : ℝ} (hw : 0 ≤ W) (he : 1 ≤ E) (hv : 1 ≤ v)
    (hne : q j ≠ q i) (hr : ‖q j-q i‖ ≤ E*h n v) (hb : binding hm q u i j ≤ W*v^2) :
    let X := √(m i * m j / (m i + m j)) • (q j-q i)
    let P := √(m i * m j / (m i + m j)) • (u j-u i)
    let B := √((2*W*E^α + 2*Q)*Q^α)
    ‖P‖ ≤ B * v^eps n * ‖X‖ ^ (-(α/2)) ∧ ‖X‖ * ‖P‖ ≤ B * (Q*E) := by
  have hQ₁ := hQ.one
  have hv₀ := zero_lt_one.trans_le hv
  have he₀ := zero_lt_one.trans_le he
  have hε : 0 ≤ eps n := by unfold eps; split <;> norm_num
  have hl : h n v = v^eps n * len v := by
    rw [len_newton hα hv₀,h,← Real.rpow_two,one_div,← Real.rpow_neg hv₀.le,
      ← Real.rpow_add hv₀]; ring_nf
  have ht := pair_speed_bound hm hQ hw (show 0 < E*v^eps n by positivity) hv₀ hne
    (by rw [mul_assoc,← hl]; exact hr) hb
  have hB : √((2*W*(E*v^eps n)^α + 2*Q)*Q^α) ≤ √((2*W*E^α + 2*Q)*Q^α)*v^eps n := by
    rw [hα,Real.rpow_one,Real.rpow_one,Real.rpow_one]
    have h₁ := Real.one_le_rpow hv hε
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have h₂ : v^eps n ≤ (v^eps n)^2 := by nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg Q)]
  intro X P B
  have hx : 0 < ‖X‖ := norm_pos_iff.mpr (smul_ne_zero (root_pos hm i j).ne' (sub_ne_zero.mpr hne))
  have hy : ‖P‖ ≤ B * v^eps n * ‖X‖ ^ (-(α/2)) := ht.trans
    (mul_le_mul_of_nonneg_right hB (by positivity))
  refine ⟨hy,(mul_le_mul_of_nonneg_left hy hx.le).trans ?_⟩
  have hx' : ‖X‖ ≤ Q*E*h n v := by
    rw [mul_assoc]
    unfold X
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hQ.root _ _) hr (norm_nonneg _) (by linarith)
  have h₀ := one_le_mul_of_one_le_of_one_le hQ₁ he
  rw [hα]
  calc
    _ = B * (v^eps n * ‖X‖^(1/2:ℝ)) := by
      rw [show (1/2:ℝ) = 1 + -(1/2:ℝ) by norm_num,Real.rpow_add hx,Real.rpow_one]
      ring_nf
    _ ≤ B * (Q * E) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,← Real.rpow_mul_natCast hx.le,show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,
        Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left hx' (sq_nonneg _)).trans ?_
      rw [mul_left_comm, h,← Real.rpow_mul_natCast hv₀.le,← Real.rpow_add hv₀]
      have ht := Real.rpow_le_one_of_one_le_of_nonpos hv
        (show eps n * ((2:ℕ):ℝ) + (-2+eps n) ≤ 0 by unfold eps; split <;> norm_num)
      nlinarith


theorem wide_coverage (hm : ∀ i, 0 < m i) (hα : α = 1) (hQ : MassBound m Q)
    (hA : 1 ≤ A) (hAE : A ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (v : ℝ) (q u : Config ι), Function.Injective q →
      Seen hm A M L v q u → ∀ μ : Matching ι, μ.Covers A v q →
      ‖q μ.j - q μ.i‖ ≤ E*h n v → len v ≤ h n v →
      ‖q μ.k - (massesAt hm μ.i μ.j).center (q μ.i) (q μ.j)‖ ≤ E*h n v →
      μ.chart hm (q,u) ∈ wide μ hm K v (K*(E*h n v)) (K*h n v) (v^eps n) := by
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
  intro n v q u hinj hs μ hμ hr hD hk
  let i := μ.i
  let j := μ.j
  let k := μ.k
  have hij := μ.hij
  have hv1 := hs.one
  have hv : 0 < v := by linarith
  have hl := len_pos hv
  have hl1 := len_le_one hv1
  obtain ⟨hf, hd, ho⟩ := hs.shares hQ hA hM hμ
  obtain ⟨hY',hS'⟩ := relax_pair hm hQ hα (by exact zero_le_one.trans hW) hE hv1
    (hinj.ne μ.hij.symm) hr hd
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
    exact mul_le_mul_of_nonneg_left hs.center (by positivity)
  have hc₂ : ‖μ.comp hm u (.inl (.inr ()))‖ ≤ Kc := by
    rw [μ.comp_center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hs.momentum (by positivity)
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
    · rw [sub_self, norm_zero]
      exact hR
    · rw [← h₁]; exact hx f hfF
    · rw [← h₁, norm_sub_rev]; exact hx f hfF
  let D := h n v
  have hρ := hr
  let ρ := E * h n v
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
      have hs := hs.safe.lower h₁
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
      have := (norm_le_pi_norm q a).trans hs.size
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
    have hL := abs_le.mp (hs.angular a b ha hb)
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
      exact (wedge_bound _ _ _ _ ha hb).trans (mul_le_mul_of_nonneg_left hS' zero_le_two)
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
    exact hY'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k₁ (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _))
  · have he : μ.chartEnergy hm (μ.chart hm (q,u)) = totalEnergy m q u := by
      simp [Matching.chartEnergy]
    rw [← μ.chart_apply, he]
    exact hs.energy.trans km

end SixSeven.Flight
