import CommonDisk.Core
import CommonDisk.Count
open Real Set

/-- The key bound for the three circles themselves, with room `η` in the hypothesis. -/
lemma core_room {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ a b δ η d : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ 0 < δ ∧ δ < α ∧ 0 < η ∧ η ≤ 1 ∧ 0 < d ∧
      ∀ x y : ℝ, 0 ≤ x → cos (π*α) - η ≤ x + y →
        (α-δ) * arccos ((x*a^2+y)/a) + (1-α+δ) * arccos ((x*b^2+y)/b) ≤ α*π - d := by
  obtain ⟨a, b, δ, ε, m, hε, hεa, haε, hbε, hδ, hδα, hm, hαm, hcore⟩ := core h0 h1
  have ha0 : 0 < a := hε.trans hεa
  have ha1 : a < 1 := by linarith
  have hb1 : 1 < b := by linarith
  have pa : 0 < α-δ := by linarith
  have pb : 0 < 1-α+δ := by linarith
  -- arccos is uniformly continuous
  have huc : UniformContinuous arccos := by
    have h : UniformContinuous fun x : ℝ =>
        arcsin (projIcc (-1:ℝ) 1 (neg_le_self zero_le_one) x) :=
      (CompactSpace.uniformContinuous_of_continuous
        (continuous_arcsin.comp continuous_subtype_val)).comp
        (LipschitzWith.projIcc _).uniformContinuous
    simp only [arcsin_projIcc] at h
    exact uniformContinuous_const.sub h
  set d := α*π - m with hd
  have hd0 : 0 < d := by linarith
  obtain ⟨e, he, huc'⟩ := Metric.uniformContinuous_iff.1 huc (d/2) (by linarith)
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η < a*e :=
    ⟨min 1 (a*e/2), lt_min one_pos (by positivity), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self (by positivity))⟩
  -- the key lemma with a little room
  have room : ∀ x y : ℝ, 0 ≤ x → cos (π*α) - η ≤ x + y →
      (α-δ) * arccos ((x*a^2+y)/a) + (1-α+δ) * arccos ((x*b^2+y)/b) ≤ m + d/2 := by
    intro x y hx hxy
    have := hcore a b (by simpa using hε) (by simpa using hε) x (y+η) hx (by linarith)
    have shift : ∀ r, a ≤ r → arccos ((x*r^2+y)/r) ≤ arccos ((x*r^2+(y+η))/r) + d/2 := by
      intro r hr
      have hr0 : 0 < r := ha0.trans_le hr
      have h2 : dist ((x*r^2+y)/r) ((x*r^2+(y+η))/r) < e := by
        rw [Real.dist_eq, show (x*r^2+y)/r - (x*r^2+(y+η))/r = -(η/r) by ring, abs_neg,
          abs_of_pos (by positivity), div_lt_iff₀ hr0]
        nlinarith
      have := huc' h2
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have k1 := mul_le_mul_of_nonneg_left (shift a le_rfl) pa.le
    have k2 := mul_le_mul_of_nonneg_left (shift b (by linarith)) pb.le
    linarith
  refine ⟨a, b, δ, η, d/2, ha0, ha1, hb1, hδ, hδα, hη0, hη1, by linarith, fun x y hx hxy => ?_⟩
  linarith [room x y hx hxy]

/-- The arithmetic at the end of the proof: the counts on the three circles are incompatible. -/
lemma counts_absurd {α δ d η M n ma mb t1 ta tb : ℝ} (hη : π < M*η) (hd : 3*π < M*d)
    (hM : 0 < M) (hn : n = α*M) (h1 : M * (t1/π) - 1 ≤ n)
    (hA : n ≤ (ma * (ta/π) + 1) + (mb * (tb/π) + 1))
    (ha : ma ≤ (α-δ)*M) (hb : mb ≤ (1-α+δ)*M + 1) (ta0 : 0 ≤ ta) (tb0 : 0 ≤ tb) (tbp : tb ≤ π)
    (key : t1 ≤ π*α + η → (α-δ)*ta + (1-α+δ)*tb ≤ α*π - d) : False := by
  have hp := pi_pos
  have ht : t1 ≤ π*α + η := by
    have e2 : M * (t1/π) * π = M * t1 := by field_simp
    have e3 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.1 h1) hp.le
    rw [e2, hn] at e3
    refine le_of_mul_le_mul_left (?_ : M * t1 ≤ M * (π*α + η)) hM
    linarith
  have h5 := mul_le_mul_of_nonneg_right hA hp.le
  have e2 : (ma * (ta/π) + 1 + (mb * (tb/π) + 1)) * π = ma * ta + mb * tb + 2*π := by
    field_simp; ring
  rw [e2, hn] at h5
  have h6 := mul_le_mul_of_nonneg_right ha ta0
  have h7 := mul_le_mul_of_nonneg_right hb tb0
  have h8 := mul_le_mul_of_nonneg_left (key ht) hM.le
  linarith

/-- If the arc share is at most `α` plus a little, the line parameter is at least `cos πα` minus
a little. -/
lemma low_of_arccos {α η s : ℝ} (h0 : 0 < α) (h1 : α < 1/2) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (h : arccos s ≤ π*α + η) : cos (π*α) - η ≤ s := by
  have hlt : π*α + η < π := by nlinarith [pi_gt_three]
  have h2 : cos (π*α + η) ≤ cos (arccos s) :=
    cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hlt.le h
  have h3 : cos (π*α) - η ≤ cos (π*α + η) := by
    have := abs_cos_sub_cos_le (π*α) (π*α + η)
    rw [show π*α - (π*α + η) = -η by ring, abs_neg, abs_of_pos hη0] at this
    linarith [(abs_le.1 this).2]
  rcases le_total s 1 with h4 | h4
  · have h5 : -1 ≤ s := by
      by_contra h'; push Not at h'
      rw [arccos_of_le_neg_one h'.le] at h; linarith
    rw [cos_arccos h5 h4] at h2; linarith
  · linarith [cos_le_one (π*α)]

/-- **Finite sets.** For every `k ≥ 3` and every large `n` there are two sets of `k n` points in the
plane such that no circle has exactly `n` points of each inside. -/
theorem no_common_circle {k : ℕ} (hk : 3 ≤ k) : ∃ N : ℕ, ∀ n ≥ N, ∃ A B : Finset ℂ,
    A.card = k*n ∧ B.card = k*n ∧ ∀ (c : ℂ) (ρ : ℝ),
      ¬ ((Metric.ball c ρ ∩ A).ncard = n ∧ (Metric.ball c ρ ∩ B).ncard = n) := by
  classical
  have hp := pi_pos
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  set α : ℝ := 1/k with hα
  have h0 : 0 < α := by positivity
  have h1 : α < 1/2 := by rw [hα]; exact one_div_lt_one_div_of_lt two_pos (by linarith)
  have hαk : α * k = 1 := by rw [hα]; field_simp
  obtain ⟨a, b, δ, η, d, ha0, ha1, hb1, hδ, hδα, hη0, hη1, hd0, room⟩ := core_room h0 h1
  have hb0 : 0 < b := by linarith
  have pa : 0 < α-δ := by linarith
  have pb : 0 < 1-α+δ := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (π/η)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (3*π/d)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (1/(α-δ))
  refine ⟨N1 + N2 + N3 + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  set M := k*n with hM
  have hM0 : 0 < M := by positivity
  have hnM : n ≤ M := by rw [hM]; nlinarith
  have hMn : (n:ℝ) = α * M := by rw [hM]; push_cast; linear_combination (-(n:ℝ))*hαk
  have big : ∀ X : ℝ, ∀ N' : ℕ, X < N' → N' ≤ n → X < M := fun X N' h h' =>
    h.trans_le (by exact_mod_cast h'.trans hnM)
  have g1 := big _ _ hN1 (by omega)
  have g2 := big _ _ hN2 (by omega)
  have g3 := big _ _ hN3 (by omega)
  rw [div_lt_iff₀ hη0] at g1; rw [div_lt_iff₀ hd0] at g2; rw [div_lt_iff₀ pa] at g3
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  set ma := ⌊(α-δ)*M⌋₊ with hma
  have ma1 : (ma:ℝ) ≤ (α-δ)*M := Nat.floor_le (by positivity)
  have ma2 : (α-δ)*M < ma + 1 := Nat.lt_floor_add_one _
  have ma0 : 0 < ma := Nat.floor_pos.2 (by linarith)
  have maM : ma < M := by
    have : (ma:ℝ) < M := by nlinarith
    exact_mod_cast this
  set mb := M - ma with hmb
  have mb0 : 0 < mb := by omega
  have mbr : (mb:ℝ) = M - ma := by rw [hmb, Nat.cast_sub maM.le]
  have hdisj : Disjoint (ngon a ma) (ngon b mb) := by
    rw [Finset.disjoint_left]; intro z h h'
    linarith [norm_ngon ha0 h, norm_ngon hb0 h']
  refine ⟨ngon a ma ∪ ngon b mb, ngon 1 M, ?_, card_ngon one_pos _, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, card_ngon ha0, card_ngon hb0]; omega
  rintro c ρ ⟨hA, hB⟩
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [Metric.ball_eq_empty.2 hρ, empty_inter, ncard_empty] at hB; omega
  by_cases hc : c = 0
  · -- a circle about `0` has all or none of `B` inside
    subst hc
    rcases le_or_gt ρ 1 with h | h
    · have : (Metric.ball (0:ℂ) ρ ∩ ngon 1 M : Set ℂ) = ∅ := by
        ext z; simp only [mem_inter_iff, mem_ball_zero_iff, Finset.mem_coe, mem_empty_iff_false,
          iff_false, not_and]
        intro h2 h3; linarith [norm_ngon one_pos h3]
      rw [this, ncard_empty] at hB; omega
    · have : (Metric.ball (0:ℂ) ρ ∩ ngon 1 M : Set ℂ) = ngon 1 M := by
        rw [inter_eq_right]; intro z h3
        rw [mem_ball_zero_iff, norm_ngon one_pos h3]; exact h
      rw [this, Set.ncard_coe_finset, card_ngon one_pos, hM] at hB
      nlinarith
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have c1 := (count_ngon hc hρ one_pos hM0).1
  have ca := (count_ngon hc hρ ha0 ma0).2
  have cb := (count_ngon hc hρ hb0 mb0).2
  have hx0 : 0 ≤ 1/(2*‖c‖) := by positivity
  rw [hB] at c1
  have hAle : (n:ℝ) ≤ ((Metric.ball c ρ ∩ ngon a ma).ncard : ℝ)
      + (Metric.ball c ρ ∩ ngon b mb).ncard := by
    rw [← hA, Finset.coe_union, inter_union_distrib_left]; exact_mod_cast ncard_union_le _ _
  refine counts_absurd g1 g2 hMr hMn c1 (hAle.trans (add_le_add ca cb)) ma1
    (by rw [mbr]; linarith) (arccos_nonneg _) (arccos_nonneg _) (arccos_le_pi _) fun ht => ?_
  refine room _ _ hx0 (low_of_arccos h0 h1 hη0 hη1 ?_)
  rwa [one_pow, mul_one, div_one] at ht
