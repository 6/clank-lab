import BoundedTreewidth.Statements

/-!
# From a quadratic inequality to exponential decay
-/

namespace BTW

open scoped ENNReal
open Filter Topology

theorem bootstrap (t : ℕ) : Bootstrap t := by
  classical
  rintro u hu ⟨L₀, k₀, hL₀, hq₀⟩
  -- enlarge the constant so that it is positive
  set L := L₀ + 1 with hLdef
  have hL : L ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hL₀, ENNReal.one_ne_top⟩
  have hL1 : 1 ≤ L := le_add_self
  set τ : ℝ≥0∞ := t + 1 with hτdef
  have hτ : τ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top t, ENNReal.one_ne_top⟩
  have hτ1 : 1 ≤ τ := le_add_self
  have hA : 12 * (L * τ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hL hτ)
  have hA0 : 12 * (L * τ) ≠ 0 := by
    have : L * τ ≠ 0 := mul_ne_zero (zero_lt_one.trans_le hL1).ne' (zero_lt_one.trans_le hτ1).ne'
    exact mul_ne_zero (by norm_num) this
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((ENNReal.tendsto_sum_nat_add u hu).eventually
    (ge_mem_nhds (ENNReal.inv_pos.2 hA)))
  set M := max m (max k₀ 1) with hMdef
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMk : k₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  set T := ∑' k, u (k + M) with hTdef
  have hT : 12 * (L * τ) * T ≤ 1 := by
    calc 12 * (L * τ) * T ≤ 12 * (L * τ) * (12 * (L * τ))⁻¹ := by
          gcongr; exact hm M (le_max_left _ _)
      _ = 1 := ENNReal.mul_inv_cancel hA0 hA
  set z : ℝ≥0∞ := ENNReal.ofReal (Real.exp (1 / (4 * M))) with hzdef
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
  have hz1 : 1 < z := by
    rw [hzdef, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.one_lt_exp_iff.2 (by positivity))
  have hzt : z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hz3 : z ^ (4 * M) ≤ 3 := by
    rw [hzdef, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have h1 : ((4 * M : ℕ) : ℝ) * (1 / (4 * M)) = 1 := by push_cast; field_simp
    rw [h1]
    calc ENNReal.ofReal (Real.exp 1) ≤ ENNReal.ofReal 3 :=
          ENNReal.ofReal_le_ofReal (Real.exp_one_lt_three.le)
      _ = 3 := by norm_num
  -- partial sums
  let S : ℕ → ℝ≥0∞ := fun q => ∑ k ∈ Finset.Ico M q, u k * z ^ k
  have hIco : ∀ q, ∑ k ∈ Finset.Ico M q, u k ≤ T := by
    intro q
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (q - M), u (M + k) = ∑ k ∈ Finset.range (q - M), u (k + M) :=
          Finset.sum_congr rfl fun k _ => by rw [add_comm]
      _ ≤ T := ENNReal.sum_le_tsum _
  have hsmall : ∀ q, q ≤ 4 * M → S q ≤ 3 * T := by
    intro q hq
    calc S q ≤ ∑ k ∈ Finset.Ico M q, u k * 3 := by
          refine Finset.sum_le_sum fun k hk => ?_
          gcongr
          exact (pow_le_pow_right₀ hz1.le (by have := (Finset.mem_Ico.1 hk).2; omega)).trans hz3
      _ = 3 * ∑ k ∈ Finset.Ico M q, u k := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 3 * T := by gcongr; exact hIco q
  have hmono : ∀ {a b}, a ≤ b → S a ≤ S b := fun h =>
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)
  have hmain : ∀ q, S q ≤ 6 * T := by
    intro q
    induction q with
    | zero => exact (hsmall 0 (by omega)).trans (by gcongr; norm_num)
    | succ q ih =>
      rcases le_or_gt (q + 1) (4 * M) with h | h
      · exact (hsmall _ h).trans (by gcongr; norm_num)
      · have hsplit : S (q + 1) = S (4 * M) + ∑ k ∈ Finset.Ico (4 * M) (q + 1), u k * z ^ k :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        have hquad : ∑ k ∈ Finset.Ico (4 * M) (q + 1), u k * z ^ k ≤ L * τ * (S q * S q) := by
          let I : ℕ → ℕ → Finset ℕ := fun k s =>
            (Finset.range k).filter fun i => k ≤ 4 * i ∧ k ≤ 4 * (k + s - i) ∧ k + s - i < k
          have hs : ∀ s, ∑ k ∈ Finset.Ico (4 * M) (q + 1), ∑ i ∈ I k s,
              (u i * z ^ i) * (u (k + s - i) * z ^ (k + s - i)) ≤ S q * S q := by
            intro s
            rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
            let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 + s - x.2)
            have hφ : Set.InjOn φ ((Finset.Ico (4 * M) (q + 1)).sigma fun k => I k s) := by
              rintro ⟨k, i⟩ h1 ⟨k', i'⟩ h2 h3
              simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, I,
                Finset.mem_filter, Finset.mem_range] at h1 h2
              simp only [φ, Prod.mk.injEq] at h3
              obtain ⟨rfl, h4⟩ := h3
              have : k = k' := by omega
              rw [this]
            calc _ = ∑ y ∈ ((Finset.Ico (4 * M) (q + 1)).sigma fun k => I k s).image φ,
                  (u y.1 * z ^ y.1) * (u y.2 * z ^ y.2) := by
                  rw [Finset.sum_image hφ]
              _ ≤ _ := by
                  refine Finset.sum_le_sum_of_subset fun y hy => ?_
                  obtain ⟨⟨k, i⟩, h1, rfl⟩ := Finset.mem_image.1 hy
                  simp only [Finset.mem_sigma, Finset.mem_Ico, I, Finset.mem_filter,
                    Finset.mem_range] at h1
                  simp only [φ, Finset.mem_product, Finset.mem_Ico]
                  omega
          calc ∑ k ∈ Finset.Ico (4 * M) (q + 1), u k * z ^ k
              ≤ ∑ k ∈ Finset.Ico (4 * M) (q + 1), L * ∑ s ∈ Finset.Icc 2 (t + 1),
                  ∑ i ∈ I k s, (u i * z ^ i) * (u (k + s - i) * z ^ (k + s - i)) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk0 : k₀ ≤ k := by have := (Finset.mem_Ico.1 hk).1; omega
                calc u k * z ^ k ≤ (L * ∑ s ∈ Finset.Icc 2 (t + 1), ∑ i ∈ I k s,
                      u i * u (k + s - i)) * z ^ k := by
                      gcongr
                      refine (hq₀ k hk0).trans ?_
                      gcongr
                      exact le_self_add
                  _ = L * ∑ s ∈ Finset.Icc 2 (t + 1), ∑ i ∈ I k s,
                      u i * u (k + s - i) * z ^ k := by
                      rw [mul_assoc, Finset.sum_mul]
                      simp_rw [Finset.sum_mul]
                  _ ≤ _ := by
                      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun s hs =>
                        Finset.sum_le_sum fun i hi => ?_)
                      have hi' : i < k := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
                      calc u i * u (k + s - i) * z ^ k ≤ u i * u (k + s - i) * z ^ (k + s) := by
                            gcongr
                            · exact hz1.le
                            · omega
                        _ = _ := by
                            have : k + s = i + (k + s - i) := by omega
                            conv_lhs => rw [this, pow_add]
                            have h5 : i + (k + s - i) - i = k + s - i := by omega
                            rw [h5]
                            ring
            _ = L * ∑ s ∈ Finset.Icc 2 (t + 1), ∑ k ∈ Finset.Ico (4 * M) (q + 1),
                  ∑ i ∈ I k s, (u i * z ^ i) * (u (k + s - i) * z ^ (k + s - i)) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
            _ ≤ L * ∑ _s ∈ Finset.Icc 2 (t + 1), S q * S q := by
                gcongr with s _
                exact hs s
            _ ≤ L * (τ * (S q * S q)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                gcongr
                rw [Nat.card_Icc, hτdef]
                exact_mod_cast (by omega : t + 1 + 1 - 2 ≤ t + 1)
            _ = _ := by ring
        rw [hsplit]
        calc S (4 * M) + ∑ k ∈ Finset.Ico (4 * M) (q + 1), u k * z ^ k
            ≤ 3 * T + L * τ * ((6 * T) * (6 * T)) := by
              gcongr
              · exact hsmall _ le_rfl
              · exact hquad.trans (by gcongr)
          _ = 3 * T + (12 * (L * τ) * T) * (3 * T) := by ring
          _ ≤ 3 * T + 1 * (3 * T) := by gcongr
          _ = 6 * T := by ring
  have hTt : T ≠ ⊤ := ne_top_of_le_ne_top hu
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective M) u)
  refine ⟨z, hz1, ?_⟩
  have hut : ∀ k, u k ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hu
  have hC : (∑ k ∈ Finset.range M, u k * z ^ k) + 6 * T ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun k _ =>
      (ENNReal.mul_ne_top (hut k) (ENNReal.pow_ne_top hzt)).lt_top).ne,
      ENNReal.mul_ne_top (by norm_num) hTt⟩
  refine ne_top_of_le_ne_top hC (ENNReal.tsum_le_of_sum_range_le fun q => ?_)
  calc ∑ k ∈ Finset.range q, u k * z ^ k ≤ ∑ k ∈ Finset.range (max q M), u k * z ^ k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    _ = (∑ k ∈ Finset.range M, u k * z ^ k) + S (max q M) :=
        (Finset.sum_range_add_sum_Ico _ (le_max_right _ _)).symm
    _ ≤ _ := by gcongr; exact hmain _

end BTW
