import BoundedTreewidth.Few
import BoundedTreewidth.Bootstrap

/-!
# The blocks converge beyond the critical point
-/

namespace BTW

open scoped ENNReal

theorem blkWeight_ne_top {t : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r ≤ 1)
    (hR : ∑' c : Col (widthClass t), r ^ c.size ≠ ⊤) (hG : (widthClass t).total r ≠ ⊤) (k : ℕ) :
    blkWeight (widthClass t) r k ≠ ⊤ := by
  obtain ⟨C₁, hC₁, hbd⟩ := pieces_weight (widthClass t) hr0 hr1 hR hG 0 one_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (zero_classes r hr1 0 _)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top) (hbd k 0 hk le_rfl)

/-- The second moment of the number of vertices of the blocks is finite. -/
theorem second_moment {t : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r < 1)
    (hR : ∑' c : Col (widthClass t), r ^ c.size ≠ ⊤) (hG : (widthClass t).total r ≠ ⊤) :
    ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * blkWeight (widthClass t) r k ≠ ⊤ := by
  classical
  obtain ⟨δ, η, hδ, hη, C, hC, hfew⟩ := fewOrbits hr0 hr1 hR hG
  have hmom := orbitMoment (widthClass t) r hR
  let k₁ : ℕ := ⌈1 / δ⌉₊
  let A : ℝ≥0∞ := ENNReal.ofReal (2 / δ ^ 2)
  have key : ∀ k : ℕ, (k : ℝ≥0∞) ^ 2 * blkWeight (widthClass t) r k ≤
      (if k < k₁ then (k : ℝ≥0∞) ^ 2 * blkWeight (widthClass t) r k else 0) +
      (C * ENNReal.ofReal ((k : ℝ) ^ 2 * Real.exp (-η) ^ k) +
      A * ∑' c : Blk (widthClass t) k, ((c.orbits * (c.orbits - 1) : ℕ) : ℝ≥0∞) * c.1.wt r) := by
    intro k
    split_ifs with hk
    · exact le_self_add
    rw [zero_add]
    have hk1 : 1 ≤ δ * k := by
      have h1 : 1 / δ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hk)
      rwa [div_le_iff₀ hδ, mul_comm] at h1
    have h1 : blkWeight (widthClass t) r k ≤
        ∑' c : {c : Blk (widthClass t) k // (c.orbits : ℝ) ≤ δ * k}, c.1.1.wt r +
        ∑' c : Blk (widthClass t) k, if (c.orbits : ℝ) ≤ δ * k then 0 else c.1.wt r := by
      rw [← tsum_ite' (fun c : Blk (widthClass t) k => (c.orbits : ℝ) ≤ δ * k) fun c => c.1.wt r,
        ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun c => ?_
      split_ifs <;> simp
    calc _ ≤ (k : ℝ≥0∞) ^ 2 * (C * ENNReal.ofReal (Real.exp (-η * k)) +
          ∑' c : Blk (widthClass t) k, if (c.orbits : ℝ) ≤ δ * k then 0 else c.1.wt r) :=
          mul_le_mul' le_rfl (h1.trans (add_le_add (hfew k) le_rfl))
      _ = C * ENNReal.ofReal ((k : ℝ) ^ 2 * Real.exp (-η) ^ k) +
          ∑' c : Blk (widthClass t) k,
            (k : ℝ≥0∞) ^ 2 * if (c.orbits : ℝ) ≤ δ * k then 0 else c.1.wt r := by
          rw [mul_add, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ← Real.exp_nat_mul,
            mul_comm (k : ℝ) (-η)]
          ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun c => ?_
          split_ifs with h
          · simp
          rw [← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          rw [not_le] at h
          have h2 : 2 ≤ c.orbits := by
            have : (1 : ℝ) < c.orbits := lt_of_le_of_lt hk1 h
            exact_mod_cast this
          have h3 : ((c.orbits * (c.orbits - 1) : ℕ) : ℝ) = c.orbits * (c.orbits - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          rw [← ENNReal.ofReal_natCast (c.orbits * (c.orbits - 1)),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast k,
            ← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h4 : (2 : ℝ) ≤ c.orbits := by exact_mod_cast h2
          have h5 : (δ * k) ^ 2 ≤ (c.orbits : ℝ) ^ 2 := by gcongr
          nlinarith
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC ?_,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hR hmom)⟩⟩
  · rw [tsum_eq_sum (s := Finset.range k₁) fun k hk => ite_eq_right fun h =>
      hk (Finset.mem_range.2 h)]
    refine (ENNReal.sum_lt_top.2 fun k _ => ?_).ne
    split_ifs
    · exact (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (blkWeight_ne_top hr0 hr1.le hR hG k)).lt_top
    · simp
  · refine (summable_pow_mul_geometric_of_norm_lt_one 2 ?_).tsum_ofReal_ne_top
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)

/-- **The conclusion of Sections 2 to 5.** For `t ≥ 1` the radius of convergence `r` of the rooted
connected graphs of tree-width at most `t`, up to isomorphism, satisfies `0 < r < 1`, their
generating function is finite at `r`, and the blocks converge beyond the critical point. -/
theorem blocksBeyond {t : ℕ} (ht : 1 ≤ t) :
    crit (widthClass t) ≠ 0 ∧ crit (widthClass t) < 1 ∧
      Rgf (widthClass t) (crit (widthClass t)) ≠ ⊤ ∧
      BlocksBeyond (widthClass t) (crit (widthClass t)) := by
  have hs := stars ht
  have h0 := crit_pos (expCount t)
  have h1 := crit_le_one hs
  have hR := crit_Rgf hs h0
  have hG := total_ne_top hs h0 hR
  refine ⟨h0, h1, hR, ?_⟩
  set r := crit (widthClass t)
  obtain ⟨z, hz, hsum⟩ := bootstrap t _ (second_moment h0 h1 hR hG) (blkCut ht h0 h1.le)
  refine ⟨z, hz, ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨blkWeight_ne_top h0 h1.le hR hG 0, hsum⟩) ?_
  rw [← tsum_ite_eq 0 fun _ : ℕ => blkWeight (widthClass t) r 0, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine le_trans (mul_le_mul' (le_mul_of_one_le_left zero_le ?_) le_rfl) le_add_self
    exact_mod_cast Nat.one_le_pow _ _ hk

end BTW
