import BoundedTreewidth.Labelled
import BoundedTreewidth.Stable
import BoundedTreewidth.Powers

/-!
# The labelled count, from the published theorem
-/

namespace BTW

open Published
open scoped ENNReal
open Filter Topology

variable {t : ℕ}

theorem radius_eq {f : ℝ≥0∞ → ℝ≥0∞} {ρ : ℝ≥0∞} (h : f ρ ≠ ⊤) (h' : ∀ x, ρ < x → f x = ⊤) :
    radius f = ρ :=
  le_antisymm (sSup_le fun x hx => le_of_not_gt fun hlt => hx (h' x hlt)) (le_sSup h)

theorem labelledSubcritical (ht : 1 ≤ t) : LabelledSubcritical (widthG t) := by
  obtain ⟨ρ, τ, z, h0, hρt, hτ, hz, h1, h2, h3⟩ := subcriticalLabelled ht
  have h1' : CEgf (widthG t) ρ = τ := h1
  have hr : radius (CEgf (widthG t)) = ρ := radius_eq (by rw [h1']; exact hτ) h2
  rw [LabelledSubcritical, hr, h1']
  have hτ0 : τ ≠ 0 := by
    intro h
    rw [← h1'] at h
    have := (ENNReal.tsum_eq_zero.1 h) 1
    have h4 : 0 < labConn (widthG t) 1 := by
      have : Nonempty {G : SimpleGraph (Fin 1) // widthG t _ G ∧ G.Connected} :=
        ⟨⟨⊥, (stars ht).single, ⟨fun a b => by rw [Subsingleton.elim (α := Fin 1) a b]⟩⟩⟩
      exact Nat.card_pos
    simp [h0, h4.ne'] at this
  -- a point between `τ` and `z τ`
  obtain ⟨w, hw1, hwz⟩ := exists_between hz
  have hwt : w ≠ ⊤ := hwz.ne_top
  have hlt : τ < w * τ := by
    calc τ = 1 * τ := (one_mul _).symm
      _ < w * τ := (ENNReal.mul_lt_mul_iff_left hτ0 hτ).2 hw1
  refine hlt.trans_le (le_sSup ?_)
  change BEgf' (widthG t) (w * τ) ≠ ⊤
  -- compare the coefficients
  obtain ⟨D, hD, hDn⟩ := linear_pow hwz
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD
    (ENNReal.inv_ne_top.2 hτ0)) h3) ?_
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (add_left_injective 1) _)
  change (labBlock (widthG t) (n + 1) : ℝ≥0∞) * (w * τ) ^ n / n.factorial ≤ D * τ⁻¹ *
    ((labBlock (widthG t) (n + 1) : ℝ≥0∞) * (z * τ) ^ (n + 1) / (n + 1).factorial)
  have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h4 : ((n + 1).factorial : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) = (n.factorial : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inl hn0) (.inl hnt), mul_right_comm,
      ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← h4]
  calc _ = ((n + 1).factorial : ℝ≥0∞)⁻¹ * labBlock (widthG t) (n + 1) *
        (((n + 1 : ℕ) : ℝ≥0∞) * w ^ n) * τ ^ n := by rw [mul_pow]; ring
    _ ≤ ((n + 1).factorial : ℝ≥0∞)⁻¹ * labBlock (widthG t) (n + 1) * (D * z ^ (n + 1)) *
        (τ⁻¹ * τ ^ (n + 1)) := by
        have h5 : τ⁻¹ * τ ^ (n + 1) = τ ^ n := by
          rw [pow_succ', ← mul_assoc, ENNReal.inv_mul_cancel hτ0 hτ, one_mul]
        rw [h5]
        exact mul_le_mul' (mul_le_mul' le_rfl ((hDn n).trans
          (mul_le_mul' le_rfl (pow_le_pow_right₀ hz.le n.le_succ)))) le_rfl
    _ = _ := by rw [mul_pow]; ring

theorem labConn_pos (ht : 1 ≤ t) (n : ℕ) (hn : 1 ≤ n) : 0 < labConn (widthG t) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv m).symm
  let φ : star m ≃g (star m).comap e.symm := (SimpleGraph.Iso.comap e.symm (star m)).symm
  have : Nonempty {G : SimpleGraph (Fin (m + 1)) // widthG t _ G ∧ G.Connected} :=
    ⟨⟨(star m).comap e.symm, (star_width m ht).of_embed e.symm.toEmbedding (fun _ _ h => h),
      φ.connected_iff.1 (star_connected m)⟩⟩
  exact Nat.card_pos

/-- **[Theorem 2, the count]** The published Theorem 8 is the only hypothesis. -/
theorem mainLabelled (h8 : DFKKRTheorem8) : MainLabelled := by
  intro t ht
  obtain ⟨c, γ, hc, hγ, h⟩ := h8 (widthG t) (blockStable ht) (labelledSubcritical ht)
    ⟨1, labConn_pos ht⟩
  refine ⟨c, γ, hc, lt_of_lt_of_le (Real.one_lt_exp_iff.2 one_pos) hγ, h.congr fun n => ?_⟩
  change (labelledCount t n / n.factorial : ℝ) / _ = _
  rw [div_div, mul_comm (n.factorial : ℝ)]

end BTW
