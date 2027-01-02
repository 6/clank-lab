import Flight.Charges

/-! # Uniform payments beyond the separation cutoffs -/

noncomputable section
namespace SixSeven.Flight.Charge
open NBody Set Filter MeasureTheory
open scoped ENNReal Topology

variable {n : ℕ} {v Q B K : ℝ}

def flat (n : ℕ) (K v : ℝ) :=
  amount n drift K v (v^top n drift) + amount n slow K v (v^top n slow)

lemma flat_nonneg (n : ℕ) (hk : 0 ≤ K) (hv : 0 < v) : 0 ≤ flat n K v := by
  unfold flat amount; positivity

lemma flat_limit (n : ℕ) (K : ℝ) : Tendsto (flat n K) atTop (𝓝 0) := by
  have aux (i : Charge) (hi : i = drift ∨ i = slow) :
      Tendsto (fun v : ℝ => amount n i K v (v^top n i)) atTop (𝓝 0) := by
    have hr : price n i - top n i*i.power < 0 := by
      rcases hi with rfl|rfl <;> by_cases hn : n=6 <;> norm_num [price,top,power,eps,a,hn]
    have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).const_mul K
    rw [neg_neg,mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    rw [amount,Real.rpow_sub hv,Real.rpow_mul_natCast hv.le,mul_div_assoc]
  have ht := (aux drift (Or.inl rfl)).add (aux slow (Or.inr rfl))
  rw [zero_add] at ht
  exact ht

variable [Setting] (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H C : ℝ} {z : FullPhase (Fin n)}

def allRates (H C B K v : ℝ) (z : FullPhase (Fin n)) :=
  ∑ i, payment d hm H C B K i v z

lemma charged (i : Charge) (hv : 0 < v) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hz : Zone d hm H C v z) (hq : qScale n v ≤ Q) (hs : separation d hm z.1 ≤ 2*Q)
    (he : separation d hm z.1 ≤ Q ∨ Q = qScale n v)
    (hp : d.S hm z.1 ≤ h n v ∨
      ‖d.p hm z.2‖*Real.sqrt ‖d.y hm z.1‖ ≤ radialCap n i B v Q)
    (hi : i = boundary → Q = qScale n v) :
    ENNReal.ofReal (amount n i K v Q) ≤ allRates d hm H C B K v z + ENNReal.ofReal (flat n K v) := by
  have h₀ : 0 < qScale n v := Real.rpow_pos_of_pos hv _
  have hQ := h₀.trans_le hq
  have lo {U : ℝ} (hu : 0 < U) (hu' : U ≤ Q) :
      amount n i K v Q ≤ amount n i K v U := by
    unfold amount; gcongr
  by_cases ht : Q ≤ v^top n i
  · refine le_add_right (le_trans (b := payment d hm H C B K i v z) ?_
      (Finset.single_le_sum (f := fun j => payment d hm H C B K j v z)
        (fun _ _ => bot_le) (Finset.mem_univ i)))
    apply bins_le h₀ hq ht
    intro U hu hu' hu''
    have hu₀ := h₀.trans_le hu
    have hsep : separation d hm z.1 ≤ 2*U := by
      rcases he with e|e <;> linarith
    have hmem : z ∈ tray d hm H C v (2*U) (radialCap n i B v U) := by
      refine ⟨hz,hsep,hp.imp_right (fun h => h.trans ?_)⟩
      unfold radialCap; gcongr
    rw [charge,tagged,indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal (lo hu₀ hu')
  have hnb : i ≠ boundary := fun e => ht (by rw [hi e,e]; exact le_rfl)
  apply le_add_left
  apply ENNReal.ofReal_le_ofReal
  refine (lo (Real.rpow_pos_of_pos hv _) (le_of_not_ge ht)).trans ?_
  cases i
  · exact le_add_of_nonneg_right (by unfold amount; positivity)
  · contradiction
  · exact le_add_of_nonneg_left (by unfold amount; positivity)
  · exact le_add_of_nonneg_left (by unfold amount; positivity)

end SixSeven.Flight.Charge
