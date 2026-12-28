import PairCharge
import OwnMean

/-! Combine the two resamplings with the logarithmic factor from
the transfer. Absorb the remaining cutoff, which lies in [0,1]. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule DyadLaw Real Finset
variable (d : Data) (r : ℝ)
def mixedFactor :=
  (d.crossFee * (1/r) + log (d.δ/(8*r)) * (d.dropFee * (1/r))) /
    (d.payRate r * d.payRate r)

variable {d r} {a : Scale d} {Y : Prices d.g.m} {K J B l p : ℕ}
    {w : DyadLaw.Sample} {z : ℤ} {x : Fin d.g.m → ℕ}
local notation "N" => k d.N (Sigma.fst w)
local notation "I" => d.atSlot (N) B l
local notation "A" => a.linePanel w x (I) z

theorem Scale.Replay.factor_nn (H : a.Replay K J r) : 0 ≤ d.mixedFactor r :=
  have hp := (one_div_pos.mpr H.pos).le
  div_nonneg (add_nonneg (mul_nonneg d.crossFee_nn hp)
    (mul_nonneg H.log_nn (mul_nonneg d.dropFee_nn hp))) (mul_self_nonneg _)

theorem fits.mixed_draw (h : d.fits (N) B) (hl : l < (N)) (H : a.Replay K J r)
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hp : p ∈ PinMass.levels r d.C.τ) :
    d.siteWeight w (I) x z * a.mixedLine Y.price r w x (I) z p ≤
      d.mixedFactor r * a.drawTest Y K J B w z l x := by
  have hnn := mul_nonneg H.factor_nn (h.drawTest_nn (a := a) (z := z)
    (K := K) (J := J) hl ht hw hx)
  by_cases hn : d.siteWeight w (I) x z = 0
  · rw [hn,zero_mul]; exact hnn
  have hc := h.rectangle hl H ht hw hx hn hp d.donor 0
    (a.parent_bounds H.cutoff hx hn).2.1 (.inl rfl)
    (d.before (d.speedIndex w) (I) z) (fun q u => (A).cross Y.price u q) d.crossFee_nn
    (fun _ _ => ⟨d.before_nn ..,H.before_le⟩) (fun _ _ => before_mass) (fun _ _ => .inr rfl)
  have hd := h.rectangle hl H ht hw hx hn hp (a.parentLevel w x (I) z) 1
    le_rfl (.inr rfl) (d.loss (d.speedIndex w) (I) z)
    (fun q u => (A).forward Y.price u (q+1)) d.dropFee_nn
    (fun _ hq => ⟨le_max_right ..,H.loss_le hq⟩) (fun _ _ => loss_mass) (fun _ _ => .inl rfl)
  have he : a.mixedLine Y.price r w x (I) z p ≤ d.mixedFactor r *
      a.drawTest Y K J B w z l x := by
    rw [mixedFactor,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (d.payRate_pos r) (d.payRate_pos r))]
    rw [mul_comm,Scale.mixedLine]
    rw [mul_add,mul_assoc,mul_left_comm _ (log _),mul_assoc (d.payRate r),
      add_mul,mul_assoc (log _)]
    exact add_le_add hc (mul_le_mul_of_nonneg_left hd H.log_nn)
  refine (mul_le_mul_of_nonneg_left he (siteWeight_nn ..)).trans (mul_le_of_le_one_left hnn ?_)
  unfold siteWeight
  split
  · exact (d.weight _).2
  · norm_num

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.factor_nn
#print axioms Traffic.V2.Dyadic.Data.fits.mixed_draw
