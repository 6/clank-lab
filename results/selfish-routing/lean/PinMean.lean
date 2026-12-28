import PinPeak
import EntryPrice

/-! Average over pins, speeds, stages, offsets and initial levels on the
same space as the later payment. Only the nearby drops remain explicit. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule Real
open scoped Classical
noncomputable section

variable (d : Data) {K J L : ℕ} {Y : Prices d.g.m} {r c a t : ℝ}

def startBudget (K L : ℕ) (t r : ℝ) :=
  24 / PinMass.c d.δ 1 * d.entryBudget K L t r

theorem pinnedStart_mean (ht : Tests d.g Y) (hf : fineClock d.C)
    (hs : d.screens K J) (m : d.MarginsOK K J L c a t) (he : d.screen.high = d.hot)
    (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/6) (hm : d.C.ν ≤ d.C.τ/100)
    (hκ : 1/d.δ^2 ≤ d.κ) (hc : 2 < d.clip*d.C.ν) :
    d.draw.dist.avg (fun u => d.pinnedStart Y u.1 hτ u.2) ≤ d.startBudget K L t r := by
  have hr₀ : 0 < r := by linarith [d.sizes.ht]
  have hA : 0 ≤ 24 / PinMass.c d.δ 1 := div_nonneg (by norm_num) (PinMass.c_pos d.hd _).le
  rw [Draw.dist, Law.joint_avg]
  refine le_trans ?_ (d.Q.const (d.startBudget K L t r)).le
  refine Law.mono _ fun w hw => ?_
  have h := d.start_total Y w hf hτ (by linarith) he hA
    (fun l hl => by
      refine (d.entry_mass hr₀ hr hτ hm hκ hc hl).trans_eq ?_
      refine congrArg (_ * ·) (sum_congr rfl fun u _ => ?_)
      unfold entryBand
      split <;> rfl)
    (fun _ hl _ _ hu => (d.entry_bounds hr₀ hr hτ hm hl hu).2.2)
  exact h.trans (mul_le_mul_of_nonneg_left
    (d.entry_total ht hw hs m hτ (fun _ _ hp hh => d.entry_price hr₀ ht m hp hh)) hA)

def pinBudget (K L : ℕ) (t r : ℝ) :=
  d.startBudget K L t r + (d.factor (3 / (PinMass.c d.δ r * r)) * d.bound K L t +
    d.allPairs.card * (d.penalty K L t * d.errorRate))

theorem pin_mean (ht : Tests d.g Y) (hf : fineClock d.C)
    (hs : d.screens K J) (m : d.MarginsOK K J L c a t) (he : d.screen.high = d.hot)
    (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/6) (hm : d.C.ν ≤ d.C.τ/100)
    (hκ : 1/d.δ^2 ≤ d.κ) (hc : 2 < d.clip*d.C.ν)
    (hh : 0 < d.η) (hm' : d.g.m * d.C.ν ≤ d.δ^2) (hc' : 1 - log r < d.clip*d.C.ν) :
    d.draw.dist.avg (fun u => d.pinTotal Y u.1 u.2 hτ) ≤ d.pinBudget K L t r +
      d.draw.dist.avg (fun u => d.pinNear Y u.1 u.2 hτ) := by
  have hr₀ : 0 < r := by linarith [d.sizes.ht]
  simp_rw [d.pin_split]
  rw [Law.add, Law.add]
  exact add_le_add (add_le_add (d.pinnedStart_mean ht hf hs m he hτ hr hm hκ hc)
    (d.pinFar_mean Y hτ ht hf hs m hh he hr₀ (by linarith) hm' hc' hκ)) le_rfl

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.pinnedStart_mean
#print axioms Traffic.V2.Dyadic.Data.pin_mean
