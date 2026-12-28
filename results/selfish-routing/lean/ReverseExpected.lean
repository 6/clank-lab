import ForwardExpected
import ReverseAvg

/-! Sum distant charges from the independently pinned earlier
site. A charge may depend on the unused offset but must respect
the same small pin cap at every value. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
noncomputable section
variable (d : Data) {K J H : ℕ} {c a t r : ℝ} {Y : Prices d.g.m}
    {w : DyadLaw.Sample} {e b : Keys.Label d.g.m}

theorem back_bound (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (s : d.MarginsOK K J H c a t)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hτ : d.C.τ ≤ r/6)
    {x : Fin d.g.m → ℕ} (h : d.ReverseAt w x e b r) :
    3*d.C.τ/r * d.back Y w x e b ≤ d.penalty K H t := by
  have hu : 3*d.C.τ/r ≤ d.T.U := by
    refine le_trans ?_ (show (1:ℝ) ≤ d.T.U by exact_mod_cast d.T.unit)
    rw [div_le_iff₀ hr]
    linarith
  refine mul_le_mul hu ?_ (le_max_right _ _) (Nat.cast_nonneg _)
  have hp := d.pin_limit hw hs ht s h.anchor (e := b) h.order.ne h.count
    (le_trans (by decide) h.lower) h.upper (h.cap.trans (by linarith [d.limits.1]))
  exact max_le ((neg_le_abs _).trans (hp.trans (le_abs_self _))) (abs_nonneg _)

theorem reverse_pair (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (s : d.MarginsOK K J H c a t)
    (hh : 0 < d.η) (he : d.screen.high = d.hot)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hτ : d.C.τ ≤ r/6)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hc : 1 - log r < d.clip * d.C.ν)
    (hκ : 1/d.δ^2 ≤ d.κ)
    (F : (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ x, 0 < F x → d.ReverseAt w x e b r ∧ F x ≤ 3*d.C.τ/r*d.back Y w x e b) :
    d.offsets.avg F ≤ d.fee (3 / (PinMass.c d.δ r * r)) w.1 *
      d.offsets.avg (fun x => d.receipt Y w x (e,b)) + d.penalty K H t * d.errorRate := by
  have hp := PinMass.c_pos d.hd r
  have ha : 0 ≤ 3 / (PinMass.c d.δ r * r) := by positivity
  have hn := d.penalty_nn K H t
  have hg (x) := d.receipt_nonneg Y w x (e,b) ht hf hw
  refine d.charge_clear (d.speedIndex w) b e _ _ hn (d.fee_nn hh ha _) hg ?_
    (fun x hx => (h x hx).1.inside) ?_
  · intro x
    rcases le_or_gt (F x) 0 with hx|hx
    · exact hx.trans hn
    exact (h x hx).2.trans (d.back_bound ht hw hs s hr hr' hτ (h x hx).1)
  intro x _ _ hz
  apply d.fee_le (D := e.1.val-b.1.val) hh ha (fun _ => hg _)
  intro u _ hu
  have hu' := (h _ hu).1.erase
  refine ⟨hu'.far,hu'.avg ht hf hw he hr (by linarith) hm hc hκ hz ?_⟩
  intro i
  rcases le_or_gt (F (update x b.1 i)) 0 with hi|hi
  · have ht' := d.sizes.ht
    exact hi.trans (mul_nonneg (by positivity) (le_max_right _ _))
  have h' := (h _ hi).2
  rwa [back_update _ _ _ _ _ _ hu'.order] at h'

theorem reverse_expected (ht : Tests d.g Y) (hf : fineClock d.C)
    (hs : d.screens K J) (s : d.MarginsOK K J H c a t)
    (hh : 0 < d.η) (he : d.screen.high = d.hot)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hτ : d.C.τ ≤ r/6)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hc : 1 - log r < d.clip * d.C.ν)
    (hκ : 1/d.δ^2 ≤ d.κ)
    (F : DyadLaw.Sample → d.Duo → (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ v ∈ d.Q.S, ∀ p ∈ d.allPairs, ∀ x, 0 < F v p x →
      d.ReverseAt v x p.1 p.2 r ∧ F v p x ≤ 3*d.C.τ/r*d.back Y v x p.1 p.2) :
    d.draw.dist.avg (fun u => ∑ p ∈ d.allPairs, F u.1 p u.2) ≤
      d.factor (3 / (PinMass.c d.δ r * r)) * d.bound K H t +
      d.allPairs.card * (d.penalty K H t * d.errorRate) := by
  have hp := PinMass.c_pos d.hd r
  refine d.charge_mean Y ht hs s hh (by positivity) hf F ?_
  exact fun v hv p hp' => d.reverse_pair ht hf hv hs s hh he hr hr' hτ hm hc hκ _ (h v hv p hp')

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.back_bound
#print axioms Traffic.V2.Dyadic.Data.reverse_pair
#print axioms Traffic.V2.Dyadic.Data.reverse_expected
