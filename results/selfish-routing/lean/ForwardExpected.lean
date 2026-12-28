import ForwardAt

/-! Sum all distant forward charges. The error from interfering
clocks is linear in the clock mesh at fixed level spacing. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
noncomputable section
variable (d : Data) {K J H : ℕ} {c a t A : ℝ} {Y : Prices d.g.m}
    {w : DyadLaw.Sample} {e b : Keys.Label d.g.m}

def penalty (K H : ℕ) (t : ℝ) := d.T.U * |2 * d.priceLimit K H t|

theorem penalty_nn (K H : ℕ) (t : ℝ) : 0 ≤ d.penalty K H t := by
  unfold penalty
  positivity

theorem fwd_bound (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (r : d.MarginsOK K J H c a t)
    {x : Fin d.g.m → ℕ} (h : d.ForwardAt w x e b A) :
    e.2 * d.C.τ * d.fwd Y w x e b ≤ d.penalty K H t := by
  have hτ := d.sizes.ht
  have hu : e.2*d.C.τ ≤ d.T.U := by
    rw [← d.T.cap]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.upper.le) hτ.le
  apply mul_le_mul hu _ (le_max_right _ _) (Nat.cast_nonneg _)
  change d.fwd Y w x e b ≤ _
  rw [d.fwd_actual Y w x e b hf h.lower h.upper h.anchor h.order h.same h.time]
  exact max_le ((le_abs_self _).trans ((d.event_limit hw hs h.count ht r h.anchor e.1).trans
    (le_abs_self _))) (abs_nonneg _)

theorem forward_pair (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (r : d.MarginsOK K J H c a t)
    (hh : 0 < d.η) (hr : d.screen.high = d.hot)
    (hK : A+1 < d.clip * d.C.ν) (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1)
    (F : (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ x, 0 < F x → d.ForwardAt w x e b A ∧ F x ≤ e.2*d.C.τ*d.fwd Y w x e b) :
    d.offsets.avg F ≤ d.fee (2*exp 4) w.1 * d.offsets.avg (fun x => d.receipt Y w x (e,b)) +
      d.penalty K H t * d.errorRate := by
  have ha : 0 ≤ 2*exp 4 := by positivity
  have hn := d.penalty_nn K H t
  have hg (x) := d.receipt_nonneg Y w x (e,b) ht hf hw
  refine d.charge_clear (d.speedIndex w) e b _ _ hn (d.fee_nn hh ha _) hg ?_
    (fun x hx => (h x hx).1.inside) ?_
  · intro x
    rcases le_or_gt (F x) 0 with hx|hx
    · exact hx.trans hn
    exact (h x hx).2.trans (d.fwd_bound ht hf hw hs r (h x hx).1)
  intro x _ _ hc
  apply d.fee_le (D := e.1.val-b.1.val) hh ha (fun _ => hg _)
  intro u _ hu
  have hu' := (h _ hu).1
  have hcap := hu'.cap
  rw [update_self] at hcap
  have hl : 0 < e.2 := lt_of_lt_of_le (by decide) hu'.lower
  have hτ := d.sizes.ht
  have I := d.forward_interval x (d.speedIndex w) e b hf hu'.order hl hu'.upper hu'.level
    hu'.band hcap hK hk
  refine ⟨hu'.far,I.avg (G := d.passes x e.1) (Δ := d.fwd Y w x e b)
    (by positivity) (le_max_right _ _) (d.passes_mono x e.1 hr) (fun _ => hg _) ?_ ?_
    (hu'.pays ht hf hw hc)⟩
  · exact fun i _ hi => ⟨(h _ hi).1.band,(h _ hi).1.count⟩
  · intro i
    rcases le_or_gt (F (update x e.1 i)) 0 with hi|hi
    · exact hi.trans (mul_nonneg (by positivity) (le_max_right _ _))
    have he := (h _ hi).2
    rwa [fwd_update _ _ _ _ _ _ hu'.order] at he

theorem forward_expected (ht : Tests d.g Y) (hf : fineClock d.C)
    (hs : d.screens K J) (r : d.MarginsOK K J H c a t)
    (hh : 0 < d.η) (hr : d.screen.high = d.hot)
    (hK : A+1 < d.clip * d.C.ν) (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1)
    (F : DyadLaw.Sample → d.Duo → (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ v ∈ d.Q.S, ∀ p ∈ d.allPairs, ∀ x, 0 < F v p x →
      d.ForwardAt v x p.1 p.2 A ∧ F v p x ≤ p.1.2*d.C.τ*d.fwd Y v x p.1 p.2) :
    d.draw.dist.avg (fun u => ∑ p ∈ d.allPairs, F u.1 p u.2) ≤
      d.factor (2*exp 4) * d.bound K H t + d.allPairs.card * (d.penalty K H t * d.errorRate) := by
  refine d.charge_mean Y ht hs r hh (by positivity) hf F ?_
  exact fun v hv p hp => d.forward_pair ht hf hv hs r hh hr hK hk _ (h v hv p hp)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.penalty_nn
#print axioms Traffic.V2.Dyadic.Data.fwd_bound
#print axioms Traffic.V2.Dyadic.Data.forward_pair
#print axioms Traffic.V2.Dyadic.Data.forward_expected
