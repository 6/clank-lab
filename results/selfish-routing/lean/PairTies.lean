import PairTest

/-! The pair attached to slot l uses that slot's rule at equality.
Compare all these expectations to a single product law before
summing over the slots. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real TripleLaw LevelWeights LevelWeights.Params
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J k j B : ℕ} {z : ℤ}
    {v : ℝ}

def Scale.common (a : Scale d) (Y : Prices d.g.m) (K J k B : ℕ) (v : ℝ)
    (x : Fin d.g.m → ℕ) :=
  Law.flag (a.screen K J x) * a.params.prices Y (d.atSlot k B) k x
    (a.params.row d.T.D v x)

theorem fits.sum_common (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    {x : Fin d.g.m → ℕ} (hx : a.params.Ready d.T.D x) :
    (∑ l ∈ range k, a.pairTest Y K J k B v l x) ≤ 2 * a.common Y K J k B v x := by
  rw [Scale.common,mul_left_comm]
  simp only [Scale.pairTest,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_pair a ht hv hx) (Law.nn _)

theorem fits.sum_ties (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hr : d.running k j B z) (hc : 2*a.c ≤ d.δ) (hg : a.regular) (hf : a.fineTick) :
    (∑ l ∈ range k, (prod ((a.frozen k j (d.atSlot k B l) z).law a)).avg
      (a.pairTest Y K J k B v l)) ≤
    exp 1 * (2 * (prod ((a.atKey k j B z (fun _ => true)).law a)).avg
      (a.common Y K J k B v)) := by
  let f := a.atKey k j B z (fun _ => true)
  let P := prod (f.law a)
  let F := a.pairTest Y K J k B v
  refine le_trans (b := ∑ l ∈ range k, exp 1 * P.avg (F l)) ?_ ?_
  · refine sum_le_sum fun l hl => ?_
    have hl' := mem_range.mp hl
    rw [Scale.frozen,(h.read hl').1.2]
    exact Maps.avg_bound a _ f hg (a.atKey_adjusts _ hr hc) hf _
      (fun _ hx => h.test_nn ht hv hx hl')
  · rw [← mul_sum,← P.linear,← P.scale 2]
    exact mul_le_mul_of_nonneg_left
      (P.mono_live fun x hx => h.sum_common (K := K) (J := J) ht hv (f.ready a x hx)) (exp_pos _).le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.sum_common
#print axioms Traffic.V2.Dyadic.Data.fits.sum_ties
