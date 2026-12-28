import PairShift
import NearStrip
import NearSide
import NearCut

/-! Make a single choice at clock equalities, then sum the
emitter weights on each interval before paying for the cuts.
Averaging the prefix draw uses the existing table estimate. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real TripleLaw LevelWeights DyadLaw
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J L n j B w q : ℕ}
    {z₀ : ℤ} {t c b v y r A : ℝ}

def Scale.nearTotal (a : Scale d) (Y : Prices d.g.m) (K J n j B q : ℕ) (z₀ : ℤ) (y : ℝ) :=
  ∑ u ∈ range n, ∑ l ∈ nearSlots n q u,
    (prod ((a.frozen n j (d.atSlot n B l) z₀).law a)).avg
      (a.nearTest Y K J n B y l u)

theorem fits.near_common (h : d.fits n B) (ht : Tests d.g Y) (hy : y ∈ d.g.S)
    (m : d.MarginsOK K (J+5) L c b t)
    {x : Fin d.g.m → ℕ} (hx : a.params.Ready d.T.D x) :
    (∑ u ∈ range n, ∑ l ∈ nearSlots n q u, a.nearTest Y K J n B y l u x) ≤
      a.nearWidth K q * a.common Y K J n B y x := by
  change _ ≤ _ * (Law.flag (a.screen K J x) * ∑ u ∈ range n, a.atCut Y n B y x u)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hu' := mem_range.mp hu
  unfold Scale.nearTest
  rw [← sum_mul]
  by_cases hs : a.screen K J x
  · exact mul_le_mul_of_nonneg_right (h.near_width hu' m hx hs q)
      (mul_nonneg (Law.nn _) (h.cut_nn a ht hy hx hu'))
  simp [Law.flag,hs]

theorem fits.near_ties (h : d.fits n B) (ht : Tests d.g Y) (hy : y ∈ d.g.S)
    (m : d.MarginsOK K (J+5) L c b t) (H : a.Near K J r A)
    (hr : d.runningFrom r n j B z₀) :
    a.nearTotal Y K J n j B q z₀ y ≤
    exp 1 * (a.nearWidth K q * (prod ((a.atKey n j B z₀ (fun _ => true)).law a)).avg
      (a.common Y K J n B y)) := by
  let f := a.atKey n j B z₀ (fun _ => true)
  let P := prod (f.law a)
  let F := a.nearTest Y K J n B y
  refine le_trans (b := ∑ u ∈ range n, ∑ l ∈ nearSlots n q u, exp 1 * P.avg (F l u)) ?_ ?_
  · refine sum_le_sum fun u hu => sum_le_sum fun l hl => ?_
    have hl' := mem_range.mp (mem_filter.mp hl).1
    rw [Scale.frozen,(h.read hl').1.2]
    exact Maps.avg_bound a _ f H.law (a.adjusts_from _ hr H.floor) H.tick _
      (fun _ hx => h.near_nn a ht hy hx (mem_range.mp hu))
  · simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have he (u : ℕ) : ∑ l ∈ nearSlots n q u, P.avg (F l u) =
        P.avg (fun x => ∑ l ∈ nearSlots n q u, F l u x) :=
      (P.linear _ (fun l => F l u)).symm
    simp_rw [he]
    rw [← P.linear,← P.scale]
    exact P.mono_live fun x hx => h.near_common ht hy m (f.ready a x hx)

theorem fits.near_shift (h : d.fits n B) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window w v)
    (H : a.Near K J r A) (hr : d.runningFrom r n j B z₀) :
    (shifts d.T.prefix_pos).avg (fun i => a.nearTotal Y K J n j B q z₀ (z d.T.Z i)) ≤
      exp 1 * (a.nearWidth K q * a.bill K L n w t v) := by
  let f := a.atKey n j B z₀ (fun _ => true)
  have hac (i : ℕ) (hi : i < n) : f.active a (d.atSlot n B i) :=
    a.active_from _ hr (h.read hi).1 H.floor
  let tab := f.clock_table a bw.regular h.suffix h.order hac
  have hbound : f.bounded a := a.bounded_from _ hr
  have hp := f.bill_avg a ht m bw hbound tab hac
  rw [f.shift_average a tab (a.nearTotal Y K J n j B q z₀)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (a.width_pos K q).le) (exp_pos _).le)
  rw [← tab.law.scale,← tab.law.scale]
  refine tab.law.mono fun i hi => ?_
  exact h.near_ties ht (d.T.z_grid _ (mem_range.mp hi).le) m H hr

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.near_common
#print axioms Traffic.V2.Dyadic.Data.fits.near_ties
#print axioms Traffic.V2.Dyadic.Data.fits.near_shift
