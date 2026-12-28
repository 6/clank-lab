import ClockBill
import NeighRead

/-! Return the bill to the original iid offset law and prefix draw.
Removing rows with more stringent tests is allowed only after the signs
of the individual prices on the clock interval have been established. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset LevelWeights LevelWeights.Params DyadLaw
open scoped Classical

variable {d : Data} (a : Scale d) (f : Maps d)
  {K J L w n : ℕ} {c b t v : ℝ} {Y : Prices d.g.m} {e : ℕ → Fin d.g.m}

def Maps.value (f : Maps d) (a : Scale d) (Y : Prices d.g.m) (e : ℕ → Fin d.g.m)
    (n : ℕ) (z : ℝ) (x : Fin d.g.m → ℕ) :=
  a.params.prices Y e n (f.row x) (a.params.row d.T.D z (f.row x))

theorem Maps.value_nn (ht : Tests d.g Y) (hs : ∀ i < n, d.T.D ≤ (e i).val)
    (ho : ∀ i j, i < j → j < n → e i < e j) {z : ℝ} (hz : z ∈ d.g.S)
    {x : Fin d.g.m → ℕ} (hx : x ∈ d.offsets.S) : 0 ≤ f.value a Y e n z x := by
  have hr : a.params.Ready d.T.D (f.row x) :=
    fun i _ => f.bounds i _ (Fintype.mem_piFinset.mp hx i)
  have he : StrictMonoOn e (Set.Iio n) := fun i _ j hj hij => ho i j hij hj
  have hp (i : ℕ) (hi : i < n) : a.params.row d.T.D z (f.row x) (e i) =
      a.params.p ((f.row x ∘ e) i) :=
    ite_eq_right (Nat.not_lt.mpr (hs i hi))
  unfold value prices
  refine sum_nonneg (fun j hj => mul_nonneg (Response.θ_nonneg (a.params.p_nn _)) ?_)
  exact nearest_nonneg ht a.grid (hr.grid a.grid hz) he hp (mem_range.mp hj)

theorem Maps.shift_average (tab : Table a.params (f.law a) e d.T.D n d.T.Z)
    (F : ℝ → ℝ) :
    (shifts d.T.prefix_pos).avg (fun j => F (z d.T.Z j)) =
      tab.law.avg (fun l => F (WalkBudget.z d.g.s l)) := by
  have hz : 2*d.T.Z - d.T.Z = d.T.Z := by omega
  change _ = tab.law.avg (fun l => F (WalkBudget.z d.T.s l))
  simp only [shifts, Table.law, Law.avg, Law.uniform, Nat.card_Ico, hz,
    sum_Ico_eq_sum_range, card_range, d.T.z_eq, z]
  rfl

theorem Maps.screen_bill (ht : Tests d.g Y) (r : d.MarginsOK K (J+5) L c b t)
    (hscr : d.screens K J) (bw : a.Window w v) (h : f.bounded a)
    (hs : ∀ i < n, d.T.D ≤ (e i).val)
    (ho : ∀ i j, i < j → j < n → e i < e j) (hac : ∀ i < n, f.active a (e i)) :
    (shifts d.T.prefix_pos).avg (fun j => d.offsets.avg (fun x =>
      Law.flag (d.good x) * f.value a Y e n (z d.T.Z j) x)) ≤ a.bill K L n w t v := by
  let tab := f.clock_table a bw.regular hs ho hac
  rw [f.shift_average a tab (fun z' => d.offsets.avg (fun x =>
    Law.flag (d.good x) * f.value a Y e n z' x))]
  refine le_trans ?_ (f.bill_avg a ht r bw h tab hac)
  apply Law.mono
  intro l hl
  rw [← f.transform a]
  apply Law.mono
  intro x hx
  have hpos := f.value_nn a ht hs ho (d.T.z_grid _ (mem_range.mp hl).le) hx
  refine mul_le_mul_of_nonneg_right ?_ hpos
  by_cases hg : d.good x
  · rw [Law.yes hg, Law.yes (f.screen_of_good a h hscr (Fintype.mem_piFinset.mp hx) hg)]
  · rw [Law.no hg]
    exact Law.nn _

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.value_nn
#print axioms Traffic.V2.Dyadic.Data.Maps.shift_average
#print axioms Traffic.V2.Dyadic.Data.Maps.screen_bill
