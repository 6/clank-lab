import PairTies

/-! Average over the common prefix draw at a fixed speed and stamp.
The bound holds uniformly over every block of the given length. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real TripleLaw LevelWeights DyadLaw
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J L n j B w : ℕ} {u : ℤ}
    {t c b v : ℝ}

def Scale.slotTotal (a : Scale d) (Y : Prices d.g.m) (K J n j B : ℕ) (u : ℤ) (y : ℝ) :=
  ∑ l ∈ range n, (prod ((a.frozen n j (d.atSlot n B l) u).law a)).avg
    (a.pairTest Y K J n B y l)

theorem fits.shift_total (h : d.fits n B) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window w v) (hf : a.fineTick)
    (hr : d.running n j B u) (hc : 2*a.c ≤ d.δ) :
    (shifts d.T.prefix_pos).avg (fun i => a.slotTotal Y K J n j B u (z d.T.Z i)) ≤
      exp 1 * (2 * a.bill K L n w t v) := by
  let f := a.atKey n j B u (fun _ => true)
  have hac (i : ℕ) (hi : i < n) : f.active a (d.atSlot n B i) :=
    a.atKey_active _ hr (h.read hi).1 hc
  let tab := f.clock_table a bw.regular h.suffix h.order hac
  have hbound : f.bounded a := a.atKey_bounded _ hr
  have hp := f.bill_avg a ht m bw hbound tab hac
  rw [f.shift_average a tab (a.slotTotal Y K J n j B u)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
  rw [← tab.law.scale,← tab.law.scale]
  refine tab.law.mono fun i hi => ?_
  exact h.sum_ties ht (d.T.z_grid _ (mem_range.mp hi).le) hr hc bw.regular hf

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.shift_total
