import BlockOrder
import ScreenBill
import TieLaw

/-! Keep the two prices at the ends of each adjacent pair separate.
The sum over all pairs uses any one price at most twice. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset LevelWeights LevelWeights.Params
variable {d : Data} (a : Scale d) (Y : Prices d.g.m)
  (k B : ℕ) (v : ℝ) (x : Fin d.g.m → ℕ) (l : ℕ)

def Scale.atCut :=
  a.params.b (x (d.atSlot k B l)) *
  a.params.nearest (x ∘ d.atSlot k B) Y (a.params.row d.T.D v x) (d.atSlot k B) k l

def Scale.pairBill :=
  a.atCut Y k B v x l + if l = 0 then 0 else a.atCut Y k B v x (l-1)

variable {Y k B v x l}

theorem fits.strict (h : d.fits k B) : StrictMonoOn (d.atSlot k B) (Set.Iio k) :=
  fun i _ j hj hij => h.order i j hij hj

theorem fits.row_at (h : d.fits k B) (v : ℝ) (x : Fin d.g.m → ℕ) (j : ℕ) (hj : j < k) :
    a.params.row d.T.D v x (d.atSlot k B j) = a.params.p ((x ∘ d.atSlot k B) j) :=
  ite_eq_right (Nat.not_lt.mpr (h.suffix j hj))

theorem fits.cut_nn (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hl : l < k) : 0 ≤ a.atCut Y k B v x l :=
  mul_nonneg (Response.θ_nonneg (a.params.p_nn _))
    (nearest_nonneg ht a.grid (hx.grid a.grid hv) h.strict (h.row_at a v x) hl)

theorem fits.pair_nn (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hl : l < k) : 0 ≤ a.pairBill Y k B v x l := by
  apply add_nonneg (h.cut_nn a ht hv hx hl)
  split
  · exact le_rfl
  · exact h.cut_nn a ht hv hx (by omega)

theorem fits.sum_pair (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) :
    (∑ l ∈ range k, a.pairBill Y k B v x l) ≤
      2 * a.params.prices Y (d.atSlot k B) k x (a.params.row d.T.D v x) := by
  let f := a.atCut Y k B v x
  change (∑ l ∈ range k, (f l + if l = 0 then 0 else f (l-1))) ≤ 2 * ∑ l ∈ range k, f l
  rw [sum_add_distrib, two_mul]
  apply add_le_add le_rfl
  have he : (∑ l ∈ range (k+1), if l = 0 then 0 else f (l-1)) = ∑ l ∈ range k, f l := by
    rw [sum_range_succ']
    simp
  rw [← he, sum_range_succ]
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  · exact h.cut_nn a ht hv hx (by omega)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.cut_nn
#print axioms Traffic.V2.Dyadic.Data.fits.pair_nn
#print axioms Traffic.V2.Dyadic.Data.fits.sum_pair
