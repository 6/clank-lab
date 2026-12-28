import PairBill
import PanelPay

/-! A cut comparison on an arbitrary level row. Unit responses at
the pair and at two outside sites suffice for both directions. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open LevelWeights LevelWeights.Params
variable {d : Data} (a : Scale d) {Y : Prices d.g.m} {v r : ℝ} {k B l q u : ℕ}
    {x : Fin d.g.m → ℕ} {A : Panel d.g.m}
local notation "e" => d.atSlot k B

theorem fits.pay_pair (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hl : l < k) (hl' : 0 < l)
    (hi : A.i = (e) (l-1)) (hj : A.j = (e) l) (hτ : A.τ = d.C.τ)
    (he : A.row u q = a.params.row d.T.D v x)
    (hr : 0 < r) (hu : r ≤ u*A.τ) (hq : r ≤ q*A.τ)
    (hlft : ∃ j < l-1, a.params.r (x ((e) j)) = 1)
    (hrgt : ∃ j > l, j < k ∧ a.params.r (x ((e) j)) = 1)
    (hu' : a.params.r (x ((e) (l-1))) = 1 ∧ a.params.b (x ((e) (l-1))) = u*A.τ)
    (hq' : a.params.r (x ((e) l)) = 1 ∧ a.params.b (x ((e) l)) = q*A.τ) :
    A.forward Y.price u q ≤ 1/r * a.pairBill Y k B v x l ∧
    A.cross Y.price u q ≤ 1/r * a.pairBill Y k B v x l := by
  have hm : l-1 < l := by omega
  have hp := hx.grid a.grid hv
  have hf := nearest_forward ht a.grid hp h.strict (h.row_at a v x) hl hm hu'.1 hrgt
  have hb := nearest_reverse ht a.grid hp h.strict (h.row_at a v x)
    (hm.trans hl) hlft hm hl
  have hr' : a.params.r ((x ∘ (e)) l) = 1 := hq'.1
  rw [hr',one_mul] at hb
  have hne : A.i ≠ A.j := by rw [hi,hj]; exact (h.order _ _ hm hl).ne
  have hτ' : a.params.τ = A.τ := hτ.symm
  rw [Scale.pairBill,ite_eq_right hl'.ne',Scale.atCut,Scale.atCut,hq'.2,hu'.2]
  refine A.pay Y.price hr (by rw [hτ]; exact d.sizes.ht) hu hq
    (nearest_nonneg ht a.grid hp h.strict (h.row_at a v x) hl)
    (nearest_nonneg ht a.grid hp h.strict (h.row_at a v x) (hm.trans hl)) ?_ ?_
  · rw [Panel.read_forward (g := d.g) hne hτ',he,hi,hj]
    exact hf
  · rw [Panel.read_reverse (g := d.g) hτ',he,hj,hi]
    exact hb

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.pay_pair
