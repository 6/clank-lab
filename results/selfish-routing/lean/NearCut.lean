import NearRange
import PairCut

/-! Price every nearby event at the cut of its affected site.
In the reverse direction the response at the emitting site
may be small. Its pre-level pays for that loss. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open LevelWeights LevelWeights.Params
variable {d : Data} (a : Scale d) (Y : Prices d.g.m)
  (K J k B : ℕ) (v : ℝ) (l u : ℕ) (x : Fin d.g.m → ℕ)

def Scale.nearTest :=
  (1 + 2*a.params.c + a.params.p (x (d.atSlot k B l))) *
    (Law.flag (a.screen K J x) * a.atCut Y k B v x u)

variable {Y K J k B v l u x} {r : ℝ}
local notation "e" => d.atSlot k B
local notation "P" => a.params.row d.T.D v x

theorem fits.near_nn (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hu : u < k) :
    0 ≤ a.nearTest Y K J k B v l u x :=
  mul_nonneg (add_nonneg (by linarith only [a.params.hc]) (a.params.p_nn _))
    (mul_nonneg (Law.nn _) (h.cut_nn a ht hv hx hu))

theorem fits.pay_forward (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hs : a.screen K J x) (hl : l < u) (hu : u < k)
    (ha : a.params.r (x ((e) l)) = 1)
    (hr : ∃ j > u, j < k ∧ a.params.r (x ((e) j)) = 1)
    (h₁ : 3*a.params.ξ ≤ a.params.p (x ((e) u)))
    (h₂ : a.params.p (x ((e) u)) ≤ a.params.U/2) :
    a.params.p (x ((e) l)) *
      ((P) ((e) u) * a.params.change Y (P) ((e) l) ((e) u)) ≤
      a.nearTest Y K J k B v l u x := by
  have hf := nearest_forward ht a.grid (hx.grid a.grid hv)
    h.strict (h.row_at a v x) hu hl ha hr
  rw [Scale.nearTest,Law.yes hs,one_mul,h.row_at a v x u hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show a.params.p (x ((e) l)) ≤ 1+2*a.params.c+a.params.p (x ((e) l)) by
      linarith only [a.params.hc]) (h.cut_nn a ht hv hx hu))
  apply mul_le_mul_of_nonneg_left _ (a.params.p_nn _)
  rw [Scale.atCut,LevelWeights.Params.b,Response.θ_eq a.params.hx a.params.hU h₁ h₂]
  exact mul_le_mul_of_nonneg_left hf (a.params.p_nn _)

theorem fits.pay_reverse (h : d.fits k B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hs : a.screen K J x) (hu : u < l) (hl : l < k)
    (ha : ∃ j < u, a.params.r (x ((e) j)) = 1)
    (hr : 0 < r) (hb : r ≤ a.params.b (x ((e) u)))
    (h₁ : 3*a.params.ξ ≤ a.params.p (x ((e) l)))
    (h₂ : a.params.p (x ((e) l)) ≤ a.params.U/2) :
    a.params.p (x ((e) l)) *
      max (-a.params.change Y (P) ((e) l) ((e) u)) 0 ≤
      1/r * a.nearTest Y K J k B v l u x := by
  have hm := hu.trans hl
  have hn := nearest_nonneg ht a.grid (hx.grid a.grid hv) h.strict (h.row_at a v x) hm
  have hf := nearest_reverse ht a.grid (hx.grid a.grid hv)
    h.strict (h.row_at a v x) hm ha hu hl
  have he := a.params.pay_response h₁ h₂
  let p := a.params.p (x ((e) l))
  let c := 1+2*a.params.c+p
  let y := a.params.nearest (x ∘ (e)) Y (P) (e) k u
  have hcp : 0 ≤ c := add_nonneg (by linarith only [a.params.hc]) (a.params.p_nn _)
  have hc : p ≤ c * a.params.r (x ((e) l)) := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (a.params.r_unit _).1)
    unfold c p
    linarith
  rw [Scale.nearTest,Law.yes hs,one_mul,Scale.atCut]
  refine le_trans (b := c*y) ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_right hc (le_max_right _ _)) ?_
    rw [mul_assoc,mul_max_of_nonneg _ _ (a.params.r_unit _).1,mul_zero]
    exact mul_le_mul_of_nonneg_left (max_le hf hn) hcp
  · rw [one_div,le_inv_mul_iff₀ hr,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hn) hcp

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.pay_forward
#print axioms Traffic.V2.Dyadic.Data.fits.pay_reverse
