import Spent
import Buffers

/-! The numerical margins do not refer to offsets, prices or rows.
Use the same grid points and widths for every test price. -/
namespace Traffic.V2.Dyadic.Data
open Finset ExRoads
open scoped Classical
noncomputable section
variable (d : Data)

structure MarginsOK (K J L : ℕ) (c a t : ℝ) : Prop where
  fit : L + 2*K ≤ d.T.D
  width : 0 < K
  bc : d.b ≤ c
  ca : c ≤ a
  at' : a ≤ t
  top : t < 1
  gc : c ∈ d.g.S
  ga : a ∈ d.g.S
  gt : t ∈ d.g.S
  slack : 2*(J : ℝ)*d.T.U ≤ K*(c - d.b)
  pay : ((J : ℝ)+1)*d.T.U ≤ K*(a-c)
  gap : (3*(K : ℝ)+1)*d.T.U ≤ L*(t-a)
  small : 2*d.g.s*d.T.U ≤ d.T.τ*t
  fine : d.g.s*d.g.m ≤ 1

def base (t : ℝ) := 2 + 1/(1-t)
def bound (K L : ℕ) (t : ℝ) :=
  allowance d.T.D d.g.m d.b d.T.U (d.b * base t)
    (d.risk K * d.g.m) (d.risk K * (d.T.U * bufferBound K L (base t) t))

theorem tick : d.T.τ ∈ d.g.S := by
  simpa [g] using d.T.level (DyadLaw.n d.N) 1 le_rfl d.T.size

theorem tick_bounds : d.g.s ≤ d.T.τ ∧ d.T.τ ≤ d.b ∧ d.g.s ≤ 1/2 := by
  have h := d.g.least _ d.tick
  have le := d.limits.2.1.trans (show (1:ℝ)/4 ≤ 1/2 by norm_num)
  exact ⟨h, le.trans d.limits.1, h.trans le⟩

variable {K J L : ℕ} {c a t : ℝ} {Y : Prices d.g.m}

theorem Row.ordinary {S p} (h : d.Row K J S p) (ht : Tests d.g Y)
    (r : d.MarginsOK K J L c a t) (i : Fin d.g.m)
    (hi : i ∉ S ∨ i.val < L + 2*K) :
    Y.price p i ≤ Ordered.envelope d.g Y t i := by
  have hct := r.ca.trans r.at'
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  refine h.sparse.ordinary_price r.width h.high (d.T.step_pos.le.trans d.tick_bounds.2.1)
    r.bc (hct.trans r.top.le) hu r.slack ht d.tick_bounds.2.2 h.grid (r.bc.trans hct) r.top i ?_
  rcases hi with hi | hi
  · exact h.clean _ hi
  · rintro ⟨j,hj,_,hh⟩
    exact hh.not_ge (h.first j ((lt_of_le_of_lt (Fin.le_def.mp hj) hi).trans_le r.fit))

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.tick_bounds
#print axioms Traffic.V2.Dyadic.Data.Row.ordinary
