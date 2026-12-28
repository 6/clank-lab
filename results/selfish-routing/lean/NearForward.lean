import NearUnit

namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw Margins
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J B l u q : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {b : Keys.Label d.g.m} {z : ℤ}

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

local notation "S" => d.atSlot (N) B
local notation "I" => (S) l
local notation "F" => a.frozen (N) (V) (I) z

theorem Scale.keep_cost {v : ℝ} {y : Fin d.g.m → ℕ} {L : ℝ}
    (hn : 0 ≤ L)
    (hread : beforeKey d.C (d.B w) x b = a.params.row d.T.D v y)
    (hlevel : y b.1 = q-1)
    (i : Fin d.g.m)
    (hpay : a.params.p (y b.1) * (a.params.row d.T.D v y i *
      a.params.change Y (a.params.row d.T.D v y) b.1 i) ≤ L) :
    a.params.p (q-1) * (keep d.C (d.B w) x b * d.laterAt Y w x b i) ≤ L := by
  have hkeep := bounded d.C (d.B w) x d.sizes.toRegular b
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ?_ hkeep.1).trans (mul_le_of_le_one_left hn hkeep.2)
  rw [laterAt,hread,← hlevel]
  exact hpay

theorem Scale.Near.emit_row (H : a.Near K J r A) (he : b ∈ E d.C x)
    (hz : z = d.stamp (V) x b)
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) b.1) z) :
    beforeKey d.C (d.B w) x b =
      a.params.row d.T.D (d.B w).z ((a.frozen (N) (V) b.1 z).row x) := by
  subst z
  exact a.row_from H.fine he hr (d.B w).z (d.q w.1)

theorem fits.room_response (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (hk : 0 < keep d.C (d.B w) x ((I),q))
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) (I)) z)
    (ht' : d.nearby w ((I),q) ((S) u)) :
    l < u ∧ ∃ j > u, j < (N) ∧ a.params.r ((F).row x ((S) j)) = 1 := by
  obtain ⟨hlu,j,hj,hj',hcen⟩ := h.right_room hl hu H hk rfl ht'
  exact ⟨hlu,j,hj,hj',a.anchor_from (winTies (I)) H.room H.cap hr (h.same_block hl hj') hcen⟩

set_option maxHeartbeats 1000000 in
theorem fits.near_forward (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (ht : Tests d.g Y)
    (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (he : ((I),q) ∈ E d.C x) (hk : 0 < keep d.C (d.B w) x ((I),q))
    (hz : z = d.stamp (V) x ((I),q))
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) (I)) z)
    (ht' : d.nearby w ((I),q) ((S) u)) :
    a.params.p (q-1) * (keep d.C (d.B w) x ((I),q) * d.laterAt Y w x ((I),q) ((S) u)) ≤
      a.nearTest Y K J (N) B (d.B w).z l u ((F).row x) := by
  have hm := h.room_response hl hu H hk hr ht'
  have hb := a.near_range (winTies (I)) hr (h.same_block hl hu) H.lowLevel (H.outer_off hk ((S) u))
  have hscr := (F).screen_of_good a (a.bounded_from (winTies (I)) hr) H.short
    (Fintype.mem_piFinset.mp hx) (d.good_of_ok (d.kept_ok H.offsets hk))
  have hread := H.emit_row (w := w) he hz hr
  have hlevel : (F).row x (I) = q-1 := a.event_level (w := w) H.fine he hz hr
  have hn := h.near_nn (l := l) (K := K) (J := J) a ht (d.prefix_mem w hw)
    ((F).valid a hx) hu
  refine Scale.keep_cost hn hread hlevel ((S) u) ?_
  exact h.pay_forward a ht (d.prefix_mem w hw) ((F).valid a hx) hscr hm.1 hu
    (H.kept_unit he hk hz hr) hm.2 hb.1 hb.2

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.near_forward
