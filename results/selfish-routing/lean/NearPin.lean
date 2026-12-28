import NearUnit
import NearReplay
import EdgeAverage

/-! At a nearby pin restore precisely the overwritten site.
The emitting site and the earlier witness keep their original
offsets throughout this comparison. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw Margins Function
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J B l u q p c : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {b : Keys.Label d.g.m} {z : ℤ}
  {i : Fin d.g.m}

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w
local notation "T" => d.timeAt (V) z

theorem Scale.Near.pin_row (H : a.Near K J r A) (he : b ∈ E d.C x)
    (hi : d.inBlock (N) (block d.C.D (N) b.1) i)
    (hz : z = d.stamp (V) x b)
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) b.1) z)
    (hp : d.Interior r ((T) i) p) (hc : c ∈ d.replay ((T) i) p) :
    let f := a.frozen (N) (V) b.1 z
    f.level i c = p ∧ pinRow d.C (d.B w) x b (i,p) =
      a.params.row d.T.D (d.B w).z (f.row (update x i c)) := by
  have hread : beforeKey d.C (d.B w) x b =
      a.params.row d.T.D (d.B w).z ((a.frozen (N) (V) b.1 z).row x) := by
    subst z
    exact a.row_from H.fine he hr (d.B w).z (d.q w.1)
  have hl : (a.frozen (N) (V) b.1 z).level i c = p := by
    rw [Scale.frozen,a.atKey_eq _ hi]
    exact hp.clock a _ H.mesh hc
  refine ⟨hl,?_⟩
  funext j
  rw [pinRow,hread,Maps.row_update,hl]
  by_cases hj : j = i
  · subst j
    simp only [update_self,LevelWeights.Params.row,ite_eq_right (not_lt.mpr (show d.T.D ≤ i.val from hi.1))]
    rfl
  simp only [update_of_ne hj,LevelWeights.Params.row]

local notation "S" => d.atSlot (N) B
local notation "I" => (S) l
local notation "U" => (S) u
local notation "F" => a.frozen (N) (V) (I) z

set_option maxHeartbeats 1000000 in
theorem fits.near_reverse (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (ht : Tests d.g Y)
    (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (he : ((I),q) ∈ E d.C x) (hk : d.usedPin w x (U))
    (hz : z = d.stamp (V) x ((I),q))
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) (I)) z)
    (ht' : (U) < (I)) (hp : d.Interior r ((T) (U)) p)
    (hc : c ∈ d.replay ((T) (U)) p) :
    a.params.p (q-1) * d.back Y w x ((I),q) ((U),p) ≤
      1/r * a.nearTest Y K J (N) B (d.B w).z l u ((F).row (update x (U) c)) := by
  have hul : u < l := by
    rw [Fin.lt_def,h.val hu,h.val hl] at ht'
    omega
  obtain ⟨j,hj,hcen⟩ := h.left_room hu H hk
  obtain ⟨e,_,hke⟩ := hk
  let x' := update x (U) c
  have hx' : x' ∈ d.offsets.S := refresh_mem _ hx (mem_filter.mp hc).1
  have hg : d.good x' := by
    apply d.good_update (d.good_of_ok (d.kept_ok H.offsets hke))
    rw [H.high]
    exact fun ha => (hp.cool H.narrow hc ha).elim
  have hscr := (F).screen_of_good a (a.bounded_from (winTies (I)) hr) H.short
    (Fintype.mem_piFinset.mp hx') hg
  have hcen' : d.central (x' ((S) j)) := by
    rw [show x' = update x (U) c from rfl,update_of_ne (h.order _ _ hj hu).ne]
    exact hcen
  have hc' := a.anchor_from (winTies (I)) H.room H.cap hr (h.same_block hl (hj.trans hu)) hcen'
  have hn : ¬d.outer (x' (I)) := by
    rw [show x' = update x (U) c from rfl,update_of_ne ht'.ne']
    exact H.outer_off hke _
  have hb := a.near_range (winTies (I)) hr (h.same_block hl hl) H.lowLevel hn
  obtain ⟨hlc,hrc⟩ := H.pin_row he (h.same_block hl hu) hz hr hp hc
  have hpay : r ≤ a.params.b ((F).row x' (U)) := by
    rw [Maps.row,show x' = update x (U) c from rfl,update_self,hlc,(hp.unit a H.floor H.cap).2]
    exact hp.floor
  have hlevel : (F).row x' (I) = q-1 := by
    rw [Maps.row,show x' = update x (U) c from rfl,update_of_ne ht'.ne']
    exact a.event_level (w := w) H.fine he hz hr
  rw [back,hrc,← hlevel]
  exact h.pay_reverse a ht (d.prefix_mem w hw) ((F).valid a hx') hscr hul hl
    ⟨j,hj,hc'⟩ H.toReplay.pos hpay hb.1 hb.2

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Near.pin_row
#print axioms Traffic.V2.Dyadic.Data.fits.near_reverse
