import MoveProof

namespace Potts.FlowTest
open Cut Network SliceFinite
open scoped Classical

/-- The small wired box is the only boundary hypothesis needed for this estimate. -/
theorem leaf_bound {d q : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (t : Odds)
    (hs : Small d q t) (hl : t.u+t.v ≤ 2*d*t.u) (k c : Nat) :
    ∃ N ≥ c, 2 * R d k < N ∧ AlongLeaves d q t k N := by
  have ha : AtRisk d q t := ⟨hs,hl⟩
  obtain ⟨n,hn,hsmall⟩ := hs
  have h : Inputs d q := transports hd
  have single : SingleTilt d q t (by omega) := by
    intro hb
    obtain ⟨N,hN,test⟩ := h.single t ha hb n hn
    exact ⟨N,hN,fun x hx j => tilt_of_compensated hd (by omega) ha _ _
      (compensated hd (by omega) ha hn hsmall hN (test x hx j))⟩
  have hw := worst_of_single hd hq ha single
  obtain ⟨N,hc,hN,test⟩ := h.packs t ha hw n hn k (c+2*R d k+1)
  have hp : PackedAt d q t k N (2^(d/500000)) (mass d q t N (fun _ => True)) := by
    intro xs bs hx hb
    exact paid hd (by omega) ha bs (tilt_of_compensated hd (by omega) ha _ _
      (compensated hd (by omega) ha hn hsmall hN (test xs bs hx hb _)))
  have hr := (row_iff_worst (d := d) (by omega) hq).mpr hw
  have site : SiteBound d q t N := fun x H hx hH =>
    row_iff_slices.mp hr _ _ (siteLaw hq t hN x H hx hH)
  refine ⟨N,by omega,by omega,?_⟩
  intro xs hx
  simpa using pathsAt hd (fits_of_price (skipCostWeak hd) tiltShort)
    site (bondPrice _ _ _ _) hp (descriptions hd (by omega)) xs hx

end Potts.FlowTest
