import NearParts
import NearForward
import EdgeAverage

/-! Average over the emitting offset for one ordered pair.
The law on the right can depend on the emitter but the test
uses the same affected slot for every emitter in its interval. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset DyadLaw Schedule Margins TripleLaw
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J B l u : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {e b : Keys.Label d.g.m} {z : ℤ}

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

theorem Scale.Near.emitter (H : a.Near K J r A) (he : e ∈ E d.C x)
    (hk : 0 < keep d.C (d.B w) x b)
    (hz : z = d.stamp (V) x e)
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) e.1) z) :
    (0 < x e.1 ∧ x e.1 < 2*d.clip) ∧ a.ξ ≤ a.params.p (e.2-1) := by
  refine ⟨(d.kept_safe H.offsets H.inside hk).inside _,?_⟩
  have hi : d.inBlock (N) (block d.C.D (N) e.1) e.1 :=
    ⟨((memE ..).mp he).1.1,rfl⟩
  rw [← a.event_level (w := w) H.fine he hz hr]
  refine le_trans (b := 3*a.params.ξ) ?_
    (a.near_range (winTies e.1) hr hi H.lowLevel (H.outer_off hk e.1)).1
  change a.ξ ≤ 3*a.ξ
  linarith only [a.hx]

local notation "S" => d.atSlot (N) B
local notation "I" => (S) l
local notation "U" => (S) u

theorem fits.avg_sent (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (ht : Tests d.g Y) (hw : w ∈ d.Q.S) :
    d.offsets.avg (fun x => ∑ q ∈ Icc 2 d.C.L, d.sent Y w (U) (I) x q) ≤
      a.params.edgeFee * ∑ z ∈ d.nearKeys r (N) (V) B,
        (prod ((a.frozen (N) (V) (I) z).law a)).avg (a.nearTest Y K J (N) B (d.B w).z l u) := by
  refine (a.edge_average w (I) H.fine H.law H.floor (d.sent Y w (U) (I))
    (fun _ => (a.nearTest Y K J (N) B (d.B w).z l u)) ?_ ?_).trans_eq ?_
  · exact fun _ _ _ hy => h.near_nn a ht (d.prefix_mem w hw) hy hu
  · intro x hx q _ hp
    unfold sent at hp ⊢
    split at hp
    · rename_i hq
      obtain ⟨he,hn⟩ := hq
      rw [ite_eq_left ⟨he,hn⟩]
      have hk : 0 < keep d.C (d.B w) x ((I),q) :=
        lt_of_le_of_ne (bounded d.C (d.B w) x d.sizes.toRegular _).1
          (fun hz => (ne_of_gt hp) (by rw [← hz,zero_mul]))
      have hr := (d.stamp_running hw he (kept_info hk).2.1).from_small H.toReplay.pos
        (by linarith only [H.toReplay.pos,H.small])
      have ha := H.emitter he hk rfl hr
      exact ⟨he,hr,ha.1,ha.2,h.near_forward hl hu H ht hw hx he hk rfl hr hn⟩
    · exact (lt_irrefl _ hp).elim
  · rw [(h.read hl).1.2]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Near.emitter
#print axioms Traffic.V2.Dyadic.Data.fits.avg_sent
