import PairPlace
import ReplayGrid
import Later
import PinPeak
import NearRange
import TieLaw

/-! The buffer included in skip leaves a full screened interval to
the right of a nearby target. For a pin, use the kept event that
caused this particular pin to be used. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Margins Schedule DyadLaw Function
variable {d : Data} {a : Scale d} {K J B l u : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {b : Keys.Label d.g.m}

structure Scale.Near (a : Scale d) (K J : ℕ) (r A : ℝ) : Prop extends a.Replay K J r where
  law : a.regular
  tick : a.fineTick
  room : 4*a.c ≤ r
  extreme : d.screen.extreme = d.outer
  lowLevel : a.nearFloor r
  offsets : d.OffsetRange A
  inside : A+1 < d.clip*d.C.ν

theorem kept_pair (hk : 0 < keep d.C (d.B w) x b) : d.pairAllowed b.1 x := by
  unfold keep at hk
  split at hk
  · rename_i h
    exact h.2.2
  exact (lt_irrefl _ hk).elim

theorem Scale.Near.outer_off (H : a.Near K J r A) (hk : 0 < keep d.C (d.B w) x b)
    (i : Fin d.g.m) : ¬d.outer (x i) := by
  rw [← H.extreme]
  exact (d.kept_ok H.offsets hk).1 i (notMem_empty _)

local notation "N" => k d.N (Sigma.fst w)
local notation "S" => d.atSlot (N) B

theorem fits.right_room (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (hk : 0 < keep d.C (d.B w) x b) (he : b.1 = (S) l)
    (ht : d.nearby w b ((S) u)) :
    l < u ∧ ∃ j > u, j < (N) ∧ d.central (x ((S) j)) := by
  have hs := (kept_info hk).1
  have hm : d.M + d.q w.1 ≤ (N) - 1 - slot d.C.D (N) b.1 :=
    le_of_not_gt fun m => hs (Or.inr (Or.inr m))
  have hd := ht.2.2
  have hi := ht.1
  rw [he,(h.read hl).2] at hm
  rw [he,h.val hl,h.val hu] at hd
  rw [Fin.lt_def,he,h.val hl,h.val hu] at hi
  have hq : u-l ≤ d.q w.1 := by
    have hd' : ((u-l:ℕ):ℝ) < d.η * (N) := by
      rwa [Nat.add_sub_add_left] at hd
    exact_mod_cast hd'.le.trans (Nat.le_ceil _)
  obtain ⟨j,hj,hj',hc⟩ := h.anchor (kept_pair hk) H.long H.anchor
    (show u+1+d.M ≤ (N) by omega)
  exact ⟨by omega,j,hj,by omega,hc⟩

theorem fits.left_room (h : d.fits (N) B) (hu : u < (N)) (H : a.Near K J r A)
    (hk : d.usedPin w x ((S) u)) :
    ∃ j < u, d.central (x ((S) j)) := by
  obtain ⟨b,he,hb⟩ := hk
  have hn := (kept_info hb).1
  have hi : d.inBlock (N) B b.1 := by
    refine ⟨le_of_not_gt fun m => hn (Or.inl m),?_⟩
    rw [pred_block hn,he,(h.read hu).1.2]
  let l := slot d.C.D (N) b.1
  have hl : l < (N) := Nat.mod_lt _ (k_pos d.N w.1)
  have hl' : (S) l = b.1 := h.write (k_pos d.N w.1) hi
  have hs : ¬Schedule.skip d.C (d.B w) ((S) l) := hl'.symm ▸ hn
  have hp : d.pairAllowed ((S) l) x := by rw [hl']; exact kept_pair hb
  have hu' : u = l-1 := by
    have hr := (h.room hl hs).2.2
    rw [hl',he] at hr
    apply_fun Fin.val at hr
    rw [h.val hu,h.val (show l-1 < (N) by omega)] at hr
    omega
  rw [hu']
  exact (h.sides hl hs hp H.long H.anchor).1

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Near.outer_off
#print axioms Traffic.V2.Dyadic.Data.fits.right_room
#print axioms Traffic.V2.Dyadic.Data.fits.left_room
