import PairMix
import PairShift
import StampCount

/-! Return the resampled offsets to their original distribution.
Only stamps with every site in the block running need be included. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open scoped Classical
open Schedule DyadLaw Finset TripleLaw
variable {d : Data} (a : Scale d) (Y : Prices d.g.m) (r : ℝ) (w : DyadLaw.Sample)
    (p : ℕ) (i : Fin d.g.m) (z : ℤ)

def Scale.piece :=
  d.offsets.avg fun x => d.siteWeight w i x z * a.mixedLine Y.price r w x i z p

def Scale.blockTotal (K J : ℕ) (w : DyadLaw.Sample) (B : ℕ) :=
  ∑ u ∈ d.liveKeys (k d.N w.1) (d.speedIndex w) B,
    a.slotTotal Y K J (k d.N w.1) (d.speedIndex w) B u (d.B w).z

variable {a Y r w p i z} {K J B l : ℕ}
local notation "N" => k d.N (Sigma.fst w)
local notation "I" => d.atSlot (N) B l
local notation "j" => d.speedIndex w

theorem fits.piece_le (h : d.fits (N) B) (hl : l < (N)) (H : a.Replay K J r)
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hp : p ∈ PinMass.levels r d.C.τ) :
    a.piece Y r w p (I) z ≤ d.mixedFactor r *
      (prod ((a.frozen (N) (j) (I) z).law a)).avg
        (a.pairTest Y K J (N) B (d.B w).z l) := by
  rw [← Maps.transform]
  change _ ≤ _ * d.offsets.avg (a.testAt Y K J B w z l)
  have he : d.offsets.avg (a.testAt Y K J B w z l) =
      d.offsets.avg (a.drawTest Y K J B w z l) :=
    d.P.refresh_pair (I) (pred (I)) (a.testAt Y K J B w z l)
  rw [he,← Law.scale]
  exact d.offsets.mono fun _ hx => h.mixed_draw hl H ht hw hx hp

theorem fits.piece_zero (h : d.fits (N) B) (hl : l < (N)) (hw : w ∈ d.Q.S)
    (ho : ¬d.running (N) (j) B z) :
    a.piece Y r w p (I) z = 0 := by
  have he (x : Fin d.g.m → ℕ) : d.siteWeight w (I) x z = 0 := by
    by_contra hn
    obtain ⟨hs,hy,_⟩ := siteWeight_ne hn
    have hr := window_running hw hs hy
    rw [(h.read hl).1.2] at hr
    exact ho hr
  simp only [Scale.piece,he,zero_mul,Law.const]

theorem fits.piece_sum (h : d.fits (N) B) (H : a.Replay K J r)
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hp : p ∈ PinMass.levels r d.C.τ) :
    (∑ l ∈ range (N), ∑ z ∈ d.stamps (j), a.piece Y r w p (d.atSlot (N) B l) z) ≤
      d.mixedFactor r * a.blockTotal Y K J w B := by
  rw [sum_comm,Scale.blockTotal,mul_sum]
  let f := fun z => ∑ l ∈ range (N), a.piece Y r w p (d.atSlot (N) B l) z
  have he : ∑ z ∈ d.liveKeys (N) (j) B, f z = ∑ z ∈ d.stamps (j), f z := by
    refine sum_subset (filter_subset _ _) ?_
    intro u hu hn
    have ho : ¬d.running (N) (j) B u := fun h' => hn (mem_filter.mpr ⟨hu,h'⟩)
    exact sum_eq_zero fun l hl => h.piece_zero (mem_range.mp hl) hw ho
  refine he.symm.le.trans (sum_le_sum fun u _ => ?_)
  rw [Scale.slotTotal,mul_sum]
  exact sum_le_sum fun _ hl => h.piece_le (mem_range.mp hl) H ht hw hp

theorem Scale.Replay.mixed_sum (H : a.Replay K J r) (ht : Tests d.g Y)
    (hw : w ∈ d.Q.S) (hp : p ∈ PinMass.levels r d.C.τ) :
    d.offsets.avg (fun x => a.mixedCost Y.price r w x p) ≤
      d.mixedFactor r * ∑ B ∈ range (2^w.1), a.blockTotal Y K J w B := by
  have hs := (mem.mp hw).1
  unfold Scale.mixedCost
  rw [d.offsets.linear d.sites (fun i x => ∑ u ∈ d.stamps (j),
    d.siteWeight w i x u * a.mixedLine Y.price r w x i u p),d.sum_blocks hs,mul_sum]
  refine sum_le_sum fun b hb => ?_
  refine le_trans ?_ ((block_fit hs (mem_range.mp hb)).piece_sum H ht hw hp)
  refine le_of_eq (sum_congr rfl fun l _ => ?_)
  exact d.offsets.linear (d.stamps (j)) (fun u x =>
    d.siteWeight w (d.atSlot (N) b l) x u *
      a.mixedLine Y.price r w x (d.atSlot (N) b l) u p)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.piece_le
#print axioms Traffic.V2.Dyadic.Data.fits.piece_zero
#print axioms Traffic.V2.Dyadic.Data.fits.piece_sum
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.mixed_sum
