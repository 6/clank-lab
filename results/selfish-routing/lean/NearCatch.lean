import NearSend
import NearPin

/-! Average over the emitting offset for reverse changes. The inner
draw restores the pin at a fixed time. Averaging it out then recovers
the same product law as for forward changes. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real DyadLaw Schedule Margins TripleLaw Function
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J B l u : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample}

def Maps.reroll (f : Maps d) (i : Fin d.g.m) (R : (Fin d.g.m → ℕ) → ℝ)
    (x : Fin d.g.m → ℕ) :=
  d.P.avg fun c => R (update x i (f.level i c))

theorem Maps.avg_reroll (f : Maps d) (a : Scale d) (i : Fin d.g.m)
    (R : (Fin d.g.m → ℕ) → ℝ) :
    (prod (f.law a)).avg (f.reroll i R) = (prod (f.law a)).avg R := by
  rw [← f.transform,← f.transform,d.P.refresh i (fun x => R (f.row x))]
  simp only [reroll,Maps.row_update]

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w
local notation "S" => d.atSlot (N) B
local notation "I" => (S) l
local notation "U" => (S) u
local notation "F" => a.frozen (N) (V) (I)

theorem fits.avg_caught (h : d.fits (N) B) (hl : l < (N)) (hu : u < (N))
    (H : a.Near K J r A) (ht : Tests d.g Y) (hw : w ∈ d.Q.S) :
    d.offsets.avg (fun x => ∑ q ∈ Icc 2 d.C.L, d.caught Y w (U) (I) x H.step q) ≤
      (a.params.edgeFee * d.pinFactor r) * ∑ z ∈ d.nearKeys r (N) (V) B,
        (prod (((F) z).law a)).avg (a.nearTest Y K J (N) B (d.B w).z l u) := by
  let G := fun x q => d.caught Y w (U) (I) x H.step q
  let W := fun z y => d.pinFactor r * ((F) z).reroll (U) (a.nearTest Y K J (N) B (d.B w).z l u) y
  refine (a.edge_average w (I) H.fine H.law H.floor G W ?_ ?_).trans_eq ?_
  · intro z _ y hy
    refine mul_nonneg (pinFactor_pos H.toReplay.pos).le ?_
    have hh : d.P.avg (fun _ => (0:ℝ)) ≤ ((F) z).reroll (U) (a.nearTest Y K J (N) B (d.B w).z l u) y := by
      apply d.P.mono
      intro c hc
      obtain ⟨h₁,h₂⟩ := ((F) z).bounds (U) c hc
      exact h.near_nn a ht (d.prefix_mem w hw) (hy.update (U) h₁ h₂) hu
    simpa only [Law.const] using hh
  · intro x hx q _ hp
    unfold G caught at hp ⊢
    split at hp
    · rename_i hq
      obtain ⟨he,hg,hk,hd,hlt,hdis⟩ := hq
      rw [ite_eq_left ⟨he,hg,hk,hd,hlt,hdis⟩]
      have hr := hd.running hw H.toReplay.pos
      obtain ⟨b,heq,hb⟩ := hk
      have ha := H.emitter he hb rfl hr
      refine ⟨he,hr,ha.1,ha.2,?_⟩
      let z := d.stamp (V) x ((I),q)
      have hl' : log (2*r) ≤ d.timeAt (V) z (U) := by
        rw [timeAt,show z = d.stamp (V) x ((I),q) from rfl,stamp_eq]
        exact hd.2.2.1
      have hu' := (hr _ (h.same_block hl hu)).2
      rw [← Law.scale]
      refine H.toReplay.pin_avg hl' hu' _
        (fun c => (a.nearTest Y K J (N) B (d.B w).z l u) (update (((F) z).row x) (U) (((F) z).level (U) c)))
        (fun p => mul_nonneg (a.params.p_nn _) (le_max_right _ _)) ?_ ?_
      · intro c hc
        rw [← Maps.row_update]
        exact h.near_nn a ht (d.prefix_mem w hw)
          (((F) z).valid a (refresh_mem _ hx hc)) hu
      · intro p _ hi c hc
        rw [← Maps.row_update]
        exact h.near_reverse hl hu H ht hw hx he
          ⟨b,heq,hb⟩ rfl hr hlt hi hc
    · exact (lt_irrefl _ hp).elim
  · rw [(h.read hl).1.2,mul_assoc]
    congr 1
    rw [mul_sum]
    simp only [W,Law.scale,Maps.avg_reroll]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.avg_reroll
#print axioms Traffic.V2.Dyadic.Data.fits.avg_caught
