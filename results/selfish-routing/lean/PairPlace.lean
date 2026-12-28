import PairScreen
import KeptPin

/-! A retained slot has room for an anchor on either side of the
two coordinates. Use the slot order also for the predecessor. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Margins Schedule DyadLaw Finset
variable {d : Data} {w : DyadLaw.Sample} {B l : ℕ} {x : Fin d.g.m → ℕ}
local notation "K" => k d.N (Sigma.fst w)
local notation "e" => d.atSlot (K) B
local notation "i" => (e) l

theorem fits.room (h : d.fits (K) B) (hl : l < (K))
    (hn : ¬Schedule.skip d.C (d.B w) (i)) :
    d.M+1 ≤ l ∧ l+1+d.M ≤ (K) ∧ pred (i) = (e) (l-1) := by
  have ha : d.M + 1 ≤ slot d.C.D (K) (i) := le_of_not_gt fun m => hn (Or.inr (Or.inl m))
  have hb : d.M + d.q w.1 ≤ (K) - 1 - slot d.C.D (K) (i) :=
    le_of_not_gt fun m => hn (Or.inr (Or.inr m))
  rw [(h.read hl).2] at ha hb
  refine ⟨ha,by omega,?_⟩
  apply Fin.ext
  have hi := pred_adjacent hn
  rw [h.val hl] at hi
  rw [h.val (show l-1 < (K) by omega)]
  omega

theorem fits.sides (h : d.fits (K) B) (hl : l < (K)) (hn : ¬Schedule.skip d.C (d.B w) (i))
    (ho : d.pairAllowed (i) x) (hlong : d.screen.long = Windows.family d.g.m d.M)
    (ha : d.screen.anchor = d.central) :
    (∃ j < l-1, d.central (x ((e) j))) ∧ (∃ j > l, j < (K) ∧ d.central (x ((e) j))) := by
  obtain ⟨hs,ht,_⟩ := h.room hl hn
  obtain ⟨j,_,hj,hj'⟩ := h.anchor ho hlong ha (show 0+d.M ≤ (K) by omega)
  obtain ⟨u,hu,hu',hv⟩ := h.anchor ho hlong ha ht
  exact ⟨⟨j,by omega,hj'⟩,⟨u,hu,by omega,hv⟩⟩

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.room
#print axioms Traffic.V2.Dyadic.Data.fits.sides
