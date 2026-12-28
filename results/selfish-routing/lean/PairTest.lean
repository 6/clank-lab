import PairCut
import PairRestore
import PairPlace
import PairResponse
import ReplayGrid
import LinePost

/-! At a positive event we can price both differences by a single
test of the restored row. All screened conditions follow from the
original outside screen and the two replacement cells. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule DyadLaw Finset Function
variable {d : Data} (a : Scale d) (Y : Prices d.g.m) (K J n B : ℕ)
    (v : ℝ) (l : ℕ) (x : Fin d.g.m → ℕ)

def Scale.pairTest :=
  Law.flag (a.screen K J x) * a.pairBill Y n B v x l

variable {a Y K J n B v l x} {r : ℝ} {w : DyadLaw.Sample} {z : ℤ} {u q c b : ℕ}

theorem fits.test_nn (h : d.fits n B) (ht : Tests d.g Y) (hv : v ∈ d.g.S)
    (hx : a.params.Ready d.T.D x) (hl : l < n) : 0 ≤ a.pairTest Y K J n B v l x :=
  mul_nonneg (Law.nn _) (h.pair_nn a ht hv hx hl)

local notation "N" => k d.N (Sigma.fst w)
local notation "E" => d.atSlot (N) B
local notation "I" => (E) l
local notation "T" => d.timeAt (d.speedIndex w) z
local notation "F" => a.frozen (N) (d.speedIndex w) (I) z

theorem fits.pair_test (h : d.fits (N) B) (hl : l < (N)) (H : a.Replay K J r)
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hn : d.siteWeight w (I) x z ≠ 0)
    (hq : d.Interior r ((T) (I)) q) (hu : d.Interior r ((T) (pred (I))) u)
    (hc : c ∈ d.replay ((T) (I)) q) (hb : b ∈ d.replay ((T) (pred (I))) u) :
    let A := a.linePanel w x (I) z
    let y := (F).row (replacePair (I) x c b)
    A.forward Y.price u q ≤ 1/r * a.pairTest Y K J (N) B (d.B w).z l y ∧
    A.cross Y.price u q ≤ 1/r * a.pairTest Y K J (N) B (d.B w).z l y := by
  obtain ⟨hs,hy,ho,_⟩ := siteWeight_ne hn
  obtain ⟨hm,_,hp⟩ := h.room hl hs
  let x' := replacePair (I) x c b
  have hx' : x' ∈ d.offsets.S := replacePair_mem hx (mem_filter.mp hc).1 (mem_filter.mp hb).1
  have ho' : d.pairAllowed (I) x' := ho.replace c b
  have hg : d.good x' := by
    apply ho'.good H.high
    · rw [show x' (I) = c by simp [x',replacePair,(pred_diff hs).symm]]
      exact hq.cool H.narrow hc
    · rw [show x' (pred (I)) = b by simp [x',replacePair]]
      exact hu.cool H.narrow hb
  have hrun := window_running hw hs hy
  have hbound : (F).bounded a := a.atKey_bounded (winTies (I)) hrun
  have hscr := (F).screen_of_good a hbound H.short (Fintype.mem_piFinset.mp hx') hg
  have anchor (j : ℕ) (hj : j < (N)) (hv : d.central (x' ((E) j))) :
      a.params.r ((F).row x' ((E) j)) = 1 := by
    have hblock : d.inBlock (N) (Margins.block d.C.D (N) (I)) ((E) j) :=
      ⟨(h.read hj).1.1,(h.read hj).1.2.trans (h.read hl).1.2.symm⟩
    exact a.anchor_unit H.floor H.small H.cap hrun hblock (winTies (I)) hv
  obtain ⟨⟨j,hj,hj'⟩,⟨s,hs',hk,hk'⟩⟩ := h.sides hl hs ho' H.long H.anchor
  obtain ⟨h₁,h₂⟩ := a.restore_levels (x := x) hs H.mesh hq hu hc hb
  dsimp only
  rw [Scale.pairTest,Law.yes hscr,one_mul]
  refine h.pay_pair (A := a.linePanel w x (I) z) (q := q) (u := u) a ht (d.prefix_mem w hw) ((F).valid a hx') hl (by omega)
    hp rfl rfl (a.restore_row (x := x) hs H.mesh hq hu hc hb).symm H.pos hu.floor hq.floor
    ⟨j,hj,anchor j (by omega) hj'⟩ ⟨s,hs',hk,anchor s hk hk'⟩ ?_ ?_
  · rw [← hp,h₂]
    exact hu.unit a H.floor H.cap
  · rw [h₁]
    exact hq.unit a H.floor H.cap

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.test_nn
#print axioms Traffic.V2.Dyadic.Data.fits.pair_test
