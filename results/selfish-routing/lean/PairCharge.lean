import PairTest
import PairFees

/-! Sum one rectangle of mixed charges. The test on the right
depends only on the two draws and on the untouched coordinates.
Both uses will have exactly the same right hand side up to a factor. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule DyadLaw Finset
variable {d : Data} (a : Scale d) (Y : Prices d.g.m) (K J B : ℕ)
    (w : DyadLaw.Sample) (z : ℤ) (l : ℕ) (x : Fin d.g.m → ℕ)
local notation "N" => k d.N (Sigma.fst w)
local notation "I" => d.atSlot (N) B l
local notation "T" => d.timeAt (d.speedIndex w) z
local notation "A" => a.linePanel w x (I) z

def Scale.testAt :=
  let f := a.frozen (N) (d.speedIndex w) (I) z
  a.pairTest Y K J (N) B (d.B w).z l (f.row x)

def Scale.drawTest :=
  d.P.avg fun c => d.P.avg fun b =>
    a.testAt Y K J B w z l (replacePair (I) x c b)

variable {a Y K J B w z l x} {r C : ℝ} {p : ℕ}

theorem fits.testAt_nn (h : d.fits (N) B) (hl : l < (N))
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S) :
    0 ≤ a.testAt Y K J B w z l x :=
  h.test_nn ht (d.prefix_mem w hw) ((a.frozen (N) (d.speedIndex w) (I) z).valid a hx) hl

theorem fits.drawTest_nn (h : d.fits (N) B) (hl : l < (N))
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S) :
    0 ≤ a.drawTest Y K J B w z l x := by
  rw [← d.P.const 0]
  refine d.P.mono ?_
  intro c hc
  rw [← d.P.const 0]
  exact d.P.mono fun b hb => h.testAt_nn hl ht hw (replacePair_mem hx hc hb)

theorem fits.rectangle (h : d.fits (N) B) (hl : l < (N)) (H : a.Replay K J r)
    (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hn : d.siteWeight w (I) x z ≠ 0) (hp : p ∈ PinMass.levels r d.C.τ)
    (V o : ℕ) (hv : V ≤ a.parentLevel w x (I) z) (ho : o = 0 ∨ o = 1)
    (g : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Ico 1 d.C.L, 0 ≤ g q ∧ g q ≤ C)
    (hm : ∀ q u, 0 < g q * f q u → d.keyMass (d.speedIndex w) ((I),q+1) z ≠ 0)
    (hf : ∀ q u, f q u = (A).forward Y.price u (q+o) ∨ f q u = (A).cross Y.price u (q+o)) :
    d.payRate r * (d.payRate r * ∑ q ∈ Ico 1 d.C.L, g q * ∑ u ∈ Ico p V, f q u) ≤
      C * (1/r) * a.drawTest Y K J B w z l x := by
  let G (c b : ℕ) := a.testAt Y K J B w z l (replacePair (I) x c b)
  have hg' (c : ℕ) (hc : c ∈ d.P.S) (b : ℕ) (hb : b ∈ d.P.S) : 0 ≤ G c b :=
    h.testAt_nn hl ht hw (replacePair_mem hx hc hb)
  have hr := one_div_pos.mpr H.pos
  have he : C * (1/r) * a.drawTest Y K J B w z l x =
      d.P.avg (fun c => d.P.avg fun b => C * (1/r) * G c b) := by
    simp only [Law.scale]
    rfl
  rw [he]
  simp_rw [show ∀ q, g q * ∑ u ∈ Ico p V, f q u = ∑ u ∈ Ico p V, g q * f q u
    from fun q => mul_sum _ _ _]
  refine H.grid ((T) (I)) ((T) (pred (I))) o _ _ (fun q u => g q * f q u) _
    (fun c hc b hb => mul_nonneg (mul_nonneg hC hr.le) (hg' c hc b hb)) ?_
  intro q hq u hu hpos
  have hevent := interior_event H.clip H.cutoff H.small (siteWeight_ne hn).2.1 hq (hm q u hpos)
  have he' : d.Interior r ((T) (I)) (q+o) := by
    rcases ho with rfl|rfl
    · exact hevent.1
    · exact hevent.2
  have hp' := a.interior_parent H.cutoff hw hx hn H.step H.small hp
    (mem_Ico.mpr ⟨(mem_Ico.mp hu).1,lt_of_lt_of_le (mem_Ico.mp hu).2 hv⟩)
  refine ⟨he',hp',?_⟩
  intro c hc b hb
  have htest := h.pair_test hl H ht hw hx hn he' hp' hc hb
  have hle : f q u ≤ 1/r * G c b := by
    rcases hf q u with h₁|h₁
    · rw [h₁]; exact htest.1
    · rw [h₁]; exact htest.2
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left hle (hg q hq).1 |>.trans
    (mul_le_mul_of_nonneg_right (hg q hq).2
      (mul_nonneg hr.le (hg' c (mem_filter.mp hc).1 b (mem_filter.mp hb).1)))

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.drawTest_nn
#print axioms Traffic.V2.Dyadic.Data.fits.rectangle
