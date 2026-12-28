import LevelExists

/-! Throughout a block the same key moves by less than δ² in
local time. This uses only the sampled speed and the block length. -/
namespace Traffic.V2
open Finset Real Schedule DyadLaw
noncomputable section

theorem Margins.close {D u i j : ℕ} (hu : 0 < u) (hi : D ≤ i) (hj : D ≤ j)
    (he : Margins.block D u i = Margins.block D u j) :
    i < j + u := by
  have hi' : u * Margins.block D u i + (i-D)%u = i-D := Nat.div_add_mod _ _
  have hj' : u * Margins.block D u j + (j-D)%u = j-D := Nat.div_add_mod _ _
  rw [he] at hi'
  have h := Nat.mod_lt (i-D) hu
  omega

namespace Dyadic.Data
variable (d : Data) (x : Fin d.g.m → ℕ) {w : DyadLaw.Sample}
    {a b : Keys.Label d.g.m} {i : Fin d.g.m}

def speedIndex (w : DyadLaw.Sample) := L d.R w.1 + w.2.1

theorem local_close (hw : w ∈ d.Q.S) (hb : b ∈ E d.C x) (hi : d.C.D ≤ i.val)
    (hs : Margins.block d.C.D (k d.N w.1) i = Margins.block d.C.D (k d.N w.1) b.1) :
    |d.localTime x (d.speedIndex w) i b - y d.C x b| < d.δ^2 := by
  have hD := ((memE ..).mp hb).1.1
  have hk := k_pos d.N w.1
  have hkr : (0:ℝ) < k d.N w.1 := by exact_mod_cast hk
  have hs₁ : (i.val:ℝ) < b.1.val + (k d.N w.1:ℝ) :=
    by exact_mod_cast Margins.close hk hi hD hs
  have hs₂ : (b.1.val:ℝ) < i.val + (k d.N w.1:ℝ) :=
    by exact_mod_cast Margins.close hk hD hi hs.symm
  have hv : (d.speedIndex w:ℝ)*d.C.ν * k d.N w.1 < d.δ^2 :=
    (lt_div_iff₀ hkr).mp (ranges d.hd hw).1.2
  have hν := d.sizes.hν
  have hn : 0 ≤ (d.speedIndex w:ℝ)*d.C.ν := by positivity
  unfold localTime keyTime
  exact abs_lt.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hs₁.le hn],
    by linarith [mul_le_mul_of_nonneg_left hs₂.le hn]⟩

theorem block_index (hw : w ∈ d.Q.S) {A t : ℝ} (hi : b.1 < i) (hb : b ∈ E d.C x)
    (hs : Margins.block d.C.D (k d.N w.1) i = Margins.block d.C.D (k d.N w.1) b.1)
    (ht : t ≤ y d.C x b) (ho : h d.C - log d.T.U ≤ d.C.X (x i))
    (hc : |d.C.X (x i)| ≤ A)
    (htau : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ t) :
    ∃ l : ℕ, 2 ≤ l ∧ l < d.C.L ∧ 2*d.C.τ ≤ l*d.C.τ*d.δ^2 ∧
      (x i:ℤ) ∈ Ico (d.tie x (d.speedIndex w) (i,l) b - d.width l)
        (d.tie x (d.speedIndex w) (i,l) b) := by
  apply d.forward_index x _ hi hb ho hc
  have hd := ((memE ..).mp hb).1.1.trans hi.le
  linarith [(abs_lt.mp (d.local_close x hw hb hd hs)).1]

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Margins.close
#print axioms Traffic.V2.Dyadic.Data.local_close
#print axioms Traffic.V2.Dyadic.Data.block_index
