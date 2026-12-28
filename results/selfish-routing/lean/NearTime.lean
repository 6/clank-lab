import StampCount
import PinPeak

/-! A retained forward event and a drop during a pin share this
larger range of times. Its length costs one constant per block. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw Margins
open scoped Classical

variable (d : Data) (r : ℝ) (k j B : ℕ)
def nearKeys := (d.stamps j).filter (d.runningFrom r k j B)
def nearSpan := |Schedule.h d.C - (log r - d.δ^2)| + d.C.ν

variable {d k B r}
theorem fits.near_count (h : d.fits k B) (r : ℝ) (hk : 0 < k) :
    (d.nearKeys r k j B).card * d.C.ν ≤ d.nearSpan r := by
  let i := d.atSlot k B 0
  let t := (j:ℝ)*d.C.ν*i.val
  have hi : d.inBlock k B i := (h.read hk).1
  have he : d.nearSpan r = |(Schedule.h d.C+t) - (log r - d.δ^2+t)| + d.C.ν := by
    rw [add_sub_add_right_eq_sub,nearSpan]
  rw [he]
  refine int_count _ d.sizes.hν ?_
  intro z hz
  have h' := (mem_filter.mp hz).2 i hi
  exact ⟨le_sub_iff_add_le.mp h'.1,sub_le_iff_le_add.mp h'.2⟩

theorem running.from_small {j : ℕ} {z : ℤ} (h : d.running k j B z)
    (hr : 0 < r) (hs : r ≤ d.δ) : d.runningFrom r k j B z :=
  fun i hi => ⟨(sub_le_sub (log_le_log hr hs) le_rfl).trans (h i hi).1,(h i hi).2⟩

variable {w : DyadLaw.Sample} {i : Fin d.g.m} {x : Fin d.g.m → ℕ}
    {e : Keys.Label d.g.m}
local notation "N" => DyadLaw.k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

theorem during.running (hy : d.during w x i e r) (hw : w ∈ d.Q.S) (hr : 0 < r) :
    d.runningFrom r (N) (V) (block d.C.D (N) e.1) (d.stamp (V) x e) := by
  intro u hu
  have hi := hy.1
  have h := hu.2.trans hy.2.1
  have hk := k_pos d.N w.1
  have h₁ : (u.val:ℝ) < i.val + ((N):ℝ) :=
    by exact_mod_cast Margins.close hk hu.1 hi h
  have h₂ : (i.val:ℝ) < u.val + ((N):ℝ) :=
    by exact_mod_cast Margins.close hk hi hu.1 h.symm
  have hkr : (0:ℝ) < (N) := by exact_mod_cast hk
  have hv : ((V):ℝ)*d.C.ν * (N) < d.δ^2 :=
    (lt_div_iff₀ hkr).mp (ranges d.hd hw).1.2
  have hn : 0 ≤ ((V):ℝ)*d.C.ν := mul_nonneg (Nat.cast_nonneg _) d.sizes.hν.le
  obtain ⟨hl,hu'⟩ := hy.2.2
  unfold localTime at hl hu'
  rw [timeAt,stamp_eq]
  constructor
  · linarith only [log_le_log hr (by linarith : r ≤ 2*r),hl,hv,
      mul_le_mul_of_nonneg_left h₁.le hn]
  · linarith only [hu',hv,mul_le_mul_of_nonneg_left h₂.le hn]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.near_count
#print axioms Traffic.V2.Dyadic.Data.during.running
