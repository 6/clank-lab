import Assemble
import ForwardExpected

/-! The actual table of prices just before a recorded step.
For each later site in the same block at distance at least ηk,
charge the unique occupied level. -/
namespace Traffic.V2
noncomputable section
open Finset Real Schedule DyadLaw Function Curl
open scoped Classical

namespace Dyadic.Data
variable (d : Data) (A : ℝ) (Y : Prices d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)

def forwardCost (p : d.Duo) :=
  if d.ForwardAt w x p.1 p.2 A then p.1.2*d.C.τ*d.fwd Y w x p.1 p.2 else 0

theorem forward_nn (p : d.Duo) : 0 ≤ d.forwardCost A Y w x p := by
  unfold forwardCost
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) d.sizes.ht.le) (le_max_right _ _)
  · exact le_rfl

def laterAt (b : Keys.Label d.g.m) (i : Fin d.g.m) :=
  let p := beforeKey d.C (d.B w) x b
  p i * delta b.1 d.C.τ (fun q => Y.price q i) p

def distant (b : Keys.Label d.g.m) (i : Fin d.g.m) :=
  b.1 < i ∧ Margins.block d.C.D (k d.N w.1) i = Margins.block d.C.D (k d.N w.1) b.1 ∧
    d.η * k d.N w.1 ≤ ((i.val - b.1.val : ℕ) : ℝ)

structure Safe : Prop where
  count : d.good x
  inside : ∀ i, 0 < x i ∧ x i < 2*d.clip
  lower : ∀ i, h d.C - log d.T.U ≤ d.C.X (x i)
  cap : ∀ i, |d.C.X (x i)| ≤ A

variable {A w x} {b : Keys.Label d.g.m} {i : Fin d.g.m}

theorem forward_site (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hs : d.Safe A x) (hb : b ∈ E d.C x)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ y d.C x b)
    (hi : d.distant w b i) :
    d.laterAt Y w x b i ≤ ∑ l ∈ Icc 2 d.C.L, d.forwardCost A Y w x ((i,l),b) := by
  obtain ⟨hi,he,hf'⟩ := hi
  obtain ⟨l,hl,hL,hτ,hm⟩ :=
    d.block_index x hw hi hb he ht (hs.lower i) (hs.cap i) le_rfl
  have hband := (d.level_band x (d.speedIndex w) (i,l) b hi.ne' (x i)).mpr hm
  rw [update_eq_self] at hband
  have ha : d.ForwardAt w x (i,l) b A :=
    ⟨hi, he, hf', hb, hl, hL, hτ, hs.count, fun j _ _ => hs.inside j, hs.cap i, hband⟩
  have hp : beforeKey d.C (d.B w) x b i = l * d.C.τ :=
    (beforeKey_band_iff (a := (i,l)) (j := d.speedIndex w) d.sizes.toRegular hf hl hL hb hi he
      (((memE ..).mp hb).1.1.trans hi.le) (z d.T.Z w.2.2) (d.q w.1)).mpr hband
  refine le_trans ?_ (single_le_sum (f := fun l => d.forwardCost A Y w x ((i,l),b))
    (fun _ _ => d.forward_nn ..) (mem_Icc.mpr ⟨hl,hL.le⟩))
  simp only [forwardCost, ha, ↓reduceIte, laterAt, hp]
  rw [d.fwd_actual Y w x (i,l) b hf hl hL hb hi he hband]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) d.sizes.ht.le)


def farCost (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) :=
  ∑ e ∈ E d.C x, keep d.C (d.B w) x e *
    ∑ j, if d.distant w e j then d.laterAt Y w x e j else 0

theorem farCost_le (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hs : ∀ e ∈ E d.C x, 0 < keep d.C (d.B w) x e → d.Safe A x)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ log d.δ) :
    d.farCost Y w x ≤ ∑ p ∈ d.allPairs, d.forwardCost A Y w x p := by
  have sub : E d.C x ⊆ d.labels := by
    intro e he
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ((memE ..).mp he).1.2⟩
  rw [allPairs, sum_product, sum_comm, farCost]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun e _ _ =>
    sum_nonneg fun _ _ => d.forward_nn ..)
  refine sum_le_sum fun e he => ?_
  rw [labels, sum_product, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ ∑ l ∈ Icc 2 d.C.L, d.forwardCost A Y w x ((i,l),e) :=
    sum_nonneg fun _ _ => d.forward_nn ..
  split
  · rename_i hi
    have hk := bounded d.C (d.B w) x d.sizes.toRegular e
    rcases hk.1.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
      exact hnn
    have hu : log d.δ ≤ y d.C x e := by
      unfold keep at hz
      split at hz
      · rename_i h; exact h.2.1.1
      · exact (lt_irrefl _ hz).elim
    exact le_trans (mul_le_mul_of_nonneg_left
      (d.forward_site Y hf hw (hs e he hz) he (ht.trans hu) hi) hk.1)
      (mul_le_of_le_one_left hnn hk.2)
  · rw [mul_zero]; exact hnn


/-- One-coordinate tests on the cutoff and the screened offsets. -/
structure OffsetRange (A : ℝ) : Prop where
  allowed : ∀ v, ¬d.screen.extreme v →
    h d.C - log d.T.U ≤ d.C.X v ∧ |d.C.X v| ≤ A
  restore : ∀ v, 0 < d.χ v → ¬d.screen.extreme v ∧ ¬d.screen.high v

theorem kept_ok (r : d.OffsetRange A) (hk : 0 < keep d.C (d.B w) x b) :
    d.screen.ok ∅ 4 x := by
  unfold keep at hk
  split at hk
  · rename_i h
    apply d.screen.restore h.2.2
    intro i hi
    have hn := fun j => (d.weight (x j)).1
    change 0 < d.χ (x b.1) * d.χ (x (pred b.1)) at hk
    rcases mem_insert.mp hi with e|e
    · exact e.symm ▸ r.restore _ (pos_of_mul_pos_left hk (hn _))
    · have he : i = pred b.1 := Finset.mem_singleton.mp e
      exact he.symm ▸ r.restore _ (pos_of_mul_pos_right hk (hn _))
  · exact (lt_irrefl _ hk).elim

theorem kept_safe (r : d.OffsetRange A) (hK : A+1 < d.clip * d.C.ν)
    (hk : 0 < keep d.C (d.B w) x b) : d.Safe A x := by
  have hx := d.kept_ok r hk
  have hs := fun i => r.allowed (x i) (hx.1 i (notMem_empty _))
  refine ⟨d.good_of_ok hx, ?_, fun i => (hs i).1, fun i => (hs i).2⟩
  intro i
  have hν := d.sizes.hν
  have hw := abs_le.mp (hs i).2
  change -A ≤ ((x i:ℝ)-d.clip)*d.C.ν ∧ ((x i:ℝ)-d.clip)*d.C.ν ≤ A at hw
  constructor
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at hw
    linarith
  · by_contra! hz
    have hy : 2*(d.clip:ℝ) ≤ x i := by exact_mod_cast hz
    linarith [mul_le_mul_of_nonneg_right hy hν.le]

theorem farCost_mean {K J H : ℕ} {c a t : ℝ} {P : Profile d.g.m → Profile d.g.m}
    (hp : Charges d.g P) (hf : fineClock d.C) (hs : d.screens K J)
    (r : d.MarginsOK K J H c a t) (hh : 0 < d.η) (hr : d.screen.high = d.hot)
    (hK : A+1 < d.clip * d.C.ν) (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1)
    (ho : d.OffsetRange A)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ log d.δ) :
    d.draw.dist.avg (fun u => d.farCost ⟨fun _ => 0,P⟩ u.1 u.2) ≤
      d.factor (2*exp 4) * d.bound K H t + d.allPairs.card * (d.penalty K H t * d.errorRate) := by
  refine le_trans (d.draw.dist.mono (g := fun u =>
    ∑ p ∈ d.allPairs, d.forwardCost A ⟨fun _ => 0,P⟩ u.1 u.2 p) ?_)
    (d.forward_expected hp.toTests hf hs r hh hr hK hk
      (fun v p x => d.forwardCost A ⟨fun _ => 0,P⟩ v x p) ?_)
  · intro u hu
    exact d.farCost_le _ hf (mem_sigma.mp hu).1 (fun _ _ => d.kept_safe ho hK) ht
  · intro v _ p _ x hv
    by_cases h : d.ForwardAt v x p.1 p.2 A
    · exact ⟨h, by simp only [forwardCost,h,↓reduceIte,le_refl]⟩
    · simp [forwardCost,h] at hv

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Dyadic.Data.forward_site
#print axioms Traffic.V2.Dyadic.Data.farCost_le
#print axioms Traffic.V2.Dyadic.Data.kept_safe
#print axioms Traffic.V2.Dyadic.Data.farCost_mean
