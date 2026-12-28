import BlockClock
import OwnCost

/-! At a fixed speed use a common finite set of keys for all sites.
Each (site, level, key) determines at most one offset. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Function
variable (d : Data) (j : ℕ)

def keyAt (e : Keys.Label d.g.m) (u : ℕ) : ℤ :=
  (u : ℤ) - d.clip + d.position j e

def stamps : Finset ℤ :=
  (d.labels ×ˢ d.P.S).image (fun p => d.keyAt j p.1 p.2)

def keyMass (e : Keys.Label d.g.m) (z : ℤ) : ℝ :=
  ∑ u ∈ d.P.S with d.keyAt j e u = z, d.P.μ u * d.C.χ u

def eventWeight (i : Fin d.g.m) (z : ℤ) (l : ℕ) :=
  l * d.C.τ * d.keyMass j (i,l) z

theorem keyMass_nn (e : Keys.Label d.g.m) (z : ℤ) :
    0 ≤ d.keyMass j e z :=
  sum_nonneg fun u hu => mul_nonneg (d.P.prob u (mem_filter.mp hu).1) (d.weight u).1

theorem mass_at (e : Keys.Label d.g.m) {u : ℕ} (hu : u ∈ d.P.S) :
    d.keyMass j e (d.keyAt j e u) = d.P.μ u * d.C.χ u := by
  have he : d.P.S.filter (fun v => d.keyAt j e v = d.keyAt j e u) = {u} := by
    ext v
    rw [mem_filter, mem_singleton]
    constructor
    · intro hv
      have h := hv.2
      unfold keyAt at h
      omega
    rintro rfl
    exact ⟨hu,rfl⟩
  rw [keyMass, he, sum_singleton]

theorem keyMass_avg {e : Keys.Label d.g.m} (he : e ∈ d.labels) (F : ℤ → ℝ) :
    d.P.avg (fun u => d.C.χ u * F (d.keyAt j e u)) =
      ∑ z ∈ d.stamps j, d.keyMass j e z * F z := by
  have hm : ∀ u ∈ d.P.S, d.keyAt j e u ∈ d.stamps j :=
    fun u hu => mem_image.mpr ⟨(e,u),mem_product.mpr ⟨he,hu⟩,rfl⟩
  refine Eq.trans (sum_fiberwise_of_maps_to hm
    (fun u => d.P.μ u * (d.C.χ u * F (d.keyAt j e u)))).symm ?_
  refine sum_congr rfl fun z _ => ?_
  rw [keyMass, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.mp hu).2, mul_assoc]

variable {d}

theorem keyAt_time (j : ℕ) (u : ℕ) (e : Keys.Label d.g.m) (x : Fin d.g.m → ℕ) :
    d.timeAt j (d.keyAt j e u) e.1 = y d.C (update x e.1 u) e := by
  have he : d.keyAt j e u = d.stamp j (update x e.1 u) e := by
    simp [stamp, keyAt]
  rw [timeAt, he, stamp_eq, keyTime, add_sub_cancel_right]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.keyMass_nn
#print axioms Traffic.V2.Dyadic.Data.mass_at
#print axioms Traffic.V2.Dyadic.Data.keyMass_avg
