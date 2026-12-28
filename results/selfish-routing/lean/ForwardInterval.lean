import BlockTime
import ForwardMass

/-! An occupied forward level determines an interval in the
offset law. Its last distance-many atoms form the crossing interval. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule
noncomputable section
variable (d : Data) (x : Fin d.g.m → ℕ) (j : ℕ)
    (a b : Keys.Label d.g.m)

structure Interval (q : ℤ) (l D : ℕ) (p : ℝ) : Prop where
  left : 0 < q - d.width l
  right : q ≤ 2 * (d.clip:ℤ)
  large : (d.g.m:ℤ) < d.width l
  dist : 1 ≤ D
  fits : D ≤ (d.width l).toNat
  short : (D:ℝ)*d.C.ν*p ≤ d.C.τ
  long : ((d.width l).toNat:ℝ)*d.C.ν*p ≤ 2*d.C.τ
  mass : (D:ℝ) * (∑ i ∈ Ico (q.toNat - (d.width l).toNat) q.toNat, d.P.μ i) ≤
    exp 4 * ((d.width l).toNat:ℝ) * ∑ i ∈ Ico (q.toNat - D) q.toNat, d.P.μ i

theorem forward_interval (hf : fineClock d.C) (hi : b.1 < a.1)
    (hl : 0 < a.2) (hlt : a.2 < d.C.L) (hmin : 2*d.C.τ ≤ a.2*d.C.τ*d.δ^2)
    {u : ℕ} {A : ℝ} (hu : (u:ℤ) ∈ Ico (d.tie x j a b-d.width a.2) (d.tie x j a b))
    (hc : |d.C.X u| ≤ A) (hK : A+1 < d.clip * d.C.ν)
    (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1) :
    d.Interval (d.tie x j a b) a.2 (a.1.val - b.1.val) (a.2*d.C.τ) := by
  have hν := d.sizes.hν
  have ht := d.sizes.ht
  have hκ := d.hκ
  have hw := d.width_tiny hf hl hlt hmin
  have hw' := d.width_large hf hl hlt
  obtain ⟨h1,h2⟩ := d.unclipped hu hc hK hw
  have hd : ((a.1.val - b.1.val : ℕ):ℝ) ≤ d.g.m := by exact_mod_cast (by omega :
    a.1.val - b.1.val ≤ d.g.m)
  have he : ((d.width a.2).toNat:ℝ) = d.width a.2 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ d.width a.2 by omega)
  have hfits : a.1.val - b.1.val ≤ (d.width a.2).toNat := by omega
  refine ⟨h1,h2,hw',by omega,hfits,?_,?_,?_⟩
  · rw [mul_comm _ (_ * d.C.τ)]
    apply le_trans _ (d.mesh_level hf hlt.le)
    gcongr
    linarith
  · rw [he,mul_comm _ (_ * d.C.τ)]
    exact d.width_small hf hl hlt
  · apply Offsets.forward_mass_compare d.hd hκ hν (K := d.clip) (by omega) (by omega) hfits
    · rw [he,one_div,inv_mul_le_iff₀ (pow_pos d.hd 2),mul_one]
      exact hw
    · refine le_trans ?_ hk
      rw [mul_assoc d.κ, add_mul, one_mul]
      gcongr

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.forward_interval
