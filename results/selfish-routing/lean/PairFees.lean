import ReplayGrid

/-! Prices before the change of measure. The factor of clock mesh
is essential when summing over all stamps. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real
variable (d : Data) (j : ℕ) (i : Fin d.g.m) (z : ℤ) (q : ℕ)

def crossFee := 2 * (d.C.τ * (d.C.ν * (1/d.δ^2)))
def dropFee := d.C.ν * (2 * (1/d.δ^2) * d.C.τ / d.δ^3)
def before := 2 * (d.C.τ * d.keyMass j (i,q+1) z)
def loss := max (d.eventWeight j i z (q+1) - d.eventWeight j i z (q+2)) 0

theorem crossFee_nn : 0 ≤ d.crossFee := by
  have := d.sizes.ht
  have := d.sizes.hν
  unfold crossFee
  positivity

theorem dropFee_nn : 0 ≤ d.dropFee := by
  have := d.sizes.ht
  have := d.sizes.hν
  have := d.hd
  unfold dropFee
  positivity

theorem before_nn : 0 ≤ d.before j i z q :=
  mul_nonneg (by norm_num) (mul_nonneg d.sizes.ht.le (d.keyMass_nn ..))

theorem event_nn : 0 ≤ d.eventWeight j i z q :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) d.sizes.ht.le) (d.keyMass_nn ..)

variable {d i j z q} {a : Scale d} {K J : ℕ} {r : ℝ}

theorem before_mass {v : ℝ} (h : 0 < d.before j i z q * v) :
    d.keyMass j (i,q+1) z ≠ 0 := by
  intro he
  simp [before,he] at h

theorem loss_mass {v : ℝ} (h : 0 < d.loss j i z q * v) :
    d.keyMass j (i,q+1) z ≠ 0 := by
  intro he
  have hz : d.eventWeight j i z (q+1) = 0 := by simp [eventWeight,he]
  have hu : d.eventWeight j i z (q+1) - d.eventWeight j i z (q+2) ≤ 0 :=
    sub_nonpos.mpr (hz.trans_le (d.event_nn ..))
  simp [loss,max_eq_right hu] at h

theorem Scale.Replay.before_le (H : a.Replay K J r) :
    d.before j i z q ≤ d.crossFee :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mass_ceiling H.clip H.cutoff) d.sizes.ht.le) (by norm_num : (0:ℝ) ≤ 2)

theorem Scale.Replay.loss_le (H : a.Replay K J r) (hq : q ∈ Ico 1 d.C.L) :
    d.loss j i z q ≤ d.dropFee :=
  max_le (d.eventWeight_drop j i z (q+1) H.clip H.cutoff H.fine
    (Nat.succ_pos q) (mem_Ico.mp hq).2) d.dropFee_nn

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.before_mass
#print axioms Traffic.V2.Dyadic.Data.loss_mass
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.before_le
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.loss_le
