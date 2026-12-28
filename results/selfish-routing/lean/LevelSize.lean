import ClockIndex

/-! One forward interval contains enough atoms to pay for every
distance. The product of its length and the level is at most two
steps. An offset from the compact part keeps the whole interval
away from both clipped bins. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule
noncomputable section
variable (d : Data) {l : ℕ}

theorem width_eq (l : ℕ) :
    (d.width l : ℝ) * d.C.ν = Band.roundedLog d.C.ν (↑(l+1) * d.C.τ) -
      Band.roundedLog d.C.ν (l * d.C.τ) := by
  simp [width, height, Band.roundedLog, sub_mul]

theorem width_large (hf : fineClock d.C) (hl : 0 < l) (hlt : l < d.C.L) :
    (d.g.m:ℤ) < d.width l := by
  have h := Band.roundedLog_separated hl (Nat.lt_succ_self l) hlt
    d.sizes.ht hf.1 hf.2
  rw [← width_eq] at h
  have hm : 0 ≤ (d.g.m:ℝ) := Nat.cast_nonneg _
  have h' : (d.g.m:ℝ) * d.C.ν < (d.width l:ℝ) * d.C.ν :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hf.1.le) h
  exact_mod_cast (mul_lt_mul_iff_left₀ hf.1).mp h'

theorem mesh_level (hf : fineClock d.C) (hl : l ≤ d.C.L) :
    (l*d.C.τ) * (((d.g.m:ℝ)+1) * d.C.ν) ≤ d.C.τ := by
  have ht := d.sizes.ht
  have hν := hf.1
  calc
    _ ≤ (d.C.L*d.C.τ) * ((10*d.g.m+1) * d.C.ν) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) d.g.m]
    _ ≤ _ := by rw [mul_comm]; exact hf.2.le

theorem width_small (hf : fineClock d.C) (hl : 0 < l) (hlt : l < d.C.L) :
    (l*d.C.τ) * ((d.width l:ℝ)*d.C.ν) ≤ 2*d.C.τ := by
  have ht := d.sizes.ht
  have hν := hf.1
  let p := l*d.C.τ
  have hp : 0 < p := by unfold p; positivity
  have hm : p * d.C.ν ≤ d.C.τ := by
    refine le_trans (b := p * (((d.g.m:ℝ)+1)*d.C.ν)) ?_ (d.mesh_level hf hlt.le)
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) d.g.m]
  have hr := (Band.roundedLog_bounds hν (p+d.C.τ)).2
  have hs := (Band.roundedLog_bounds hν p).1
  have he := Band.log_gap (add_pos hp ht) hp
  have hq := (div_le_iff₀ hp).mp he
  rw [d.width_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  change p * (Band.roundedLog d.C.ν (p+d.C.τ) - Band.roundedLog d.C.ν p) ≤ _
  linarith [mul_le_mul_of_nonneg_left hr hp.le, mul_le_mul_of_nonneg_left hs hp.le]

theorem width_tiny (hf : fineClock d.C) (hl : 0 < l) (hlt : l < d.C.L)
    (hmin : 2*d.C.τ ≤ l*d.C.τ*d.δ^2) :
    (d.width l:ℝ)*d.C.ν ≤ d.δ^2 := by
  have ht := d.sizes.ht
  exact (mul_le_mul_iff_right₀ (show 0 < l*d.C.τ by positivity)).mp
    ((d.width_small hf hl hlt).trans hmin)

theorem unclipped {q : ℤ} {u : ℕ} {A : ℝ} (hu : (u:ℤ) ∈ Ico (q-d.width l) q)
    (hc : |d.C.X u| ≤ A) (hK : A + 1 < d.clip * d.C.ν)
    (hw : (d.width l:ℝ)*d.C.ν ≤ d.δ^2) :
    0 < q-d.width l ∧ q ≤ 2 * (d.clip:ℤ) := by
  have hν := d.sizes.hν
  have hd : d.δ^2 ≤ 1 := by nlinarith [d.hd, d.hs]
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
  have h₃ : (q:ℝ) - d.width l ≤ u := by exact_mod_cast h₁
  have h₄ : (u:ℝ) < q := by exact_mod_cast h₂
  change |((u:ℝ)-d.clip) * d.C.ν| ≤ A at hc
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  constructor
  · have h : 0 < ((q:ℝ) - d.width l) * d.C.ν := by
      linarith [mul_lt_mul_of_pos_right h₄ hν]
    exact_mod_cast (mul_pos_iff_of_pos_right hν).mp h
  · have h : (q:ℝ)*d.C.ν ≤ (2*d.clip)*d.C.ν := by
      linarith [mul_le_mul_of_nonneg_right h₃ hν.le]
    exact_mod_cast (mul_le_mul_iff_left₀ hν).mp h

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.width_eq
#print axioms Traffic.V2.Dyadic.Data.width_large
#print axioms Traffic.V2.Dyadic.Data.mesh_level
#print axioms Traffic.V2.Dyadic.Data.width_small
#print axioms Traffic.V2.Dyadic.Data.width_tiny
#print axioms Traffic.V2.Dyadic.Data.unclipped
