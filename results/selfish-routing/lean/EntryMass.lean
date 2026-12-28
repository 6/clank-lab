import PinMass
import Slopes

/-! Compare a uniform pin level with the offsets whose consecutive
rounded keys straddle log (2r). The interval is open on the left. -/

namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real

variable (d : Data) {r : ℝ} {l : ℕ}

/-- Rounding the two keys and then counting lattice points still leaves
at least τ/(8r) of mesh length. -/
private theorem entry_window (hr : 0 < r) (hr1 : r ≤ 1/6)
    (hs : d.C.τ ≤ r/6) (hm : d.C.ν ≤ d.C.τ/100)
    (hl : l ∈ PinMass.levels r d.C.τ) :
    let a := log (2*r) - Band.roundedLog d.C.ν ((l+1 : ℕ)*d.C.τ)
    let b := log (2*r) - Band.roundedLog d.C.ν (l*d.C.τ)
    0 ≤ a ∧ b ≤ 1 ∧ d.C.τ / (8*r) ≤ b - a - d.C.ν := by
  let p := (l : ℝ) * d.C.τ
  let q := ((l+1 : ℕ) : ℝ) * d.C.τ
  have ht := d.sizes.ht
  obtain ⟨hp, hp'⟩ := (PinMass.mem_levels ht hs).mp hl
  change r ≤ p at hp
  change p ≤ 3*r/2 at hp'
  have he : q = p + d.C.τ := by unfold q p; push_cast; ring
  have hq : q ≤ 5*r/3 := by linarith only [he, hp', hs]
  have hq0 : 0 < q := by linarith only [he, hp, hr, ht]
  have hp0 := hr.trans_le hp
  have h2 : 0 < 2*r := by positivity
  have hν := d.sizes.hν
  have hlow := (Band.roundedLog_bounds hν p).1
  have hhigh := (Band.roundedLog_bounds hν q).2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have gap : 1/6 ≤ log (2*r) - log q :=
      le_trans ((le_div_iff₀ h2).mpr (by linarith only [hq])) (Band.log_gap hq0 h2)
    linarith only [gap, hhigh, hm, hs, hr1]
  · have hlog := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne']
    linarith only [hlow, log_le_log hr hp, hlog]
  · have gap : d.C.τ / (2*r) ≤ log q - log p := by
      refine le_trans ?_ (Band.log_gap hp0 hq0)
      rw [show q - p = d.C.τ by linarith only [he]]
      exact div_le_div_of_nonneg_left ht.le hq0 (by linarith only [hq, hr])
    have hscale : d.C.τ ≤ d.C.τ / (2*r) :=
      (le_div_iff₀ h2).mpr (mul_le_of_le_one_right ht.le (by linarith only [hr1]))
    rw [show d.C.τ / (8*r) = d.C.τ / (2*r) / 4 by ring]
    linarith only [gap, hscale, ht, hm, (Band.roundedLog_bounds hν p).2,
      (Band.roundedLog_bounds hν q).1]

/-- Every offset in the entry band is in the unit interval and is cold,
even without a support membership assumption. -/
theorem entry_bounds (hr : 0 < r) (hr1 : r ≤ 1/6)
    (hs : d.C.τ ≤ r/6) (hm : d.C.ν ≤ d.C.τ/100)
    (hl : l ∈ PinMass.levels r d.C.τ) {u : ℕ}
    (hu : d.C.X u + Band.roundedLog d.C.ν (l*d.C.τ) ≤ log (2*r) ∧
      log (2*r) < d.C.X u + Band.roundedLog d.C.ν ((l+1 : ℕ)*d.C.τ)) :
    0 ≤ d.C.X u ∧ d.C.X u ≤ 1 ∧ ¬d.hot u := by
  obtain ⟨ha,hb,_⟩ := d.entry_window hr hr1 hs hm hl
  have hx := ha.trans (sub_lt_iff_lt_add.mpr hu.2).le
  refine ⟨hx, (le_sub_iff_add_le.mpr hu.1).trans hb, not_lt.mpr (le_trans ?_ hx)⟩
  change log (1 - 2*d.δ) - log (1 - d.δ) ≤ 0
  exact sub_nonpos.mpr (log_le_log (by linarith [d.hs]) (by linarith [d.hd]))

/-- Counting floors loses at most one step. The clipping hypothesis puts
every atom counted here strictly inside the support. -/
theorem interval_mass (hκ : 1/d.δ^2 ≤ d.κ) (hc : 1 < d.clip*d.C.ν)
    (hc' : 1 - log r < d.clip*d.C.ν)
    {a b : ℝ} (ha : -d.δ/4 ≤ a) (hb : b ≤ 1 - log r) (hab : a ≤ b) :
    (b - a - d.C.ν) * PinMass.c d.δ r ≤
      ∑ u ∈ d.P.S, if a < d.C.X u ∧ d.C.X u ≤ b then d.P.μ u else 0 := by
  have hν := d.sizes.hν
  have hmesh : d.C.ν ≤ 1 :=
    d.sizes.mesh.trans (by change d.δ^2 ≤ 1; nlinarith [d.hd, d.hs])
  let A := a + d.clip*d.C.ν
  let B := b + d.clip*d.C.ν
  have hA : 0 ≤ A := by unfold A; linarith only [ha, d.hs, hc]
  have hB : 0 ≤ B := by unfold B; linarith only [ha, d.hs, hc, hab]
  let i := ⌊A / d.C.ν⌋₊
  let j := ⌊B / d.C.ν⌋₊
  let S := Ioc i j
  have hcard : b - a - d.C.ν ≤ (S.card : ℝ) * d.C.ν := by
    have hi : (i : ℝ) * d.C.ν ≤ A :=
      (le_div_iff₀ hν).mp (Nat.floor_le (div_nonneg hA hν.le))
    have hj : B < ((j : ℝ) + 1) * d.C.ν :=
      (div_lt_iff₀ hν).mp (Nat.lt_floor_add_one _)
    have h : j ≤ i + S.card := by rw [show S = Ioc i j from rfl, Nat.card_Ioc]; omega
    have h' : (j : ℝ) ≤ i + (S.card : ℝ) := by exact_mod_cast h
    unfold A at hi
    unfold B at hj
    linarith only [hi, hj, mul_le_mul_of_nonneg_right h' hν.le]
  have atoms (u : ℕ) (hu : u ∈ S) :
      u ∈ d.P.S ∧ a < d.C.X u ∧ d.C.X u ≤ b ∧
        d.C.ν * PinMass.c d.δ r ≤ d.P.μ u := by
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hu
    have hlow : A < (u : ℝ) * d.C.ν :=
      (div_lt_iff₀ hν).mp ((Nat.floor_lt (div_nonneg hA hν.le)).mp hi)
    have hhigh : (u : ℝ) * d.C.ν ≤ B :=
      (le_div_iff₀ hν).mp ((Nat.le_floor_iff (div_nonneg hB hν.le)).mp hj)
    unfold A at hlow
    unfold B at hhigh
    have hx : a < d.C.X u ∧ d.C.X u ≤ b := by
      change a < ((u : ℝ) - d.clip) * d.C.ν ∧ ((u : ℝ) - d.clip) * d.C.ν ≤ b
      rw [sub_mul]
      constructor <;> linarith only [hlow, hhigh]
    have hu0 : 0 < u := by omega
    have hu2 : u < 2*d.clip := by
      have ht : (u : ℝ) < 2*d.clip := by
        apply (mul_lt_mul_iff_left₀ hν).mp
        linarith only [hhigh, hc', hb]
      exact_mod_cast ht
    refine ⟨mem_range.mpr (by omega : u < 2*d.clip+1), hx.1, hx.2, ?_⟩
    exact PinMass.right_mass_lower (r := r) d.hd d.hκ hν hκ hmesh hu0 hu2
      (ha.trans hx.1.le) (hx.2.trans hb)
  rw [← sum_filter]
  let T := d.P.S.filter fun u => a < d.C.X u ∧ d.C.X u ≤ b
  have hsub : S ⊆ T := by
    intro u hu
    obtain ⟨hs,hl,hh,_⟩ := atoms u hu
    exact mem_filter.mpr ⟨hs,hl,hh⟩
  calc
    _ ≤ ((S.card : ℝ) * d.C.ν) * PinMass.c d.δ r :=
      mul_le_mul_of_nonneg_right hcard (PinMass.c_pos d.hd r).le
    _ = ∑ _u ∈ S, d.C.ν * PinMass.c d.δ r := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ u ∈ S, d.P.μ u := sum_le_sum fun u hu => (atoms u hu).2.2.2
    _ ≤ ∑ u ∈ T, d.P.μ u :=
      sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => d.P.prob u (mem_filter.mp hu).1

/-- Uniform level mass is controlled by the probability of entering
at that level, with comparison constant depending only on δ. -/
theorem entry_mass (hr : 0 < r) (hr1 : r ≤ 1/6)
    (hs : d.C.τ ≤ r/6) (hm : d.C.ν ≤ d.C.τ/100)
    (hκ : 1/d.δ^2 ≤ d.κ) (hc : 2 < d.clip*d.C.ν)
    (hl : l ∈ PinMass.levels r d.C.τ) :
    (PinMass.natLaw d.sizes.ht hs).μ l ≤
      24 / PinMass.c d.δ 1 * (∑ u ∈ d.P.S,
        if d.C.X u + Band.roundedLog d.C.ν (l*d.C.τ) ≤ log (2*r) ∧
          log (2*r) < d.C.X u + Band.roundedLog d.C.ν ((l+1 : ℕ)*d.C.τ)
        then d.P.μ u else 0) := by
  obtain ⟨ha,hb,hw⟩ := d.entry_window hr hr1 hs hm hl
  have ht := d.sizes.ht
  have hν := d.sizes.hν
  have hpos : 0 < d.C.τ / (8*r) := by positivity
  have h := d.interval_mass (r := 1) hκ (by linarith) (by rw [log_one]; linarith)
    (b := log (2*r) - Band.roundedLog d.C.ν (l*d.C.τ))
    (le_trans (by linarith [d.hd]) ha) (by rw [log_one,sub_zero]; exact hb)
    (by linarith only [hw, hpos, hν])
  have hp := PinMass.c_pos d.hd 1
  have hmass := (mul_le_mul_of_nonneg_right hw hp.le).trans h
  refine (PinMass.nat_weight_le ht hs l).trans ?_
  calc
    _ = 24 / PinMass.c d.δ 1 * (d.C.τ / (8*r) * PinMass.c d.δ 1) := by
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hmass.trans (sum_le_sum fun u _ => ?_)
      simp only [sub_lt_iff_lt_add, le_sub_iff_add_le, and_comm, le_refl]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.entry_bounds
#print axioms Traffic.V2.Dyadic.Data.entry_mass
#print axioms Traffic.V2.Dyadic.Data.interval_mass
