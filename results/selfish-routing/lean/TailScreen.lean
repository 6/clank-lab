import Distant
import Ramp

/-! The two tail tests give a deterministic offset range and a finite
bound on the screen loss. The parameter t is free throughout. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule

variable (d : Data) {K J : ℕ} {t : ℝ}

def outer (v : ℕ) : Prop :=
  d.C.X v < h d.C - log (d.T.U / (2 : ℝ)) ∨ 20 * log (DyadLaw.n d.N) < d.C.X v

def central (v : ℕ) : Prop := 0 ≤ d.C.X v ∧ d.C.X v ≤ d.δ / 4

/-- The stronger lower threshold before weakening to the full grid cap. -/
theorem outer_bounds {v : ℕ} (hv : ¬d.outer v) :
    h d.C - log (d.T.U / (2 : ℝ)) ≤ d.C.X v ∧
    d.C.X v ≤ 20 * log (DyadLaw.n d.N) :=
  ⟨le_of_not_gt fun e => hv (.inl e), le_of_not_gt fun e => hv (.inr e)⟩

theorem tail_half {v : ℕ} (hv : ¬d.outer v) :
    exp (h d.C - d.C.X v) ≤ d.T.U / (2 : ℝ) := by
  have hu : (0 : ℝ) < d.T.U := by exact_mod_cast d.T.unit
  rw [← Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < d.T.U / 2)]
  linarith [(d.outer_bounds hv).1]

/-- A coordinate passing the outer test stays below half the grid cap
at every row, provided the prefix also starts below that cap. -/
theorem row_half (hU : 16 ≤ d.T.U) (B : Stage) (x : Fin d.g.m → ℕ)
    (hz : B.z ≤ d.T.U / (2 : ℝ)) {j : ℕ} (hj : j ≤ (path d.C B x).count)
    (i : Fin d.g.m) (hi : ¬d.outer (x i)) :
    (path d.C B x).row j i ≤ d.T.U / (2 : ℝ) := by
  have hu : (16 : ℝ) ≤ d.T.U := by exact_mod_cast hU
  have hτ : d.C.τ ≤ 1 / 4 := d.limits.2.1
  exact row_cutoff d.C B x d.sizes hj i hz (by linarith) (d.outer_bounds hi).1

private theorem ramp_safe (hN : 1 ≤ d.N) (hU : 16 ≤ d.T.U) {v : ℕ}
    (hv : 0 < Ramp.χ d.δ (d.C.X v)) : ¬d.outer v ∧ ¬d.hot v := by
  have hd := d.hd
  have hs := d.hs
  obtain ⟨hl, hr⟩ := Ramp.χ_support hd hv
  have ha : 0 < 1 - 2 * d.δ := by linarith
  have hb : 0 < 1 - d.δ := by linarith
  have hg := Band.log_gap ha hb
  have hg' : d.δ ≤ (1 - d.δ - (1 - 2 * d.δ)) / (1 - d.δ) :=
    (le_div_iff₀ hb).mpr (by nlinarith [sq_nonneg d.δ])
  have hhot : h d.C - log d.b ≤ d.C.X v := by
    change log (1 - 2 * d.δ) - log (1 - d.δ) ≤ d.C.X v
    linarith [show 0 < d.δ ^ 3 by positivity]
  refine ⟨?_, not_lt.mpr hhot⟩
  have hu : (16 : ℝ) ≤ d.T.U := by exact_mod_cast hU
  have hb' : d.b ≤ d.T.U / (2 : ℝ) := by unfold b; linarith
  have hn : 2 ≤ DyadLaw.n d.N := by
    change 2 ^ 1 ≤ (2 : ℕ) ^ (2 * d.N)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn' := log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ DyadLaw.n d.N by exact_mod_cast hn)
  have htwo := Band.log_gap zero_lt_one (by norm_num : (0 : ℝ) < 2)
  rw [log_one] at htwo
  rintro (e | e)
  · linarith [log_le_log (show 0 < d.b from hb) hb']
  · linarith

theorem offsetRange (hN : 1 ≤ d.N) (hU : 16 ≤ d.T.U)
    (hw : d.screen = Windows.screen d.g.m K d.M J d.outer d.hot d.central)
    (hχ : d.χ = fun v => Ramp.χ d.δ (d.C.X v)) :
    d.OffsetRange (1 + log d.T.U + 20 * log (DyadLaw.n d.N)) := by
  constructor
  · intro v hv
    rw [hw] at hv
    obtain ⟨hl, hr⟩ := d.outer_bounds hv
    have hu : (16 : ℝ) ≤ d.T.U := by exact_mod_cast hU
    have hu' := log_le_log (by linarith : (0 : ℝ) < d.T.U / 2)
      (show (d.T.U : ℝ) / 2 ≤ d.T.U by linarith)
    have hx : h d.C - log d.T.U ≤ d.C.X v := by linarith
    have hh : -1 ≤ h d.C := by
      change -1 ≤ log (1 - 2 * d.δ)
      have hh' := log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
        (show 1 / 2 ≤ 1 - 2 * d.δ by linarith [d.hs])
      rw [log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), log_one] at hh'
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hn := log_nonneg (show (1 : ℝ) ≤ DyadLaw.n d.N by exact_mod_cast DyadLaw.n_pos d.N)
    have hlog := log_nonneg (show (1 : ℝ) ≤ d.T.U by linarith)
    exact ⟨hx, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro v hv
    rw [hw]
    rw [hχ] at hv
    exact d.ramp_safe hN hU hv

/-- All terms are explicit in the parameters of the finite draw. -/
def screenBound (K J : ℕ) (t : ℝ) : ℝ :=
  d.g.m * (exp (-d.κ * log d.T.U * 3 / 4) + exp (-20 * log (DyadLaw.n d.N))) +
    ((d.g.m : ℝ) + 1) *
      ((1 + (t - 1) * exp (-d.κ * d.δ * 3 / 4)) ^ K / t ^ (J + 1) +
        (1 - Offsets.anchorBound d.δ / 2) ^ d.M / (1/2) ^ 5)

theorem screen_bound (hU : 16 ≤ d.T.U)
    (hw : d.screen = Windows.screen d.g.m K d.M J d.outer d.hot d.central)
    (ht : 1 ≤ t) (hr : 1 / d.δ ^ 2 ≤ d.κ) (hc : 0 < d.clip) :
    d.screen.bound d.P t ≤ d.screenBound K J t := by
  have ho : d.P.chance d.outer ≤
      exp (-d.κ * log d.T.U * 3 / 4) + exp (-20 * log (DyadLaw.n d.N)) := by
    refine (d.P.either (fun v => d.C.X v < h d.C - log (d.T.U / (2 : ℝ)))
      (fun v => 20 * log (DyadLaw.n d.N) < d.C.X v)).trans (add_le_add ?_ ?_)
    · exact Offsets.chance_low d.hd d.hκ d.sizes.hν d.hs d.sizes.mesh
        (show (16 : ℝ) ≤ d.T.U by exact_mod_cast hU)
    · exact Offsets.chance_high d.hd d.hκ d.sizes.hν d.hs
        (show (1 : ℝ) ≤ DyadLaw.n d.N by exact_mod_cast DyadLaw.n_pos d.N)
  have hx : d.P.chance d.hot ≤ exp (-d.κ * d.δ * 3 / 4) :=
    Offsets.chance_exception d.hd d.hκ d.sizes.hν d.hs d.sizes.mesh
  have ha : Offsets.anchorBound d.δ ≤ d.P.chance d.central :=
    Offsets.chance_anchor d.hd d.hκ d.sizes.hν hc hr
  have hu : d.P.chance d.central ≤ 1 := by
    refine le_trans (b := d.P.avg (fun _ => 1)) ?_ (d.P.const 1).le
    apply d.P.mono
    intro v _
    unfold Law.flag
    split <;> simp
  rw [hw]
  refine (Windows.bound d.g.m K d.M J d.outer d.hot d.central d.P ht).trans ?_
  unfold screenBound
  have ht' := sub_nonneg.mpr ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  refine add_le_add (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg ht' (d.P.chance_nn _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ht')) K) (by positivity)
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) d.M) (by norm_num)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.outer_bounds
#print axioms Traffic.V2.Dyadic.Data.tail_half
#print axioms Traffic.V2.Dyadic.Data.row_half
#print axioms Traffic.V2.Dyadic.Data.offsetRange
#print axioms Traffic.V2.Dyadic.Data.screen_bound
