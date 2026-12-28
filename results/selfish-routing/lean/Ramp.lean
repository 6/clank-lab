import Band
import Offsets

/-! Signed loss for a post-step level on the rounded logarithmic clock. -/
namespace Traffic.V2.Ramp
noncomputable section
open Real

variable {δ ν τ p x y γ κ m A t : ℝ}

def χ (δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x + δ / 4 - δ ^ 3) / δ ^ 3) ((δ / 4 - x) / (δ / 8))))

theorem χ_nonneg (δ x : ℝ) : 0 ≤ χ δ x := le_max_left _ _

theorem χ_le_one (δ x : ℝ) : χ δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem χ_core (hd : 0 < δ) (hl : -δ / 4 + 2 * δ ^ 3 ≤ x) (hr : x ≤ δ / 8) :
    χ δ x = 1 := by
  apply le_antisymm (χ_le_one _ _)
  apply le_max_of_le_right
  refine le_min le_rfl (le_min ?_ ?_)
  · rw [le_div_iff₀ (by positivity : 0 < δ ^ 3)]
    linarith
  · rw [le_div_iff₀ (by positivity : 0 < δ / 8)]
    linarith

theorem χ_support (hd : 0 < δ) (hx : 0 < χ δ x) :
    -δ / 4 + δ ^ 3 < x ∧ x < δ / 4 := by
  unfold χ at hx
  have h := (lt_min_iff.mp (lt_max_iff.mp hx |>.resolve_left (lt_irrefl _))).2
  obtain ⟨hl, hr⟩ := lt_min_iff.mp h
  rw [lt_div_iff₀ (by positivity : 0 < δ ^ 3)] at hl
  rw [lt_div_iff₀ (by positivity : 0 < δ / 8)] at hr
  constructor <;> linarith

private theorem min_step {a b c d s : ℝ} (ha : a ≤ c + s) (hb : b ≤ d + s) :
    min a b ≤ min c d + s := by
  rcases le_total c d with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans ha
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hb

/-- Only the increasing flank can contribute a positive difference. -/
theorem χ_sub_le (hd : 0 < δ) (hyx : y ≤ x) :
    χ δ x - χ δ y ≤ (x - y) / δ ^ 3 := by
  have hs : 0 ≤ (x - y) / δ ^ 3 := div_nonneg (sub_nonneg.mpr hyx) (by positivity)
  rw [sub_le_iff_le_add, add_comm]
  refine max_le (add_nonneg (χ_nonneg _ _) hs) ?_
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  refine min_step (le_add_of_nonneg_right hs) (min_step ?_ ?_)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact (div_le_div_of_nonneg_right (sub_le_sub_left hyx _) (by positivity)).trans
      (le_add_of_nonneg_right hs)

def X (ν t p : ℝ) := t - Band.roundedLog ν p

theorem X_step (hν : 0 < ν) (hp : 0 < p) (ht : 0 ≤ τ) (t : ℝ) :
    X ν t (p + τ) ≤ X ν t p :=
  sub_le_sub_left (Band.roundedLog_mono hν hp (add_pos_of_pos_of_nonneg hp ht)
    (le_add_of_nonneg_right ht)) _

theorem X_gap (hν : 0 < ν) (hp : 0 < p) (ht : 0 ≤ τ) (hmesh : ν * p ≤ τ) (t : ℝ) :
    p * (X ν t p - X ν t (p + τ)) ≤ 2 * τ := by
  have hq := add_pos_of_pos_of_nonneg hp ht
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne', add_div, div_self hp.ne'] at hl
  have h : X ν t p - X ν t (p + τ) ≤ τ / p + ν := by
    unfold X
    linarith [(Band.roundedLog_bounds hν p).1, (Band.roundedLog_bounds hν (p + τ)).2]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  linarith

/-- The argument p is the level *after* the increment, i.e. q + τ. -/
def w (δ ν A t p : ℝ) : ℝ :=
  p * A * exp ((1 / δ ^ 2) * (-δ / 4 - X ν t p)) * χ δ (X ν t p)

theorem w_nonneg (hp : 0 ≤ p) (hA : 0 ≤ A) (δ ν t : ℝ) : 0 ≤ w δ ν A t p :=
  mul_nonneg (mul_nonneg (mul_nonneg hp hA) (exp_pos _).le) (χ_nonneg _ _)

/-- Signed drop for the mesh. No upper cutoff on t or on p is needed
when the mesh error times the current level is at most one step. -/
theorem w_drop (hd : 0 < δ) (hν : 0 < ν) (hp : 0 < p) (ht : 0 ≤ τ)
    (hmesh : ν * p ≤ τ) (hA : 0 ≤ A) (ha : A ≤ 1 / δ ^ 2) (t : ℝ) :
    w δ ν A t p - w δ ν A t (p + τ) ≤ 2 * (1 / δ ^ 2) * τ / δ ^ 3 := by
  by_cases hx : 0 < χ δ (X ν t p)
  · have hyx := X_step hν hp ht t
    have hm : -δ / 4 ≤ X ν t p :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ δ ^ 3)).trans (χ_support hd hx).1.le
    let B (q : ℝ) := q * A * exp ((1 / δ ^ 2) * (-δ / 4 - X ν t q))
    have hb : 0 ≤ B p := mul_nonneg (mul_nonneg hp.le hA) (exp_pos _).le
    have hb' : B p ≤ B (p + τ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) hA)
        _ (exp_pos _).le (by positivity)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hyx _) (by positivity))
    have hcap : B p ≤ p * (1 / δ ^ 2) := by
      refine (mul_le_of_le_one_right (mul_nonneg hp.le hA) (exp_le_one_iff.mpr ?_)).trans
        (mul_le_mul_of_nonneg_left ha hp.le)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hm)
    calc
      _ ≤ B p * χ δ (X ν t p) - B p * χ δ (X ν t (p + τ)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hb' (χ_nonneg _ _)) _
      _ = B p * (χ δ (X ν t p) - χ δ (X ν t (p + τ))) := (mul_sub _ _ _).symm
      _ ≤ p * (1 / δ ^ 2) * ((X ν t p - X ν t (p + τ)) / δ ^ 3) :=
        (mul_le_mul_of_nonneg_left (χ_sub_le hd hyx) hb).trans
          (mul_le_mul_of_nonneg_right hcap (div_nonneg (sub_nonneg.mpr hyx) (by positivity)))
      _ = (1 / δ ^ 2) * (p * (X ν t p - X ν t (p + τ))) / δ ^ 3 := by ring
      _ ≤ (1 / δ ^ 2) * (2 * τ) / δ ^ 3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (X_gap hν hp ht hmesh t) (by positivity)) (by positivity)
      _ = _ := by ring
  · have hz : w δ ν A t p = 0 := by
      rw [w, le_antisymm (not_lt.mp hx) (χ_nonneg _ _), mul_zero]
    rw [hz]
    exact (sub_nonpos.mpr (w_nonneg (add_nonneg hp.le ht) hA δ ν t)).trans (by positivity)

theorem w_drop_of_le_one (hd : 0 < δ) (hν : 0 < ν) (hnt : ν ≤ τ) (htp : τ ≤ p)
    (hp : p ≤ 1) (hA : 0 ≤ A) (ha : A ≤ 1 / δ ^ 2) (t : ℝ) :
    w δ ν A t p - w δ ν A t (p + τ) ≤ 2 * (1 / δ ^ 2) * τ / δ ^ 3 :=
  w_drop hd hν (hν.trans_le (hnt.trans htp)) (hν.le.trans hnt)
    ((mul_le_of_le_one_right hν.le hp).trans hnt) hA ha t

/-- The right-hand density averaged over a single mesh interval starting at the mode. -/
def amplitude (γ κ ν : ℝ) : ℝ :=
  κ / (γ + κ) * (1 - exp (-γ * ν)) / ν

theorem amplitude_bounds (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) :
    0 ≤ amplitude γ κ ν ∧ amplitude γ κ ν ≤ γ := by
  have he : 0 ≤ 1 - exp (-γ * ν) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hν.le))
  have hf : κ / (γ + κ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold amplitude
  refine ⟨div_nonneg (mul_nonneg (by positivity) he) hν.le, (div_le_iff₀ hν).mpr ?_⟩
  refine (mul_le_of_le_one_left he hf).trans ?_
  linarith [add_one_le_exp (-γ * ν)]

theorem mass_eq {K i : ℕ} (hν : 0 < ν) (hi : 0 < i) (hi' : i < 2 * K)
    (hm : m ≤ Offsets.point ν K i) :
    Offsets.mass γ κ m ν K i =
      ν * amplitude γ κ ν * exp (γ * (m - Offsets.point ν K i)) := by
  rw [Offsets.mass_eq hi hi', Offsets.cdf_right (hm.trans (le_add_of_nonneg_right hν.le)),
    Offsets.cdf_right hm, show γ * (m - (Offsets.point ν K i + ν)) =
      γ * (m - Offsets.point ν K i) + -γ * ν by ring, exp_add, amplitude]
  field_simp
  ring

end
end Traffic.V2.Ramp

#print axioms Traffic.V2.Ramp.χ_nonneg
#print axioms Traffic.V2.Ramp.χ_le_one
#print axioms Traffic.V2.Ramp.χ_core
#print axioms Traffic.V2.Ramp.χ_support
#print axioms Traffic.V2.Ramp.χ_sub_le
#print axioms Traffic.V2.Ramp.X_step
#print axioms Traffic.V2.Ramp.X_gap
#print axioms Traffic.V2.Ramp.w_nonneg
#print axioms Traffic.V2.Ramp.w_drop
#print axioms Traffic.V2.Ramp.w_drop_of_le_one
#print axioms Traffic.V2.Ramp.amplitude_bounds
#print axioms Traffic.V2.Ramp.mass_eq
