import Flight.ExteriorPair

/-! # One target edge in the two low-dimensional regimes -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    {m : ι → ℝ} {B W U P R θ : ℝ}
local notation "d" => Setting.d

def one (m : ι → ℝ) (i j : ι) (B W P θ U R : ℝ) :=
  {a : FullPhase ι × Space | Frame m B W a.1 ∧ shot i j θ P W U R a}

theorem single_three (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = 4)
    (hk : 4 ≤ d) (hij : i ≠ j) (hb : 0 < B) (ht : θ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W P U R : ℝ, 0 < W → 0 < P → 0 < U → 0 < R →
      volume (one m i j B W P θ U R) ≤
        ENNReal.ofReal (C * P^d * W^9 * R^3 / P^3) := by
  obtain ⟨C,hC,h⟩ := merged_volume (k := 2) hm hc (by omega) hij hb
  have hf := fee_nn θ
  refine ⟨fee θ*C,by positivity,fun W P U R hw hp hu hr => ?_⟩
  refine (charge (i := i) (j := j) (show 3 ≤ d-1 by omega) (by omega)
    hu hp hr ht (h W U hw hu.le) ?_).trans ?_
  · exact fun a h => ⟨⟨h.1.x,h.1.p,h.1.spin,h.1.cap,h.2.2.1⟩,h.2.1⟩
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ fee θ*P^d*(R/U/P)^3*(C*W^9*U^3) := by
      change _ * (_ * W^9 * U^3) ≤ _
      gcongr; exact min_le_right ..
    _ = _ := by field_simp

omit [Fintype ι] [DecidableEq ι] in
lemma shot_raw {a : FullPhase ι × Space} (hs : shot i j θ P W U R a)
    (x y : Space) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |wedge (a.1.1 j-a.1.1 i) (a.1.2 j-a.1.2 i) x y| ≤ (1+2*|θ|)*max R (U*P) := by
  have h := hs.1.2.2 x y hx hy
  rw [wedge_sum] at h
  have hh := unit_wedge (a.1.1 j-a.1.1 i) a.2 x y hx hy
  have hp : ‖a.2‖ ≤ P := hs.1.2.1
  have hu := hs.2.1
  have hn := (norm_nonneg _).trans hu
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num))
    hp (norm_nonneg _) (by positivity)
  have hw := abs_sub (wedge (a.1.1 j-a.1.1 i) (a.1.2 j-a.1.2 i) x y + θ * wedge (a.1.1 j-a.1.1 i) a.2 x y)
    (θ * wedge (a.1.1 j-a.1.1 i) a.2 x y)
  rw [add_sub_cancel_right,abs_mul] at hw
  rw [add_mul,one_mul]
  refine hw.trans (add_le_add (h.trans (le_max_left ..)) ?_)
  have hh' := mul_le_mul_of_nonneg_left (hh.trans ha) (abs_nonneg θ)
  nlinarith only [hh',mul_le_mul_of_nonneg_left (le_max_right R (U*P)) (abs_nonneg θ)]

omit [Setting] in
lemma fourth (hu : 0 < U) (hp : 0 < P) (hr : 0 < R) :
    min 1 (R/U/P)^4 * U * max R (U*P)^3 ≤ R^4/P := by
  rw [div_div]
  rcases le_total R (U*P) with h|h
  · rw [max_eq_right h,min_eq_right ((div_le_iff₀ (by positivity)).mpr (by simpa using h))]
    exact le_of_eq (by field_simp)
  · rw [max_eq_left h,min_eq_left ((le_div_iff₀ (by positivity)).mpr (by simpa using h)),one_pow,one_mul]
    field_simp
    exact h

theorem single_four (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = 5)
    (hk : 7 ≤ d) (hij : i ≠ j) (hb : 0 < B) (ht : θ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W P U R : ℝ, 0 < W → 0 < P → 0 < U → 0 < R →
      volume (one m i j B W P θ U R) ≤
        ENNReal.ofReal (C * P^d * W^13 * R^4 / P) := by
  obtain ⟨C,hC,h⟩ := single_O (k := 3) hm hc (by omega) hij hb
  have hf := fee_nn θ
  refine ⟨fee θ*C*2*(1+2*|θ|)^3,by positivity,fun W P U R hw hp hu hr => ?_⟩
  let D := (1+2*|θ|)*max R (U*P)
  have hd : 0 < D := by unfold D; positivity
  have ha := h W U (2*W) D hw hu (by positivity) hd
  refine (charge (i := i) (j := j) (show 4 ≤ d-1 by omega) (by omega)
    hu hp hr ht ha ?_).trans ?_
  · exact fun _ h => ⟨edge_of_frame h.1 h.2.2.1 (shot_raw h.2),h.2.1⟩
  apply ENNReal.ofReal_le_ofReal
  let A := fee θ*C*2*(1+2*|θ|)^3*P^d*W^13
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * (min 1 (R/U/P)^4 * U * max R (U*P)^3) * min 1 D^(d-(3+1)) := by
      change _ * (C*W^12*(2*W)*U*D^3*_) = _
      unfold A D; ring
    _ ≤ A * (R^4/P) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (fourth hu hp hr) hA)
      (pow_le_one₀ (by positivity) (min_le_left ..)) (by positivity) (by positivity)
    _ = _ := by unfold A; ring

end SixSeven.Flight.Twin
