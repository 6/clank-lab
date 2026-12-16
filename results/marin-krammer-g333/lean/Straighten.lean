import Sharp

/- Straighten the cubed half-turn without hitting
   either fixed point or the diagonal. -/
namespace Marin.Paths
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

def blendSq (s : I) (z : ℂ) := (1-(s.val : ℂ))*z^2 + s.val
def wing (s : I) (z : ℂ) := 125 + 75*z + (15+z)*blendSq s z

lemma blend_le (s : I) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖blendSq s z‖ ≤ 1 := by
  have h : ‖1-(s.val : ℂ)‖ = 1-s.val := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s.2.2)]
  apply (norm_add_le _ _).trans
  rw [norm_mul,h,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg s.2.1]
  nlinarith [mul_le_mul_of_nonneg_left (show ‖z‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg z) hz)
    (sub_nonneg.mpr s.2.2)]

lemma wing_far (s : I) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≠ wing s z ∧ 1 ≠ wing s z := by
  have bound : ‖wing s z - 125‖ ≤ 91 := by
    rw [wing,add_assoc,add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h := norm_add_le (15 : ℂ) z
    norm_num at h ⊢
    linarith [mul_le_of_le_one_right (norm_nonneg ((15:ℂ)+z)) (blend_le s hz)]
  constructor <;> intro e <;> rw [← e] at bound <;> norm_num at bound

lemma wing_ne (s : I) {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : z ≠ 0) :
    wing s (-z) ≠ wing s z := by
  have e : wing s (-z) - wing s z = -2*z*(75+blendSq s z) := by
    unfold wing blendSq
    ring
  rw [← sub_ne_zero,e]
  refine mul_ne_zero (mul_ne_zero (by norm_num) hn) ?_
  intro bad
  have := blend_le s hz
  rw [show blendSq s z = -75 by linear_combination bad] at this
  norm_num at this

def pairAt (s : I) (z : ℂ) : ℂ × V := (0,1,wing s (-z),wing s z)
lemma pair_ok (s : I) {z : ℂ} (hz : ‖z‖ = 1) :
    fourDistinct (pairAt s z) := by
  have a := wing_far s hz.le
  have b := wing_far s (show ‖-z‖ ≤ 1 by rw [norm_neg,hz])
  exact ⟨zero_ne_one,b.1,a.1,b.2,a.2,wing_ne s hz.le (by intro e; simp [e] at hz)⟩

def before : V := (-1,-5,-1)

lemma initial_pair (z : ℂ) : pairAt 0 z = cubes (normal before z) := by
  ext <;> simp [pairAt,wing,blendSq,cubes,normal,before] <;> ring

lemma final_pair (z : ℂ) : pairAt 1 z = (0,1,140-76*z,140+76*z) := by
  ext <;> simp [pairAt,wing,blendSq] <;> ring

lemma endpoints (s : I) (z : ℂ) (hz : z^2 = 1) : pairAt s z = pairAt 0 z := by
  simp [pairAt,wing,blendSq,hz]

lemma before_good (r : Root) : before ∈ good r := by
  refine ⟨by norm_num [before],fun z hz p hp => ?_⟩
  by_cases e : z = 0
  · subst z
    obtain ⟨i,j⟩ := p
    have impossible (k : Fin 3) (h : -5 + phase r k = 0) : False := by
      have u := phase_cube r k
      rw [show phase r k = 5 by linear_combination h] at u
      norm_num at u
    fin_cases i
    · intro f
      change -5 + -1*(0:ℂ) - phase r j * (-5 - -1*0) = 0 at f
      have h := faithful_phase r (show phase r j = phase r 0 by
        change phase r j = 1
        linear_combination f / 5)
      exact hp (by subst j; rfl)
    all_goals
      intro f
      norm_num [hyperplane,normal,before] at f
      exact impossible _ f
  apply (complement r _).mp _ p
  have a := wing_far 0 hz
  have b := wing_far 0 (show ‖-z‖ ≤ 1 by rw [norm_neg]; exact hz)
  have h : fourDistinct (pairAt 0 z) := ⟨zero_ne_one,b.1,a.1,b.2,a.2,wing_ne 0 hz e⟩
  rw [initial_pair] at h
  simpa [fourDistinct,cubes,Regular] using h.2.2.2

end
end Marin.Paths
