import Flight.Tight
import Flight.Fast

/-! # A high third momentum fixes a unique binary

B is a fixed length coefficient. The lower cutoff for S is
lower * B / V². No assumption on the exterior kinetic energy at
scale V is needed for the upper bound on binary binding. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {H R Q V B : ℝ}

def hardCoeff := 1 / (24 * (d.my hm).μ)

lemma hard_pos : 0 < hardCoeff d hm :=
  one_div_pos.mpr (mul_pos (by norm_num) (d.my hm).μ_pos)

def accelCoeff (m : Fin n → ℝ) := 8 * ∑ j, m j

structure FastThreshold (B : ℝ) : Prop where
  pos : 0 < B
  potential : (∑ j, m j)^2 ≤ 2 * hardCoeff d hm * B
  binary : m d.i * m d.j < hardCoeff d hm * B
  convex : 2 * accelCoeff m * (2*(d.my hm).μ)^2 ≤ B
  impulse : (d.my hm).μ * accelCoeff m * (2*(1+(6:ℝ)^2)*Real.pi) * (2*(d.my hm).μ) < B/2

lemma threshold_exists : ∃ B : ℝ, FastThreshold d hm B := by
  have hp := hard_pos d hm
  let k := (d.my hm).μ
  let X := k * accelCoeff m * (2*(1+(6:ℝ)^2)*Real.pi) * (2*k)
  obtain ⟨B,h⟩ := exists_gt (max (max 0 ((∑ j, m j)^2 / (2*hardCoeff d hm)))
    (max (m d.i * m d.j / hardCoeff d hm) (max (2 * accelCoeff m * (2*k)^2) (2*X))))
  simp only [max_lt_iff] at h
  refine ⟨B,h.1.1,((div_lt_iff₀' (by positivity)).mp h.1.2).le,
    (div_lt_iff₀' hp).mp h.2.1,h.2.2.1.le,?_⟩
  change X < B/2
  linarith [h.2.2.2]

def StrictPair (q : Config (Fin n)) : Prop :=
  ‖d.x q‖ < ‖q d.k-q d.i‖ ∧ ‖d.x q‖ < ‖q d.k-q d.j‖

lemma fast_binding (hα : α = 1) (hV : 0 < V) (hB : FastThreshold d hm B)
    (he : H ≤ hardCoeff d hm * V^2) (hD : B/V^2 ≤ Q/2)
    (hc : d.Closest q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2)
    (hu : d.OuterBound hm u R) (ht : |totalEnergy m q u| ≤ H)
    (hr : d.lower hm * (B/V^2) ≤ d.S hm q) (hp : V/2 ≤ ‖d.p hm u‖) :
    d.e hm q u ≤ -(hardCoeff d hm * V^2) := by
  have h₀ := hB.pos
  have h₁ := (d.my hm).μ_pos
  have h₃ := (le_div_iff₀' (d.lower_pos hm)).mpr hr
  have h := (binding_bounds d hm hα (by positivity)
    (closest_offpair hm hc hs hx (by positivity) hD h₃) hu ht).2
  have hk : 3*(hardCoeff d hm * V^2) ≤ ‖d.p hm u‖^2/(2*(d.my hm).μ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hp 2) (by positivity))
    unfold hardCoeff
    exact le_of_eq (by field_simp; ring)
  have hc' : (∑ j, m j)^2 / (2*(B/V^2)) ≤ hardCoeff d hm * V^2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hB.potential.trans_eq (by field_simp)
  linarith

lemma fast_unique (hα : α = 1) (hV : 0 < V) (hB : FastThreshold d hm B)
    (hf : Function.Injective q) (hc : d.Closest q)
    (hr : d.lower hm * (B/V^2) ≤ d.S hm q)
    (he : d.e hm q u ≤ -(hardCoeff d hm * V^2)) :
    StrictPair d q ∧ B/V^2 ≤ ‖d.y hm q‖ := by
  have hp := hard_pos d hm
  have hx : ‖d.x q‖ < B/V^2 := by
    refine (hard_pair d hm hα hf hV hp he).1.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact (mul_lt_mul_of_pos_right hB.binary (by positivity : 0 < V^2)).trans_eq (by ring)
  have hd := (le_div_iff₀' (d.lower_pos hm)).mpr hr
  obtain ⟨hi,hj⟩ := d.closest_separation hm hc
  refine ⟨⟨hx.trans_le (hd.trans hi),hx.trans_le (hd.trans hj)⟩,?_⟩
  by_contra! hh
  have hy : ‖d.y hm q‖ ≤ 2 * max ‖d.x q‖ ‖d.y hm q‖ := by
    linarith [le_max_right ‖d.x q‖ ‖d.y hm q‖,norm_nonneg (d.y hm q)]
  exact (mul_lt_mul_of_pos_left (max_lt hx hh) (d.lower_pos hm)).not_ge
    (hr.trans (d.S_le hm (le_max_left _ _) hy))

end SixSeven.Flight
