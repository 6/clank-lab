import Flight.Selection
import Flight.Torque
import Common.Position

/-! # Bounds at contact and on the incoming ordinary leg

Outside the isolated triple every body is a singleton for the guard. The
third body of a closest labeling is also a singleton, while either the
pair center or its two members have the ordinary speed bound. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {K v : ℝ}

lemma center_cap (b : PairMass) {x y : Space} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖b.center x y‖ ≤ R := by
  apply le_of_mul_le_mul_left _ b.total_pos
  rw [← Real.norm_of_nonneg b.total_pos.le,← norm_smul,b.momentum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg b.ha.le,Real.norm_of_nonneg b.hb.le,
    Real.norm_of_nonneg b.total_pos.le, PairMass.total,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx b.ha.le) (mul_le_mul_of_nonneg_left hy b.hb.le)

lemma outer_of_norm (d : Triple n) {R : ℝ} (h : ‖q‖ ≤ R) : d.OuterBound hm q R := by
  have he (i) := (norm_le_pi_norm q i).trans h
  exact ⟨center_cap _ (center_cap _ (he d.i) (he d.j)) (he d.k),fun i _ => he i⟩

lemma ordinary_distances (d : Triple n) (hc : d.Closest q)
    (hv : 0 < v) (hl : len v ≤ qScale n v / 2) (hh : d.lower hm * len v ≤ h n v)
    (hs : d.S hm q ≤ 2*s n v) (hd : h n v ≤ d.S hm q)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v / 2))
    (hQ : d.Qge hm q (qScale n v)) :
    (∀ i, d.Outside i → ∀ j, i ≠ j → len v ≤ ‖q j-q i‖) ∧
    (∀ j, d.k ≠ j → len v ≤ ‖q j-q d.k‖) ∧
    (len v ≤ ‖d.x q‖ → (∀ j, d.i ≠ j → len v ≤ ‖q j-q d.i‖) ∧
      (∀ j, d.j ≠ j → len v ≤ ‖q j-q d.j‖)) := by
  have ho (i) (hi : d.Outside i) (j) (hij : i ≠ j) : len v ≤ ‖q j-q i‖ := by
    by_cases hj : d.Outside j
    · linarith [hQ.2 j i hj hi hij.symm,len_pos hv]
    rw [norm_sub_rev]
    exact hl.trans (outer_distance d hm hQ (half_separated d hm he hs le_rfl j hj) hi)
  have inside (l) (h : ¬d.Outside l) : l = d.i ∨ l = d.j ∨ l = d.k := by
    unfold Triple.Outside at h
    tauto
  have hk (j) (hj : d.k ≠ j) : len v ≤ ‖q j-q d.k‖ := by
    rw [norm_sub_rev]
    by_cases hout : d.Outside j
    · exact ho j hout _ hj.symm
    have h := (le_div_iff₀' (d.lower_pos hm)).mpr (hh.trans hd)
    rcases inside j hout with rfl|rfl|rfl
    · exact h.trans (d.closest_separation hm hc).1
    · exact h.trans (d.closest_separation hm hc).2
    exact (hj rfl).elim
  refine ⟨ho,hk,fun hx => ⟨?_,?_⟩⟩
  · intro j hj
    by_cases hout : d.Outside j
    · rw [norm_sub_rev]; exact ho j hout _ hj.symm
    rcases inside j hout with rfl|rfl|rfl
    · exact (hj rfl).elim
    · exact hx
    exact hx.trans hc.1
  intro j hj
  by_cases hout : d.Outside j
  · rw [norm_sub_rev]; exact ho j hout _ hj.symm
  rcases inside j hout with rfl|rfl|rfl
  · rw [norm_sub_rev]; exact hx
  · exact (hj rfl).elim
  exact hx.trans hc.2

def Singles (v K : ℝ) (q u : Config (Fin n)) : Prop :=
  ∀ i, (∀ j, i ≠ j → len v ≤ ‖q j-q i‖) → ‖u i‖ ≤ K*v

def Pairs (v K : ℝ) (q u : Config (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ‖q j-q i‖ < 42 * len v →
    ‖(massesAt hm i j).center (u i) (u j)‖ ≤ K*v ∧
    |binding hm q u i j| ≤ K*v^2 ∧ ‖relP hm i j u‖^2 * ‖q j-q i‖ ≤ K

lemma relative_cap (b : PairMass) {x y : Space} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖b.μ • (y-x)‖ ≤ 2*b.μ*R := by
  rw [norm_smul,Real.norm_of_nonneg b.μ_pos.le]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hy hx))
    b.μ_pos.le).trans_eq (by ring)

lemma pair_spin_control (hα : α = 1) (d : Triple n) (hv : 1 ≤ v) (hK : 1 ≤ K)
    (hp : Pairs hm v K q u) (hd : d.S hm q = h n v)
    (hs : len v ≤ ‖d.x q‖ → ‖u d.i‖ ≤ K*v ∧ ‖u d.j‖ ≤ K*v) :
    ‖d.x q‖ * ‖d.px hm u‖ ≤ (K + 2 * d.upper hm * (d.mx hm).μ * K) * lam n v := by
  have hv' := zero_lt_one.trans_le hv
  have hk := zero_lt_one.trans_le hK
  have hu := upper_pos hm d
  have hμ := (d.mx hm).μ_pos
  have hLam := lt_of_lt_of_le (inv_pos.mpr hv') (inverse_le_lam n hv)
  rcases lt_or_ge ‖d.x q‖ (len v) with hx|hx
  · have hb : ‖d.px hm u‖^2 * ‖d.x q‖ ≤ K := (hp _ _ d.hij
      (hx.trans_le (by linarith [len_pos hv']))).2.2
    have he := mul_le_mul hb (hx.le.trans_eq (len_newton hα hv')) (norm_nonneg _) hk.le
    have h₂ : ‖d.x q‖ * ‖d.px hm u‖ ≤ K*v⁻¹ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,inv_pow]
      rw [one_div] at he
      linarith [mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith)
        (show 0 ≤ (v^2)⁻¹ by positivity)]
    exact h₂.trans (mul_le_mul (by exact le_add_of_nonneg_right (by positivity))
      (inverse_le_lam n hv) (by positivity) (by positivity))
  obtain ⟨hi,hj⟩ := hs hx
  have h₁ := d.xy_le hm q
  rw [hd] at h₁
  have h₂ := relative_cap (d.mx hm) hi hj
  have h₃ : ‖d.x q‖ ≤ d.upper hm * h n v := by linarith [norm_nonneg (d.y hm q)]
  refine (mul_le_mul h₃ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₃)).trans ?_
  unfold lam at *
  linarith [mul_pos hk hLam]

end SixSeven.Flight
