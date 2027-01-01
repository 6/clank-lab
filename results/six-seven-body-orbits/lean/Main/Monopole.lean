import Common.Jacobi

/-! The energy comparison for the slab only needs an inverse-length
error. A direct bound suffices when all other pairs are separated and
the collapsed state has no short nonzero distances. -/
noncomputable section
namespace SixSeven.Triple
open NBody

variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) [Setting]

def Pair (l b : Fin n) : Prop := (l = t.i ∧ b = t.j) ∨ (l = t.j ∧ b = t.i)

def Apart (q : Config (Fin n)) (R : ℝ) : Prop :=
  ∀ l b, l ≠ b → ¬ t.Pair l b → R ≤ ‖q b - q l‖

def WeakSeparation (q : Config (Fin n)) (R : ℝ) : Prop :=
  ∀ l b, q b = q l ∨ R ≤ ‖q b - q l‖

def remainder (q : Config (Fin n)) (l b : Fin n) : ℝ :=
  if l = t.i ∧ b = t.j then 0 else
    if l = t.j ∧ b = t.i then 0 else m l * m b * newton (q b - q l)

lemma remainder_sum (q : Config (Fin n)) :
    (∑ l, ∑ b, t.remainder (m := m) q l b) / 2 =
      potential m q - m t.i*m t.j*newton (t.x q) := by
  have he (l b : Fin n) : t.remainder (m := m) q l b =
      m l * m b * newton (q b - q l) -
      (if l = t.i then if b = t.j then m t.i*m t.j*newton (t.x q) else 0 else 0) -
      (if l = t.j then if b = t.i then m t.i*m t.j*newton (t.x q) else 0 else 0) := by
    by_cases h : l = t.i ∧ b = t.j
    · obtain ⟨rfl,rfl⟩ := h
      simp [remainder,t.hij,x]
    by_cases h' : l = t.j ∧ b = t.i
    · obtain ⟨rfl,rfl⟩ := h'
      simp [remainder,t.hij,t.hij.symm,x,newton,norm_sub_rev (q t.i) (q t.j),mul_comm]
    simp only [remainder, ite_eq_right h, ite_eq_right h']
    rw [← ite_and, ← ite_and, ite_eq_right h, ite_eq_right h', sub_zero, sub_zero]
  simp only [he, Finset.sum_sub_distrib, potential]
  simp
  ring

lemma newton_bound (hα : α = 1) {R : ℝ} (hR : 0 < R) {x : Space}
    (h : x = 0 ∨ R ≤ ‖x‖) : |newton x| ≤ 1/R := by
  rcases h with h|h
  · rw [h,newton_zero,abs_zero]; positivity
  rw [newton, hα, Real.rpow_neg_one, abs_neg, abs_of_pos (inv_pos.mpr (hR.trans_le h)),
    one_div]
  exact (inv_anti₀ hR h)

include hm

lemma remainder_bound (hα : α = 1) {R : ℝ} (hR : 0 < R) {q : Config (Fin n)}
    (h : ∀ l b, ¬ t.Pair l b → q b = q l ∨ R ≤ ‖q b - q l‖) (l b : Fin n) :
    |t.remainder (m := m) q l b| ≤ m l * m b * (1/R) := by
  have hl := hm l
  have hb := hm b
  unfold remainder
  split
  · rw [abs_zero]; positivity
  split
  · rw [abs_zero]; positivity
  rw [abs_mul, abs_of_pos (mul_pos hl hb)]
  exact mul_le_mul_of_nonneg_left (newton_bound hα hR
    ((h l b (by unfold Pair; tauto)).imp_left sub_eq_zero.mpr)) (by positivity)

lemma potential_bound (hα : α = 1) {R : ℝ} (hR : 0 < R) {q : Config (Fin n)}
    (h : ∀ l b, ¬ t.Pair l b → q b = q l ∨ R ≤ ‖q b - q l‖) :
    |potential m q - m t.i*m t.j*newton (t.x q)| ≤ (∑ l, m l)^2 / (2*R) := by
  rw [← t.remainder_sum, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (∑ l, ∑ b, m l * m b * (1/R)) / 2 = (∑ l, m l)^2 / (2*R) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [← he]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  exact Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ => t.remainder_bound hm hα hR h l b)

lemma Hstar_bound (hα : α = 1) {R : ℝ} (hR : 0 < R) {q : Config (Fin n)}
    (h : t.Apart q R) (hc : WeakSeparation (t.collapse hm q) R) (u : Config (Fin n)) :
    |t.Hstar hm q u - t.e hm q u - ‖t.p hm u‖^2 / (2*(t.my hm).μ)| ≤
      (∑ l, m l)^2 / R := by
  have h₁ := t.potential_bound hm hα hR (q := q) fun l b hp => by
    by_cases he : l = b
    · exact Or.inl (by rw [he])
    · exact Or.inr (h l b he hp)
  have h₂ := t.potential_bound hm hα hR (q := t.collapse hm q) fun l b _ => hc l b
  have hx : t.x (t.collapse hm q) = 0 := by simp [x,collapse]
  rw [hx,newton_zero,mul_zero,sub_zero] at h₂
  have he : t.Hstar hm q u - t.e hm q u - ‖t.p hm u‖^2 / (2*(t.my hm).μ) =
      potential m q - m t.i*m t.j*newton (t.x q) - potential m (t.collapse hm q) := by
    rw [p,canonical_norm,Hstar,totalEnergy,totalEnergy,e,binding,PairMass.energy]
    have hk := t.kinetic_eq hm u
    dsimp only [Ssq,x,mx,massesAt] at hk ⊢
    linarith
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end SixSeven.Triple
