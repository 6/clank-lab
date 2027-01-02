import Flight.Ordinary
import Flight.Fast
import Common.Geometry

/-! # The actual acceleration of the third particle relative to the pair

Cancel the internal binary force before estimating the center acceleration.
The binary speed never enters the resulting fast-arc criterion. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Config (Fin n)} {Q : ℝ}

def minusPair (m : Fin n → ℝ) (j : Fin n) := if j = d.i ∨ j = d.j then 0 else m j

omit hm in
lemma pair_split (m : Fin n → ℝ) (q : Config (Fin n)) (l : Fin n) :
    force m q l = m d.i • grav (q d.i - q l) + m d.j • grav (q d.j - q l) +
        force (minusPair d m) q l := by
  have e (j : Fin n) : m j • grav (q j-q l) =
      (if j = d.i then m j • grav (q j-q l) else 0) +
      (if j = d.j then m j • grav (q j-q l) else 0) + minusPair d m j • grav (q j-q l) := by
    by_cases hi : j = d.i
    · subst j; simp [minusPair,d.hij]
    by_cases hj : j = d.j <;> simp [minusPair,hi,hj,d.hij.symm]
  unfold force field
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => e j)

lemma binary_accel (q : Config (Fin n)) :
    d.g hm (force m q) = d.g hm (force (minusPair d m) q) := by
  unfold Triple.g
  rw [pair_split d m q d.i,pair_split d m q d.j,sub_self, sub_self, grav_zero,
    smul_zero,zero_add,smul_zero,add_zero]
  exact (d.mx hm).center_acceleration (minusPair d m) _ _ q

include hm in
lemma remaining_bound (hα : α = 1) (hp : 0 < Q) (l : Fin n)
    (h : ∀ j, j ≠ d.i → j ≠ d.j → Q ≤ ‖q j-q l‖) :
    ‖force (minusPair d m) q l‖ ≤ (∑ j, m j) * (Q^2)⁻¹ := by
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold minusPair
  split
  · rw [zero_smul,norm_zero]; exact mul_nonneg (hm j).le (by positivity)
  next hn =>
    have hs := source_bound (hm j).le hp (h j (not_or.mp hn).1 (not_or.mp hn).2)
    rwa [hα,one_mul,one_add_one_eq_two,Real.rpow_neg hp.le,Real.rpow_two] at hs

lemma y_accel (hα : α = 1) (hp : 0 < Q)
    (h : ∀ j, j ≠ d.i → j ≠ d.j → Q ≤ ‖q j - q d.i‖ ∧ Q ≤ ‖q j - q d.j‖)
    (hk : ∀ j, j ≠ d.k → Q ≤ ‖q j-q d.k‖) :
    ‖d.y hm (force m q)‖ ≤ 2 * (∑ j, m j) * (Q^2)⁻¹ := by
  rw [Triple.y,binary_accel, mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (force_bound hm hα hp hk)
    (center_cap (d.mx hm) (remaining_bound d hm hα hp _ fun j hi hj => (h j hi hj).1)
      (remaining_bound d hm hα hp _ fun j hi hj => (h j hi hj).2)))

lemma closest_accel (hα : α = 1) (hp : 0 < ‖d.y hm q‖) (hc : d.Closest q)
    (hs : d.Qge hm q Q) (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2) :
    ‖d.y hm (force m q)‖ * ‖d.y hm q‖^2 ≤ 8 * ∑ j, m j := by
  have h₁ : ‖d.g hm q - q d.i‖ ≤ ‖d.x q‖ := by
    simpa [Triple.g,Triple.x,PairMass.center] using (d.mx hm).left_norm (q d.j - q d.i)
  have h₂ : ‖d.g hm q - q d.j‖ ≤ ‖d.x q‖ := by
    unfold Triple.g
    rw [PairMass.right_center]
    simpa [Triple.x] using (d.mx hm).right_norm (q d.j - q d.i)
  have hl (l) (h : ‖d.g hm q - q l‖ ≤ ‖d.x q‖) (hh : ‖d.x q‖ ≤ ‖q d.k - q l‖) :
      ‖d.y hm q‖/2 ≤ ‖q d.k-q l‖ := by
    rw [Triple.y]
    rw [norm_sub_rev] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub (q d.k) (q l) (d.g hm q)]
  have hi := hl _ h₁ hc.1
  have hj := hl _ h₂ hc.2
  have hk : ‖d.y hm q‖ ≤ Q := by
    rw [Triple.y]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (d.cm hm q) _).trans ?_
    rw [norm_sub_rev (d.cm hm q),Triple.g]
    have hg := center_cap (d.mx hm) (hx d.i (by simp [Triple.Outside])) (hx d.j (by simp [Triple.Outside]))
    rw [← PairMass.center_sub] at hg
    simp only [PairMass.center,sub_self,smul_zero,add_zero] at hg ⊢
    linarith [hx d.k (by simp [Triple.Outside])]
  have ho (l) (hl : ¬d.Outside l) (j) (hj : d.Outside j) :
      ‖d.y hm q‖/2 ≤ ‖q j-q l‖ :=
    (by gcongr : ‖d.y hm q‖/2 ≤ Q/2).trans (outer_distance d hm hs (hx l hl) hj)
  refine (mul_le_mul_of_nonneg_right (y_accel d hm hα (half_pos hp) ?_ ?_) (sq_nonneg _)).trans_eq ?_
  · intro j h₁ h₂
    by_cases h₃ : j = d.k
    · subst j; exact ⟨hi,hj⟩
    exact ⟨ho _ (by simp [Triple.Outside]) _ ⟨h₁,h₂,h₃⟩,ho _ (by simp [Triple.Outside]) _ ⟨h₁,h₂,h₃⟩⟩
  · intro j h₃
    by_cases h₁ : j = d.i
    · subst j; rwa [norm_sub_rev]
    by_cases h₂ : j = d.j
    · subst j; rwa [norm_sub_rev]
    exact ho _ (by simp [Triple.Outside]) _ ⟨h₁,h₂,h₃⟩
  · field_simp; ring

theorem fast_arc {x u : ℝ → Config (Fin n)} {I : Set ℝ} {w : ℝ}
    (hα : α = 1) (hr : Regular m x u I) (hw : 0 < w)
    (hc : ∀ t ∈ I, d.Closest (x t)) (hs : ∀ t ∈ I, d.Qge hm (x t) Q)
    (hx : ∀ t ∈ I, ∀ i, ¬d.Outside i → ‖x t i-d.cm hm (x t)‖ ≤ Q/2)
    (hf : ∀ t ∈ I, w ≤ ‖d.y hm (u t)‖)
    (hl : ∀ t ∈ I, 16 * ∑ j, m j ≤ ‖d.y hm (x t)‖ * w^2) :
    FastArc (fun t => d.y hm (x t)) (fun t => d.y hm (u t))
      (fun t => d.y hm (force m (x t))) (8 * ∑ j, m j) w I := by
  have hM : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) ⟨d.i,Finset.mem_univ _⟩
  refine ⟨by positivity,hw,fun _ ht => y_deriv d hm hr ht,?_,hf,?_,fun t ht => by linarith [hl t ht]⟩
  · intro t ht
    have h := hasDerivAt_pi.mp (hr.velocity t ht)
    exact (h d.k).fun_sub ((d.mx hm).center_deriv (h d.i) (h d.j))
  intro t ht
  apply closest_accel d hm hα _ (hc t ht) (hs t ht) (hx t ht)
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (hl t ht)) (sq_nonneg _)

end SixSeven.Flight
