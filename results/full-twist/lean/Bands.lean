/- Conjugating a spoke by one internal Artin generator, entirely by relations. -/
import Complement
namespace Spokes
noncomputable section
variable {G : Type} [Group G] {s t a b : G}

theorem through (st : Commute s t) (h : s*a = b*s) :
    s * (t*a*t⁻¹) = (t*b*t⁻¹) * s := by
  rw [← mul_assoc, ← mul_assoc, st.eq, mul_assoc t, h]
  simp only [mul_assoc, st.inv_right.eq]

theorem nested (h : s*t*s = t*s*t) (c : Commute t a) :
    Commute s (t*(s*a*s⁻¹)*t⁻¹) := by
  change s * _ = _ * s
  have q : t*s⁻¹*t⁻¹ = s⁻¹*t⁻¹*s := by
    apply inv_injective
    simp only [mul_inv_rev, inv_inv]
    apply mul_left_cancel (a := s)
    apply mul_right_cancel (b := t)
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, mul_inv_cancel_left,
      mul_inv_cancel] using h
  calc
    _ = (s*t*s)*a*s⁻¹*t⁻¹ := by simp only [mul_assoc]
    _ = (t*s*t)*a*s⁻¹*t⁻¹ := by rw [h]
    _ = t*s*a*(t*s⁻¹*t⁻¹) := by rw [mul_assoc (t*s) t a, c.eq]; simp only [mul_assoc]
    _ = _ := by rw [q]; simp only [mul_assoc]

theorem near_bands (h : s*t*s = t*s*t) :
    s * (t*(s*s)*t⁻¹) = (t*t)*s ∧
    s * (t*t) = ((t*t)⁻¹*(t*(s*s)*t⁻¹)*(t*t))*s := by
  have x : s * (t*(s*s)*t⁻¹) = (t*t)*s := by
    calc
      _ = s*t*s*s*t⁻¹ := by simp only [mul_assoc]
      _ = t*(s*t*s)*t⁻¹ := by
        conv => lhs; rw [h]
        simp only [mul_assoc]
      _ = _ := by rw [h]; simp [mul_assoc]
  have y : s * (t*(s*s)*t⁻¹) * (t*t) = t*(s*s)*t⁻¹*(t*t)*s := by
    calc
      _ = (s*t*s)*s*t := by simp [mul_assoc]
      _ = t*s*(t*s*t) := by rw [h]; simp only [mul_assoc]
      _ = _ := by rw [← h]; simp [mul_assoc]
  refine ⟨x, ?_⟩
  rw [x, mul_assoc] at y
  rw [← eq_inv_mul_iff_mul_eq] at y
  simpa only [mul_assoc] using y

variable {g : ℕ → G} {n i k p : ℕ}
theorem Art.right_band (art : Art n g) (hi : 1 ≤ i) (hk : i+1 < k)
    (h : k < p) (hp : p ≤ n) : Commute (g i) (A g k p) := by
  induction p, h using Nat.le_induction with
  | base =>
    rw [A_next]
    have c := art.far hi hk (by omega)
    exact c.mul_right c
  | succ p h ih =>
    rw [A_step _ (show k < p from h)]
    have c := art.far hi (by omega : i+1 < p) (by omega)
    exact (c.mul_right (ih (by omega))).mul_right c.inv_right

theorem Art.below_band (art : Art n g) (hk : 1 ≤ k) (h : k < p) (hp : p < i)
    (hi : i < n) : Commute (g i) (A g k p) := by
  induction p, h using Nat.le_induction with
  | base =>
    rw [A_next]
    have c := (art.far hk hp hi).symm
    exact c.mul_right c
  | succ p h ih =>
    rw [A_step _ (show k < p from h)]
    have c := (art.far (by omega : 1 ≤ p) hp hi).symm
    exact (c.mul_right (ih (by omega))).mul_right c.inv_right

theorem Art.left_band (art : Art n g) (hk : 1 ≤ k) (h : k < i) (hi : i+1 < p)
    (hp : p ≤ n) : Commute (g i) (A g k p) := by
  induction p, hi using Nat.le_induction with
  | base =>
    rw [A_step _ (by omega : k < i+1), A_step _ h]
    exact nested (art.near (by omega : 1 ≤ i) (by omega))
      (art.below_band hk h (by omega) (by omega))
  | succ p hi ih =>
    rw [A_step _ (by omega : k < p)]
    exact through (art.far (by omega) hi (by omega)) (ih (by omega)).eq

theorem Art.adjacent (art : Art n g) (hi : 1 ≤ i) (h : i+1 < p) (hp : p ≤ n) :
    g i * A g i p = A g (i+1) p * g i ∧
    g i * A g (i+1) p = (A g (i+1) p)⁻¹ * A g i p * A g (i+1) p * g i := by
  induction p, h using Nat.le_induction with
  | base =>
    rw [A_next, A_step _ (Nat.lt_succ_self i), A_next]
    exact near_bands (art.near hi (by omega))
  | succ p h ih =>
    rw [A_step _ (by omega : i < p), A_step _ (show i+1 < p from h)]
    have c := art.far hi h (by omega)
    obtain ⟨x,y⟩ := ih (by omega)
    refine ⟨through c x, ?_⟩
    simpa [mul_assoc] using through c y

end
end Spokes
