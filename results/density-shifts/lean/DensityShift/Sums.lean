import Mathlib

/-!
# Sums over integer intervals and rectangles
-/

namespace DensityShift

open Finset

lemma sum_split (f : ℤ → ℤ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ x ∈ Ico a c, f x = ∑ x ∈ Ico a b, f x + ∑ x ∈ Ico b c, f x := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

lemma sum_shift (f : ℤ → ℤ) (a b c : ℤ) :
    ∑ x ∈ Ico (a + c) (b + c), f x = ∑ x ∈ Ico a b, f (x + c) := by
  rw [← Finset.map_add_right_Ico, Finset.sum_map]; rfl

lemma sum_periodic {f : ℤ → ℤ} {M : ℤ} (hM : 0 ≤ M) (hf : ∀ x, f (x + M) = f x) (u : ℤ) :
    ∑ x ∈ Ico u (u + M), f x = ∑ x ∈ Ico 0 M, f x := by
  have step : ∀ u, ∑ x ∈ Ico (u + 1) (u + 1 + M), f x = ∑ x ∈ Ico u (u + M), f x := by
    intro u
    have h1 := sum_split f (a := u) (b := u + 1) (c := u + 1 + M) (by omega) (by omega)
    have h2 := sum_split f (a := u) (b := u + M) (c := u + 1 + M) (by omega) (by omega)
    have h3 : ∑ x ∈ Ico u (u + 1), f x = f u := by
      rw [show Ico u (u + 1) = {u} by ext; simp; omega]; simp
    have h4 : ∑ x ∈ Ico (u + M) (u + 1 + M), f x = f u := by
      rw [show Ico (u + M) (u + 1 + M) = {u + M} by ext; simp; omega]; simp [hf]
    omega
  induction u using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step (-(i : ℤ) - 1)]; congr 2 <;> ring

/-- The sum of `p` over `[u,u') × [v,v')`. -/
def rect (p : ℤ → ℤ → ℤ) (u u' v v' : ℤ) : ℤ := ∑ x ∈ Ico u u', ∑ y ∈ Ico v v', p x y

lemma rect_splitX (p : ℤ → ℤ → ℤ) {a b c : ℤ} (v v' : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) :
    rect p a c v v' = rect p a b v v' + rect p b c v v' := sum_split _ h1 h2

lemma rect_splitY (p : ℤ → ℤ → ℤ) {a b c : ℤ} (u u' : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) :
    rect p u u' a c = rect p u u' a b + rect p u u' b c := by
  unfold rect; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => sum_split _ h1 h2

lemma rect_comm (p : ℤ → ℤ → ℤ) (u u' v v' : ℤ) :
    rect p u u' v v' = ∑ y ∈ Ico v v', ∑ x ∈ Ico u u', p x y := Finset.sum_comm

lemma rect_shift (p : ℤ → ℤ → ℤ) (u u' v v' c d : ℤ) :
    rect p (u + c) (u' + c) (v + d) (v' + d) = rect (fun x y => p (x + c) (y + d)) u u' v v' := by
  unfold rect; rw [sum_shift]; exact Finset.sum_congr rfl fun x _ => sum_shift _ _ _ _

lemma rect_add (p q : ℤ → ℤ → ℤ) (u u' v v' : ℤ) :
    rect (fun x y => p x y + q x y) u u' v v' = rect p u u' v v' + rect q u u' v v' := by
  simp [rect, Finset.sum_add_distrib]

lemma rect_sum {ι : Type} [Fintype ι] (p : ι → ℤ → ℤ → ℤ) (u u' v v' : ℤ) :
    rect (fun x y => ∑ i, p i x y) u u' v v' = ∑ i, rect (p i) u u' v v' := by
  unfold rect
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma rect_congr {p q : ℤ → ℤ → ℤ} {u u' v v' : ℤ}
    (h : ∀ x y, u ≤ x → x < u' → v ≤ y → y < v' → p x y = q x y) :
    rect p u u' v v' = rect q u u' v v' := by
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_Ico] at hx hy; exact h x y hx.1 hx.2 hy.1 hy.2

lemma rect_mono {p q : ℤ → ℤ → ℤ} {u u' v v' : ℤ}
    (h : ∀ x y, u ≤ x → x < u' → v ≤ y → y < v' → p x y ≤ q x y) :
    rect p u u' v v' ≤ rect q u u' v v' := by
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  rw [Finset.mem_Ico] at hx hy; exact h x y hx.1 hx.2 hy.1 hy.2

section Periodic

variable {p : ℤ → ℤ → ℤ} {M : ℤ} (hM : 0 ≤ M) (h1 : ∀ x y, p (x + M) y = p x y)
  (h2 : ∀ x y, p x (y + M) = p x y)
include hM h1 h2

omit h2 in
lemma rect_fullX (u v v' : ℤ) :
    rect p u (u + M) v v' = ∑ y ∈ Ico v v', ∑ x ∈ Ico 0 M, p x y := by
  rw [rect_comm]
  exact Finset.sum_congr rfl fun y _ => sum_periodic (f := fun x => p x y) hM (fun x => h1 x y) u

omit h1 in
lemma rect_fullY (u u' v : ℤ) :
    rect p u u' v (v + M) = ∑ x ∈ Ico u u', ∑ y ∈ Ico 0 M, p x y :=
  Finset.sum_congr rfl fun x _ => sum_periodic (f := fun y => p x y) hM (fun y => h2 x y) v

lemma rect_full (u v : ℤ) : rect p u (u + M) v (v + M) = rect p 0 M 0 M := by
  rw [rect_fullX hM h1, sum_periodic (f := fun y => ∑ x ∈ Ico 0 M, p x y) hM
    (fun y => by simp only [h2]), ← rect_comm]

/-- A square of side `M + t`. -/
lemma rect_larger (u v : ℤ) {t : ℤ} (ht : 0 ≤ t) :
    rect p u (u + (M + t)) v (v + (M + t)) = rect p 0 M 0 M
      + ∑ y ∈ Ico v (v + t), ∑ x ∈ Ico 0 M, p x y
      + ∑ x ∈ Ico u (u + t), ∑ y ∈ Ico 0 M, p x y + rect p u (u + t) v (v + t) := by
  have e1 := rect_splitX p (a := u) (b := u + t) (c := u + (M + t)) v (v + (M + t))
    (by omega) (by omega)
  have e2 := rect_splitY p (a := v) (b := v + t) (c := v + (M + t)) u (u + t)
    (by omega) (by omega)
  have e3 := rect_splitY p (a := v) (b := v + t) (c := v + (M + t)) (u + t) (u + (M + t))
    (by omega) (by omega)
  have e4 := rect_fullY hM h2 u (u + t) (v + t)
  have e5 := rect_fullX hM h1 (u + t) v (v + t)
  have e6 := rect_full hM h1 h2 (u + t) (v + t)
  rw [show u + t + M = u + (M + t) by ring] at e5 e6
  rw [show v + t + M = v + (M + t) by ring] at e4 e6
  omega

/-- A square of side `M - t`. -/
lemma rect_smaller (u v : ℤ) {t : ℤ} (ht : 0 ≤ t) (htM : t ≤ M) :
    rect p u (u + (M - t)) v (v + (M - t)) = rect p 0 M 0 M
      - ∑ y ∈ Ico (v - t) v, ∑ x ∈ Ico 0 M, p x y
      - ∑ x ∈ Ico (u - t) u, ∑ y ∈ Ico 0 M, p x y + rect p (u - t) u (v - t) v := by
  have e1 := rect_splitX p (a := u - t) (b := u) (c := u + (M - t)) (v - t) (v + (M - t))
    (by omega) (by omega)
  have e2 := rect_splitY p (a := v - t) (b := v) (c := v + (M - t)) u (u + (M - t))
    (by omega) (by omega)
  have e3 := rect_splitX p (a := u - t) (b := u) (c := u + (M - t)) (v - t) v
    (by omega) (by omega)
  have e4 := rect_fullY hM h2 (u - t) u (v - t)
  have e5 := rect_fullX hM h1 (u - t) (v - t) v
  have e6 := rect_full hM h1 h2 (u - t) (v - t)
  rw [show u - t + M = u + (M - t) by ring] at e5 e6
  rw [show v - t + M = v + (M - t) by ring] at e4 e6
  omega

end Periodic

/-- A sum of terms in `[0,B]`, at most one of which is non-zero, is at most `B`. -/
lemma sum_unique_le {ι : Type} [Fintype ι] {T : ι → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ i, T i ≤ B) (hu : ∀ i j, T i ≠ 0 → T j ≠ 0 → i = j) : ∑ i, T i ≤ B := by
  classical
  by_cases h0 : ∃ i, T i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.sum_eq_single i (fun j _ hj => by
      by_contra hc; exact hj (hu j i hc hi)) (by simp)]
    exact h i
  · push Not at h0; simp [h0, hB]

/-- A set of cells pairwise `m`-separated has at most `(k+1)²` members in a square of side at
most `(k+1)·m`. -/
lemma card_separated {A : Finset (ℤ × ℤ)} {u v m : ℤ} {k : ℕ} (hm : 0 < m)
    (hA : ∀ c ∈ A, u ≤ c.1 ∧ c.1 < u + (k + 1) * m ∧ v ≤ c.2 ∧ c.2 < v + (k + 1) * m)
    (hs : ∀ c ∈ A, ∀ c' ∈ A, |c.1 - c'.1| < m → |c.2 - c'.2| < m → c = c') :
    A.card ≤ (k + 1) ^ 2 := by
  have : A.card ≤ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => (((c.1 - u) / m).toNat, ((c.2 - v) / m).toNat)) ?_ ?_
    · intro c hc
      obtain ⟨h1, h2, h3, h4⟩ := hA c hc
      have a1 := Int.ediv_nonneg (a := c.1 - u) (b := m) (by omega) hm.le
      have a2 := Int.ediv_nonneg (a := c.2 - v) (b := m) (by omega) hm.le
      have a3 := Int.ediv_lt_of_lt_mul (a := c.1 - u) (b := (k : ℤ) + 1) hm (by linarith)
      have a4 := Int.ediv_lt_of_lt_mul (a := c.2 - v) (b := (k : ℤ) + 1) hm (by linarith)
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    · intro c hc c' hc' hcc
      obtain ⟨h1, h2, h3, h4⟩ := hA c hc
      obtain ⟨h1', h2', h3', h4'⟩ := hA c' hc'
      have a1 := Int.ediv_nonneg (a := c.1 - u) (b := m) (by omega) hm.le
      have a2 := Int.ediv_nonneg (a := c.2 - v) (b := m) (by omega) hm.le
      have b1 := Int.ediv_nonneg (a := c'.1 - u) (b := m) (by omega) hm.le
      have b2 := Int.ediv_nonneg (a := c'.2 - v) (b := m) (by omega) hm.le
      simp only [Prod.mk.injEq] at hcc
      have e1 : (c.1 - u) / m = (c'.1 - u) / m := by omega
      have e2 : (c.2 - v) / m = (c'.2 - v) / m := by omega
      have key : ∀ a b : ℤ, a / m = b / m → |a - b| < m := by
        intro a b hab
        have r1 := Int.mul_ediv_add_emod a m
        have r2 := Int.mul_ediv_add_emod b m
        have r3 := Int.emod_nonneg a hm.ne'
        have r4 := Int.emod_nonneg b hm.ne'
        have r5 := Int.emod_lt_of_pos a hm
        have r6 := Int.emod_lt_of_pos b hm
        rw [hab] at r1
        rw [abs_lt]; constructor <;> linarith
      refine hs c hc c' hc' ?_ ?_
      · have := key _ _ e1; simpa using this
      · have := key _ _ e2; simpa using this
  simpa [sq] using this

end DensityShift
