import Reduction

/-!
Equal increments on single positions of an arbitrary profile.
All payments use the whole grid, even when testing just three positions.
-/

namespace Traffic
namespace Curl
noncomputable section
open Finset

variable {m : ℕ}

/-- A single additive change of slope. -/
def bump (i : Fin m) (τ : ℝ) : Profile m := fun a => if a = i then τ else 0

theorem stamp_bump (p : Profile m) (i : Fin m) (τ : ℝ) (n : ℕ) :
    stamp (p + bump i τ) n = stamp p n + if i.val < n then τ / m else 0 := by
  have h : (∑ a : Fin m, if a.val < n then bump i τ a else 0) =
      if i.val < n then τ else 0 := by
    rw [sum_eq_single i]
    · simp [bump]
    · intro a _ ha
      simp [bump, ha]
    · simp
  simp only [stamp, Pi.add_apply, ite_add_zero, sum_add_distrib]
  rw [h, add_div]
  split <;> simp

theorem pay_bump (Y : Prices m) (p q : Profile m) (i : Fin m) (τ : ℝ) :
    pay Y p q (bump i τ) = τ * (Y.price q i - Y.price p i) := by
  unfold pay
  rw [sum_eq_single i]
  · simp [bump]
  · intro a _ ha
    simp [bump, ha]
  · simp

variable {g : Grid} {Y : Prices g.m} {p q : Profile g.m} {i j k a : Fin g.m} {τ : ℝ}

/-- Serve just the tied site on a road whose label gap never exceeds the delay. -/
theorem tie (ht : Tests g Y) (hp : g.has p) (hq : g.has q) {d : ℝ} (hd : 0 ≤ d)
    (bound : ∀ n : ℕ, stamp q n - stamp p n ≤ d)
    (ha : stamp q a.val - stamp p a.val = d)
    (hb : stamp q (a.val + 1) - stamp p (a.val + 1) = d) :
    Y.price p a ≤ Y.price q a := by
  have hc : compatible p q d (bump a (q a)) := by
    intro b
    by_cases he : b = a
    · subst b
      right
      simp [ha, hb, bump]
    · exact Or.inl ⟨sub_nonpos.mpr (bound _), sub_nonpos.mpr (bound _), by simp [bump, he]⟩
  have hx := ht.2.2.2 p q hp hq d hd ⟨a.val, a.isLt.le, ha.symm⟩ _ hc
  rw [pay_bump] at hx
  have hpos := lt_of_lt_of_le g.pos (g.least _ (hq a))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((le_max_left _ _).trans hx) hpos)

private theorem step_nonneg (hτ : 0 ≤ τ) : 0 ≤ τ / (g.m : ℝ) :=
  div_nonneg hτ (Nat.cast_nonneg _)

/-- On a reverse, zero-delay road all earlier sites tie. -/
theorem reverse_tie (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hτ : 0 ≤ τ) (ha : a < i) :
    Y.price (p + bump i τ) a ≤ Y.price p a := by
  apply tie ht hi hp le_rfl
  · intro n
    rw [stamp_bump, sub_nonpos]
    apply le_add_of_nonneg_right
    split
    · exact step_nonneg (g := g) hτ
    · exact le_rfl
  · simp [stamp_bump, Nat.not_lt.mpr (Nat.le_of_lt ha)]
  · simp [stamp_bump, Nat.not_lt.mpr (Nat.succ_le_of_lt ha)]

/-- At the final delay on the forward road all later sites tie. -/
theorem forward_tie (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hτ : 0 ≤ τ) (ha : i < a) :
    Y.price p a ≤ Y.price (p + bump i τ) a := by
  apply tie ht hp hi (step_nonneg (g := g) hτ)
  · intro n
    rw [stamp_bump, add_sub_cancel_left]
    split
    · exact le_rfl
    · exact step_nonneg (g := g) hτ
  · simp [stamp_bump, show i.val < a.val from ha]
  · simp [stamp_bump, Nat.lt_succ_of_lt ha]

/-- Moving the increment from the earlier to the later site can only raise a
price outside the closed interval between the two sites. -/
theorem compare_tie (ht : Tests g Y) (hi : g.has (p + bump i τ))
    (hj : g.has (p + bump j τ)) (hτ : 0 ≤ τ) (hij : i < j) (ha : a < i ∨ j < a) :
    Y.price (p + bump i τ) a ≤ Y.price (p + bump j τ) a := by
  have hstamp (n : ℕ) (hn : n ≤ i.val ∨ j.val < n) :
      stamp (p + bump j τ) n - stamp (p + bump i τ) n = 0 := by
    rcases hn with h | h
    · simp [stamp_bump, Nat.not_lt.mpr h, Nat.not_lt.mpr (h.trans hij.le)]
    · simp [stamp_bump, h, Nat.lt_trans hij h]
  apply tie ht hi hj le_rfl
  · intro n
    rw [sub_nonpos, stamp_bump, stamp_bump]
    apply add_le_add_right
    by_cases h : j.val < n
    · simp [h, Nat.lt_trans hij h]
    · simp only [h, ↓reduceIte]
      split
      · exact step_nonneg (g := g) hτ
      · exact le_rfl
  · exact hstamp _ (ha.imp (fun h => h.le) id)
  · exact hstamp _ (ha.imp Nat.succ_le_of_lt Nat.lt_succ_of_lt)

section Algebra
variable (Z : Prices m) (x : Profile m) (u v : Fin m) (t : ℝ)

/-- Unscaled forward difference on profiles. -/
def delta (u : Fin m) (t : ℝ) (f : Profile m → ℝ) (x : Profile m) : ℝ :=
  f (x + bump u t) - f x

/-- Payment at the original weights, including every coordinate. -/
def T (Z : Prices m) (x : Profile m) (u : Fin m) (t : ℝ) : ℝ :=
  pay Z x (x + bump u t) x

theorem T_sum :
    T Z x u t = ∑ l, x l * (Z.price (x + bump u t) l - Z.price x l) := rfl

def A (Z : Prices m) (x : Profile m) (u v : Fin m) (t : ℝ) : ℝ :=
  T Z x u t - T Z x v t

/-- D_uv is the change of price v from raising u, starting with v already raised. -/
def D (Z : Prices m) (x : Profile m) (u v : Fin m) (t : ℝ) : ℝ :=
  delta u t (fun y => Z.price y v) (x + bump v t)

theorem pay_raise (y z : Profile m) :
    pay Z y z (x + bump u t) =
      pay Z y z x + t * (Z.price z u - Z.price y u) := by
  rw [← pay_bump]
  simp only [pay, Pi.add_apply, add_mul, sum_add_distrib]

theorem pay_chain (y z weights : Profile m) :
    pay Z x y weights + pay Z y z weights = pay Z x z weights := by
  unfold pay
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [← mul_add]
  congr 1
  linarith

/-- The two paths around a square have identical fixed-weight contributions. -/
theorem square :
    delta v t (fun y => T Z y u t) x - delta u t (fun y => T Z y v t) x =
      t * D Z x u v t - t * D Z x v u t := by
  unfold delta T D
  simp only [delta, pay_raise, add_right_comm x (bump u t) (bump v t)]
  have hv := pay_chain Z x (x + bump v t) (x + bump v t + bump u t) x
  have hu := pay_chain Z x (x + bump u t) (x + bump v t + bump u t) x
  linarith only [hv, hu]

end Algebra

/-- Inside the interval the two increments have opposite signs. -/
theorem compare_middle (ht : Tests g Y) (hp : g.has p)
    (hi : g.has (p + bump i τ)) (hj : g.has (p + bump j τ))
    (hτ : 0 ≤ τ) (hia : i < a) (haj : a < j) :
    delta j τ (fun x => Y.price x a) p ≤ 0 ∧
    0 ≤ delta i τ (fun x => Y.price x a) p :=
  ⟨sub_nonpos.mpr (reverse_tie ht hp hj hτ haj),
   sub_nonneg.mpr (forward_tie ht hp hi hτ hia)⟩

/-- The left hand side of triangle (1), with the two differences at j retained. -/
def curl (Z : Prices m) (x : Profile m) (i j k : Fin m) (t : ℝ) : ℝ :=
  (delta j t (fun y => A Z y i j t) x - delta k t (fun y => A Z y i j t) x) -
  (delta i t (fun y => A Z y j k t) x - delta j t (fun y => A Z y j k t) x)

/-- The identity uses no tests or order assumptions. -/
theorem triangle_identity (Z : Prices m) (x : Profile m) (i j k : Fin m) (t : ℝ) :
    curl Z x i j k t =
      t * (D Z x k i t - D Z x j i t) +
      t * (D Z x i j t - D Z x k j t) +
      t * (D Z x j k t - D Z x i k t) := by
  have hij := square Z x i j t
  have hjk := square Z x j k t
  have hik := square Z x i k t
  unfold curl A
  unfold delta at hij hjk hik ⊢
  simp only [mul_sub]
  linarith only [hij, hjk, hik]

/-- No additional grid assumption for a combined bump at different positions. -/
theorem has_pair (hi : g.has (p + bump i τ)) (hj : g.has (p + bump j τ))
    (hne : i ≠ j) : g.has (p + bump i τ + bump j τ) := by
  intro l
  by_cases hl : l = j
  · subst l
    simpa [bump, Ne.symm hne] using hj j
  · simpa [bump, hl] using hi l

/-- Signed middle increments and the two outside comparisons used in (1). -/
theorem triangle_signs (ht : Tests g Y) (hτ : 0 ≤ τ) (hij : i < j) (hjk : j < k)
    (hi : g.has (p + bump i τ)) (hj : g.has (p + bump j τ))
    (hk : g.has (p + bump k τ)) :
    D Y p j i τ ≤ D Y p k i τ ∧
    0 ≤ D Y p i j τ ∧ D Y p k j τ ≤ 0 ∧
    D Y p i k τ ≤ D Y p j k τ := by
  have hik := hij.trans hjk
  have hmid := compare_middle ht hj (has_pair hj hi hij.ne.symm) (has_pair hj hk hjk.ne)
    hτ hij hjk
  refine ⟨?_, hmid.2, hmid.1, ?_⟩
  · exact sub_le_sub (compare_tie ht (has_pair hi hj hij.ne) (has_pair hi hk hik.ne)
      hτ hjk (.inl hij)) le_rfl
  · exact sub_le_sub (compare_tie ht (has_pair hk hi hik.ne.symm) (has_pair hk hj hjk.ne.symm)
      hτ hij (.inr hjk)) le_rfl

/-- Three-block comparison (1) for equal unit widths. Single-bump grid
membership suffices. No restriction on the other coordinates or on memory. -/
theorem triangle (ht : Tests g Y) (hτ : 0 ≤ τ) (hij : i < j) (hjk : j < k)
    (hi : g.has (p + bump i τ)) (hj : g.has (p + bump j τ))
    (hk : g.has (p + bump k τ)) :
    curl Y p i j k τ =
      τ * (D Y p k i τ - D Y p j i τ) +
      τ * (D Y p i j τ - D Y p k j τ) +
      τ * (D Y p j k τ - D Y p i k τ) ∧
    τ * (D Y p i j τ - D Y p k j τ) ≤ curl Y p i j k τ ∧
    0 ≤ τ * (D Y p i j τ - D Y p k j τ) := by
  obtain ⟨hl, hp, hn, hr⟩ := triangle_signs ht hτ hij hjk hi hj hk
  refine ⟨triangle_identity _ _ _ _ _ _, ?_, mul_nonneg hτ (sub_nonneg.mpr (hn.trans hp))⟩
  rw [triangle_identity]
  exact (le_add_of_nonneg_left (mul_nonneg hτ (sub_nonneg.mpr hl))).trans
    (le_add_of_nonneg_right (mul_nonneg hτ (sub_nonneg.mpr hr)))

end
end Curl
end Traffic

#print axioms Traffic.Curl.tie
#print axioms Traffic.Curl.reverse_tie
#print axioms Traffic.Curl.forward_tie
#print axioms Traffic.Curl.compare_tie
#print axioms Traffic.Curl.compare_middle
#print axioms Traffic.Curl.square
#print axioms Traffic.Curl.triangle_identity
#print axioms Traffic.Curl.triangle_signs
#print axioms Traffic.Curl.triangle
