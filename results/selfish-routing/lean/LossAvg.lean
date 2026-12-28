import Line
import BoxPrice
import Resample

/-! Average the line estimates on eligible levels. The line extends through
level L for the final difference, but only its left endpoints are charged. -/
namespace Traffic.V2.LossAvg
noncomputable section
open Finset LevelWeights

variable {s : Params} {I J : Law ℕ} {C P : ℝ}
    {g : Grid} {Y : Prices g.m} {i j : Fin g.m}

private def first (s : Params) : ℕ := ⌈s.ξ / 2 / s.τ⌉₊
private def len (s : Params) : ℕ := s.L - first s

private theorem first_le (s : Params) (a : ℕ) :
    first s ≤ a ↔ s.ξ / 2 ≤ s.p a :=
  Nat.ceil_le.trans (div_le_iff₀ s.ht)

private theorem first_pos (s : Params) : 1 ≤ first s := by
  by_contra! h
  have hl := (first_le s 0).mp (by omega)
  simp only [Params.p, Nat.cast_zero, zero_mul] at hl
  linarith only [hl, s.hx]

private theorem finish (s : Params) : first s + len s = s.L := by
  apply Nat.add_sub_of_le
  apply (first_le s s.L).mpr
  rw [Params.p, s.cap_eq]
  linarith only [s.hx, s.xc, s.cu]

private theorem level {k : ℕ} (hk : k ≤ len s) :
    1 ≤ first s + k ∧ first s + k ≤ s.L ∧ s.ξ / 2 ≤ s.p (first s + k) :=
  ⟨(first_pos s).trans (Nat.le_add_right _ _),
    (Nat.add_le_add_left hk _).trans_eq (finish s),
    (first_le s _).mp (Nat.le_add_right _ _)⟩

private theorem before_end {k : ℕ} (hk : k < len s) : first s + k < s.L :=
  (Nat.add_lt_add_left hk (first s)).trans_eq (finish s)

private def atom (s : Params) (I : Law ℕ) (k : ℕ) :=
  I.μ (first s + k) * Law.flag (s.Paid (first s + k))

private theorem shift (hI : Box s I) (f : ℕ → ℝ) :
    I.avg (fun a => Law.flag (s.Paid a) * f a) =
      ∑ k ∈ range (len s), atom s I k * f (first s + k) := by
  let F (a : ℕ) := I.μ a * (Law.flag (s.Paid a) * f a)
  have hL : F s.L = 0 := by
    have hoff : ¬s.Paid s.L := fun h => by have := (s.interior h).2; omega
    simp only [F, Law.no hoff, zero_mul, mul_zero]
  have hlow : ∑ a ∈ range (first s), F a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    have hoff : ¬s.Paid a := fun h =>
      (mem_range.mp ha).not_ge ((first_le s a).mpr h.1)
    simp only [F, Law.no hoff, zero_mul, mul_zero]
  have hsplit := sum_range_add F (first s) (len s)
  rw [finish, hlow, zero_add] at hsplit
  rw [Law.avg, hI.box]
  change ∑ a ∈ range (s.L + 1), F a = _
  rw [sum_range_succ, hL, add_zero, hsplit]
  exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private theorem atom_mass (hI : Box s I) : ∑ k ∈ range (len s), atom s I k ≤ 1 := by
  have h := shift hI (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  refine (I.mono (g := fun _ => 1) fun a _ => ?_).trans_eq (I.const 1)
  unfold Law.flag
  split <;> simp

private theorem atom_bounds (hI : Box s I) (hC : 0 ≤ C)
    (hμ : ∀ a, s.Paid a → I.μ a ≤ C * s.τ) (k : ℕ) (_hk : k < len s) :
    0 ≤ atom s I k ∧ atom s I k ≤ C * s.τ := by
  unfold atom
  by_cases hp : s.Paid (first s + k)
  · rw [Law.yes hp, mul_one]
    refine ⟨I.prob _ ?_, hμ _ hp⟩
    rw [hI.box, mem_range]
    have := (s.interior hp).2
    omega
  · rw [Law.no hp, mul_zero]
    exact ⟨le_rfl, mul_nonneg hC s.ht.le⟩

private theorem shift_pair (hI : Box s I) (hJ : Box s J) (f : ℕ → ℕ → ℝ) :
    I.avg (fun a => J.avg fun b => Law.flag (s.Paid a ∧ s.Paid b) * f a b) =
      ∑ k ∈ range (len s), ∑ l ∈ range (len s),
        atom s I k * atom s J l * f (first s + k) (first s + l) := by
  have row (a : ℕ) :
      J.avg (fun b => Law.flag (s.Paid a ∧ s.Paid b) * f a b) =
        Law.flag (s.Paid a) * J.avg (fun b => Law.flag (s.Paid b) * f a b) := by
    by_cases ha : s.Paid a
    · rw [Law.yes ha, one_mul]
      simp only [ha, true_and]
    · rw [Law.no ha, zero_mul]
      simp only [ha, false_and, Law.no not_false, zero_mul, J.const]
  simp_rw [row]
  rw [shift hI]
  refine sum_congr rfl fun k _ => ?_
  rw [shift hJ, mul_sum]
  exact sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

/-- The expected last-site loss, restricted to paid levels. -/
theorem weighted_last (ht : Tests g Y) (hI : Box s I) (hC : 0 ≤ C)
    (hμ : ∀ a, s.Paid a → I.μ a ≤ C * s.τ) {x : ℕ → Profile g.m}
    (hg : ∀ a, 1 ≤ a → a ≤ s.L →
      g.has (x a) ∧ x a i = s.p a ∧ WalkBudget.Weighted Y P (x a))
    (hi : ∀ a, 1 ≤ a → a < s.L → x (a+1) = x a + Curl.bump i s.τ) :
    I.avg (fun a => Law.flag (s.Paid a) * max 0 (-Curl.T Y (x a) i s.τ)) ≤
      C * s.τ^2 * (2 * P) / (s.ξ / 2) := by
  have hξ := half_pos s.hx
  rw [shift hI, le_div_iff₀ hξ, mul_comm _ (s.ξ / 2)]
  refine Line.weighted_last (x := fun k => x (first s + k)) (i := i)
    ht s.ht.le hξ.le hC ?_ ?_ (atom_bounds hI hC hμ)
  · intro k hk
    obtain ⟨hl, hu, hp⟩ := level hk
    obtain ⟨hx, he, hw⟩ := hg _ hl hu
    exact ⟨hx, hp.trans_eq he.symm, hw⟩
  · intro k hk
    exact hi _ (level hk.le).1 (before_end hk)

/-- Pair losses for two independent levels. Each of the two line estimates
uses the atom bound on one coordinate and total mass on the other. -/
theorem weighted_pair (ht : Tests g Y) (hI : Box s I) (hJ : Box s J)
    (hC : 0 ≤ C) (hμ : ∀ a, s.Paid a → I.μ a ≤ C * s.τ)
    (hν : ∀ b, s.Paid b → J.μ b ≤ C * s.τ) (hij : i < j)
    {x : ℕ → ℕ → Profile g.m}
    (hg : ∀ a, 1 ≤ a → a ≤ s.L → ∀ b, 1 ≤ b → b ≤ s.L →
      g.has (x a b) ∧ x a b i = s.p a ∧ x a b j = s.p b ∧ WalkBudget.Weighted Y P (x a b))
    (hi : ∀ a, 1 ≤ a → a < s.L → ∀ b, 1 ≤ b → b ≤ s.L →
      x (a+1) b = x a b + Curl.bump i s.τ)
    (hj : ∀ a, 1 ≤ a → a ≤ s.L → ∀ b, 1 ≤ b → b < s.L →
      x a (b+1) = x a b + Curl.bump j s.τ) :
    I.avg (fun a => J.avg fun b =>
      Law.flag (s.Paid a ∧ s.Paid b) * max 0 (-Curl.A Y (x a b) i j s.τ)) ≤
      C * s.τ^2 * (4 * P) / (s.ξ / 2) := by
  have hξ := half_pos s.hx
  have h0 := level (Nat.zero_le (len s))
  have hP : 0 ≤ P := (abs_nonneg _).trans (WalkBudget.total_bound
    (hg _ h0.1 h0.2.1 _ h0.1 h0.2.1).2.2.2)
  have hu := atom_bounds hI hC hμ
  have hv := atom_bounds hJ hC hν
  rw [shift_pair hI hJ, le_div_iff₀ hξ, mul_comm _ (s.ξ / 2)]
  refine Line.weighted_pair (x := fun k l => x (first s + k) (first s + l))
    (w := fun k l => atom s I k * atom s J l)
    ht s.ht.le hξ.le hC hP hij ?_ ?_ ?_ (fun k hk => (hu k hk).1)
    (fun l hl => (hv l hl).1) (atom_mass hI) (atom_mass hJ) ?_
  · intro k hk l hl
    obtain ⟨ha, ha', hp⟩ := level hk
    obtain ⟨hb, hb', _⟩ := level hl
    obtain ⟨hx, he, _, hw⟩ := hg _ ha ha' _ hb hb'
    exact ⟨hx, hp.trans_eq he.symm, hw⟩
  · intro k hk l hl
    exact hi _ (level hk.le).1 (before_end hk) _ (level hl).1 (level hl).2.1
  · intro k hk l hl
    exact hj _ (level hk).1 (level hk).2.1 _ (level hl.le).1 (before_end hl)
  · intro k hk l hl
    obtain ⟨hk₀, hk₁⟩ := hu k hk
    obtain ⟨hl₀, hl₁⟩ := hv l hl
    refine ⟨mul_nonneg hk₀ hl₀, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hk₁ hl₀).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hl₁ hk₀).trans_eq (by ring)

end
end Traffic.V2.LossAvg

#print axioms Traffic.V2.LossAvg.weighted_last
#print axioms Traffic.V2.LossAvg.weighted_pair
