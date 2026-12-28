import CutProd

/-! Bounds for the last selected predecessor and first selected successor at a cut. -/

namespace Traffic.V2.Bsplit
noncomputable section
open Finset Traffic.CutProd

/-- Weighted difference across the cut. The cut site itself is omitted. -/
def B (R d : ℕ → ℝ) (l j h : ℕ) : ℝ :=
  ∑ i ∈ Ico l j, ∑ k ∈ Ico (j + 1) h,
    R i * Q R (i + 1) j * (R k * Q R (j + 1) k) * (d i - d k)

variable {R d : ℕ → ℝ} {l j h : ℕ}

private theorem Q_forced {a b i : ℕ} (hi : i ∈ Ico a b) (hiR : R i = 1) :
    Q R a b = 0 :=
  prod_eq_zero hi (sub_eq_zero.mpr hiR.symm)

private theorem term_le (hR : ∀ a ∈ Ico l h, 0 ≤ R a ∧ R a ≤ 1)
    {i k : ℕ} (hi : i ∈ Ico l j) (hk : k ∈ Ico (j + 1) h)
    {c : ℝ} (hc : 0 < R i → 0 < R k → c ≤ d i - d k) :
    R i * Q R (i + 1) j * (R k * Q R (j + 1) k) * c ≤
      R i * Q R (i + 1) j * (R k * Q R (j + 1) k) * (d i - d k) := by
  rw [mem_Ico] at hi hk
  have ri := (hR i (mem_Ico.mpr (by omega))).1
  have rk := (hR k (mem_Ico.mpr (by omega))).1
  rcases ri.eq_or_lt with ei | pi
  · simp [← ei]
  rcases rk.eq_or_lt with ek | pk
  · simp [← ek]
  apply mul_le_mul_of_nonneg_left (hc pi pk)
  have q : ∀ a b : ℕ, l ≤ a → b ≤ h → 0 ≤ Q R a b := by
    intro a b ha hb
    refine prod_nonneg fun x hx => sub_nonneg.mpr (hR x ?_).2
    exact mem_Ico.mpr ⟨ha.trans (mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le hb⟩
  exact mul_nonneg (mul_nonneg ri (q _ _ (by omega) (by omega)))
    (mul_nonneg rk (q _ _ (by omega) (by omega)))

variable (hR : ∀ a ∈ Ico l h, 0 ≤ R a ∧ R a ≤ 1)
  (hL : ∀ i ∈ Ico l j, 0 < R i → 0 ≤ d i)
  (hU : ∀ k ∈ Ico (j + 1) h, 0 < R k → d k ≤ 0)

include hR hL hU

private theorem term_nonneg {i k : ℕ} (hi : i ∈ Ico l j) (hk : k ∈ Ico (j + 1) h) :
    0 ≤ R i * Q R (i + 1) j * (R k * Q R (j + 1) k) * (d i - d k) := by
  simpa only [mul_zero] using term_le (d := d) (c := 0) hR hi hk
    (fun pi pk => sub_nonneg.mpr ((hU k hk pk).trans (hL i hi pi)))

/-- Signs are needed only on the positive support of the weights. -/
theorem B_nonneg : 0 ≤ B R d l j h :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hk => term_nonneg hR hL hU hi hk

/-- Restrict to a suffix on the left and a prefix on the right, retaining the
original nearest-site weights. Outside this rectangle the terms are nonnegative. -/
private theorem box_le {u v : ℕ} (hlu : l ≤ u) (huj : u ≤ j)
    (hjv : j + 1 ≤ v) (hvh : v ≤ h) {c : ℝ}
    (hc : ∀ i ∈ Ico u j, ∀ k ∈ Ico (j + 1) v, 0 < R i → 0 < R k → c ≤ d i - d k) :
    (1 - Q R u j) * (1 - Q R (j + 1) v) * c ≤ B R d l j h := by
  have sl : Ico u j ⊆ Ico l j := Ico_subset_Ico hlu le_rfl
  have sr : Ico (j + 1) v ⊆ Ico (j + 1) h := Ico_subset_Ico le_rfl hvh
  let t := fun i k => R i * Q R (i + 1) j * (R k * Q R (j + 1) k) * (d i - d k)
  calc
    _ ≤ ∑ i ∈ Ico u j, ∑ k ∈ Ico (j + 1) v, t i k := by
      rw [← backward_mass R huj, ← forward_mass R hjv, sum_mul, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum, sum_mul]
      exact sum_le_sum fun k hk => term_le hR (sl hi) (sr hk) (hc i hi k hk)
    _ ≤ ∑ i ∈ Ico u j, ∑ k ∈ Ico (j + 1) h, t i k :=
      sum_le_sum fun _ hi => sum_le_sum_of_subset_of_nonneg sr fun _ hk _ =>
        term_nonneg hR hL hU (sl hi) hk
    _ ≤ B R d l j h :=
      sum_le_sum_of_subset_of_nonneg sl fun _ hi _ =>
        sum_nonneg fun _ hk => term_nonneg hR hL hU hi hk

/-- A forced predecessor and any forced successor give full mass on the
rectangle starting at the predecessor. Only the left side needs monotonicity. -/
theorem forward (hmono : MonotoneOn d {a | a ∈ Ico l j ∧ 0 < R a})
    {i : ℕ} (hi : i ∈ Ico l j) (hiR : R i = 1)
    (hs : ∃ k ∈ Ico (j + 1) h, R k = 1) :
    d i ≤ B R d l j h := by
  obtain ⟨k, hk, hkR⟩ := hs
  obtain ⟨hli, hij⟩ := mem_Ico.mp hi
  have b := box_le hR hL hU hli hij.le ((mem_Ico.mp hk).1.trans (mem_Ico.mp hk).2.le)
    le_rfl (c := d i) (by
      intro a ha b hb pa pb
      obtain ⟨hia, haj⟩ := mem_Ico.mp ha
      have e : d i ≤ d a := hmono ⟨hi, by rw [hiR]; exact zero_lt_one⟩
        ⟨mem_Ico.mpr ⟨hli.trans hia, haj⟩, pa⟩ hia
      exact e.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (hU b hb pb))))
  rwa [Q_forced (mem_Ico.mpr ⟨le_refl i, hij⟩) hiR, Q_forced hk hkR,
    sub_zero, one_mul, one_mul] at b

omit hL hU in
/-- The probability of some selection by site k is at least the probability
of selecting k itself. -/
private theorem prefix_mass (hlj : l ≤ j) {k : ℕ} (hk : k ∈ Ico (j + 1) h) :
    R k ≤ 1 - Q R (j + 1) (k + 1) := by
  obtain ⟨hjk, hkh⟩ := mem_Ico.mp hk
  have qr : Q R (j + 1) k ≤ 1 := by
    apply prod_le_one₀
    · intro a ha
      rw [mem_Ico] at ha
      exact sub_nonneg.mpr (hR a (mem_Ico.mpr (by omega))).2
    · intro a ha
      rw [mem_Ico] at ha
      exact sub_le_self _ (hR a (mem_Ico.mpr (by omega))).1
  have he : Q R (j + 1) (k + 1) = Q R (j + 1) k * (1 - R k) :=
    prod_Ico_succ_top hjk _
  have p := sub_nonneg.mpr (hR k (mem_Ico.mpr (by omega))).2
  rw [he]
  exact le_sub_comm.mpr (mul_le_of_le_one_left p qr)

/-- With a forced predecessor, each successor's own weight suffices.
No forced successor or left monotonicity is required. -/
theorem reverse (hmono : MonotoneOn d {a | a ∈ Ico (j + 1) h ∧ 0 < R a})
    (hp : ∃ i ∈ Ico l j, R i = 1) {k : ℕ} (hk : k ∈ Ico (j + 1) h) :
    R k * (-d k) ≤ B R d l j h := by
  obtain ⟨i, hi, hiR⟩ := hp
  have hlj := (mem_Ico.mp hi).1.trans (mem_Ico.mp hi).2.le
  obtain ⟨hjk, hkh⟩ := mem_Ico.mp hk
  rcases (hR k (mem_Ico.mpr (by omega))).1.eq_or_lt with ek | pk
  · rw [← ek, zero_mul]
    exact B_nonneg hR hL hU
  have b := box_le hR hL hU le_rfl hlj (Nat.le_succ_of_le hjk) hkh (c := -d k) (by
    intro a ha b hb pa pb
    obtain ⟨hjb, hbk⟩ := mem_Ico.mp hb
    have e : d b ≤ d k := hmono ⟨mem_Ico.mpr ⟨hjb, hbk.trans_le hkh⟩, pb⟩
      ⟨hk, pk⟩ (Nat.le_of_lt_succ hbk)
    simpa only [zero_sub] using sub_le_sub (hL a ha pa) e)
  rw [Q_forced hi hiR, sub_zero, one_mul] at b
  exact (mul_le_mul_of_nonneg_right (prefix_mass hR hlj hk)
    (neg_nonneg.mpr (hU k hk pk))).trans b

end
end Traffic.V2.Bsplit

#print axioms Traffic.V2.Bsplit.B_nonneg
#print axioms Traffic.V2.Bsplit.forward
#print axioms Traffic.V2.Bsplit.reverse
