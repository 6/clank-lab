import TrianglePacking.KernelTable1
import TrianglePacking.KernelTable2

namespace TrianglePacking

theorem table1_ok : (table1.all (rowOk 1 2 0) && covers 734 table1) = true := table1_ok_kernel

theorem table2_ok : (table2.all (rowOk 2 3 1) && covers 759 table2) = true := table2_ok_kernel

theorem odd_ok : table1.all oddOk = true := odd_ok_kernel

theorem odd_sound {s : Spec} (h : oddOk s = true) {k : ℕ} (h2 : 2 ≤ k)
    (hk' : ∀ k1, s.k1 = some k1 → k ≤ k1) {x : ℝ} (hx : 0 ≤ x)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : (s.E : ℝ) / 10 ^ 5 < x := by
  simp only [oddOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hE, h⟩ := h
  by_contra hh
  push Not at hh
  have hE' : (s.E : ℝ) < 17811 := by exact_mod_cast hE
  have hx' : x < 17811 / 100000 := by
    refine lt_of_le_of_lt hh ?_
    rw [div_lt_iff₀ (by positivity)]; linarith
  have need := p.need h2 hx hx'
  have m1 := z_mono_excess hx hh (k - 2)
  rcases hs : s.k1 with _ | k1
  · rw [hs] at h
    simp only [decide_eq_true_eq] at h
    have h5 : (3 : ℝ) * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10 := by exact_mod_cast h
    have hY : Y ((s.E : ℝ) / 10 ^ 5) ≤ 1 := by
      have : Y ((s.E : ℝ) / 10 ^ 5) = 3 * (10 ^ 5 + s.E) ^ 2 / (4 * 10 ^ 10) := by
        unfold Y; field_simp
      rw [this, div_le_one (by positivity)]; exact h5
    have h6 := z_le_fix (hx.trans hh) hY (k - 2)
    have := Real.sqrt_nonneg (1 - Y ((s.E : ℝ) / 10 ^ 5))
    linarith
  · rw [hs] at h
    simp only at h
    obtain ⟨o1, o2⟩ := leB_sound h
    have m2 := z_mono_index (hx.trans hh) o1 (show k - 2 ≤ k1 - 2 by have := hk' k1 hs; omega)
    push_cast at o2
    linarith

theorem of_table {l : List Spec} {g a b k0 : ℕ} (h : (l.all (rowOk g a b) && covers k0 l) = true)
    (k : ℕ) (hk : k0 ≤ k) : ∃ x₀ : ℝ, Fits (T (a * k + b) + g) (((a * k + b : ℕ) : ℝ) - 1 + x₀) ∧
      ∀ (q : ℕ) (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k q x u w e → x₀ < x := by
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨s, h1, h2, h3⟩ := covers_sound l k0 k h.2 hk
  exact ⟨_, row_sound (h.1 s h1) h2 h3⟩

/-- For every `k ≥ 734`, `T(2k)+1` disks fit in a smaller triangle than the pattern of Graham and
Lubachevsky, which has `2k` rows and parameters `(k, 1)`. -/
theorem family_2k (k : ℕ) (hk : 734 ≤ k) : ∃ S : ℝ, Fits (T (2 * k) + 1) S ∧
    ∀ (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k 1 x u w e → S < 2 * k - 1 + x := by
  obtain ⟨x₀, h1, h2⟩ := of_table table1_ok k hk
  refine ⟨_, h1, fun x u w e hx hp => ?_⟩
  have := h2 1 x u w e hx hp
  push_cast; linarith

/-- For every `k ≥ 759`, `T(3k+1)+2` disks fit in a smaller triangle than the pattern of Graham and
Lubachevsky, which has `3k+1` rows and parameters `(k, 2)`. -/
theorem family_3k1 (k : ℕ) (hk : 759 ≤ k) : ∃ S : ℝ, Fits (T (3 * k + 1) + 2) S ∧
    ∀ (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k 2 x u w e → S < 3 * k + x := by
  obtain ⟨x₀, h1, h2⟩ := of_table table2_ok k hk
  refine ⟨_, h1, fun x u w e hx hp => ?_⟩
  have := h2 2 x u w e hx hp
  push_cast; linarith

/-- For every `k ≥ 734`, `T(2k+1)+1` disks fit in a smaller triangle than the pattern of Graham and
Lubachevsky with a depressed cage, which has `2k+1` rows. -/
theorem family_2k1 (k : ℕ) (hk : 734 ≤ k) : ∃ S : ℝ, Fits (T (2 * k + 1) + 1) S ∧
    ∀ (x : ℝ) (A3 A5 A6 A7 A8 A10 : ℝ × ℝ) (a4 a9 a11 : ℝ) (u w e : ℕ → ℝ), 0 ≤ x →
      CagePattern k x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e → S < 2 * k + x := by
  have h := table1_ok
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨s, h1, h2, h3⟩ := covers_sound table1 734 k h.2 hk
  have h4 := h.1 s h1
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, -⟩ := h4
  obtain ⟨l1, l2⟩ := check_sound c1
  have hf := fits_of_layer l1 1 (l2.trans c2) (2 * k + 1) (by omega)
  have e : ((s.F : ℤ) : ℝ) / ((unit : ℤ) : ℝ) = (s.E : ℝ) / 10 ^ 5 := by
    simp only [Spec.F, unit]; push_cast; ring
  rw [e] at hf
  refine ⟨_, hf, fun x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e hx hp => ?_⟩
  have := odd_sound (List.all_eq_true.1 odd_ok s h1) (by omega) h3 hx hp
  push_cast; linarith

#print axioms family_2k
#print axioms family_2k1
#print axioms family_3k1

end TrianglePacking
