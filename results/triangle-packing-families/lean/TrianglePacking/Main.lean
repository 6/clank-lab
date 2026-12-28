import TrianglePacking.Sound
import TrianglePacking.Cage
import TrianglePacking.Build
/-! The packings conjectured by Graham and Lubachevsky for `T(2k)+1`, `T(2k+1)+1` and `T(3k+1)+2` disks
are not optimal for `k ≥ 734`, `k ≥ 734` and `k ≥ 759`. -/
namespace TrianglePacking

/-- the layer passes, has gain `g`, starts early enough for `m = a k + b` rows, and the 1995 pattern
stays open at its excess for all `k` of its range -/
def rowOk (g a b : ℕ) (s : Spec) : Bool :=
  s.ok && decide (s.N = ∑ r ∈ Finset.range s.R, (s.M - r) + g) && decide (s.M ≤ a * s.k0 + b) &&
  match s.k1 with
  | some k1 => openB s.E k1
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

def covers : ℕ → List Spec → Bool
  | _, [] => false
  | k, s :: l => decide (s.k0 ≤ k) &&
    match s.k1 with
    | none => true
    | some k1 => covers (k1 + 1) l

theorem covers_sound : ∀ (l : List Spec) (k0 k : ℕ), covers k0 l = true → k0 ≤ k →
    ∃ s ∈ l, s.k0 ≤ k ∧ ∀ k1, s.k1 = some k1 → k ≤ k1
  | [], _, _, h, _ => by simp [covers] at h
  | s :: l, k0, k, h, hk => by
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hs : s.k1 with _ | k1
    · exact ⟨s, by simp, h.1.trans hk, by simp [hs]⟩
    · by_cases hk' : k ≤ k1
      · exact ⟨s, by simp, h.1.trans hk, by rintro _ h1; rw [hs] at h1; cases h1; exact hk'⟩
      · rw [hs] at h
        obtain ⟨s', h1, h2⟩ := covers_sound l (k1 + 1) k h.2 (by omega)
        exact ⟨s', by simp [h1], h2⟩

theorem row_sound {g a b : ℕ} {s : Spec} (h : rowOk g a b s = true) {k : ℕ} (hk : s.k0 ≤ k)
    (hk' : ∀ k1, s.k1 = some k1 → k ≤ k1) :
    Fits (T (a * k + b) + g) (((a * k + b : ℕ) : ℝ) - 1 + (s.E : ℝ) / 10 ^ 5) ∧
      ∀ (q : ℕ) (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k q x u w e → (s.E : ℝ) / 10 ^ 5 < x := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  constructor
  · obtain ⟨l1, l2⟩ := check_sound h1
    have := fits_of_layer l1 g (l2.trans h2) (a * k + b) (h3.trans (by gcongr))
    have e : ((s.F : ℤ) : ℝ) / ((unit : ℤ) : ℝ) = (s.E : ℝ) / 10 ^ 5 := by
      simp only [Spec.F, unit]; push_cast; ring
    rwa [e] at this
  · intro q x u w e hx hp
    rcases hs : s.k1 with _ | k1
    · rw [hs] at h4
      simp only [decide_eq_true_eq] at h4
      refine lt_of_le_of_lt ?_ (hp.excess hx)
      have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      have h3' : 0 < √3 := by positivity
      have h5 : (3 : ℝ) * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10 := by exact_mod_cast h4
      rw [le_sub_iff_add_le, le_div_iff₀ h3']
      apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_pow, h3]
      have : ((s.E : ℝ) / 10 ^ 5 + 1) ^ 2 * 3 = 3 * (10 ^ 5 + s.E) ^ 2 / 10 ^ 10 := by
        field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]; linarith
    · rw [hs] at h4
      obtain ⟨o1, o2⟩ := openB_sound h4
      exact hp.excess_of_open hx (hk' k1 hs) o1 o2

theorem table1_ok : (table1.all (rowOk 1 2 0) && covers 734 table1) = true := by native_decide

theorem table2_ok : (table2.all (rowOk 2 3 1) && covers 759 table2) = true := by native_decide

/-- the layers of the first table also serve `m = 2k + 1` rows; the ripple of the cage pattern stays below 1.38895 -/
def oddOk (s : Spec) : Bool :=
  decide (s.E < 17811) &&
  match s.k1 with
  | some k1 => leB s.E (k1 - 2) 138895
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

theorem odd_ok : table1.all oddOk = true := by native_decide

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
