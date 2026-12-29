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

/-- the layers of the first table also serve `m = 2k + 1` rows; the ripple of the cage pattern stays below 1.38895 -/
def oddOk (s : Spec) : Bool :=
  decide (s.E < 17811) &&
  match s.k1 with
  | some k1 => leB s.E (k1 - 2) 138895
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

end TrianglePacking
