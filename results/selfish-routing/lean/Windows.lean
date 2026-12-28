import Screen

/-! Consecutive tests for a finite screen. We can test only full windows,
since every shorter stretch is contained in one when the width fits. -/

namespace Traffic.V2.Windows
open Finset Law

/-- The indices of the half-open interval [l,h) that lie in Fin m. -/
def interval (m l h : ℕ) : Finset (Fin m) :=
  univ.filter fun i => l ≤ i.val ∧ i.val < h

/-- Full windows of width k, with start positions taken from 0 through m. -/
def family (m k : ℕ) : Finset (Finset (Fin m)) :=
  ((range (m + 1)).filter fun l => l + k ≤ m).image fun l => interval m l (l + k)

variable {m l h k : ℕ}

@[simp] theorem mem_interval {i : Fin m} :
    i ∈ interval m l h ↔ l ≤ i.val ∧ i.val < h := by
  simp [interval]

theorem card_interval (hh : h ≤ m) : (interval m l h).card = h - l := by
  rw [← Nat.card_Ico]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_Ico.mpr (mem_interval.mp hi)
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro n hn
    have hn' := mem_Ico.mp hn
    exact ⟨⟨n, hn'.2.trans_le hh⟩, mem_interval.mpr hn', rfl⟩

theorem mem_family {s : Finset (Fin m)} :
    s ∈ family m k ↔ ∃ l, l + k ≤ m ∧ interval m l (l + k) = s := by
  simp only [family, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨a, ⟨_, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨by omega, ha⟩, rfl⟩

theorem family_empty (hk : m < k) : family m k = ∅ := by
  ext s
  simp only [mem_family, notMem_empty, iff_false]
  rintro ⟨a, ha, _⟩
  omega

theorem card_of_mem_family {s : Finset (Fin m)} (hs : s ∈ family m k) : s.card = k := by
  obtain ⟨a, ha, rfl⟩ := mem_family.mp hs
  rw [card_interval ha, Nat.add_sub_cancel_left]

theorem card_family (m k : ℕ) : (family m k).card ≤ m + 1 := by
  unfold family
  exact card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)

/-- Slide back only when starting at l would overshoot the last index. -/
theorem covered (hlen : h - l ≤ k) (hk : k ≤ m) :
    ∃ s ∈ family m k, interval m l h ⊆ s := by
  let a := min l (m - k)
  have ha : a + k ≤ m := by unfold a; omega
  refine ⟨interval m a (a + k), mem_family.mpr ⟨a, ha, rfl⟩, ?_⟩
  intro i hi
  obtain ⟨hl, hh⟩ := mem_interval.mp hi
  apply mem_interval.mpr
  unfold a
  omega

variable {α : Type}

def screen (m K M J : ℕ) (extreme high anchor : α → Prop) : Screen (Fin m) α where
  extreme := extreme
  high := high
  anchor := anchor
  short := family m K
  long := family m M
  J := J

open scoped Classical
noncomputable section

private lemma sum_family_le (m k : ℕ) (f : ℕ → ℝ) (hf : 0 ≤ f k) :
    ∑ s ∈ family m k, f s.card ≤ ((m : ℝ) + 1) * f k := by
  calc
    _ = ∑ _s ∈ family m k, f k :=
      sum_congr rfl fun _ hs => congrArg f (card_of_mem_family hs)
    _ = ((family m k).card : ℝ) * f k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_family m k) hf

theorem bound (m K M J : ℕ) (extreme high anchor : α → Prop)
    (P : Law α) {t : ℝ} (ht : 1 ≤ t) :
    (screen m K M J extreme high anchor).bound P t ≤
      m * P.chance extreme + ((m : ℝ) + 1) *
        ((1 + (t - 1) * P.chance high) ^ K / t ^ (J + 1) +
          (1 - P.chance anchor / 2) ^ M / (1/2) ^ 5) := by
  have ha : P.chance anchor ≤ 1 := by
    calc
      _ ≤ P.avg (fun _ => 1) := by
        apply P.mono
        intro a _
        unfold flag
        split <;> simp
      _ = 1 := P.const 1
  have hb : 0 ≤ 1 - P.chance anchor / 2 := by linarith
  have hc : 0 ≤ 1 + (t - 1) * P.chance high :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ht) (P.chance_nn high))
  have heq : 1 + (1/2 - 1) * P.chance anchor = 1 - P.chance anchor / 2 := by ring
  simp only [Screen.bound, screen, Fintype.card_fin, heq]
  rw [mul_add ((m : ℝ) + 1)]
  exact add_le_add le_rfl (add_le_add
    (sum_family_le m K (fun n => (1 + (t - 1) * P.chance high) ^ n / t ^ (J + 1))
      (div_nonneg (pow_nonneg hc _) (pow_nonneg (zero_le_one.trans ht) _)))
    (sum_family_le m M (fun n => (1 - P.chance anchor / 2) ^ n / (1/2) ^ 5)
      (div_nonneg (pow_nonneg hb _) (by norm_num))))

variable {K M J : ℕ} {extreme high anchor : α → Prop} {x : Fin m → α}

theorem high_le (hok : (screen m K M J extreme high anchor).ok ∅ 4 x)
    (hlen : h - l ≤ K) (hK : K ≤ m) :
    hits (interval m l h) high x ≤ J := by
  obtain ⟨s, hs, hsub⟩ := covered hlen hK
  have hw : hits (s \ ∅) high x ≤ J := hok.2.1 s hs
  rw [sdiff_empty] at hw
  exact (card_le_card (filter_subset_filter _ hsub)).trans hw

theorem anchors (hok : (screen m K M J extreme high anchor).ok ∅ 4 x)
    (hl : l + M ≤ m) :
    4 ≤ hits (interval m l (l + M)) anchor x := by
  have hs : interval m l (l + M) ∈ family m M := mem_family.mpr ⟨l, hl, rfl⟩
  simpa only [screen, sdiff_empty] using hok.2.2 _ hs

/-- Select four distinct anchor positions, even when the window has more. -/
theorem four_anchors (hok : (screen m K M J extreme high anchor).ok ∅ 4 x)
    (hl : l + M ≤ m) :
    ∃ s : Finset (Fin m), s.card = 4 ∧ s ⊆ interval m l (l + M) ∧
      ∀ i ∈ s, anchor (x i) := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (anchors hok hl)
  exact ⟨s, hcard, fun _ hi => (mem_filter.mp (hs hi)).1,
    fun _ hi => (mem_filter.mp (hs hi)).2⟩

end
end Traffic.V2.Windows

#print axioms Traffic.V2.Windows.mem_interval
#print axioms Traffic.V2.Windows.card_interval
#print axioms Traffic.V2.Windows.mem_family
#print axioms Traffic.V2.Windows.family_empty
#print axioms Traffic.V2.Windows.card_of_mem_family
#print axioms Traffic.V2.Windows.card_family
#print axioms Traffic.V2.Windows.covered
#print axioms Traffic.V2.Windows.bound
#print axioms Traffic.V2.Windows.high_le
#print axioms Traffic.V2.Windows.anchors
#print axioms Traffic.V2.Windows.four_anchors
