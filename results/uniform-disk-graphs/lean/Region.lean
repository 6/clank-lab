/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The arcs of a cut curve. For the chords of a cut system on one curve, and a place `z`, this
file describes the arcs of the curve that the caps around `z` replace.
-/
import Picture

namespace DiskGraphs

variable {V Λ : Type*} {d : Drawing V Λ} {C : Finset (ℕ × ℕ)} {v : V}

/-- The smaller place of the two ends of a chord. -/
def Drawing.lo (d : Drawing V Λ) (c : ℕ × ℕ) : ℕ := min (d.pl c.1) (d.pl c.2)
/-- The larger place of the two ends of a chord. -/
def Drawing.hi (d : Drawing V Λ) (c : ℕ × ℕ) : ℕ := max (d.pl c.1) (d.pl c.2)

/-- What the places of the hits of one curve satisfy. -/
structure Places (d : Drawing V Λ) (v : V) : Prop where
  inj : ∀ u u', d.Hit v u → d.Hit v u' → d.pl u = d.pl u' → u = u'
  mod : ∀ u, d.Hit v u → d.pl u % 4 = 0 ∧ 0 < d.pl u

theorem ins_iff (c : ℕ × ℕ) (z : ℕ) : d.Ins c z ↔ d.lo c < z ∧ z < d.hi c := by
  unfold Drawing.Ins Drawing.lo Drawing.hi; omega

/-- The chords of the system on the curve `v`. -/
def On (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (c : ℕ × ℕ) : Prop :=
  c ∈ C ∧ d.own c.1 = v

theorem lo_hi (P : Places d v) (h : d.Ok C v) {c : ℕ × ℕ} (hc : On d C v c) :
    d.lo c % 4 = 0 ∧ d.hi c % 4 = 0 ∧ 0 < d.lo c ∧ d.lo c < d.hi c := by
  obtain ⟨h1, h2, h3, -⟩ := h.chord c hc.1 hc.2
  have a := P.mod _ h2
  have b := P.mod _ h3
  have n : d.pl c.1 ≠ d.pl c.2 := fun e => absurd (P.inj _ _ h2 h3 e) (by omega)
  unfold Drawing.lo Drawing.hi
  omega

/-- Two chords are nested or side by side. -/
theorem nested_or (P : Places d v) (h : d.Ok C v) {c c' : ℕ × ℕ} (hc : On d C v c)
    (hc' : On d C v c') (n : c ≠ c') :
    (d.hi c < d.lo c' ∨ d.hi c' < d.lo c ∨ (d.lo c < d.lo c' ∧ d.hi c' < d.hi c) ∨
      (d.lo c' < d.lo c ∧ d.hi c < d.hi c')) := by
  obtain ⟨h1, h2, h3, -⟩ := h.chord c hc.1 hc.2
  obtain ⟨h1', h2', h3', -⟩ := h.chord c' hc'.1 hc'.2
  obtain ⟨e1, e2, e3, e4⟩ := h.ends c hc.1 c' hc'.1 hc.2 hc'.2 n
  have n1 : d.pl c.1 ≠ d.pl c'.1 := fun e => e1 (P.inj _ _ h2 h2' e)
  have n2 : d.pl c.1 ≠ d.pl c'.2 := fun e => e2 (P.inj _ _ h2 h3' e)
  have n3 : d.pl c.2 ≠ d.pl c'.1 := fun e => e3 (P.inj _ _ h3 h2' e)
  have n4 : d.pl c.2 ≠ d.pl c'.2 := fun e => e4 (P.inj _ _ h3 h3' e)
  have m : d.pl c.1 ≠ d.pl c.2 := fun e => absurd (P.inj _ _ h2 h3 e) (by omega)
  have m' : d.pl c'.1 ≠ d.pl c'.2 := fun e => absurd (P.inj _ _ h2' h3' e) (by omega)
  have p := h.place c hc.1 c' hc'.1 hc.2 hc'.2
  unfold Drawing.Ins at p
  unfold Drawing.lo Drawing.hi
  omega

/-- The chord `e` separates the place `z` from the chord `c`. -/
def Sep (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (c e : ℕ × ℕ) : Prop :=
  On d C v e ∧ e ≠ c ∧ ¬ (d.Ins e z ↔ d.Ins e (d.pl c.1))

theorem pl_or (c : ℕ × ℕ) : d.pl c.1 = d.lo c ∨ d.pl c.1 = d.hi c := by
  unfold Drawing.lo Drawing.hi; omega

theorem Sep.trans (P : Places d v) (h : d.Ok C v) {z : ℕ} {c e f : ℕ × ℕ} (hc : On d C v c)
    (h1 : Sep d C v z c e) (h2 : Sep d C v z e f) : Sep d C v z c f := by
  obtain ⟨he, n1, s1⟩ := h1
  obtain ⟨hf, n2, s2⟩ := h2
  have a := nested_or P h hc he (Ne.symm n1)
  have b := nested_or P h he hf (Ne.symm n2)
  have lc := lo_hi P h hc
  have le := lo_hi P h he
  have lf := lo_hi P h hf
  have pc := pl_or (d := d) c
  have pe := pl_or (d := d) e
  rw [ins_iff, ins_iff] at s1 s2
  have n3 : f ≠ c := by rintro rfl; omega
  have g := nested_or P h hc hf (Ne.symm n3)
  refine ⟨hf, n3, ?_⟩
  rw [ins_iff, ins_iff]
  omega

/-- If a chord is not on the boundary of the region of `z`, a cap of the region separates
it from `z`. -/
theorem exists_cap_sep (P : Places d v) (h : d.Ok C v) (z : ℕ) {c : ℕ × ℕ} (hc : On d C v c)
    (n : ¬ d.Cap C v z c) : ∃ e, d.Cap C v z e ∧ Sep d C v z c e := by
  classical
  have key : ∀ k, ∀ c, On d C v c → (C.filter (Sep d C v z c)).card = k → ¬ d.Cap C v z c →
      ∃ e, d.Cap C v z e ∧ Sep d C v z c e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c hc hk n
      have : ∃ e, Sep d C v z c e := by
        by_contra hne
        push_neg at hne
        refine n ⟨hc.1, hc.2, fun c' h1 h2 h3 => ?_⟩
        by_contra h4
        exact hne c' ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨e, he⟩ := this
      by_cases hcap : d.Cap C v z e
      · exact ⟨e, hcap, he⟩
      have lt : (C.filter (Sep d C v z e)).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨e, ?_, ?_⟩)
        · intro f hf
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨hf.1, he.trans P h hc hf.2⟩
        · exact Finset.mem_filter.2 ⟨he.1.1, he⟩
        · intro hf
          exact (Finset.mem_filter.1 hf).2.2.1 rfl
      obtain ⟨f, hf, hs⟩ := ih _ lt e he.1 rfl hcap
      exact ⟨f, hf, he.trans P h hc hs⟩
  exact key _ c hc rfl n

/-- The arc that the cap along `c` replaces, without its ends. -/
def Cut (d : Drawing V Λ) (z : ℕ) (c : ℕ × ℕ) : Set ℝ :=
  {t | (d.Ins c z ∧ (t < d.lo c + 1 ∨ (d.hi c : ℝ) - 1 < t)) ∨
    (¬ d.Ins c z ∧ (d.lo c : ℝ) - 1 < t ∧ t < d.hi c + 1)}

/-- The arc that the cap along `c` replaces, with its ends. -/
def CutC (d : Drawing V Λ) (z : ℕ) (c : ℕ × ℕ) : Set ℝ :=
  {t | (d.Ins c z ∧ (t ≤ d.lo c + 1 ∨ (d.hi c : ℝ) - 1 ≤ t)) ∨
    (¬ d.Ins c z ∧ (d.lo c : ℝ) - 1 ≤ t ∧ t ≤ d.hi c + 1)}

theorem cut_subset (z : ℕ) (c : ℕ × ℕ) : Cut d z c ⊆ CutC d z c := by
  rintro t (⟨a, b⟩ | ⟨a, b, b'⟩)
  · exact Or.inl ⟨a, b.imp le_of_lt le_of_lt⟩
  · exact Or.inr ⟨a, b.le, b'.le⟩

/-- Numbers with remainder zero modulo four that are ordered differ by at least four. -/
theorem gap {a b : ℕ} (h : a < b) (ha : a % 4 = 0) (hb : b % 4 = 0) : (a : ℝ) + 4 ≤ b := by
  have : a + 4 ≤ b := by omega
  exact_mod_cast this

theorem cutC_disjoint (P : Places d v) (h : d.Ok C v) {z : ℕ} {c c' : ℕ × ℕ}
    (hc : d.Cap C v z c) (hc' : d.Cap C v z c') (n : c ≠ c') {t : ℝ} (ht : t ∈ CutC d z c) :
    t ∉ CutC d z c' := by
  have oc : On d C v c := ⟨hc.1, hc.2.1⟩
  have oc' : On d C v c' := ⟨hc'.1, hc'.2.1⟩
  have a := hc.2.2 c' hc'.1 hc'.2.1 n.symm
  have b := hc'.2.2 c hc.1 hc.2.1 n
  have g := nested_or P h oc oc' n
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h oc
  obtain ⟨m1, m2, m3, m4⟩ := lo_hi P h oc'
  have pc := pl_or (d := d) c
  have pc' := pl_or (d := d) c'
  have g4 := gap l4 l1 l2
  have g4' := gap m4 m1 m2
  rw [ins_iff, ins_iff] at a b
  unfold CutC at ht ⊢
  simp only [Set.mem_setOf_eq, ins_iff] at ht ⊢
  rcases g with g | g | ⟨g, g'⟩ | ⟨g, g'⟩
  · have q := gap g l2 m1
    rintro (⟨r, r'⟩ | ⟨r, r', r''⟩) <;> rcases ht with ⟨s, s'⟩ | ⟨s, s', s''⟩
    · omega
    · rcases r' with r' | r' <;> first | linarith | (exfalso; omega)
    · rcases s' with s' | s' <;> first | linarith | (exfalso; omega)
    · linarith
  · have q := gap g m2 l1
    rintro (⟨r, r'⟩ | ⟨r, r', r''⟩) <;> rcases ht with ⟨s, s'⟩ | ⟨s, s', s''⟩
    · omega
    · rcases r' with r' | r' <;> first | linarith | (exfalso; omega)
    · rcases s' with s' | s' <;> first | linarith | (exfalso; omega)
    · linarith
  · have q := gap g l1 m1
    have q' := gap g' m2 l2
    rintro (⟨r, r'⟩ | ⟨r, r', r''⟩) <;> rcases ht with ⟨s, s'⟩ | ⟨s, s', s''⟩
    · omega
    · omega
    · rcases s' with s' | s' <;> linarith
    · omega
  · have q := gap g m1 l1
    have q' := gap g' l2 m2
    rintro (⟨r, r'⟩ | ⟨r, r', r''⟩) <;> rcases ht with ⟨s, s'⟩ | ⟨s, s', s''⟩
    · omega
    · rcases r' with r' | r' <;> linarith
    · omega
    · omega

/-- Near a hit that is the end of a chord, only the ends of the short strand are left. -/
theorem near_end (P : Places d v) (h : d.Ok C v) {z : ℕ} {c : ℕ × ℕ} (hc : On d C v c)
    {u : ℕ} (hu : u = c.1 ∨ u = c.2) {t : ℝ} (h1 : (d.pl u : ℝ) - 1 < t)
    (h2 : t < (d.pl u : ℝ) + 1) : ∃ e, d.Cap C v z e ∧ t ∈ Cut d z e := by
  have hp : d.pl u = d.lo c ∨ d.pl u = d.hi c := by
    unfold Drawing.lo Drawing.hi; rcases hu with rfl | rfl <;> omega
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h hc
  have g := gap l4 l1 l2
  by_cases hcap : d.Cap C v z c
  · refine ⟨c, hcap, ?_⟩
    by_cases hi : d.Ins c z
    · refine Or.inl ⟨hi, ?_⟩
      rcases hp with hp | hp <;> rw [hp] at h1 h2
      · exact Or.inl h2
      · exact Or.inr h1
    · refine Or.inr ⟨hi, ?_⟩
      rcases hp with hp | hp <;> rw [hp] at h1 h2 <;> constructor <;> linarith
  · obtain ⟨e, he, he', n, s⟩ := exists_cap_sep P h z hc hcap
    refine ⟨e, he, ?_⟩
    obtain ⟨m1, m2, m3, m4⟩ := lo_hi P h he'
    have k := nested_or P h hc he' n.symm
    have pc := pl_or (d := d) c
    have g' := gap m4 m1 m2
    rw [ins_iff, ins_iff] at s
    unfold Cut
    simp only [Set.mem_setOf_eq, ins_iff]
    by_cases hz : d.lo e < z ∧ z < d.hi e
    · refine Or.inl ⟨hz, ?_⟩
      have : d.pl u < d.lo e ∨ d.hi e < d.pl u := by omega
      rcases this with q | q
      · left; have := (Nat.cast_lt (α := ℝ)).2 q; linarith
      · right; have := (Nat.cast_lt (α := ℝ)).2 q; linarith
    · refine Or.inr ⟨hz, ?_⟩
      have : d.lo e < d.pl u ∧ d.pl u < d.hi e := by omega
      have a := (Nat.cast_lt (α := ℝ)).2 this.1
      have b := (Nat.cast_lt (α := ℝ)).2 this.2
      constructor <;> linarith

/-- Near a hit that is the end of a chord, the closed short strand is gone. -/
theorem near_endC (P : Places d v) (h : d.Ok C v) {z : ℕ} {c : ℕ × ℕ} (hc : On d C v c)
    {u : ℕ} (hu : u = c.1 ∨ u = c.2) {t : ℝ} (h1 : (d.pl u : ℝ) - 1 ≤ t)
    (h2 : t ≤ (d.pl u : ℝ) + 1) : ∃ e, d.Cap C v z e ∧ t ∈ CutC d z e := by
  have hp : d.pl u = d.lo c ∨ d.pl u = d.hi c := by
    unfold Drawing.lo Drawing.hi; rcases hu with rfl | rfl <;> omega
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h hc
  have g := gap l4 l1 l2
  by_cases hcap : d.Cap C v z c
  · refine ⟨c, hcap, ?_⟩
    by_cases hi : d.Ins c z
    · refine Or.inl ⟨hi, ?_⟩
      rcases hp with hp | hp <;> rw [hp] at h1 h2
      · exact Or.inl h2
      · exact Or.inr h1
    · refine Or.inr ⟨hi, ?_⟩
      rcases hp with hp | hp <;> rw [hp] at h1 h2 <;> constructor <;> linarith
  · obtain ⟨e, he, he', n, s⟩ := exists_cap_sep P h z hc hcap
    refine ⟨e, he, ?_⟩
    obtain ⟨m1, m2, m3, m4⟩ := lo_hi P h he'
    have k := nested_or P h hc he' n.symm
    have pc := pl_or (d := d) c
    have g' := gap m4 m1 m2
    rw [ins_iff, ins_iff] at s
    unfold CutC
    simp only [Set.mem_setOf_eq, ins_iff]
    by_cases hz : d.lo e < z ∧ z < d.hi e
    · refine Or.inl ⟨hz, ?_⟩
      have : d.pl u < d.lo e ∨ d.hi e < d.pl u := by omega
      rcases this with q | q
      · left; have := (Nat.cast_lt (α := ℝ)).2 q; linarith
      · right; have := (Nat.cast_lt (α := ℝ)).2 q; linarith
    · refine Or.inr ⟨hz, ?_⟩
      have : d.lo e < d.pl u ∧ d.pl u < d.hi e := by omega
      have a := (Nat.cast_lt (α := ℝ)).2 this.1
      have b := (Nat.cast_lt (α := ℝ)).2 this.2
      constructor <;> linarith

/-- What a chord cuts off, seen from a region, is cut off by the caps of the region. -/
theorem behind (P : Places d v) (h : d.Ok C v) {y : ℕ} {c : ℕ × ℕ} (hc : On d C v c) {t : ℝ}
    (hy : ∀ e, d.Cap C v y e → t ∉ CutC d y e) : t ∉ CutC d y c := by
  intro m
  by_cases hcap : d.Cap C v y c
  · exact hy c hcap m
  · obtain ⟨e, he, he', ne, s⟩ := exists_cap_sep P h y hc hcap
    refine hy e he ?_
    obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h hc
    obtain ⟨m1, m2, m3, m4⟩ := lo_hi P h he'
    have k := nested_or P h hc he' ne.symm
    have pc := pl_or (d := d) c
    have g := gap l4 l1 l2
    have g' := gap m4 m1 m2
    have w := he.2.2 c hc.1 hc.2 ne.symm
    have pe := pl_or (d := d) e
    rw [ins_iff, ins_iff] at s w
    unfold CutC at m ⊢
    simp only [Set.mem_setOf_eq, ins_iff] at m ⊢
    rcases k with k | k | ⟨k, k'⟩ | ⟨k, k'⟩
    · have q := gap k l2 m1
      rcases m with ⟨a, b⟩ | ⟨a, b, b'⟩
      · omega
      · by_cases hz : d.lo e < y ∧ y < d.hi e
        · exact Or.inl ⟨hz, Or.inl (by linarith)⟩
        · omega
    · have q := gap k m2 l1
      rcases m with ⟨a, b⟩ | ⟨a, b, b'⟩
      · omega
      · by_cases hz : d.lo e < y ∧ y < d.hi e
        · exact Or.inl ⟨hz, Or.inr (by linarith)⟩
        · omega
    · have q := gap k l1 m1
      have q' := gap k' m2 l2
      rcases m with ⟨a, b⟩ | ⟨a, b, b'⟩
      · by_cases hz : d.lo e < y ∧ y < d.hi e
        · refine Or.inl ⟨hz, ?_⟩
          rcases b with b | b
          · left; linarith
          · right; linarith
        · omega
      · omega
    · have q := gap k m1 l1
      have q' := gap k' l2 m2
      rcases m with ⟨a, b⟩ | ⟨a, b, b'⟩
      · omega
      · by_cases hz : d.lo e < y ∧ y < d.hi e
        · omega
        · exact Or.inr ⟨hz, by linarith, by linarith⟩
/-- A point of the curve that is left in two regions belongs to one region. -/
theorem no_common (P : Places d v) (h : d.Ok C v) {z z' : ℕ} {c : ℕ × ℕ} (hc : On d C v c)
    (n : ¬ (d.Ins c z ↔ d.Ins c z')) {t : ℝ} (h1 : ∀ e, d.Cap C v z e → t ∉ CutC d z e)
    (h2 : ∀ e, d.Cap C v z' e → t ∉ CutC d z' e) : False := by
  have a := behind P h hc h1
  have b := behind P h hc h2
  unfold CutC at a b
  simp only [Set.mem_setOf_eq, not_or, not_and, not_le] at a b
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h hc
  have g := gap l4 l1 l2
  by_cases i : d.Ins c z
  · have i' : ¬ d.Ins c z' := fun w => n (iff_of_true i w)
    have := a.1 i
    have := b.2 i' (by linarith)
    linarith
  · have i' : d.Ins c z' := by by_contra w; exact n (iff_of_false i w)
    have := b.1 i'
    have := a.2 i (by linarith)
    linarith

end DiskGraphs
