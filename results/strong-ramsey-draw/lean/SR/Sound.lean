import SR.LemmaT
import SR.Check
set_option linter.unusedVariables false
namespace SR
/-! What the bit checks say about a real position. -/

theorem low (x : Nat) : ∃ j, (x ≠ 0 → x.testBit j = true ∧ (x &&& (x-1)).testBit j = false) := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    by_cases h0 : x = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    by_cases ho : x % 2 = 1
    · refine ⟨0, fun _ => ?_⟩
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
      have : (x-1) % 2 = 0 := by omega
      simp [ho, this]
    · obtain ⟨j, hj⟩ := ih (x/2) (by omega)
      have hj := hj (by omega)
      refine ⟨j+1, fun _ => ?_⟩
      rw [Nat.testBit_and] at hj ⊢
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have e : (x-1)/2 = x/2 - 1 := by omega
      rw [e]; exact hj

theorem has3_ex {x : Nat} (h : has 3 x = true) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    x.testBit a = true ∧ x.testBit b = true ∧ x.testBit c = true := by
  simp only [has, Bool.and_eq_true, bne_iff_ne, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, ha⟩ := low x
  obtain ⟨b, hb⟩ := low (x &&& (x-1))
  obtain ⟨c, hc⟩ := low ((x &&& (x-1)) &&& ((x &&& (x-1))-1))
  have ha := ha h1; have hb := hb h2; have hc := hc h3
  have hc1 := hc.1; rw [Nat.testBit_and, Bool.and_eq_true] at hc1
  have hb1 := hb.1; rw [Nat.testBit_and, Bool.and_eq_true] at hb1
  have hc2 := hc1.1; rw [Nat.testBit_and, Bool.and_eq_true] at hc2
  refine ⟨a, b, c, ?_, ?_, ?_, ha.1, hb1.1, hc2.1⟩
  · rintro rfl; rw [ha.2] at hb; exact absurd hb.1 (by simp)
  · rintro rfl; rw [ha.2] at hc1; exact absurd hc1.1 (by simp)
  · rintro rfl; rw [hb.2] at hc; exact absurd hc.1 (by simp)

/-- `xy` is a Player 1 edge with three common neighbours -/
def HH (A : Gr) (x y : Nat) : Prop := A x y = true ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  A x a = true ∧ A y a = true ∧ A x b = true ∧ A y b = true ∧ A x c = true ∧ A y c = true

/-- a pending leaf: Player 1's only edge at `z` goes to `y`, answered by Player 2's edge `zx` -/
def Pend (p : Pos) (z : Nat) : Prop :=
  ∃ x y, (∀ v, p.A z v = true ↔ v = y) ∧ p.B z x = true ∧ HH p.A x y

def Outside (N : Nat) (φ : Nat → Nat) (z : Nat) : Prop := ∀ i, i < N → φ i ≠ z

structure Inv (N A B : Nat) (φ : Nat → Nat) (p : Pos) : Prop where
  wf : WF p
  n16 : N ≤ 16
  inj : ∀ i j, i < N → j < N → φ i = φ j → i = j
  ha : ∀ i j, i < N → j < N → p.A (φ i) (φ j) = bit A i j
  hB : ∀ i j, i < N → j < N → bit B i j = true → p.B (φ i) (φ j) = true
  out : ∀ z, Outside N φ z → (∀ v, p.A z v = false) ∨ Pend p z

theorem in_or {N φ} (z : Nat) : (∃ i, i < N ∧ φ i = z) ∨ Outside N φ z := by
  by_cases h : ∃ i, i < N ∧ φ i = z
  · exact Or.inl h
  · exact Or.inr (fun i hi e => h ⟨i, hi, e⟩)

section
variable {N A B : Nat} {φ : Nat → Nat} {p : Pos}

theorem Inv.leaf (I : Inv N A B φ p) {z} (h : Outside N φ z) : ∃ y, ∀ v, p.A z v = true → v = y := by
  rcases I.out z h with h | ⟨x, y, h, _⟩
  · exact ⟨0, fun v e => by rw [h v] at e; cases e⟩
  · exact ⟨y, fun v e => (h v).1 e⟩

theorem Inv.inside (I : Inv N A B φ p) {z u v} (h1 : p.A z u = true) (h2 : p.A z v = true) (h : u ≠ v) :
    ∃ i, i < N ∧ φ i = z := by
  rcases in_or (N := N) (φ := φ) z with h' | h'
  · exact h'
  · obtain ⟨y, hy⟩ := I.leaf h'; exact absurd ((hy u h1).trans (hy v h2).symm) h

theorem pull (hi : ∀ i j, i < N → j < N → φ i = φ j → i = j) : ∀ l : List Nat, l.Nodup →
    (∀ q ∈ l, ∃ i, i < N ∧ φ i = q) → ∃ l' : List Nat, l'.map φ = l ∧ l'.Nodup ∧ ∀ i ∈ l', i < N := by
  intro l
  induction l with
  | nil => intros; exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | cons a l ih =>
    intro hn h
    rw [List.nodup_cons] at hn
    obtain ⟨l', e, hn', hl'⟩ := ih hn.2 (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨i, hi1, hi2⟩ := h a (by simp)
    refine ⟨i :: l', by simp [e, hi2], ?_, ?_⟩
    · rw [List.nodup_cons]; refine ⟨fun hm => hn.1 ?_, hn'⟩
      rw [← e, ← hi2]; exact List.mem_map_of_mem hm
    · intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · exact hi1
      · exact hl' j hj

/-- if `r` different real vertices give set bits of `x`, then `has r x` -/
theorem Inv.count (I : Inv N A B φ p) {r x} (l : List Nat) (hn : l.Nodup)
    (h : ∀ q ∈ l, ∃ i, i < N ∧ φ i = q ∧ x.testBit i = true) (hr : r ≤ l.length) : has r x = true := by
  obtain ⟨l', e, hn', hl'⟩ := pull I.inj l hn (fun q hq => by obtain ⟨i, h1, h2, _⟩ := h q hq; exact ⟨i, h1, h2⟩)
  refine has_of r x l' hn' ?_ (by rw [← e, List.length_map] at hr; exact hr)
  intro i hi
  obtain ⟨j, h1, h2, h3⟩ := h (φ i) (by rw [← e]; exact List.mem_map_of_mem hi)
  rwa [I.inj _ _ h1 (hl' i hi) h2] at h3

theorem Inv.two_bit (I : Inv N A B φ p) {i j t} (hi : i < N) (hj : j < N) (ht : t < N) :
    (two A i j).testBit t = (p.A (φ i) (φ t) && p.A (φ j) (φ t)) := by
  have := I.n16
  rw [two, Nat.testBit_and, row_bit (by omega), row_bit (by omega), I.ha _ _ hi ht, I.ha _ _ hj ht]

theorem Inv.common (I : Inv N A B φ p) {i j q} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (h1 : p.A (φ i) q = true) (h2 : p.A (φ j) q = true) :
    ∃ t, t < N ∧ φ t = q ∧ (two A i j).testBit t = true := by
  obtain ⟨t, ht, e⟩ := I.inside (z := q) (by rw [I.wf.sA]; exact h1) (by rw [I.wf.sA]; exact h2)
    (fun e => hij (I.inj _ _ hi hj e))
  subst e; exact ⟨t, ht, rfl, by rw [I.two_bit hi hj ht, h1, h2]; rfl⟩

theorem Inv.one_bit (I : Inv N A B φ p) {i j t} (hi : i < N) (hj : j < N) (ht : t < N) (hit : t ≠ i) (hjt : t ≠ j)
    (h : (p.A (φ i) (φ t) ^^ p.A (φ j) (φ t)) = true) (b1 : p.B (φ i) (φ t) = false) (b2 : p.B (φ j) (φ t) = false) :
    (one A B i j).testBit t = true := by
  have n16 := I.n16
  have c1 : bit B i t = false := by
    cases e : bit B i t with
    | false => rfl
    | true => rw [I.hB _ _ hi ht e] at b1; cases b1
  have c2 : bit B j t = false := by
    cases e : bit B j t with
    | false => rfl
    | true => rw [I.hB _ _ hj ht e] at b2; cases b2
  have e1 : (1 <<< i).testBit t = false := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp; omega
  have e2 : (1 <<< j).testBit t = false := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp; omega
  simp only [one, block, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, I.two_bit hi hj ht, e1, e2,
    row_bit (show t < 16 by omega), c1, c2, ← I.ha _ _ hi ht, ← I.ha _ _ hj ht]
  revert h; cases p.A (φ i) (φ t) <;> cases p.A (φ j) (φ t) <;> simp

theorem Inv.hh (I : Inv N A B φ p) {x y} (h : HH p.A x y) :
    ∃ l i, l < N ∧ i < N ∧ φ l = x ∧ φ i = y ∧ hb A l i = true := by
  obtain ⟨e, a, b, c, ab, ac, bc, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨l, hl, rfl⟩ := I.inside h1 h3 ab
  obtain ⟨i, hi, rfl⟩ := I.inside h2 h4 ab
  have hli : l ≠ i := by rintro rfl; rw [I.wf.iA] at e; cases e
  refine ⟨l, i, hl, hi, rfl, rfl, ?_⟩
  rw [SR.hb, ← I.ha _ _ hl hi, e, Bool.true_and]
  refine I.count [a,b,c] (by simp [*]) ?_ (Nat.le_refl _)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact I.common hl hi hli h1 h2
  · exact I.common hl hi hli h3 h4
  · exact I.common hl hi hli h5 h6

theorem bit_lt {x n t : Nat} (h : x < 2^n) (ht : x.testBit t = true) : t < n := by
  rcases Nat.lt_or_ge t n with h' | h'
  · exact h'
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) h'))] at ht; cases ht

def Sup (N X : Nat) : Prop := ∀ i j, i < 16 → j < 16 → bit X i j = true → i < N ∧ j < N

theorem row_lt {M i j} (h : (row M i).testBit j = true) : j < 16 :=
  bit_lt (n := 16) (by rw [row]; exact Nat.mod_lt _ (by decide)) h

theorem Inv.of_hb (I : Inv N A B φ p) (hS : Sup N A) {l i} (hl : l < N) (hi : i < N) (h : SR.hb A l i = true) :
    HH p.A (φ l) (φ i) := by
  have n16 := I.n16
  rw [SR.hb, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := has3_ex h2
  have lt : ∀ t, (two A l i).testBit t = true → t < N := by
    intro t h
    rw [two, Nat.testBit_and, Bool.and_eq_true] at h
    have h16 := row_lt h.1
    have := h.1; rw [row_bit h16] at this
    exact (hS _ _ (by omega) h16 this).2
  have la := lt a ha; have lb := lt b hb; have lc := lt c hc
  rw [I.two_bit hl hi la, Bool.and_eq_true] at ha
  rw [I.two_bit hl hi lb, Bool.and_eq_true] at hb
  rw [I.two_bit hl hi lc, Bool.and_eq_true] at hc
  exact ⟨by rw [I.ha _ _ hl hi]; exact h1, φ a, φ b, φ c, fun e => ab (I.inj _ _ la lb e),
    fun e => ac (I.inj _ _ la lc e), fun e => bc (I.inj _ _ lb lc e), ha.1, ha.2, hb.1, hb.2, hc.1, hc.2⟩

/-! ### counting a copy by its shared vertices -/
def pg (A : Gr) (m k : Nat) (l : List Nat) : Nat := (l.map fun q => (A m q).toNat + (A k q).toNat).sum
def tl2 (A : Gr) (m k : Nat) (l : List Nat) : List Nat := l.filter fun q => A m q && A k q
def tl1 (A : Gr) (m k : Nat) (l : List Nat) : List Nat := l.filter fun q => A m q ^^ A k q

theorem pg_eq (A : Gr) (m k l) : pg A m k l = 2 * (tl2 A m k l).length + (tl1 A m k l).length ∧
    (tl2 A m k l).length + (tl1 A m k l).length ≤ l.length := by
  induction l with
  | nil => simp [pg, tl2, tl1]
  | cons a l ih =>
    simp only [pg, tl2, tl1, List.map_cons, List.sum_cons, List.filter_cons, List.length_cons] at *
    cases A m a <;> cases A k a <;> simp <;> omega

theorem cnt_pg (A : Gr) (m k a b c d) : cnt A m k a b c d = (A m k).toNat + pg A m k [a,b,c,d] := by
  simp only [cnt, pg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem nodup4 {m k a b c d} (h : D6 m k a b c d) : [a,b,c,d].Nodup := by
  unfold D6 at h; simp; grind

/-- facts about the shared vertices of an open copy with base `φ i, φ j` -/
structure Pg (p : Pos) (m k : Nat) (l : List Nat) : Prop where
  n : l.Nodup
  len : l.length = 4
  nm : m ∉ l
  nk : k ∉ l
  bm : ∀ q ∈ l, p.B m q = false
  bk : ∀ q ∈ l, p.B k q = false

theorem Pg.of {m k a b c d} (h : D6 m k a b c d) (ho : Open p.B m k a b c d) : Pg p m k [a,b,c,d] := by
  have hn := nodup4 h
  unfold D6 at h; unfold Open at ho
  constructor
  · exact hn
  · rfl
  · simp; grind
  · simp; grind
  · simp; grind
  · simp; grind

theorem nb {b : Bool} (h : ¬ b = true) : b = false := by simpa using h

theorem Inv.nt_pair (I : Inv N A B φ p) {i j l} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (hc : ntc N A B i j = true) (h0 : p.B (φ i) (φ j) = false) (hl : Pg p (φ i) (φ j) l) :
    (p.A (φ i) (φ j)).toNat + pg p.A (φ i) (φ j) l ≤ 7 := by
  obtain ⟨e1, e2⟩ := pg_eq p.A (φ i) (φ j) l
  rw [hl.len] at e2
  have hab := tl (p.A (φ i) (φ j))
  refine Nat.le_of_not_lt fun hlt => ?_
  have ct : ∀ r, r ≤ (tl2 p.A (φ i) (φ j) l).length → has r (two A i j) = true := by
    intro r hr
    refine I.count _ (hl.n.filter _) ?_ hr
    intro q hq
    rw [List.mem_filter, Bool.and_eq_true] at hq
    exact I.common hi hj hij hq.2.1 hq.2.2
  have h3 := ct 3 (by omega)
  have hB : bit B i j = false := by
    refine nb fun e => ?_
    rw [I.hB _ _ hi hj e] at h0; cases h0
  simp only [ntc, h3, hB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨h4, hc⟩ := hc
  have h5 : (tl2 p.A (φ i) (φ j) l).length ≤ 3 := by
    refine Nat.le_of_not_lt fun e => ?_
    rw [ct 4 e] at h4; cases h4
  have hA : p.A (φ i) (φ j) = true := by
    cases e : p.A (φ i) (φ j) with
    | true => rfl
    | false => rw [e] at hlt; simp at hlt; omega
  rw [← I.ha _ _ hi hj, hA] at hc
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨z0, hk⟩ := hc
  have hk := allLt_iff hk
  obtain ⟨d, hd⟩ : ∃ d, d ∈ tl1 p.A (φ i) (φ j) l := by
    refine List.exists_mem_of_length_pos ?_; omega
  rw [tl1, List.mem_filter] at hd
  obtain ⟨dl, hd⟩ := hd
  have b1 := hl.bm d dl; have b2 := hl.bk d dl
  rcases in_or (N := N) (φ := φ) d with ⟨t, ht, rfl⟩ | o
  · have := I.one_bit hi hj ht (by rintro rfl; exact hl.nm dl) (by rintro rfl; exact hl.nk dl) hd b1 b2
    rw [beq_iff_eq.1 z0] at this; simp at this
  · rcases I.out d o with h | ⟨x, y, h1, h2, h3⟩
    · have a1 : p.A (φ i) d = false := by rw [I.wf.sA]; exact h _
      have a2 : p.A (φ j) d = false := by rw [I.wf.sA]; exact h _
      rw [a1, a2] at hd; cases hd
    · obtain ⟨m, n, hm, hn, rfl, rfl, e⟩ := I.hh h3
      have hk := hk m hm
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hk
      rw [I.wf.sB] at h2
      by_cases c1 : p.A (φ i) d = true
      · have := I.inj _ _ hi hn ((h1 (φ i)).1 (by rw [I.wf.sA]; exact c1)); subst this
        rcases hk.1 with q | q
        · rw [beq_iff_eq.1 q] at h2; rw [h2] at b2; cases b2
        · rw [e] at q; cases q
      · have c2 : p.A (φ j) d = true := by
          rw [nb c1] at hd; simpa using hd
        have := I.inj _ _ hj hn ((h1 (φ j)).1 (by rw [I.wf.sA]; exact c2)); subst this
        rcases hk.2 with q | q
        · rw [beq_iff_eq.1 q] at h2; rw [h2] at b1; cases b1
        · rw [e] at q; cases q

theorem Inv.few_pair (I : Inv N A B φ p) (hO : ∀ z, Outside N φ z → ∀ v, p.A z v = false)
    {i j l} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (hc : fewc A B i j = true) (h0 : p.B (φ i) (φ j) = false) (hl : Pg p (φ i) (φ j) l) :
    (p.A (φ i) (φ j)).toNat + pg p.A (φ i) (φ j) l ≤ 5 := by
  obtain ⟨e1, e2⟩ := pg_eq p.A (φ i) (φ j) l
  rw [hl.len] at e2
  have hab := tl (p.A (φ i) (φ j))
  refine Nat.le_of_not_lt fun hlt => ?_
  have ct : ∀ r, r ≤ (tl2 p.A (φ i) (φ j) l).length → has r (two A i j) = true := by
    intro r hr
    refine I.count _ (hl.n.filter _) ?_ hr
    intro q hq
    rw [List.mem_filter, Bool.and_eq_true] at hq
    exact I.common hi hj hij hq.2.1 hq.2.2
  have ct1 : ∀ r, r ≤ (tl1 p.A (φ i) (φ j) l).length → has r (one A B i j) = true := by
    intro r hr
    refine I.count _ (hl.n.filter _) ?_ hr
    intro q hq
    rw [List.mem_filter] at hq
    obtain ⟨dl, hd⟩ := hq
    rcases in_or (N := N) (φ := φ) q with ⟨t, ht, rfl⟩ | o
    · exact ⟨t, ht, rfl, I.one_bit hi hj ht (by rintro rfl; exact hl.nm dl) (by rintro rfl; exact hl.nk dl) hd
        (hl.bm _ dl) (hl.bk _ dl)⟩
    · have a1 : p.A (φ i) q = false := by rw [I.wf.sA]; exact hO _ o _
      have a2 : p.A (φ j) q = false := by rw [I.wf.sA]; exact hO _ o _
      rw [a1, a2] at hd; cases hd
  have h1 := ct 1 (by omega)
  have hz : (two A i j == 0) = false := by
    simp only [has, Bool.and_true, bne_iff_ne] at h1; simpa using h1
  have hB : bit B i j = false := by
    refine nb fun e => ?_
    rw [I.hB _ _ hi hj e] at h0; cases h0
  simp only [fewc, hz, hB, Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨h3, hc⟩ := hc
  have l2 : (tl2 p.A (φ i) (φ j) l).length ≤ 2 := by
    refine Nat.le_of_not_lt fun e => ?_
    rw [ct 3 e] at h3; cases h3
  rw [← I.ha _ _ hi hj] at hc
  by_cases e2' : (tl2 p.A (φ i) (φ j) l).length = 2
  · rw [ct 2 (by omega)] at hc
    cases e : p.A (φ i) (φ j) with
    | true => rw [e] at hc hlt; simp at hlt; rw [Bool.cond_true, Bool.cond_true, ct1 1 (by omega)] at hc; cases hc
    | false => rw [e] at hc hlt; simp at hlt; rw [Bool.cond_true, Bool.cond_false, ct1 2 (by omega)] at hc; cases hc
  · have hA : p.A (φ i) (φ j) = true := by
      cases e : p.A (φ i) (φ j) with
      | true => rfl
      | false => rw [e] at hlt; simp at hlt; omega
    rw [hA] at hc hlt; simp at hlt
    have k3 := ct1 3 (by omega)
    have k1 := ct1 1 (by omega)
    cases q : has 2 (two A i j) with
    | true => rw [q, Bool.cond_true, Bool.cond_true, k1] at hc; cases hc
    | false => rw [q, Bool.cond_false, k3] at hc; cases hc

theorem Inv.codD (I : Inv N A B φ p) {x} (hx : x < N) (hc : codDc N A x = true) : CodD p.A (φ x) := by
  intro w a b c hw ab ac bc h1 h2 h3 h4 h5 h6
  obtain ⟨j, hj, rfl⟩ := I.inside h2 h4 ab
  have := allLt_iff hc j hj
  have hxj : x ≠ j := by rintro rfl; rw [I.wf.iA] at hw; cases hw
  rw [← I.ha _ _ hx hj, hw] at this
  have h3 : has 3 (two A x j) = true := by
    refine I.count [a,b,c] (by simp [*]) ?_ (Nat.le_refl _)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact I.common hx hj hxj h1 h2
    · exact I.common hx hj hxj h3 h4
    · exact I.common hx hj hxj h5 h6
  rw [h3] at this; cases this

theorem Inv.codT (I : Inv N A B φ p) (hO : ∀ z, Outside N φ z → ∀ v, p.A z v = false)
    {x} (hx : x < N) (hc : codTc N A B x = true) : Cod 0 (φ x) p := by
  intro w a b c d hd h0
  have hn := nodup4 hd
  have hs : both p.A (φ x) w a + both p.A (φ x) w b + both p.A (φ x) w c + both p.A (φ x) w d
      = (tl2 p.A (φ x) w [a,b,c,d]).length := by
    have : ∀ l, (l.map (both p.A (φ x) w)).sum = (tl2 p.A (φ x) w l).length := by
      intro l; induction l with
      | nil => rfl
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, ih, tl2, List.filter_cons, both]
        cases p.A (φ x) q <;> cases p.A w q <;> simp <;> omega
    rw [← this]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rcases in_or (N := N) (φ := φ) w with ⟨j, hj, rfl⟩ | o
  · have hxj : x ≠ j := by rintro rfl; exact hd.1 rfl
    have ct : ∀ r, r ≤ (tl2 p.A (φ x) (φ j) [a,b,c,d]).length → has r (two A x j) = true := by
      intro r hr
      refine I.count _ (hn.filter _) ?_ hr
      intro q hq
      rw [List.mem_filter, Bool.and_eq_true] at hq
      exact I.common hx hj hxj hq.2.1 hq.2.2
    have := allLt_iff hc j hj
    have e1 : (j == x) = false := by simp; exact fun e => hxj e.symm
    have hB : bit B x j = false := by
      refine nb fun e => ?_
      rw [I.hB _ _ hx hj e] at h0; cases h0
    simp only [e1, hB, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
    have hab := tl (p.A (φ x) (φ j))
    rcases this with h | ⟨h1, h2⟩
    · have : (tl2 p.A (φ x) (φ j) [a,b,c,d]).length < 1 := by
        refine Nat.lt_of_not_le fun e => ?_
        have := ct 1 e; rw [beq_iff_eq.1 h] at this; simp [has] at this
      omega
    · rw [← I.ha _ _ hx hj] at h2
      have h2 : p.A (φ x) (φ j) = false := by simpa using h2
      have : (tl2 p.A (φ x) (φ j) [a,b,c,d]).length < 2 := by
        refine Nat.lt_of_not_le fun e => ?_
        rw [ct 2 e] at h1; cases h1
      rw [h2]; simp; omega
  · have z := hO w o
    have z' : p.A (φ x) w = false := by rw [I.wf.sA]; exact z _
    simp [both, z, z']
end
end SR
