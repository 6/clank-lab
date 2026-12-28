import Ordered

/-! Two roads for a fixed excursion. -/
namespace Traffic.ExRoads
noncomputable section
open Finset

variable {m : ℕ} {g : Grid}

/-- Cuts in the phase indices. Each cut is the first position of the next block. -/
structure Cuts (m : ℕ) where
  start : ℕ
  mid : ℕ
  stop : ℕ
  sm : start ≤ mid
  me : mid ≤ stop
  bound : stop ≤ m

namespace Cuts
variable (c : Cuts m)

def I := univ.filter fun i : Fin m => c.start ≤ i.val ∧ i.val < c.mid
def R := univ.filter fun i : Fin m => c.mid ≤ i.val ∧ i.val < c.stop
def T := univ.filter fun i : Fin m => c.stop ≤ i.val

@[simp] lemma mem_I (i : Fin m) : i ∈ c.I ↔ c.start ≤ i.val ∧ i.val < c.mid := by simp [I]
@[simp] lemma mem_R (i : Fin m) : i ∈ c.R ↔ c.mid ≤ i.val ∧ i.val < c.stop := by simp [R]
@[simp] lemma mem_T (i : Fin m) : i ∈ c.T ↔ c.stop ≤ i.val := by simp [T]

lemma start_le : c.start ≤ m := c.sm.trans (c.me.trans c.bound)

lemma partition (i : Fin m) : i.val < c.start ∨ i ∈ c.I ∨ i ∈ c.R ∨ i ∈ c.T := by
  simp only [mem_I, mem_R, mem_T]
  omega

lemma sum_tail (f : Profile m) :
    (∑ i, if c.start ≤ i.val then f i else 0) =
      (∑ i ∈ c.I, f i) + (∑ i ∈ c.R, f i) + ∑ i ∈ c.T, f i := by
  unfold I R T
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := c.sm
  have := c.me
  split_ifs <;> first | omega | simp

end Cuts

/-- The numerical slack may be zero because the tests allow saturated ties. -/
structure Shape (g : Grid) (c : Cuts g.m) (X : Profile g.m) (a d u U : ℝ) : Prop where
  has : g.has X
  initial : ∀ i : Fin g.m, i.val < c.start → X i = 1
  buffer : ∀ i ∈ c.I, X i = a
  region : ∀ i ∈ c.R, u ≤ X i ∧ X i ≤ U
  last : ∀ i ∈ c.T, X i = g.s
  su : g.s ≤ u
  ua : u ≤ a
  ad : a ≤ d
  d1 : d < 1
  top : 1 ≤ U
  grid : d ∈ g.S
  gap : (c.R.card : ℝ) * U ≤ (c.I.card : ℝ) * (d - a)
  small : 2 * g.s * U ≤ u * d

/-- Only buffers and tails of X require prior price comparisons. -/
structure LocalBounds (c : Cuts m) (Φ : Prices m) (X W : Profile m) (a : ℝ) : Prop where
  buffer : ∀ i ∈ c.I, Φ.price (flat m a) i ≤ Φ.price X i ∧ Φ.price X i ≤ W i
  last : ∀ i ∈ c.T, 0 ≤ Φ.price X i ∧ Φ.price X i ≤ W i

structure Envelope (g : Grid) (Φ : Prices g.m) (W : Profile g.m) (d B : ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  total : (∑ i, W i) ≤ B
  upper : ∀ p, g.has p → (∀ i, p i ≤ 1) → ∀ i, p i ≤ d → Φ.price p i ≤ W i

variable {Φ : Prices g.m} {c : Cuts g.m} {X W : Profile g.m} {a d u U B : ℝ}

lemma Envelope.of_stretches (hn : ∀ i, 0 ≤ W i) (ht : (∑ i, W i) ≤ B)
    (he : ∀ p, g.has p → ∀ i, p i ≤ d →
      (∀ k ≤ i.val, stamp p i.val - stamp p k ≤ ((i.val : ℝ)-k)/(g.m : ℝ)) →
      Φ.price p i ≤ W i) : Envelope g Φ W d B := by
  refine ⟨hn, ht, ?_⟩
  intro p hp h1 i hi
  apply he p hp i hi
  intro k hk
  have hl : stamp p i.val - stamp p k ≤
      stamp (Ordered.turn g i 1) i.val - stamp (Ordered.turn g i 1) k := by
    apply Ordered.stretch_le hk i.isLt.le
    intro j _ hj
    have hji : j < i := hj
    simpa [Ordered.turn, hji] using h1 j
  rwa [Ordered.turn_prefix i 1 _ le_rfl, Ordered.turn_prefix i 1 _ hk, ← sub_div] at hl

theorem ordered_envelope (h : Tests g Φ) (hs : g.s ≤ 1/2) (hsd : g.s ≤ d) (hd : d < 1) :
    ∃ W, Envelope g Φ W d (2 + 1/(1-d)) := by
  obtain ⟨W, hn, ht, he⟩ := Ordered.upper_envelope h hs hsd hd
  exact ⟨W, Envelope.of_stretches hn ht he⟩

/-- A named choice of W for use with comparisons on X itself. -/
theorem canonical_envelope (h : Tests g Φ) (hs : g.s ≤ 1/2) (hd : d < 1) :
    Envelope g Φ (Ordered.envelope g Φ d) d (2 + 1/(1-d)) := by
  refine Envelope.of_stretches (Ordered.envelope_nonneg h hd) (Ordered.envelope_sum h hs hd) ?_
  intro p hp i hi ha
  exact (Ordered.price_le_turn h hp i ha).trans (Ordered.turn_le_envelope h hd i (hp i) hi)

/-- Run a road from the cut onwards. The delay is the label excess at the cut. -/
lemma tail_test (h : Tests g Φ) (c : Cuts g.m) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q)
    (early : ∀ k ≤ c.start, stamp q k - stamp p k ≤ stamp q c.start - stamp p c.start)
    (late : ∀ k, c.start ≤ k → k ≤ g.m →
      stamp q c.start - stamp p c.start ≤ stamp q k - stamp p k) :
    0 ≤ (∑ i ∈ c.I, q i * (Φ.price q i - Φ.price p i)) +
      (∑ i ∈ c.R, q i * (Φ.price q i - Φ.price p i)) +
       ∑ i ∈ c.T, q i * (Φ.price q i - Φ.price p i) := by
  let x : Profile g.m := fun i => if c.start ≤ i.val then q i else 0
  let δ := stamp q c.start - stamp p c.start
  have hδ : 0 ≤ δ := by simpa [Ordered.stamp_zero, δ] using early 0 (Nat.zero_le _)
  have hx : compatible p q δ x := by
    intro i
    by_cases hi : c.start ≤ i.val
    · exact Or.inr ⟨sub_nonneg.mpr (late _ hi i.isLt.le),
        sub_nonneg.mpr (late _ (by omega) i.isLt), ite_eq_left hi⟩
    · exact Or.inl ⟨sub_nonpos.mpr (early _ (by omega)),
        sub_nonpos.mpr (early _ (by omega)), ite_eq_right hi⟩
  have ht := (le_max_left _ _).trans (h.2.2.2 p q hp hq δ hδ ⟨_, c.start_le, rfl⟩ x hx)
  rw [← c.sum_tail (fun i => q i * (Φ.price q i - Φ.price p i))]
  simpa only [pay, x, ite_mul, zero_mul] using ht

/-- The sign-selecting destination of the second road. -/
def Y (g : Grid) (c : Cuts g.m) (Φ : Prices g.m) (X : Profile g.m) (d : ℝ) : Profile g.m :=
  fun i => if i.val < c.start then 1
    else if i ∈ c.I ∨ (i ∈ c.R ∧ 0 < Φ.price X i) then d else g.s

lemma Y_buffer {i : Fin g.m} (hi : i ∈ c.I) : Y g c Φ X d i = d := by
  rw [Y, ite_eq_right (not_lt.mpr ((c.mem_I i).mp hi).1), ite_eq_left (Or.inl hi)]

lemma Y_region {i : Fin g.m} (hi : i ∈ c.R) :
    Y g c Φ X d i = if 0 < Φ.price X i then d else g.s := by
  have hm := ((c.mem_R i).mp hi).1
  have hn : i ∉ c.I := fun h => (not_lt.mpr hm) ((c.mem_I i).mp h).2
  simp only [Y, ite_eq_right (not_lt.mpr (c.sm.trans hm)), hn, hi, true_and, false_or]

lemma Y_last {i : Fin g.m} (hi : i ∈ c.T) : Y g c Φ X d i = g.s := by
  have hm := c.me.trans ((c.mem_T i).mp hi)
  have hn : i ∉ c.I := fun h => (not_lt.mpr hm) ((c.mem_I i).mp h).2
  have hr : i ∉ c.R := fun h => (not_lt.mpr ((c.mem_T i).mp hi)) ((c.mem_R i).mp h).2
  simp only [Y, ite_eq_right (not_lt.mpr (c.sm.trans hm)), hn, hr, false_and, or_self, ite_false]

namespace Shape

lemma sd (H : Shape g c X a d u U) : g.s ≤ d := H.su.trans (H.ua.trans H.ad)

lemma Y_has (H : Shape g c X a d u U) (Φ : Prices g.m) : g.has (Y g c Φ X d) := by
  intro i
  unfold Y
  split_ifs
  · exact g.topMem
  · exact H.grid
  · exact g.botMem

lemma Y_le (H : Shape g c X a d u U) (Φ : Prices g.m) (i : Fin g.m) :
    Y g c Φ X d i ≤ 1 := by
  unfold Y
  split_ifs
  · exact le_rfl
  · exact H.d1.le
  · exact g.least _ g.topMem

lemma prefix_eq (H : Shape g c X a d u U) (Φ : Prices g.m) {k : ℕ} (hk : k ≤ c.start) :
    stamp (Y g c Φ X d) k = stamp X k := by
  unfold stamp
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi
    exact (ite_eq_left (hi.trans_le hk)).trans (H.initial i (hi.trans_le hk)).symm
  · rfl

/-- Before the end of the buffer compare slopes. Afterwards pay for all of R,
even positions still beyond k, from the full gain on I. -/
theorem dominates (H : Shape g c X a d u U) (Φ : Prices g.m) (k : ℕ) (hk : k ≤ g.m) :
    stamp X k ≤ stamp (Y g c Φ X d) k := by
  by_cases hkm : k ≤ c.mid
  · have he : stamp X k - stamp X 0 ≤ stamp (Y g c Φ X d) k - stamp (Y g c Φ X d) 0 := by
      apply Ordered.stretch_le (Nat.zero_le _) hk
      intro i _ hi
      by_cases hs : i.val < c.start
      · simp [Y, hs, H.initial i hs]
      · have hI := (c.mem_I i).mpr ⟨le_of_not_gt hs, hi.trans_le hkm⟩
        rw [H.buffer i hI, Y_buffer hI]
        exact H.ad
    simpa only [Ordered.stamp_zero, sub_zero] using he
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb : 0 ≤ ∑ i : Fin g.m,
      ((if i ∈ c.I then d-a else 0) - (if i ∈ c.R then U else 0)) := by
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
    simpa [nsmul_eq_mul, mul_sub, Cuts.R, Cuts.I] using sub_nonneg.mpr H.gap
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine hb.trans (sum_le_sum ?_)
  intro i _
  have hU := le_trans zero_le_one H.top
  have hy := g.pos.le.trans (g.least _ (H.Y_has Φ i))
  have hsm := c.sm
  have hme := c.me
  rcases c.partition i with hi | hi | hi | hi
  · have hI : i ∉ c.I := by simp only [Cuts.mem_I]; omega
    have hR : i ∉ c.R := by simp only [Cuts.mem_R]; omega
    simp only [ite_eq_right hI, ite_eq_right hR, Y, ite_eq_left hi, H.initial i hi, sub_self, le_refl]
  · have him := ((c.mem_I i).mp hi).2
    have hR : i ∉ c.R := by simp only [Cuts.mem_R]; omega
    rw [ite_eq_left hi, ite_eq_right hR, ite_eq_left (show i.val < k by omega), ite_eq_left (show i.val < k by omega),
      H.buffer i hi, Y_buffer hi, sub_zero]
  · have him := ((c.mem_R i).mp hi).1
    have hI : i ∉ c.I := by simp only [Cuts.mem_I]; omega
    rw [ite_eq_right hI, ite_eq_left hi]
    split <;> linarith only [hy, (H.region i hi).2, hU]
  · have hie := (c.mem_T i).mp hi
    have hI : i ∉ c.I := by simp only [Cuts.mem_I]; omega
    have hR : i ∉ c.R := by simp only [Cuts.mem_R]; omega
    simp only [ite_eq_right hI, ite_eq_right hR, Y_last hi, H.last i hi, sub_self, le_refl]

end Shape

def P (c : Cuts m) (Φ : Prices m) (X : Profile m) : ℝ :=
  ∑ i ∈ c.R, max (Φ.price X i) 0

def N (c : Cuts m) (Φ : Prices m) (X : Profile m) : ℝ :=
  ∑ i ∈ c.R, max (-Φ.price X i) 0

def F (g : Grid) (c : Cuts g.m) (W : Profile g.m) (B : ℝ) : ℝ :=
  (∑ i ∈ c.I, W i) + g.s * B

def E (g : Grid) (c : Cuts g.m) (Φ : Prices g.m) (W : Profile g.m) (a B : ℝ) : ℝ :=
  (∑ i ∈ c.I ∪ c.R, W i) + g.s * B + ∑ i ∈ c.I, |Φ.price (flat g.m a) i|

lemma tail_budget (w : Envelope g Φ W d B) :
    (∑ i ∈ c.T, g.s * W i) ≤ g.s * B := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ g.pos.le
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ c.T) (fun i _ _ => w.nn i)).trans w.total

lemma scaled_upper {t z v : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : z ≤ v) (hv : 0 ≤ v) :
    t * z ≤ v :=
  (mul_le_mul_of_nonneg_left hz ht).trans (mul_le_of_le_one_left hv ht1)

/-- (3), from the bottom profile to X. -/
theorem first_road (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a) :
    u * N c Φ X ≤ U * P c Φ X + F g c W B := by
  let p := flat g.m g.s
  have hp : g.has p := fun _ => g.botMem
  have hdif : ∀ j k : ℕ, j ≤ k → k ≤ g.m → stamp X j - stamp p j ≤ stamp X k - stamp p k := by
    intro j k hj hk
    have hle : stamp p k - stamp p j ≤ stamp X k - stamp X j :=
      Ordered.stretch_le hj hk (fun i _ _ => g.least _ (H.has i))
    linarith only [hle]
  have ht := tail_test h c hp H.has (fun k hk => hdif k _ hk c.start_le)
    (fun k hk hkm => hdif _ k hk hkm)
  simp only [p, h.2.1, flat, sub_zero] at ht
  have hi : (∑ i ∈ c.I, X i * Φ.price X i) ≤ ∑ i ∈ c.I, W i := by
    apply sum_le_sum
    intro i hi
    rw [H.buffer i hi]
    exact scaled_upper (g.pos.le.trans (H.su.trans H.ua)) (H.ad.trans H.d1.le)
      (l.buffer i hi).2 (w.nn i)
  have hr : (∑ i ∈ c.R, X i * Φ.price X i) ≤ U * P c Φ X - u * N c Φ X := by
    unfold P N
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    by_cases hz : 0 ≤ Φ.price X i
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (H.region i hi).2 hz
    · have hz' := le_of_not_ge hz
      rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), mul_zero, mul_neg,
        zero_sub, neg_neg]
      exact mul_le_mul_of_nonpos_right (H.region i hi).1 hz'
  have he : (∑ i ∈ c.T, X i * Φ.price X i) ≤ g.s * B := by
    refine le_trans (sum_le_sum ?_) (tail_budget (c := c) w)
    intro i hi
    rw [H.last i hi]
    exact mul_le_mul_of_nonneg_left (l.last i hi).2 g.pos.le
  unfold F
  linarith only [ht, hi, hr, he]

/-- The second road charges the positive part at d and the negative part at s. -/
lemma sign_charge {i : Fin g.m} (hi : i ∈ c.R) :
    Y g c Φ X d i * Φ.price X i =
      d * max (Φ.price X i) 0 - g.s * max (-Φ.price X i) 0 := by
  rw [Y_region hi]
  split
  · rename_i hz
    rw [max_eq_left hz.le, max_eq_right (neg_nonpos.mpr hz.le), mul_zero, sub_zero]
  · rename_i hz
    have he := le_of_not_gt hz
    rw [max_eq_right he, max_eq_left (neg_nonneg.mpr he), mul_zero, mul_neg, zero_sub, neg_neg]

/-- First inequality of (4), from X to the sign-dependent profile. -/
theorem second_road (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a) :
    d * P c Φ X ≤ E g c Φ W a B + g.s * N c Φ X := by
  let q := Y g c Φ X d
  have ht := tail_test h c H.has (H.Y_has Φ)
    (by
      intro k hk
      rw [H.prefix_eq Φ hk, H.prefix_eq Φ le_rfl, sub_self, sub_self])
    (by
      intro k _ hk
      rw [H.prefix_eq Φ le_rfl, sub_self]
      exact sub_nonneg.mpr (H.dominates Φ k hk))
  have hq := w.upper q (H.Y_has Φ) (H.Y_le Φ)
  have hqW (i : Fin g.m) (hi : q i ≤ d) : q i * Φ.price q i ≤ W i :=
    scaled_upper (g.pos.le.trans (g.least _ (H.Y_has Φ i))) (H.Y_le Φ i) (hq i hi) (w.nn i)
  have hi : (∑ i ∈ c.I, q i * (Φ.price q i - Φ.price X i)) ≤
      (∑ i ∈ c.I, W i) + ∑ i ∈ c.I, |Φ.price (flat g.m a) i| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hqi : q i = d := Y_buffer hi
    have hn : -Φ.price X i ≤ |Φ.price (flat g.m a) i| :=
      (neg_le_neg (l.buffer i hi).1).trans (neg_le_abs _)
    rw [sub_eq_add_neg, mul_add]
    exact add_le_add (hqW i hqi.le) (scaled_upper (g.pos.le.trans (g.least _ (H.Y_has Φ i)))
      (H.Y_le Φ i) hn (abs_nonneg _))
  have hr : (∑ i ∈ c.R, q i * (Φ.price q i - Φ.price X i)) ≤
      (∑ i ∈ c.R, W i) - (d * P c Φ X - g.s * N c Φ X) := by
    unfold P N
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have hqi : q i ≤ d := by
      dsimp only [q]
      rw [Y_region hi]
      split
      · exact le_rfl
      · exact H.sd
    rw [mul_sub, ← sign_charge hi]
    exact sub_le_sub (hqW i hqi) le_rfl
  have he : (∑ i ∈ c.T, q i * (Φ.price q i - Φ.price X i)) ≤ g.s * B := by
    refine le_trans (sum_le_sum ?_) (tail_budget (c := c) w)
    intro i hi
    have hqi : q i = g.s := Y_last hi
    have hu := hq i (hqi.le.trans H.sd)
    rw [hqi]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (l.last i hi).1).trans hu) g.pos.le
  have disj : Disjoint c.I c.R := by
    apply disjoint_left.mpr
    intro i hi hr
    exact (not_lt.mpr ((c.mem_R i).mp hr).1) ((c.mem_I i).mp hi).2
  unfold E
  rw [sum_union disj]
  dsimp only [q] at hi hr he
  linarith only [ht, hi, hr, he]

/-- Second inequality of (4) after absorption. -/
theorem absorbed (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a) :
    u * d * P c Φ X ≤ 2 * (u * E g c Φ W a B + g.s * F g c W B) := by
  have h₁ := mul_le_mul_of_nonneg_left (first_road h H w l) g.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (second_road h H w l) (g.pos.le.trans H.su)
  have hP : 0 ≤ P c Φ X := sum_nonneg fun _ _ => le_max_right _ _
  have h₃ := mul_le_mul_of_nonneg_right H.small hP
  linarith only [h₁, h₂, h₃]

/-- The entire positive part on R is controlled, so each single price is too. -/
theorem positive_bound (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a) :
    P c Φ X ≤ 2 * (E g c Φ W a B + F g c W B) / d := by
  have hB : 0 ≤ B := (sum_nonneg (fun i _ => w.nn i)).trans w.total
  have hF : 0 ≤ F g c W B :=
    add_nonneg (sum_nonneg fun i _ => w.nn i) (mul_nonneg g.pos.le hB)
  apply (le_div_iff₀ (g.pos.trans_le H.sd)).mpr
  apply le_of_mul_le_mul_left _ (g.pos.trans_le H.su)
  linarith only [absorbed h H w l, mul_le_mul_of_nonneg_right H.su hF]

theorem price_bound (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a) {j : Fin g.m} (hj : j ∈ c.R) :
    Φ.price X j ≤ 2 * (E g c Φ W a B + F g c W B) / d := by
  refine le_trans (le_max_left _ 0) (le_trans ?_ (positive_bound h H w l))
  exact single_le_sum (f := fun i => max (Φ.price X i) 0) (fun _ _ => le_max_right _ _) hj

/-- Specialization with the single ordered walk. The smallness requirement
on the bottom slope already follows from the absorption budget. -/
theorem ordered_price_bound (h : Tests g Φ) (H : Shape g c X a d u U)
    (l : LocalBounds c Φ X (Ordered.envelope g Φ d) a) {j : Fin g.m} (hj : j ∈ c.R) :
    Φ.price X j ≤ 2 * (E g c Φ (Ordered.envelope g Φ d) a (2 + 1/(1-d)) +
      F g c (Ordered.envelope g Φ d) (2 + 1/(1-d))) / d := by
  have hs : g.s ≤ 1/2 := by
    have hu : u ≤ 1 := H.ua.trans (H.ad.trans H.d1.le)
    have h₁ := mul_le_mul_of_nonneg_left H.top (mul_nonneg zero_le_two g.pos.le)
    have h₂ := mul_le_of_le_one_right (g.pos.le.trans H.su) H.d1.le
    linarith only [hu, h₁, h₂, H.small]
  exact price_bound h H (canonical_envelope h hs H.d1) l hj

end
end Traffic.ExRoads

#print axioms Traffic.ExRoads.ordered_envelope
#print axioms Traffic.ExRoads.Shape.dominates
#print axioms Traffic.ExRoads.first_road
#print axioms Traffic.ExRoads.second_road
#print axioms Traffic.ExRoads.absorbed
#print axioms Traffic.ExRoads.positive_bound
#print axioms Traffic.ExRoads.price_bound
#print axioms Traffic.ExRoads.canonical_envelope
#print axioms Traffic.ExRoads.ordered_price_bound
