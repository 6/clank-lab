import Reduction

/-! Ordered single-site walks and a uniform upper envelope for prices. -/
namespace Traffic.Ordered
noncomputable section
open Finset

variable {m : ℕ} {g : Grid} {Y : Prices g.m}

theorem stamp_zero (p : Profile m) : stamp p 0 = 0 := by
  simp [stamp]

theorem stamp_step (p : Profile m) (i : Fin m) :
    stamp p (i.val + 1) = stamp p i.val + p i / (m : ℝ) := by
  unfold stamp
  have hi : (∑ j : Fin m, if j = i then p j else 0) = p i := by simp
  rw [← add_div]
  conv_rhs => lhs; rhs; rw [← hi]
  rw [← sum_add_distrib]
  apply congrArg (fun x : ℝ => x / (m : ℝ))
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp
  · have h' : (j.val < i.val + 1) ↔ (j.val < i.val) := by omega
    simp [h, h']

theorem stamp_mono {p q : Profile m} (hpq : ∀ i, p i ≤ q i) (k : ℕ) :
    stamp p k ≤ stamp q k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  split
  · exact hpq i
  · exact le_rfl

/-- Fully served road at zero delay under cumulative domination. -/
theorem full_service_zero (h : Tests g Y) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q)
    (hc : ∀ k ≤ g.m, stamp p k ≤ stamp q k) :
    max 0 (Y.h q - Y.h p) ≤ pay Y p q q := by
  have hz : ∃ k ≤ g.m, (0 : ℝ) = stamp q k - stamp p k :=
    ⟨0, Nat.zero_le _, by simp [stamp_zero]⟩
  have hx : compatible p q 0 q := by
    intro i
    exact Or.inr ⟨by simpa only [sub_zero] using sub_nonneg.mpr (hc i.val i.isLt.le),
      by simpa only [sub_zero] using sub_nonneg.mpr (hc _ i.isLt), rfl⟩
  simpa only [sub_zero] using h.2.2.2 _ _ hp hq 0 le_rfl hz q hx

/-- An equal-slope site at a global maximum of the cumulative difference
can be served alone. The maximum itself supplies an admissible delay. -/
theorem single_tie_max (h : Tests g Y) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q) (i : Fin g.m) (he : p i = q i)
    (hc : ∀ k ≤ g.m, stamp q k - stamp p k ≤ stamp q i.val - stamp p i.val) :
    Y.price p i ≤ Y.price q i := by
  let t := stamp q i.val - stamp p i.val
  have ht : 0 ≤ t := by simpa only [stamp_zero, sub_zero] using hc 0 (Nat.zero_le _)
  let x : Profile g.m := fun j => if j = i then q j else 0
  have hx : compatible p q t x := by
    intro j
    by_cases hj : j = i
    · subst j
      refine Or.inr ⟨by simp [t], ?_, by simp [x]⟩
      simp only [stamp_step, he, t]
      linarith
    · exact Or.inl ⟨sub_nonpos.mpr (hc _ j.isLt.le), sub_nonpos.mpr (hc _ j.isLt),
        by simp [x, hj]⟩
  have hh := (le_max_left _ _).trans
    (h.2.2.2 _ _ hp hq t ht ⟨i.val, i.isLt.le, rfl⟩ x hx)
  have hm : 0 ≤ q i * (Y.price q i - Y.price p i) := by
    simpa [pay, x, ite_mul] using hh
  have hi : 0 < q i := g.pos.trans_le (g.least _ (hq i))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hi)

/-- Past increments may be larger on q, future increments smaller.
Only the cumulative comparisons relative to i are needed. -/
theorem single_tie (h : Tests g Y) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q) (i : Fin g.m) (he : p i = q i)
    (past : ∀ k ≤ i.val, stamp p i.val - stamp p k ≤ stamp q i.val - stamp q k)
    (future : ∀ k, i.val ≤ k → k ≤ g.m →
      stamp q k - stamp q i.val ≤ stamp p k - stamp p i.val) :
    Y.price p i ≤ Y.price q i := by
  apply single_tie_max h hp hq i he
  intro k hk
  rcases le_total k i.val with hki|hik
  · linarith only [past k hki]
  · linarith only [future k hik hk]

/-- Equivalent comparison with the future measured from the end of i. -/
theorem single_tie_after (h : Tests g Y) {p q : Profile g.m}
    (hp : g.has p) (hq : g.has q) (i : Fin g.m) (he : p i = q i)
    (past : ∀ k ≤ i.val, stamp p i.val - stamp p k ≤ stamp q i.val - stamp q k)
    (future : ∀ k, i.val+1 ≤ k → k ≤ g.m →
      stamp q k - stamp q (i.val+1) ≤ stamp p k - stamp p (i.val+1)) :
    Y.price p i ≤ Y.price q i := by
  apply single_tie h hp hq i he past
  intro k hik hk
  rcases hik.eq_or_lt with rfl|hlt
  · simp
  · have hf := future k hlt hk
    rw [stamp_step, stamp_step, he] at hf
    linarith only [hf]

/-- Pointwise order on an interval implies cumulative order on that interval. -/
theorem stretch_le {p q : Profile m} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m)
    (hpq : ∀ j : Fin m, a ≤ j.val → j.val < b → p j ≤ q j) :
    stamp p b - stamp p a ≤ stamp q b - stamp q a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := ih (by omega) (fun j hj hj' => hpq j hj (by omega))
    let j : Fin m := ⟨b, hb⟩
    have hj := div_le_div_of_nonneg_right (hpq j hab (Nat.lt_succ_self b))
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    change stamp p (j.val + 1) - _ ≤ stamp q (j.val + 1) - _
    rw [stamp_step, stamp_step]
    change stamp p j.val - _ ≤ stamp q j.val - _ at h
    linarith only [h, hj]

/-- The profile at the beginning of turn k. -/
def walk (g : Grid) (k : ℕ) : Profile g.m :=
  fun j => if j.val < k then 1 else g.s

/-- The intermediate profile during the turn at i. -/
def turn (g : Grid) (i : Fin g.m) (r : ℝ) : Profile g.m :=
  fun j => if j < i then 1 else if j = i then r else g.s

theorem turn_has (i : Fin g.m) {r : ℝ} (hr : r ∈ g.S) : g.has (turn g i r) := by
  intro j
  unfold turn
  split
  · exact g.topMem
  · split
    · exact hr
    · exact g.botMem

@[simp] theorem turn_at (i : Fin g.m) (r : ℝ) : turn g i r i = r := by
  simp [turn]

theorem turn_start (i : Fin g.m) : turn g i g.s = walk g i.val := by
  funext j
  simp [turn, walk]

theorem turn_end (i : Fin g.m) : turn g i 1 = walk g (i.val + 1) := by
  funext j
  unfold turn walk
  split_ifs <;> first | rfl | omega

theorem turn_else (i j : Fin g.m) (hji : j ≠ i) (r t : ℝ) :
    turn g i r j = turn g i t j := by
  simp [turn, hji]

theorem turn_mono (i : Fin g.m) {r t : ℝ} (hrt : r ≤ t) (j : Fin g.m) :
    turn g i r j ≤ turn g i t j := by
  by_cases h : j = i
  · simpa [h] using hrt
  · exact (turn_else i j h r t).le

theorem earlier_sign (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t)
    {i j : Fin g.m} (hj : j < i) :
    Y.price (turn g i t) j ≤ Y.price (turn g i r) j := by
  refine single_tie h (turn_has i ht) (turn_has i hr) j (turn_else _ _ hj.ne _ _) ?_ ?_
  · intro k hk
    exact stretch_le hk j.isLt.le fun a _ ha =>
      (turn_else i a (by omega) t r).le
  · intro k hjk hk
    exact stretch_le hjk hk fun a _ _ => turn_mono i hrt a

theorem later_sign (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t)
    {i j : Fin g.m} (hj : i < j) :
    Y.price (turn g i r) j ≤ Y.price (turn g i t) j := by
  refine single_tie h (turn_has i hr) (turn_has i ht) j (turn_else _ _ hj.ne' _ _) ?_ ?_
  · intro k hk
    exact stretch_le hk j.isLt.le fun a _ _ => turn_mono i hrt a
  · intro k hjk hk
    exact stretch_le hjk hk fun a ha _ => (turn_else i a (by omega) t r).le

def total (Y : Prices m) (p : Profile m) : ℝ := ∑ j, Y.price p j

def suffix (Y : Prices m) (p : Profile m) (k : ℕ) : ℝ :=
  ∑ j, if k ≤ j.val then Y.price p j else 0

theorem suffix_step (Y : Prices m) (p : Profile m) (i : Fin m) :
    suffix Y p i.val = Y.price p i + suffix Y p (i.val+1) := by
  have hi : (∑ j : Fin m, if j = i then Y.price p j else 0) = Y.price p i := by simp
  unfold suffix
  conv_rhs => lhs; rw [← hi]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> first | omega | simp

theorem turn_payment (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t) (i : Fin g.m) :
    0 ≤ pay Y (turn g i r) (turn g i t) (turn g i t) :=
  (le_max_left _ _).trans (full_service_zero h (turn_has i hr) (turn_has i ht)
    (fun k _ => stamp_mono (turn_mono i hrt) k))

theorem total_mono (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t) (ht1 : t ≤ 1) (i : Fin g.m) :
    total Y (turn g i r) ≤ total Y (turn g i t) := by
  have hst := g.least _ ht
  have hpos := g.pos.trans_le hst
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  apply (turn_payment h hr ht hrt i).trans
  unfold pay total
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy j i with hj|rfl|hj
  · have hn := sub_nonpos.mpr (earlier_sign h hr ht hrt hj)
    exact mul_le_mul_of_nonpos_right (by simpa [turn, hj] using ht1) hn
  · rw [turn_at]
  · have hn := sub_nonneg.mpr (later_sign h hr ht hrt hj)
    exact mul_le_mul_of_nonneg_right (by simpa [turn, hj.not_gt, hj.ne'] using hst) hn

theorem suffix_mono (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t) (i : Fin g.m) :
    suffix Y (turn g i r) (i.val+1) ≤ suffix Y (turn g i t) (i.val+1) := by
  apply sum_le_sum
  intro j _
  split
  · exact later_sign h hr ht hrt (by omega)
  · exact le_rfl


/-- The exact decomposition of the payment, including the suffix charge. -/
theorem turn_account (Y : Prices g.m) (i : Fin g.m) (r t : ℝ) :
    pay Y (turn g i r) (turn g i t) (turn g i t) =
    total Y (turn g i t) - total Y (turn g i r) -
      (1-t) * (Y.price (turn g i t) i - Y.price (turn g i r) i) -
      (1-g.s) * (suffix Y (turn g i t) (i.val+1) - suffix Y (turn g i r) (i.val+1)) := by
  let p := turn g i r
  let q := turn g i t
  have he : (∑ j, if j = i then Y.price q j - Y.price p j else 0) =
      Y.price (turn g i t) i - Y.price (turn g i r) i := by simp [p, q]
  rw [← he]
  unfold total suffix pay
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj|rfl|hj
  · have hn : ¬i.val+1 ≤ j.val := by omega
    simp [turn, hj, hj.ne, hn]
  · simp [p, q]
    ring
  · have hn : i.val+1 ≤ j.val := hj
    simp only [ite_eq_right hj.ne', ite_eq_left hn]
    have ht : turn g i t j = g.s := by simp [turn, hj.not_gt, hj.ne']
    rw [ht]
    ring

theorem own_charge (h : Tests g Y) {r t : ℝ}
    (hr : r ∈ g.S) (ht : t ∈ g.S) (hrt : r ≤ t) (i : Fin g.m) :
    (1-t) * (Y.price (turn g i t) i - Y.price (turn g i r) i) ≤
      total Y (turn g i t) - total Y (turn g i r) := by
  have hpay := turn_payment h hr ht hrt i
  rw [turn_account] at hpay
  have hc := mul_nonneg (sub_nonneg.mpr (g.least _ g.topMem))
    (sub_nonneg.mpr (suffix_mono h hr ht hrt i))
  linarith only [hpay, hc]

theorem suffix_charge (h : Tests g Y) (hs : g.s ≤ 1/2) (i : Fin g.m) :
    suffix Y (walk g (i.val+1)) (i.val+1) - suffix Y (walk g i.val) (i.val+1) ≤
      2 * (total Y (walk g (i.val+1)) - total Y (walk g i.val)) := by
  have hs1 := g.least _ g.topMem
  have hpay := turn_payment h g.botMem g.topMem hs1 i
  rw [turn_account, sub_self, zero_mul, sub_zero] at hpay
  have hc := mul_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr (suffix_mono h g.botMem g.topMem hs1 i))
  rw [← turn_start, ← turn_end]
  linarith only [hc, hpay]


theorem walk_has (g : Grid) (k : ℕ) : g.has (walk g k) := by
  intro j
  unfold walk
  split
  · exact g.topMem
  · exact g.botMem

theorem walk_mono (h : Tests g Y) (i : Fin g.m) :
    total Y (walk g i.val) ≤ total Y (walk g (i.val+1)) := by
  rw [← turn_start, ← turn_end]
  exact total_mono h g.botMem g.topMem (g.least _ g.topMem) le_rfl i

theorem initial_nonneg (h : Tests g Y) (i : Fin g.m) :
    0 ≤ Y.price (walk g i.val) i := by
  have hp : g.has (flat g.m g.s) := fun _ => g.botMem
  have hs : Y.price (flat g.m g.s) i ≤ Y.price (walk g i.val) i := by
    refine single_tie h hp (walk_has _ _) i (by simp [flat, walk]) ?_ ?_
    · intro k hk
      exact stretch_le hk i.isLt.le fun j _ _ => g.least _ (walk_has g i.val j)
    · intro k hik hk
      apply stretch_le hik hk
      intro j hj _
      simp [walk, flat, hj.not_gt]
  rw [h.2.1] at hs
  exact hs

theorem turn_prefix (i : Fin g.m) (r : ℝ) (k : ℕ) (hk : k ≤ i.val) :
    stamp (turn g i r) k = (k : ℝ) / (g.m : ℝ) := by
  induction k with
  | zero => simp [stamp_zero]
  | succ k ih =>
    let j : Fin g.m := ⟨k, lt_of_lt_of_le hk i.isLt.le⟩
    have hji : j < i := hk
    have ht : turn g i r j = 1 := by simp [turn, hji]
    change stamp _ (j.val + 1) = _
    rw [stamp_step, ht, ih (by omega), ← add_div, Nat.cast_succ]

/-- Replace the past by ones and the future by the least slope. -/
theorem price_le_turn (h : Tests g Y) {p : Profile g.m} (hp : g.has p) (i : Fin g.m)
    (ha : ∀ k ≤ i.val, stamp p i.val - stamp p k ≤ ((i.val : ℝ)-k)/(g.m : ℝ)) :
    Y.price p i ≤ Y.price (turn g i (p i)) i := by
  refine single_tie h hp (turn_has i (hp i)) i (turn_at i _).symm ?_ ?_
  · intro k hk
    rw [turn_prefix i _ _ le_rfl, turn_prefix i _ _ hk, ← sub_div]
    exact ha k hk
  · intro k hik hk
    apply stretch_le hik hk
    intro j hj _
    by_cases hji : j = i
    · simp [hji]
    · have hgt : ¬j < i := by omega
      simpa [turn, hgt, hji] using g.least _ (hp j)

/-- A single envelope for all admissible histories and own slopes. -/
def envelope (g : Grid) (Y : Prices g.m) (d : ℝ) (i : Fin g.m) : ℝ :=
  Y.price (walk g i.val) i +
    (total Y (walk g (i.val+1)) - total Y (walk g i.val)) / (1-d)

theorem envelope_nonneg (h : Tests g Y) {d : ℝ} (hd : d < 1) (i : Fin g.m) :
    0 ≤ envelope g Y d i :=
  add_nonneg (initial_nonneg h i)
    (div_nonneg (sub_nonneg.mpr (walk_mono h i)) (sub_nonneg.mpr hd.le))

theorem turn_le_envelope (h : Tests g Y) {d : ℝ} (hd : d < 1) (i : Fin g.m)
    {r : ℝ} (hr : r ∈ g.S) (hrd : r ≤ d) :
    Y.price (turn g i r) i ≤ envelope g Y d i := by
  have hh := own_charge h g.botMem hr (g.least _ hr) i
  have hm := total_mono h hr g.topMem (hrd.trans hd.le) le_rfl i
  have hw := sub_nonneg.mpr (walk_mono h i)
  unfold envelope
  apply sub_le_iff_le_add'.mp
  rw [← turn_start, ← turn_end] at hw ⊢
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  by_cases hb : 0 ≤ Y.price (turn g i r) i - Y.price (turn g i g.s) i
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hrd 1) hb).trans
      (hh.trans (by gcongr))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (sub_nonneg.mpr hd.le)).trans hw


/-- Subtract the prices still due on the unvisited suffix. -/
def potential (g : Grid) (Y : Prices g.m) (d : ℝ) (k : ℕ) : ℝ :=
  (2 + 1/(1-d)) * total Y (walk g k) - suffix Y (walk g k) k

theorem envelope_step (h : Tests g Y) (hs : g.s ≤ 1/2) (d : ℝ) (i : Fin g.m) :
    envelope g Y d i ≤ potential g Y d (i.val+1) - potential g Y d i.val := by
  unfold envelope potential
  rw [suffix_step Y (walk g i.val) i, ← one_div_mul_eq_div]
  linarith only [suffix_charge h hs i]

theorem potential_zero (h : Tests g Y) (d : ℝ) : potential g Y d 0 = 0 := by
  have he : walk g 0 = flat g.m g.s := by funext i; simp [walk, flat]
  simp [potential, total, suffix, he, h.2.1, flat]

theorem potential_end (h : Tests g Y) {d : ℝ} (hd : d < 1) :
    potential g Y d g.m ≤ 2 + 1/(1-d) := by
  have he : walk g g.m = flat g.m 1 := by funext i; simp [walk, flat, i.isLt]
  have hz : suffix Y (walk g g.m) g.m = 0 := by
    apply sum_eq_zero
    intro i _
    simp [i.isLt.not_ge]
  unfold potential
  rw [hz, sub_zero, he]
  have hpos : 0 ≤ 2 + 1 / (1-d) := by
    have : 0 < 1-d := sub_pos.mpr hd
    positivity
  exact mul_le_of_le_one_right hpos h.2.2.1

theorem envelope_sum (h : Tests g Y) (hs : g.s ≤ 1/2) {d : ℝ} (hd : d < 1) :
    (∑ i, envelope g Y d i) ≤ 2 + 1/(1-d) := by
  let V := potential g Y d
  calc
    _ ≤ ∑ i : Fin g.m, (V (i.val+1) - V i.val) :=
      sum_le_sum fun i _ => envelope_step h hs d i
    _ = V g.m - V 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => V (k+1) - V k), sum_range_sub]
    _ ≤ _ := by
      unfold V
      rw [potential_zero h d, sub_zero]
      exact potential_end h hd

/-- The comparison bounds the price itself, before multiplication by the slope.
No membership of d in the grid is required. -/
theorem upper_envelope (h : Tests g Y) (hs : g.s ≤ 1/2) {d : ℝ}
    (_hsd : g.s ≤ d) (hd : d < 1) :
    ∃ W : Fin g.m → ℝ, (∀ i, 0 ≤ W i) ∧ (∑ i, W i) ≤ 2+1/(1-d) ∧
      ∀ p, g.has p → ∀ i, p i ≤ d →
      (∀ k ≤ i.val, stamp p i.val - stamp p k ≤ ((i.val : ℝ)-k)/(g.m : ℝ)) →
      Y.price p i ≤ W i := by
  refine ⟨envelope g Y d, envelope_nonneg h hd, envelope_sum h hs hd, ?_⟩
  intro p hp i hi ha
  exact (price_le_turn h hp i ha).trans (turn_le_envelope h hd i (hp i) hi)

end
end Traffic.Ordered

#print axioms Traffic.Ordered.full_service_zero
#print axioms Traffic.Ordered.single_tie_max
#print axioms Traffic.Ordered.single_tie
#print axioms Traffic.Ordered.single_tie_after
#print axioms Traffic.Ordered.price_le_turn
#print axioms Traffic.Ordered.turn_le_envelope
#print axioms Traffic.Ordered.envelope_sum
#print axioms Traffic.Ordered.upper_envelope
