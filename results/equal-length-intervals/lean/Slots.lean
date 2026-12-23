import Realize

/-! Unit slots, running maxima and the first crossing of a random level. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

/-- The number of the unit slot holding the release time. Slot 0 stays empty. -/
def slot (r : ℕ → ℝ) (i : ℕ) : ℕ := ⌊r i⌋₊ + 1

variable {r w : ℕ → ℝ}

theorem slot_mono {i j : ℕ} (h : r i ≤ r j) : slot r i ≤ slot r j :=
  Nat.add_le_add_right (Nat.floor_mono h) 1

theorem slot_lt {i j : ℕ} (h0 : 0 ≤ r i) (h : r i + 1 ≤ r j) : slot r i < slot r j := by
  have := Nat.floor_mono h
  rw [Nat.floor_add_one h0] at this
  unfold slot; omega

theorem slot_le_succ {i j : ℕ} (h0 : 0 ≤ r i) (h : r j < r i + 1) : slot r j ≤ slot r i + 1 := by
  have := Nat.floor_mono h.le
  rw [Nat.floor_add_one h0] at this
  unfold slot; omega

theorem lt_of_slot {n i j : ℕ} (hr : ∀ i j, i ≤ j → j < n → r i ≤ r j) (hi : i < n)
    (h : slot r i < slot r j) : i < j := by
  by_contra! hc
  exact absurd (slot_mono (hr j i hc hi)) (by omega)

/-- The largest weight, or 0, among the jobs `k < n` with property `q`. -/
def top (w : ℕ → ℝ) (q : ℕ → Prop) : ℕ → ℝ
  | 0 => 0
  | n+1 => if q n then max (top w q n) (w n) else top w q n

variable {q q' : ℕ → Prop}

theorem top_nonneg : ∀ n, 0 ≤ top w q n
  | 0 => le_rfl
  | n+1 => by
    unfold top; split_ifs
    · exact le_max_of_le_left (top_nonneg n)
    · exact top_nonneg n

theorem top_step (n : ℕ) : top w q n ≤ top w q (n+1) := by
  conv_rhs => unfold top
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem top_mono : Monotone (top w q) := monotone_nat_of_le_succ top_step

theorem le_top {k n : ℕ} (hk : k < n) (h : q k) : w k ≤ top w q n := by
  refine le_trans ?_ (top_mono (Nat.succ_le_of_lt hk))
  unfold top; rw [ite_eq_left h]; exact le_max_right _ _

theorem top_le {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ k < n, q k → w k ≤ b) : top w q n ≤ b := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have := ih fun k hk => h k (by omega)
    unfold top; split_ifs with c
    · exact max_le this (h n (by omega) c)
    · exact this

theorem top_le_top {m n : ℕ} (h : ∀ k < m, q k → k < n ∧ q' k) : top w q m ≤ top w q' n :=
  top_le (top_nonneg n) fun k hk c => le_top (h k hk c).1 (h k hk c).2

theorem top_congr {w' : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, w k = w' k ∧ (q k ↔ q' k)) :
    top w q n = top w' q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [top, ih fun k hk => h k (by omega), (h n (by omega)).1, (h n (by omega)).2]

/-- The first job to reach a positive level. -/
theorem crossing {t : ℝ} (ht : 0 < t) {n : ℕ} (h : t ≤ top w q n) :
    ∃ i < n, q i ∧ top w q i < t ∧ t ≤ w i := by
  induction n with
  | zero => exact absurd h (not_le.2 ht)
  | succ n ih =>
    by_cases c : t ≤ top w q n
    · obtain ⟨i, hi, H⟩ := ih c; exact ⟨i, by omega, H⟩
    · unfold top at h; split_ifs at h with hq
      · exact ⟨n, by omega, hq, not_le.1 c, (le_max_iff.1 h).resolve_left c⟩
      · exact absurd h c

/-- Among the jobs of one slot with property `on`, job `k` is the first of largest weight. -/
def Best (r w : ℕ → ℝ) (on : ℕ → Prop) (n k : ℕ) : Prop :=
  on k ∧ (∀ i < k, slot r i = slot r k → on i → w i < w k) ∧
    ∀ i < n, k < i → slot r i = slot r k → on i → w i ≤ w k

theorem Best.anti {on : ℕ → Prop} {n k : ℕ} (h : Best r w on (n+1) k) : Best r w on n k :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (by omega)⟩

theorem Best.unique {on : ℕ → Prop} {n i k : ℕ} (h : Best r w on n i) (h' : Best r w on n k)
    (hi : i < n) (hk : k < n) (s : slot r i = slot r k) : i = k := by
  rcases lt_trichotomy i k with c | c | c
  · exact absurd (h'.2.1 i c s h.1) (not_lt.2 (h.2.2 k hk c s.symm h'.1))
  · exact c
  · exact absurd (h.2.1 k c s.symm h'.1) (not_lt.2 (h'.2.2 i hi c s h.1))

theorem exists_best {on : ℕ → Prop} {n k : ℕ} (hk : k < n) (h : on k) :
    ∃ i < n, slot r i = slot r k ∧ Best r w on n i ∧ w k ≤ w i := by
  let S := (Finset.range n).filter fun i => slot r i = slot r k ∧ on i
  have mem : ∀ i, i ∈ S ↔ i < n ∧ slot r i = slot r k ∧ on i := by simp [S]
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image w ⟨k, (mem k).2 ⟨hk, rfl, h⟩⟩
  obtain ⟨i, hi, hmin⟩ := (S.filter fun i => w m ≤ w i).exists_min_image id
    ⟨m, by simp [hm]⟩
  rw [Finset.mem_filter] at hi
  obtain ⟨h1, h2, h3⟩ := (mem i).1 hi.1
  refine ⟨i, h1, h2, ⟨h3, fun j hj hs hon => ?_, fun j hj hij hs hon => ?_⟩, ?_⟩
  · by_contra! c
    have := hmin j (Finset.mem_filter.2 ⟨(mem j).2 ⟨by omega, hs.trans h2, hon⟩, hi.2.trans c⟩)
    simp only [id] at this; omega
  · exact (hmax j ((mem j).2 ⟨hj, hs.trans h2, hon⟩)).trans hi.2
  · exact (hmax k ((mem k).2 ⟨hk, rfl, h⟩)).trans hi.2

/-- The chance that the level `B(1 - a p^2)` falls in `(m, v]` only decreases when `B` grows. -/
theorem cross_anti {a m v B B' : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hB : 0 ≤ B) (hv : v ≤ B)
    (hBB : B ≤ B') :
    coin.real {p | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} ≤
      coin.real {p | m < B * (1 - a*p^2) ∧ B * (1 - a*p^2) ≤ v ∧ 0 < p * B} := by
  rcases hB.eq_or_lt with h0 | h0
  · have : {p | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [this]; simp
  have h0' : 0 < B' := by linarith
  rcases le_or_gt v m with hmv | hmv
  · have : {p | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [this]; simp
  let X : ℝ → ℝ := fun B => √((1 - m/B)/a)
  let Y : ℝ → ℝ := fun B => √((1 - v/B)/a)
  have e1 : ∀ {B p : ℝ}, 0 < B → (m < B * (1 - a*p^2) ↔ p^2 < (1 - m/B)/a) := by
    intro B p h; rw [lt_div_iff₀ ha, lt_sub_comm, div_lt_iff₀ h]
    constructor <;> intro H <;> nlinarith
  have e2 : ∀ {B p : ℝ}, 0 < B → (B * (1 - a*p^2) ≤ v ↔ (1 - v/B)/a ≤ p^2) := by
    intro B p h; rw [div_le_iff₀ ha, sub_le_comm, le_div_iff₀ h]
    constructor <;> intro H <;> nlinarith
  have up : coin.real {p | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} ≤
      max (min (X B') 1 - Y B') 0 := by
    have sub : {p | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} ∩ Icc 0 1 ⊆
        Icc (Y B') (min (X B') 1) := by
      rintro p ⟨⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨Real.sqrt_le_iff.2 ⟨h4, (e2 h0').1 h2⟩, le_min ?_ h5⟩
      exact Real.le_sqrt_of_sq_le ((e1 h0').1 h1).le
    have hms : MeasurableSet {p : ℝ | m < B' * (1 - a*p^2) ∧ B' * (1 - a*p^2) ≤ v ∧ 0 < p * B'} := by
      have h1 : MeasurableSet {p : ℝ | m < B' * (1 - a*p^2)} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      have h2 : MeasurableSet {p : ℝ | B' * (1 - a*p^2) ≤ v} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      have h3 : MeasurableSet {p : ℝ | 0 < p * B'} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter h3)
    rw [measureReal_def, Measure.restrict_apply hms]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((measure_mono sub).trans ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have low : max (min (X B) 1 - Y B) 0 ≤
      coin.real {p | m < B * (1 - a*p^2) ∧ B * (1 - a*p^2) ≤ v ∧ 0 < p * B} := by
    have sub : Ioo (Y B) (min (X B) 1) ⊆
        {p | m < B * (1 - a*p^2) ∧ B * (1 - a*p^2) ≤ v ∧ 0 < p * B} := by
      rintro p ⟨h1, h2⟩
      have hp : 0 < p := (Real.sqrt_nonneg _).trans_lt h1
      refine ⟨(e1 h0).2 ((Real.lt_sqrt hp.le).1 (lt_min_iff.1 h2).1), (e2 h0).2 ?_, by positivity⟩
      exact (Real.sqrt_lt' hp).1 h1 |>.le
    refine le_trans ?_ (measureReal_mono sub)
    have inc : Ioo (Y B) (min (X B) 1) ⊆ Icc 0 1 := fun p hp =>
      ⟨((Real.sqrt_nonneg _).trans_lt hp.1).le, (lt_min_iff.1 hp.2).2.le⟩
    rw [measureReal_def, Measure.restrict_eq_self _ inc, Real.volume_Ioo,
      ENNReal.toReal_ofReal']
  refine up.trans (le_trans (max_le_max_right 0 ?_) low)
  have hu : 1/B' ≤ 1/B := one_div_le_one_div_of_le h0 hBB
  have hmv' : m/B' ≤ m/B := div_le_div_of_nonneg_left hm h0 hBB
  have hX0 : 0 ≤ X B := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y B := Real.sqrt_nonneg _
  have hX0' : 0 ≤ X B' := Real.sqrt_nonneg _
  have hY0' : 0 ≤ Y B' := Real.sqrt_nonneg _
  have hvv : v/B' ≤ v/B := div_le_div_of_nonneg_left (hm.trans hmv.le) h0 hBB
  have hXX : X B ≤ X B' := Real.sqrt_le_sqrt (by gcongr)
  have hYY : Y B ≤ Y B' := Real.sqrt_le_sqrt (by gcongr)
  have hYX : Y B ≤ X B := Real.sqrt_le_sqrt (by gcongr)
  have hYX' : Y B' ≤ X B' := Real.sqrt_le_sqrt (by gcongr)
  have hv1 : v/B ≤ 1 := (div_le_one h0).2 hv
  have hm1 : m/B ≤ 1 := ((div_le_div_of_nonneg_right hmv.le h0.le)).trans hv1
  have sX : X B ^ 2 = (1 - m/B)/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have sY : Y B ^ 2 = (1 - v/B)/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have sX' : X B' ^ 2 = (1 - m/B')/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have sY' : Y B' ^ 2 = (1 - v/B')/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have gap : X B' - Y B' ≤ X B - Y B := by
    rcases (add_nonneg hX0' hY0').eq_or_lt with h | h
    · linarith
    · refine le_of_mul_le_mul_right ?_ h
      have k1 : (X B' - Y B') * (X B' + Y B') = (v - m)/a * (1/B') := by
        have : (X B' - Y B') * (X B' + Y B') = X B' ^ 2 - Y B' ^ 2 := by ring
        rw [this, sX', sY']; field_simp; ring
      have k2 : (X B - Y B) * (X B + Y B) = (v - m)/a * (1/B) := by
        have : (X B - Y B) * (X B + Y B) = X B ^ 2 - Y B ^ 2 := by ring
        rw [this, sX, sY]; field_simp; ring
      calc _ = (v - m)/a * (1/B') := k1
        _ ≤ (v - m)/a * (1/B) :=
          mul_le_mul_of_nonneg_left hu (div_nonneg (by linarith) ha.le)
        _ = _ := k2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rcases le_total (X B) 1 with c | c
  · rw [min_eq_left c]; linarith [min_le_left (X B') 1]
  · rw [min_eq_right c]; linarith [min_le_right (X B') 1]

end
end IntervalScheduling
