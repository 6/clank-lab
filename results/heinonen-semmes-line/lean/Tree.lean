import Accounting

/- A finite tree evaluated by telescoping local
   corrections. Levels start at zero and increase towards the leaves. -/
open Finset
open scoped Classical
namespace LineCase
noncomputable section
universe u

structure Tree (X : Type u) where
  levels : ℕ
  nodes : ℕ → Finset X
  par : ℕ → X → X
  parent : ∀ i, ∀ x ∈ nodes (i+1), par i x ∈ nodes i
  region : ℕ → X → X → Prop
  nested : ∀ i, ∀ c ∈ nodes (i+1), ∀ x, region (i+1) c x → region i (par i c) x
  active : ℕ → X → X → ℝ
  fallback : ℕ → X → X → ℝ

namespace Tree
variable {X : Type u} (T : Tree X)

def both (i : ℕ) (c x y : X) : Prop := T.region i c x ∧ T.region i c y

def reach : ℕ → X → X → X → Prop
  | 0, _, _, _ => True
  | i+1, c, x, y => T.both i (T.par i c) x y

theorem reaches {i : ℕ} {c x y : X} (hc : c ∈ T.nodes i) (h : T.both i c x y) :
    T.reach i c x y := by
  cases i with
  | zero => trivial
  | succ i => exact ⟨T.nested i _ hc _ h.1, T.nested i _ hc _ h.2⟩

def live (i : ℕ) (x y : X) := (T.nodes i).filter fun c => T.both i c x y
def seen (i : ℕ) (x y : X) := (T.nodes i).filter fun c => T.reach i c x y

def correction (i : ℕ) (c x : X) :=
  T.active i c x - T.fallback i c x +
    ∑ z ∈ T.nodes (i+1), if T.par i z = c then T.fallback (i+1) z x else 0

def layer (i : ℕ) (x y : X) := ∑ c ∈ T.live i x y, T.correction i c x
def mainTerm (i : ℕ) (x y : X) := ∑ c ∈ T.live i x y, T.active i c x
def pending (i : ℕ) (x y : X) := ∑ c ∈ T.seen i x y, T.fallback i c x
def removed (i : ℕ) (x y : X) := ∑ c ∈ T.live i x y, T.fallback i c x

def value (x : X) := T.pending 0 x x + ∑ i ∈ range T.levels, T.layer i x x

theorem telescope (i : ℕ) (x y : X) : T.layer i x y =
    T.mainTerm i x y - T.removed i x y + T.pending (i+1) x y := by
  unfold layer correction mainTerm removed pending
  rw [sum_add_distrib, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  unfold seen
  rw [sum_filter]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_ite_eq]
  simp [live, T.parent i z hz, reach]
  split_ifs <;> simp_all

variable [MetricSpace X]

/-- Terms at a wide boundary vanish because all children see the
    same end. This is the only continuity assumption on the cut. -/
def Coherent (s : ℕ → ℝ) : Prop :=
  ∀ i, ∀ c ∈ T.nodes i, ∀ x y, dist x y < 2*s i →
    T.region i c x → ¬T.region i c y → T.correction i c x = 0

theorem same {s : ℕ → ℝ} (coh : T.Coherent s) {x y : X} {i : ℕ}
    (h : dist x y < 2*s i) : T.layer i x x = T.layer i x y := by
  symm
  apply sum_subset
  · intro c hc
    obtain ⟨hn,ha⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hn,ha.1,ha.1⟩
  · intro c hc hcy
    obtain ⟨hn,ha⟩ := mem_filter.mp hc
    exact coh i c hn x y h ha.1 fun hy => hcy (mem_filter.mpr ⟨hn,ha.1,hy⟩)

def prefixTerm (i : ℕ) (x y : X) :=
  T.mainTerm i x y + (T.pending i x y - T.removed i x y)

def rest (n : ℕ) (x y : X) :=
  T.pending n x y + ∑ j ∈ range (T.levels-n), T.layer (n+j) x x

theorem cut {s : ℕ → ℝ} (coh : T.Coherent s) {x y : X} {n : ℕ}
    (hn : n ≤ T.levels) (h : ∀ i < n, dist x y < 2*s i) :
    T.value x = (∑ i ∈ range n, T.prefixTerm i x y) + T.rest n x y := by
  have he : T.pending 0 x x = T.pending 0 x y := by
    unfold pending seen
    apply sum_congr _ (fun _ _ => rfl)
    exact filter_congr (fun _ _ => Iff.rfl)
  have ht : ∑ i ∈ range n, T.layer i x x = (∑ i ∈ range n, T.prefixTerm i x y) -
      (T.pending 0 x y - T.pending n x y) := by
    rw [← sum_range_sub' (fun i => T.pending i x y), ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [T.same coh (h i (mem_range.mp hi)), T.telescope]
    unfold prefixTerm
    ring
  unfold value rest
  have split := sum_range_add (fun i => T.layer i x x) n (T.levels-n)
  rw [Nat.add_sub_of_le hn] at split
  rw [he, split, ht]
  ring


omit [MetricSpace X] in
theorem seen_live (i : ℕ) (x y : X) : T.live i x y ⊆ T.seen i x y := by
  intro c hc
  obtain ⟨hn,ha⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hn,T.reaches hn ha⟩

omit [MetricSpace X] in
theorem seen_self (i : ℕ) (x y : X) : T.seen i x y ⊆ T.seen i x x := by
  intro c hc
  obtain ⟨hn,ha⟩ := mem_filter.mp hc
  apply mem_filter.mpr
  cases i with
  | zero => exact ⟨hn,trivial⟩
  | succ i => exact ⟨hn,ha.1,ha.1⟩

omit [MetricSpace X] in
theorem small_sum {S : Finset X} {P : ℕ} {b : ℝ} (hp : S.card ≤ P) (hb : 0 ≤ b)
    {v : X → ℝ} (h : ∀ c ∈ S, |v c| ≤ b) : |∑ c ∈ S, v c| ≤ P * b := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hb

def Sized (i : ℕ) (b : ℝ) : Prop :=
  ∀ c ∈ T.nodes i, ∀ x, |T.active i c x| ≤ b ∧ |T.fallback i c x| ≤ b

omit [MetricSpace X] in
theorem pending_bound {i P : ℕ} {x : X} {b : ℝ} (sz : T.Sized i b)
    (hp : (T.seen i x x).card ≤ P) (hb : 0 ≤ b) (y : X) :
    |T.pending i x y| ≤ P * b :=
  small_sum ((card_le_card (T.seen_self i x y)).trans hp) hb
    fun c hc => (sz c (mem_filter.mp hc).1 x).2

omit [MetricSpace X] in
theorem layer_bound {i P : ℕ} {x : X} {b : ℝ}
    (hp : ∀ j, (T.seen j x x).card ≤ P) (hb : 0 ≤ b)
    (sz : ∀ j, i ≤ j → T.Sized j b) : |T.layer i x x| ≤ 3 * P * b := by
  have hl := (card_le_card (T.seen_live i x x)).trans (hp i)
  have h1 : |T.mainTerm i x x| ≤ P * b :=
    small_sum hl hb fun c hc => (sz i le_rfl c (mem_filter.mp hc).1 x).1
  have h2 : |T.removed i x x| ≤ P * b :=
    small_sum hl hb fun c hc => (sz i le_rfl c (mem_filter.mp hc).1 x).2
  have h3 := T.pending_bound (sz (i+1) (by omega)) (hp (i+1)) hb x
  rw [T.telescope]
  apply (abs_add_le _ _).trans
  have h4 := abs_sub_le (T.mainTerm i x x) 0 (T.removed i x x)
  rw [sub_zero, zero_sub, abs_neg] at h4
  linarith

theorem double_geo (n : ℕ) : (∑ j ∈ range n, (1:ℝ) / 2^(j/2)) ≤ 4 := by
  have h (k : ℕ) : ∑ j ∈ range (2*k), (1:ℝ) / 2^(j/2) =
      2 * ∑ j ∈ range k, (1:ℝ) / 2^j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        show (2*k+1)/2 = k by omega, show 2*k/2 = k by omega]
      ring
  have inc : range n ⊆ range (2*n) := range_mono (by omega)
  apply (sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => by positivity)).trans
  rw [h]
  linarith [geo_bound n]

omit [MetricSpace X] in
theorem rest_bound {n P : ℕ} {x : X} {b : ℝ}
    (hp : ∀ j, (T.seen j x x).card ≤ P) (hb : 0 ≤ b)
    (sz : ∀ j i, n+j ≤ i → T.Sized i (b / 2^(j/2))) (y : X) :
    |T.rest n x y| ≤ 13 * P * b := by
  have h0 : T.Sized n b := by simpa using sz 0 n le_rfl
  have h1 := T.pending_bound h0 (hp n) hb y
  have h2 : |∑ j ∈ range (T.levels-n), T.layer (n+j) x x| ≤ (3*P*b)*4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (double_geo (T.levels-n))
      (by positivity : (0:ℝ) ≤ 3*P*b))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    convert T.layer_bound hp (by positivity) (sz j) using 1
    ring
  unfold rest
  apply (abs_add_le _ _).trans
  linarith


omit [MetricSpace X] in
theorem seen_symm (i : ℕ) (x y : X) : T.seen i x y = T.seen i y x := by
  apply filter_congr
  intro c _
  cases i with
  | zero => exact Iff.rfl
  | succ i => exact and_comm

omit [MetricSpace X] in
theorem live_symm (i : ℕ) (x y : X) : T.live i x y = T.live i y x :=
  filter_congr (fun _ _ => and_comm)

def fee (δ : ℝ) (s : ℕ → ℝ) (x y : X) (i : ℕ) (c : X) :=
  if T.both i c x y then
    if dist x y < δ * s i then T.active i c x - T.active i c y else 0
  else T.fallback i c x - T.fallback i c y

def near (δ : ℝ) (s : ℕ → ℝ) (x y : X) (i : ℕ) :=
  if dist x y < δ * s i then 0 else T.mainTerm i x y - T.mainTerm i y x

theorem fee_split (δ : ℝ) (s : ℕ → ℝ) (x y : X) (i : ℕ) :
    T.prefixTerm i x y - T.prefixTerm i y x =
    (∑ c ∈ T.seen i x y, T.fee δ s x y i c) + T.near δ s x y i := by
  have he (g : X → ℝ) :
      ∑ c ∈ T.live i x y, g c = ∑ c ∈ T.seen i x y, if T.both i c x y then g c else 0 := by
    rw [← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext c
    simp only [live, seen, mem_filter]
    exact ⟨fun h => ⟨⟨h.1,T.reaches h.1 h.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  unfold prefixTerm near pending removed mainTerm
  rw [T.seen_symm i y x, T.live_symm i y x]
  simp only [he]
  split_ifs with h
  · rw [add_zero]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    unfold fee
    split_ifs <;> ring
  · simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    unfold fee
    split_ifs <;> ring

theorem difference {s : ℕ → ℝ} (coh : T.Coherent s) {x y : X} {n : ℕ}
    (hn : n ≤ T.levels) (h : ∀ i < n, dist x y < 2*s i) (δ : ℝ) :
    T.value x - T.value y =
      (∑ i ∈ range n, ∑ c ∈ T.seen i x y, T.fee δ s x y i c) +
      (∑ i ∈ range n, T.near δ s x y i) + (T.rest n x y - T.rest n y x) := by
  rw [T.cut coh hn h, T.cut coh (x := y) (y := x) hn
    (fun i hi => by rw [dist_comm]; exact h i hi)]
  have eq := sum_congr (s₁ := range n) rfl (fun i _ => T.fee_split δ s x y i)
  rw [sum_sub_distrib, sum_add_distrib] at eq
  linarith

theorem near_bound {δ : ℝ} (hd : 0 < δ) {s : ℕ → ℝ}
    (hs : ∀ i j, s (i+j) = s i / 2^j) (hpos : ∀ i, 0 < s i)
    {x : X} (y : X) {P : ℕ} (hp : ∀ i, (T.seen i x x).card ≤ P)
    (sz : ∀ i, T.Sized i (s i)) (n : ℕ) :
    |∑ i ∈ range n, T.near δ s x y i| ≤ (4*P/δ)*dist x y := by
  by_cases h : ∃ i, ¬dist x y < δ*s i
  · let k := Nat.find h
    have hk : δ*s k ≤ dist x y := le_of_not_gt (Nat.find_spec h)
    have hcost (j : ℕ) : |T.near δ s x y (k+j)| ≤ (2*P*s k)*(1/2^j) := by
      let i := k+j
      have hl := (card_le_card (T.seen_live i x y)).trans
        ((card_le_card (T.seen_self i x y)).trans (hp i))
      have h1 : |T.mainTerm i x y| ≤ P * s i :=
        small_sum hl (hpos i).le fun c hc => (sz i c (mem_filter.mp hc).1 x).1
      have h2 : |T.mainTerm i y x| ≤ P * s i := by
        unfold mainTerm
        rw [T.live_symm i y x]
        exact small_sum hl (hpos i).le fun c hc => (sz i c (mem_filter.mp hc).1 y).1
      have he : 2*P*s k*(1/2^j) = P*s i + P*s i := by unfold i; rw [hs]; ring
      rw [he]
      unfold near
      split
      · rw [abs_zero]
        exact add_nonneg (mul_nonneg (by positivity) (hpos i).le)
          (mul_nonneg (by positivity) (hpos i).le)
      · have := abs_sub_le (T.mainTerm i x y) 0 (T.mainTerm i y x)
        rw [sub_zero, zero_sub, abs_neg] at this
        exact this.trans (add_le_add h1 h2)
    have zero : ∑ i ∈ range k, |T.near δ s x y i| = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [near, ite_eq_left (not_not.mp (Nat.find_min h (mem_range.mp hi))), abs_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n k))
      (fun _ _ _ => abs_nonneg _)).trans
    rw [sum_range_add, zero, zero_add]
    apply (sum_le_sum (fun j _ => hcost j)).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (geo_bound n)
      (mul_nonneg (by positivity) (hpos k).le)).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) P)]
  · push Not at h
    rw [sum_eq_zero (fun i _ => by rw [near, ite_eq_left (h i)]), abs_zero]
    exact mul_nonneg (by positivity) dist_nonneg


omit [MetricSpace X] in
theorem sparse_rest {s : ℕ → ℝ} (hs : ∀ i j, s (i+j) = s i / 2^j)
    (hpos : ∀ i, 0 < s i) (ha : Antitone s)
    {x : X} {P k l : ℕ} (hp : ∀ i, (T.seen i x x).card ≤ P)
    (sz : ∀ i, T.Sized i (s i))
    (small : ∀ i, k < i → T.Sized i (s (k+2*l)))
    (y : X) : |T.rest (k+1) x y| ≤ 13 * P * (s k / 2^l) := by
  apply T.rest_bound hp (div_nonneg (hpos k).le (by positivity))
  intro j i hi

  have hh : s k / 2^l / 2^(j/2) = s (k+(l+j/2)) := by
    rw [hs, pow_add, div_div]
  rw [hh]
  intro c hc z
  rcases le_total (l+j/2) (2*l) with h|h
  · have hu := ha (Nat.add_le_add_left h k)
    exact ⟨((small i (by omega)) c hc z).1.trans hu, ((small i (by omega)) c hc z).2.trans hu⟩
  · have hu := ha (show k + (l+j/2) ≤ i by omega)
    exact ⟨(sz i c hc z).1.trans hu, (sz i c hc z).2.trans hu⟩

theorem less_early {s : ℕ → ℝ} (hs : ∀ i j, s (i+j) = s i / 2^j)
    {x y : X} {δ : ℝ} {l k : ℕ} (hl : 2 < δ * 2^l)
    (hd : dist x y < 2*s k) (hpos : 0 < s k)
    (quiet : ∀ i, i < k → k < i+l →
      T.mainTerm i x y = T.mainTerm i y x) (hk : δ ≤ 1) (hd' : s k ≤ dist x y) :
    ∑ i ∈ range (k+1), T.near δ s x y i = T.mainTerm k x y - T.mainTerm k y x := by
  rw [sum_range_succ]
  have hz : ∑ i ∈ range k, T.near δ s x y i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    unfold near
    split
    · rfl
    · rename_i hn
      rw [quiet i (mem_range.mp hi) ?_, sub_self]
      by_contra! h
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
      have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show l ≤ m by omega)
      have hdpos : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ * 2^l) (by positivity)
      have hs' : s k * 2^m = s i := by
        rw [hm, hs, div_mul_cancel₀ _ (by positivity)]
      have hmul := mul_lt_mul_of_pos_right (hl.trans_le (mul_le_mul_of_nonneg_left hpow hdpos.le)) hpos
      exact hn (hd.trans (by nlinarith [congrArg (δ * ·) hs']))
  rw [hz, zero_add, near, ite_eq_right]
  exact not_lt.mpr ((mul_le_of_le_one_left hpos.le hk).trans hd')


def Paid (s : ℕ → ℝ) (δ : ℝ) (x y : X) (k : ℕ) (b : ℝ) : Prop :=
  |∑ i ∈ range (k+1), ∑ c ∈ T.seen i x y, T.fee δ s x y i c| ≤ b

theorem upper {s : ℕ → ℝ} (hs : ∀ i j, s (i+j) = s i / 2^j)
    (hpos : ∀ i, 0 < s i) (ha : Antitone s)
    {x y : X} {P k : ℕ} (hp : ∀ i, (T.seen i x x).card ≤ P)
    (hq : ∀ i, (T.seen i y y).card ≤ P)
    (sz : ∀ i, T.Sized i (s i)) (coh : T.Coherent s)
    {δ b : ℝ} (hδ : 0 < δ) (paid : T.Paid s δ x y k b)
    (hk : k < T.levels) (hl : s k ≤ dist x y) (hu : dist x y < 2*s k) :
    |T.value x - T.value y| ≤ b + (4*P/δ + 26*P)*dist x y := by
  have close (i : ℕ) (hi : i < k+1) : dist x y < 2*s i :=
    hu.trans_le (mul_le_mul_of_nonneg_left (ha (Nat.le_of_lt_succ hi)) (by norm_num))
  rw [T.difference coh hk close δ]
  have h0 : ∀ i, k < i → T.Sized i (s (k+2*0)) := by
    intro i hi c hc z
    have h := ha (show k+2*0 ≤ i by omega)
    exact ⟨(sz i c hc z).1.trans h, (sz i c hc z).2.trans h⟩
  have h1 := T.sparse_rest hs hpos ha hp sz h0 y
  have h2 := T.sparse_rest hs hpos ha hq sz h0 x
  rw [pow_zero, div_one] at h1 h2
  have h3 := T.near_bound hδ hs hpos y hp sz (k+1)
  have h4 := abs_sub_le (T.rest (k+1) x y) 0 (T.rest (k+1) y x)
  rw [sub_zero, zero_sub, abs_neg] at h4
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  unfold Paid at paid
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) P)]

theorem lower {s : ℕ → ℝ} (hs : ∀ i j, s (i+j) = s i / 2^j)
    (hpos : ∀ i, 0 < s i) (ha : Antitone s)
    {x y : X} {P k l : ℕ} (hp : ∀ i, (T.seen i x x).card ≤ P)
    (hq : ∀ i, (T.seen i y y).card ≤ P)
    (sz : ∀ i, T.Sized i (s i)) (coh : T.Coherent s)
    {δ : ℝ} (hδ : δ ≤ 1) (paid : T.Paid s δ x y k (s k/4))
    (hk : k < T.levels) (hl : s k ≤ dist x y) (hu : dist x y < 2*s k)
    (early : 2 < δ * 2^l) (late : 104 * (P:ℝ) ≤ 2^l)
    (quiet : ∀ i, i < k → k < i+l → T.mainTerm i x y = T.mainTerm i y x)
    (small : ∀ i, k < i → T.Sized i (s (k+2*l)))
    (win : |T.mainTerm k x y - T.mainTerm k y x| = s k) :
    1/4 * dist x y ≤ |T.value x - T.value y| := by
  have close (i : ℕ) (hi : i < k+1) : dist x y < 2*s i :=
    hu.trans_le (mul_le_mul_of_nonneg_left (ha (Nat.le_of_lt_succ hi)) (by norm_num))
  have he := T.difference coh hk close δ
  rw [T.less_early hs early hu (hpos k) quiet hδ hl] at he
  have h1 := T.sparse_rest hs hpos ha hp sz small y
  have h2 := T.sparse_rest hs hpos ha hq sz small x
  have h3 : 13 * (P:ℝ) * (s k / 2^l) ≤ s k / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right late (hpos k).le]
  have h4 := abs_sub_le (T.rest (k+1) x y) 0 (T.rest (k+1) y x)
  rw [sub_zero, zero_sub, abs_neg] at h4
  unfold Paid at paid
  have aux (a b c d r : ℝ) (eq : a = b + c + d) (hb : |b| ≤ r/4)
      (hc : |c| = r) (hd : |d| ≤ r/4) : r/2 ≤ |a| := by
    rcases abs_cases c with ⟨h,_⟩|⟨h,_⟩ <;>
      linarith [(abs_le.mp hb).1, (abs_le.mp hb).2, (abs_le.mp hd).1, (abs_le.mp hd).2,
        le_abs_self a, neg_le_abs a]
  have := aux _ _ _ _ _ he paid win (by linarith)
  linarith


end Tree
end
end LineCase
