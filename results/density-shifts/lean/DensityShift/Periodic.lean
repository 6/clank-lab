import DensityShift.Grid

/-!
# The periodic configuration

`E = m² + 1`, `w = c E`, `M = (c + q) E`. On `[0,w)²` we put the switches, elsewhere lattice points,
so that line `y < w` (row or column) has exactly `R y` points per period, every other line at
least `d`, and the whole period exactly `F`.
-/

namespace DensityShift

open Finset

lemma lat_row (g : ℤ → ℤ) (m : ℤ) (c : ℤ) (q : ℕ) (y : ℤ) :
    ∑ x ∈ Ico (c * (m ^ 2 + 1)) ((c + q) * (m ^ 2 + 1)),
      (if Lat m x y then g (x / (m ^ 2 + 1)) else 0) = ∑ i ∈ Ico c (c + q), g i := by
  rw [← sum_blocks_class g (by positivity : 0 < m ^ 2 + 1) c (-(m * y)) q]
  exact sum_congr rfl fun x _ => if_congr lat_iff_x rfl rfl

lemma lat_col (g : ℤ → ℤ) (m : ℤ) (c : ℤ) (q : ℕ) (x : ℤ) :
    ∑ y ∈ Ico (c * (m ^ 2 + 1)) ((c + q) * (m ^ 2 + 1)),
      (if Lat m x y then g (y / (m ^ 2 + 1)) else 0) = ∑ i ∈ Ico c (c + q), g i := by
  rw [← sum_blocks_class g (by positivity : 0 < m ^ 2 + 1) c (m * x) q]
  exact sum_congr rfl fun y _ => if_congr lat_iff_y rfl rfl

lemma lat_row_card (m : ℤ) (c : ℤ) (q : ℕ) (y : ℤ) :
    ((Ico (c * (m ^ 2 + 1)) ((c + q) * (m ^ 2 + 1))).filter (fun x => Lat m x y)).card = q := by
  have h := lat_row (fun _ => 1) m c q y
  rw [← sum_filter, sum_const, sum_const, Int.card_Ico] at h
  simp only [nsmul_eq_mul, mul_one, add_sub_cancel_left, Int.toNat_natCast] at h
  exact_mod_cast h

lemma lat_col_card (m : ℤ) (c : ℤ) (q : ℕ) (x : ℤ) :
    ((Ico (c * (m ^ 2 + 1)) ((c + q) * (m ^ 2 + 1))).filter (fun y => Lat m x y)).card = q := by
  have h := lat_col (fun _ => 1) m c q x
  rw [← sum_filter, sum_const, sum_const, Int.card_Ico] at h
  simp only [nsmul_eq_mul, mul_one, add_sub_cancel_left, Int.toNat_natCast] at h
  exact_mod_cast h

/-- The sizes of the construction, with the inequalities the periodic part needs. -/
structure Sizes where
  (m L : ℤ)
  (n ρ c q d : ℕ)
  (R : ℤ → ℤ)
  (F : ℤ)
  hm : 0 < m
  hL : 8 * m ≤ L
  hn : (n : ℤ) ≤ ρ * L
  hw : 4 * L * n + 4 * L ≤ c * (m ^ 2 + 1)
  hq : 0 < q
  hd : d ≤ q
  hR1 : ∀ y, 0 ≤ y → y < c * (m ^ 2 + 1) → 6 * ((ρ : ℤ) + 1) ≤ R y
  hR2 : ∀ y, 0 ≤ y → y < c * (m ^ 2 + 1) → R y ≤ q
  hF1 : (q * (m ^ 2 + 1)) * d ≤ F - 2 * ∑ y ∈ Ico 0 (c * (m ^ 2 + 1)), R y
  hF2 : F - 2 * (∑ y ∈ Ico 0 (c * (m ^ 2 + 1)), R y) + c * (m ^ 2 + 1) * (6 * (ρ + 1)) ≤
    (q * (m ^ 2 + 1)) * q

namespace Sizes

variable (P : Sizes)

/-- Index of the lattice. -/
def E : ℤ := P.m ^ 2 + 1
/-- Side of the windows. -/
def w : ℤ := P.c * (P.m ^ 2 + 1)
/-- The period. -/
def M : ℤ := (P.c + P.q) * (P.m ^ 2 + 1)

/-- Index type of the switches. -/
abbrev Idx : Type := Fin P.n × Fin P.n

lemma E_pos : 0 < P.E := by unfold E; positivity
lemma L_pos : 0 < P.L := by have := P.hm; have := P.hL; omega
lemma M_eq : P.M = P.w + P.q * P.E := by unfold M w E; ring
lemma w_pos : 0 < P.w := by
  have h1 := P.hw; have h2 := P.L_pos
  have : 0 ≤ 4 * P.L * P.n := by positivity
  unfold w; omega
lemma w_lt_M : P.w < P.M := by
  rw [M_eq]; have := mul_pos (by exact_mod_cast P.hq : (0 : ℤ) < P.q) P.E_pos; omega
lemma M_pos : 0 < P.M := P.w_pos.trans P.w_lt_M

/-- The properties of the periodic configuration. -/
structure IsPeriodic (p : ℤ → ℤ → ℤ) : Prop where
  perX : ∀ x y, p (x + P.M) y = p x y
  perY : ∀ x y, p x (y + P.M) = p x y
  win : ∀ x y, 0 ≤ x → x < P.w → 0 ≤ y → y < P.w → p x y = SW P.m P.L (fun _ : P.Idx => false) x y
  lat : ∀ x y, ¬ (x % P.M < P.w ∧ y % P.M < P.w) → p x y = 0 ∨ (p x y = 1 ∧ Lat P.m x y)
  row : ∀ y, 0 ≤ y → y < P.w → ∑ x ∈ Ico 0 P.M, p x y = P.R y
  col : ∀ x, 0 ≤ x → x < P.w → ∑ y ∈ Ico 0 P.M, p x y = P.R x
  row' : ∀ y, P.w ≤ y → y < P.M → P.d ≤ ∑ x ∈ Ico 0 P.M, p x y
  col' : ∀ x, P.w ≤ x → x < P.M → P.d ≤ ∑ y ∈ Ico 0 P.M, p x y
  total : rect p 0 P.M 0 P.M = P.F

lemma sum_mem_ite (s A : Finset ℤ) (h : A ⊆ s) :
    ∑ x ∈ s, (if x ∈ A then (1 : ℤ) else 0) = A.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.2 h]

theorem exists_periodic : ∃ p, P.IsPeriodic p := by
  classical
  have hw := P.w_pos
  have hwM := P.w_lt_M
  have hE := P.E_pos
  have hME := P.M_eq
  set S := SW P.m P.L (fun _ : P.Idx => false) with hS
  have hS0 : ∀ x y, 0 ≤ S x y := SW_nonneg _ _ _
  have hSr : ∀ y, ∑ x ∈ Ico 0 P.w, S x y ≤ 6 * (P.ρ + 1) := SW_row P.L_pos P.hn _ _ _
  have hSc : ∀ x, ∑ y ∈ Ico 0 P.w, S x y ≤ 6 * (P.ρ + 1) := SW_col P.L_pos P.hn _ _ _
  -- rows of the strip
  have hA : ∀ y : ℤ, ∃ A : Finset ℤ, A ⊆ (Ico P.w P.M).filter (fun x => Lat P.m x y) ∧
      (0 ≤ y → y < P.w → (A.card : ℤ) = P.R y - ∑ x ∈ Ico 0 P.w, S x y) := by
    intro y
    by_cases hy : 0 ≤ y ∧ y < P.w
    · have h1 := P.hR1 y hy.1 hy.2
      have h2 := P.hR2 y hy.1 hy.2
      have h3 := hSr y
      have h4 : 0 ≤ ∑ x ∈ Ico 0 P.w, S x y := sum_nonneg fun _ _ => hS0 _ _
      obtain ⟨A, hA, hc⟩ := exists_subset_card_eq
        (s := (Ico P.w P.M).filter (fun x => Lat P.m x y))
        (n := (P.R y - ∑ x ∈ Ico 0 P.w, S x y).toNat)
        (by rw [show P.w = P.c * (P.m ^ 2 + 1) from rfl,
              show P.M = (P.c + P.q) * (P.m ^ 2 + 1) from rfl, lat_row_card]
            change (P.R y - ∑ x ∈ Ico 0 P.w, S x y).toNat ≤ _
            omega)
      exact ⟨A, hA, fun _ _ => by rw [hc]; omega⟩
    · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  have hB : ∀ x : ℤ, ∃ A : Finset ℤ, A ⊆ (Ico P.w P.M).filter (fun y => Lat P.m x y) ∧
      (0 ≤ x → x < P.w → (A.card : ℤ) = P.R x - ∑ y ∈ Ico 0 P.w, S x y) := by
    intro y
    by_cases hy : 0 ≤ y ∧ y < P.w
    · have h1 := P.hR1 y hy.1 hy.2
      have h2 := P.hR2 y hy.1 hy.2
      have h3 := hSc y
      have h4 : 0 ≤ ∑ x ∈ Ico 0 P.w, S y x := sum_nonneg fun _ _ => hS0 _ _
      obtain ⟨A, hA, hc⟩ := exists_subset_card_eq
        (s := (Ico P.w P.M).filter (fun x => Lat P.m y x))
        (n := (P.R y - ∑ x ∈ Ico 0 P.w, S y x).toNat)
        (by rw [show P.w = P.c * (P.m ^ 2 + 1) from rfl,
              show P.M = (P.c + P.q) * (P.m ^ 2 + 1) from rfl, lat_col_card]
            change (P.R y - ∑ x ∈ Ico 0 P.w, S y x).toNat ≤ _
            omega)
      exact ⟨A, hA, fun _ _ => by rw [hc]; omega⟩
    · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  choose A hA hAc using hA
  choose B hB hBc using hB
  -- the middle part
  let D := Ico P.w P.M ×ˢ Ico P.w P.M
  let κ : ℤ → ℤ → Prop := fun x y => (x / P.E + y / P.E) % (P.q : ℤ) < P.d
  let core := D.filter (fun z => Lat P.m z.1 z.2 ∧ κ z.1 z.2)
  let full := D.filter (fun z => Lat P.m z.1 z.2)
  have hcoreRow : ∀ y, ∑ x ∈ Ico P.w P.M, (if Lat P.m x y ∧ κ x y then (1 : ℤ) else 0) = P.d := by
    intro y
    have h := lat_row (fun i => if (i + y / P.E) % (P.q : ℤ) < P.d then 1 else 0) P.m P.c P.q y
    rw [sum_cyclic P.q P.d P.hd P.hq] at h
    exact Eq.trans (sum_congr rfl fun x _ => ite_and _ _ _ _) h
  have hcoreCol : ∀ x, ∑ y ∈ Ico P.w P.M, (if Lat P.m x y ∧ κ x y then (1 : ℤ) else 0) = P.d := by
    intro x
    have h := lat_col (fun i => if (i + x / P.E) % (P.q : ℤ) < P.d then 1 else 0) P.m P.c P.q x
    rw [sum_cyclic P.q P.d P.hd P.hq] at h
    refine Eq.trans (sum_congr rfl fun y _ => ?_) h
    rw [ite_and]; simp only [κ]; rw [add_comm (x / P.E)]; rfl
  have hlen : ((Ico P.w P.M).card : ℤ) = P.q * P.E := by
    rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)]; omega
  have hcoreCard : (core.card : ℤ) = (P.q * P.E) * P.d := by
    rw [card_filter]; push_cast; rw [sum_product_right]
    simp only [hcoreRow, sum_const, nsmul_eq_mul, hlen]
  have hfullCard : (full.card : ℤ) = (P.q * P.E) * P.q := by
    rw [card_filter]; push_cast; rw [sum_product_right]
    have : ∀ y, ∑ x ∈ Ico P.w P.M, (if Lat P.m x y then (1 : ℤ) else 0) = P.q := by
      intro y; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast lat_row_card P.m P.c P.q y
    simp only [this, sum_const, nsmul_eq_mul, hlen]
  have hSS0 : 0 ≤ rect S 0 P.w 0 P.w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hS0 _ _
  have hSS1 : rect S 0 P.w 0 P.w ≤ P.w * (6 * (P.ρ + 1)) := by
    unfold rect
    refine (sum_le_sum fun x _ => hSc x).trans ?_
    rw [sum_const, Int.card_Ico, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), sub_zero]
  have hF1 : (P.q * P.E) * P.d ≤ P.F - 2 * ∑ y ∈ Ico 0 P.w, P.R y := P.hF1
  have hF2 : P.F - 2 * (∑ y ∈ Ico 0 P.w, P.R y) + P.w * (6 * (P.ρ + 1)) ≤ (P.q * P.E) * P.q :=
    P.hF2
  have hpos : 0 ≤ (P.q * P.E) * P.d := by positivity
  obtain ⟨C, hC1, hC2, hC⟩ := exists_subsuperset_card_eq (s := core) (t := full)
    (n := (P.F - 2 * (∑ y ∈ Ico 0 P.w, P.R y) + rect S 0 P.w 0 P.w).toNat)
    (fun z hz => by
      have := mem_filter.1 hz; exact mem_filter.2 ⟨this.1, this.2.1⟩) (by omega) (by omega)
  have hC : (C.card : ℤ) = P.F - 2 * (∑ y ∈ Ico 0 P.w, P.R y) + rect S 0 P.w 0 P.w := by
    rw [hC]; omega
  let l : ℤ → ℤ → ℤ := fun x y =>
    if x < P.w then (if y < P.w then S x y else if y ∈ B x then 1 else 0)
    else if y < P.w then (if x ∈ A y then 1 else 0) else if (x, y) ∈ C then 1 else 0
  have l1 : ∀ x y, x < P.w → y < P.w → l x y = S x y := fun x y h1 h2 => by simp [l, h1, h2]
  have l2 : ∀ x y, x < P.w → P.w ≤ y → l x y = if y ∈ B x then 1 else 0 := fun x y h1 h2 => by
    simp [l, h1, not_lt.2 h2]
  have l3 : ∀ x y, P.w ≤ x → y < P.w → l x y = if x ∈ A y then 1 else 0 := fun x y h1 h2 => by
    simp [l, h2, not_lt.2 h1]
  have l4 : ∀ x y, P.w ≤ x → P.w ≤ y → l x y = if (x, y) ∈ C then 1 else 0 := fun x y h1 h2 => by
    simp [l, not_lt.2 h1, not_lt.2 h2]
  have l0 : ∀ x y, 0 ≤ l x y := by
    intro x y; simp only [l]; have := hS0 x y; split_ifs <;> omega
  clear_value l
  have lr : ∀ x y, 0 ≤ x → x < P.M → 0 ≤ y → y < P.M → l (x % P.M) (y % P.M) = l x y := by
    intro x y h1 h2 h3 h4; rw [Int.emod_eq_of_lt h1 h2, Int.emod_eq_of_lt h3 h4]
  have hAs : ∀ y, A y ⊆ Ico P.w P.M := fun y => (hA y).trans (filter_subset _ _)
  have hBs : ∀ y, B y ⊆ Ico P.w P.M := fun y => (hB y).trans (filter_subset _ _)
  have rowL : ∀ y, 0 ≤ y → y < P.w → ∑ x ∈ Ico P.w P.M, l x y = (A y).card := by
    intro y h1 h2
    rw [← sum_mem_ite _ _ (hAs y)]
    exact sum_congr rfl fun x hx => l3 x y (mem_Ico.1 hx).1 h2
  have colL : ∀ x, 0 ≤ x → x < P.w → ∑ y ∈ Ico P.w P.M, l x y = (B x).card := by
    intro x h1 h2
    rw [← sum_mem_ite _ _ (hBs x)]
    exact sum_congr rfl fun y hy => l2 x y h2 (mem_Ico.1 hy).1
  have hrow : ∀ y, 0 ≤ y → y < P.w → ∑ x ∈ Ico 0 P.M, l x y = P.R y := by
    intro y h1 h2
    rw [sum_split _ hw.le hwM.le, rowL y h1 h2, hAc y h1 h2,
      sum_congr rfl fun x hx => l1 x y (mem_Ico.1 hx).2 h2]
    ring
  have hcol : ∀ x, 0 ≤ x → x < P.w → ∑ y ∈ Ico 0 P.M, l x y = P.R x := by
    intro x h1 h2
    rw [sum_split _ hw.le hwM.le, colL x h1 h2, hBc x h1 h2,
      sum_congr rfl fun y hy => l1 x y h2 (mem_Ico.1 hy).2]
    ring
  have core_le : ∀ x y, P.w ≤ x → x < P.M → P.w ≤ y → y < P.M →
      (if Lat P.m x y ∧ κ x y then (1 : ℤ) else 0) ≤ l x y := by
    intro x y h1 h2 h3 h4
    rw [l4 x y h1 h3]
    by_cases h : Lat P.m x y ∧ κ x y
    · have : (x, y) ∈ C := hC1 (mem_filter.2 ⟨mem_product.2
        ⟨mem_Ico.2 ⟨h1, h2⟩, mem_Ico.2 ⟨h3, h4⟩⟩, h⟩)
      simp [h, this]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  refine ⟨fun x y => l (x % P.M) (y % P.M), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; simp
  · intro x y; simp
  · intro x y h1 h2 h3 h4
    beta_reduce
    rw [lr x y h1 (by omega) h3 (by omega), l1 x y h2 h4]
  · intro x y hxy
    have hmx := Int.emod_nonneg x P.M_pos.ne'
    have hmy := Int.emod_nonneg y P.M_pos.ne'
    have tr : Lat P.m (x % P.M) (y % P.M) → Lat P.m x y := by
      intro h
      have e1 := Int.mul_ediv_add_emod x P.M
      have e2 := Int.mul_ediv_add_emod y P.M
      have hdvd : (P.m ^ 2 + 1) ∣ P.M := ⟨P.c + P.q, by unfold M; ring⟩
      unfold Lat at *
      have : y - P.m * x = (y % P.M - P.m * (x % P.M)) + P.M * (y / P.M - P.m * (x / P.M)) := by
        linear_combination (-1 : ℤ) * e2 + P.m * e1
      rw [this]; exact dvd_add h (dvd_mul_of_dvd_left hdvd _)
    beta_reduce
    set X := x % P.M
    set Y := y % P.M
    by_cases h1 : X < P.w
    · have h2 : P.w ≤ Y := by by_contra hc; exact hxy ⟨h1, by omega⟩
      rw [l2 X Y h1 h2]
      by_cases h : Y ∈ B X
      · right; exact ⟨by simp [h], tr (mem_filter.1 (hB X h)).2⟩
      · left; simp [h]
    · push Not at h1
      by_cases h2 : Y < P.w
      · rw [l3 X Y h1 h2]
        by_cases h : X ∈ A Y
        · right; exact ⟨by simp [h], tr (mem_filter.1 (hA Y h)).2⟩
        · left; simp [h]
      · push Not at h2
        rw [l4 X Y h1 h2]
        by_cases h : (X, Y) ∈ C
        · right; exact ⟨by simp [h], tr (mem_filter.1 (hC2 h)).2⟩
        · left; simp [h]
  · intro y h1 h2
    rw [← hrow y h1 h2]
    exact sum_congr rfl fun x hx =>
      lr x y (mem_Ico.1 hx).1 (mem_Ico.1 hx).2 h1 (by omega)
  · intro x h1 h2
    rw [← hcol x h1 h2]
    exact sum_congr rfl fun y hy =>
      lr x y h1 (by omega) (mem_Ico.1 hy).1 (mem_Ico.1 hy).2
  · intro y h1 h2
    rw [sum_congr rfl fun x hx => lr x y (mem_Ico.1 hx).1 (mem_Ico.1 hx).2 (by omega) h2,
      sum_split _ hw.le hwM.le, ← hcoreRow y]
    have : 0 ≤ ∑ x ∈ Ico 0 P.w, l x y := sum_nonneg fun x _ => l0 x y
    have : ∑ x ∈ Ico P.w P.M, (if Lat P.m x y ∧ κ x y then (1 : ℤ) else 0) ≤
        ∑ x ∈ Ico P.w P.M, l x y := sum_le_sum fun x (hx : x ∈ Ico P.w P.M) =>
      core_le x y (mem_Ico.1 hx).1 (mem_Ico.1 hx).2 h1 h2
    omega
  · intro x h1 h2
    rw [sum_congr rfl fun y hy => lr x y (by omega) h2 (mem_Ico.1 hy).1 (mem_Ico.1 hy).2,
      sum_split _ hw.le hwM.le, ← hcoreCol x]
    have : 0 ≤ ∑ y ∈ Ico 0 P.w, l x y := sum_nonneg fun y _ => l0 x y
    have : ∑ y ∈ Ico P.w P.M, (if Lat P.m x y ∧ κ x y then (1 : ℤ) else 0) ≤
        ∑ y ∈ Ico P.w P.M, l x y := sum_le_sum fun y (hy : y ∈ Ico P.w P.M) =>
      core_le x y h1 h2 (mem_Ico.1 hy).1 (mem_Ico.1 hy).2
    omega
  · rw [rect_congr (q := l) fun x y h1 h2 h3 h4 => lr x y h1 h2 h3 h4,
      rect_splitX _ _ _ hw.le hwM.le]
    have t1 : rect l 0 P.w 0 P.M = ∑ x ∈ Ico 0 P.w, P.R x :=
      sum_congr rfl fun x hx => hcol x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2
    have t2 : rect l 0 P.M 0 P.w = ∑ x ∈ Ico 0 P.w, P.R x := by
      rw [rect_comm]
      exact sum_congr rfl fun x hx => hrow x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2
    have t3 : rect l 0 P.w 0 P.w = rect S 0 P.w 0 P.w :=
      rect_congr fun x y _ h2 _ h4 => l1 x y h2 h4
    have t4 : rect l P.w P.M P.w P.M = C.card := by
      have : (C.card : ℤ) = ∑ z ∈ D, if z ∈ C then (1 : ℤ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
          inter_eq_right.2 (hC2.trans (filter_subset _ _))]
      rw [this, sum_product]
      exact rect_congr fun x y h1 _ h3 _ => l4 x y h1 h3
    have t5 := rect_splitX l 0 P.w hw.le hwM.le
    have t6 := rect_splitY l P.w P.M hw.le hwM.le
    omega

end Sizes

end DensityShift
