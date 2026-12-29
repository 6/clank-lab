import Mathlib

/-! # A balanced sign sequence that cannot be erased gradually

For all `k, X, C` there is a finite sequence of signs with the following property. Its positions
cannot be erased in steps of at most `X` positions such that at each time the set of the remaining
positions has at most `k` boundaries and its signs have a sum of absolute value at most `C`. -/

namespace Et0l.Erase

/-- lengths of the nested blocks -/
def L (p n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => p * (n + i + 1) * L p n i

/-- the positions with sign `-1` in a block of level `i` -/
def K (p n : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i + 1, t => t / L p n i < p * (n + i) ∧ K p n i (t % L p n i)

variable {p n : ℕ}

theorem L_pos (hp : 0 < p) : ∀ i, 0 < L p n i
  | 0 => one_pos
  | i + 1 => Nat.mul_pos (Nat.mul_pos hp (by omega)) (L_pos hp i)

theorem L_dvd {i j : ℕ} (h : i ≤ j) : L p n i ∣ L p n j := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact ih.trans (Dvd.intro_left _ rfl)

open Classical in
theorem count_K (hp : 0 < p) : ∀ i, (n + i) * ((Finset.range (L p n i)).filter (K p n i)).card =
    n * L p n i
  | 0 => by
      have : (Finset.range (L p n 0)).filter (K p n 0) = Finset.range 1 :=
        Finset.filter_true_of_mem fun _ _ => trivial
      rw [this]; simp [L]
  | i + 1 => by
      have hL := L_pos (n := n) hp i
      have key : ∀ a, ((Finset.range (a * L p n i)).filter (K p n (i + 1))).card =
          min a (p * (n + i)) * ((Finset.range (L p n i)).filter (K p n i)).card := by
        intro a
        induction a with
        | zero => simp
        | succ a ih =>
          have h1 : ∀ v ∈ Finset.range (L p n i), (K p n (i + 1) (a * L p n i + v) ↔
              a < p * (n + i) ∧ K p n i v) := by
            intro v hv
            have hv := Finset.mem_range.1 hv
            simp only [K]
            rw [show a * L p n i + v = v + L p n i * a by ring, Nat.add_mul_div_left _ _ hL,
              Nat.div_eq_of_lt hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, zero_add]
          rw [Finset.card_filter, Nat.succ_mul, Finset.sum_range_add, ← Finset.card_filter, ih,
            Finset.sum_congr rfl fun v hv => by rw [if_congr (h1 v hv) rfl rfl]]
          by_cases h : a < p * (n + i)
          · simp only [h, true_and]
            rw [← Finset.card_filter, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h),
              Nat.succ_mul]
          · simp only [h, false_and, ite_false, Finset.sum_const_zero, add_zero]
            rw [min_eq_right (not_lt.1 h), min_eq_right (by omega)]
      have h2 := key (p * (n + i + 1))
      rw [min_eq_right (Nat.mul_le_mul_left _ (by omega))] at h2
      have h3 := count_K hp i
      change (n + (i + 1)) * ((Finset.range (p * (n + i + 1) * L p n i)).filter _).card = _
      rw [h2]
      generalize ((Finset.range (L p n i)).filter (K p n i)).card = c at h3 ⊢
      calc (n + (i + 1)) * (p * (n + i) * c) = p * (n + i + 1) * ((n + i) * c) := by ring
        _ = n * L p n (i + 1) := by rw [h3]; simp only [L]; ring

/-- Inside a block of level `i` that contains a position of `K`, the pattern is that of level
`i`. -/
theorem K_local {i : ℕ} (hp : 0 < p) : ∀ {j : ℕ}, i ≤ j → ∀ {t t' : ℕ}, t < L p n j → K p n j t →
    t' / L p n i = t / L p n i → (K p n j t' ↔ K p n i (t' % L p n i)) := by
  intro j h
  induction h with
  | refl =>
    intro t t' hlt _ e
    rw [Nat.div_eq_of_lt hlt, Nat.div_eq_zero_iff_lt (L_pos hp i)] at e
    rw [Nat.mod_eq_of_lt e]
  | @step j h ih =>
    intro t t' _ ht e
    obtain ⟨c, hc⟩ := L_dvd (p := p) (n := n) h
    have e1 : t' / L p n j = t / L p n j := by
      rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]
    have e2 : t' % L p n j / L p n i = t % L p n j / L p n i := by
      rw [hc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, e]
    simp only [K] at ht ⊢
    rw [e1, ih (Nat.mod_lt _ (L_pos hp j)) ht.2 e2, Nat.mod_mod_of_dvd _ (L_dvd h)]
    exact and_iff_right ht.1

/-- `t` lies in the block of level `i` with number `u`, and this block contains a position of
`K`. -/
def Real (p n i u : ℕ) : Prop := ∃ t < L p n n, K p n n t ∧ t / L p n i = u

/-- `t` lies in the gap at the end of a block of level `i + 1`. -/
def Gap (p n i t : ℕ) : Prop :=
  Real p n (i + 1) (t / L p n (i + 1)) ∧ p * (n + i) ≤ t % L p n (i + 1) / L p n i

/-- Gaps of different levels are disjoint. -/
theorem gap_level (hp : 0 < p) {i j t : ℕ} (hj : j < n) (h : i < j) (h1 : Gap p n i t)
    (h2 : Gap p n j t) : False := by
  obtain ⟨⟨t₀, h3, h4, h5⟩, -⟩ := h1
  have h6 := (K_local (n := n) hp (i := j + 1) hj h3 h4 (t' := t₀) rfl).1 h4
  simp only [K] at h6
  obtain ⟨c, hc⟩ := L_dvd (p := p) (n := n) (Nat.succ_le_of_lt h)
  have e : t₀ / L p n j = t / L p n j := by
    rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h5]
  have h7 := h2.2
  have h8 : ∀ t, t % L p n (j + 1) / L p n j = t / L p n j % (p * (n + j + 1)) := by
    intro t
    rw [show L p n (j + 1) = L p n j * (p * (n + j + 1)) by simp only [L]; ring,
      Nat.mod_mul_right_div_self]
  rw [h8, ← e, ← h8] at h7
  exact absurd h6.1 (not_lt.2 h7)

/-- A gap contains no position of `K`. -/
theorem gap_K (hp : 0 < p) {i t : ℕ} (hi : i < n) (h : Gap p n i t) : ¬ K p n n t := by
  obtain ⟨⟨t₀, h3, h4, h5⟩, h6⟩ := h
  rw [K_local hp (i := i + 1) hi h3 h4 h5.symm]
  simp only [K]
  exact fun h => absurd h.1 (not_lt.2 h6)

/-- The gap of the block of level `i + 1` with number `u` is an interval. -/
theorem gap_interval (hp : 0 < p) {i u t : ℕ} (hu : Real p n (i + 1) u)
    (h1 : u * L p n (i + 1) + p * (n + i) * L p n i ≤ t) (h2 : t < (u + 1) * L p n (i + 1)) :
    Gap p n i t := by
  have hL := L_pos (n := n) hp i
  have e : t / L p n (i + 1) = u := by
    refine Nat.div_eq_of_lt_le ?_ h2
    exact (Nat.le_add_right _ _).trans h1
  refine ⟨e ▸ hu, ?_⟩
  rw [Nat.le_div_iff_mul_le hL]
  have := Nat.div_add_mod t (L p n (i + 1))
  rw [e, mul_comm] at this
  omega

open Classical in
/-- the boundaries of a set of positions below `ℓ` -/
noncomputable def bd (ℓ : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range ℓ).filter fun t => t + 1 < ℓ ∧ ¬ (t ∈ S ↔ t + 1 ∈ S)

theorem exists_bd {ℓ : ℕ} {S : Finset ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < ℓ)
    (h : ¬ (a ∈ S ↔ b ∈ S)) : ∃ t ∈ bd ℓ S, a ≤ t ∧ t + 1 ≤ b := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ b hab ih =>
    by_cases h1 : a ∈ S ↔ b ∈ S
    · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hb, ?_⟩, hab, le_rfl⟩
      rwa [← h1]
    · obtain ⟨t, h2, h3, h4⟩ := ih (by omega) h1
      exact ⟨t, h2, h3, by omega⟩

open Classical in
/-- A difference of two sets with few boundaries that contains many positions of `K` contains a
whole block. -/
theorem exists_block (hp : 0 < p) {i k : ℕ} (hi : i ≤ n) {A B : Finset ℕ}
    (hA : A ⊆ Finset.range (L p n n)) (h1 : (bd (L p n n) A).card ≤ k)
    (h2 : (bd (L p n n) B).card ≤ k)
    (h : 2 * k * L p n i < ((A \ B).filter (K p n n)).card) :
    ∃ u, Real p n i u ∧ ∀ t, t / L p n i = u → t ∈ A \ B := by
  by_contra hno
  push Not at hno
  have hL := L_pos (n := n) hp i
  set U := ((A \ B).filter (K p n n)).image fun t => t / L p n i with hU
  have hsub : U ⊆ (bd (L p n n) A ∪ bd (L p n n) B).image fun t => t / L p n i := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    have ht3 := Finset.mem_range.1 (hA (Finset.mem_sdiff.1 ht1).1)
    obtain ⟨t', e, ht'⟩ := hno _ ⟨t, ht3, ht2, rfl⟩
    have ht4 : t' < L p n n := by
      obtain ⟨c, hc⟩ := L_dvd (p := p) (n := n) hi
      rw [hc, mul_comm, ← Nat.div_lt_iff_lt_mul hL] at ht3 ⊢
      rwa [e]
    have key : ∀ S : Finset ℕ, ¬ (t ∈ S ↔ t' ∈ S) →
        ∃ x ∈ bd (L p n n) S, x / L p n i = t / L p n i := by
      intro S hS
      rcases le_total t t' with h3 | h3
      · obtain ⟨x, h4, h5, h6⟩ := exists_bd h3 ht4 hS
        refine ⟨x, h4, le_antisymm ?_ (Nat.div_le_div_right h5)⟩
        rw [← e]; exact Nat.div_le_div_right (by omega)
      · obtain ⟨x, h4, h5, h6⟩ := exists_bd h3 ht3 fun h => hS h.symm
        refine ⟨x, h4, le_antisymm (Nat.div_le_div_right (by omega)) ?_⟩
        rw [← e]; exact Nat.div_le_div_right h5
    have : ¬ (t ∈ A ↔ t' ∈ A) ∨ ¬ (t ∈ B ↔ t' ∈ B) := by
      simp only [Finset.mem_sdiff] at ht1 ht'
      tauto
    rcases this with h3 | h3
    · obtain ⟨x, h4, h5⟩ := key A h3
      exact Finset.mem_image.2 ⟨x, Finset.mem_union_left _ h4, h5⟩
    · obtain ⟨x, h4, h5⟩ := key B h3
      exact Finset.mem_image.2 ⟨x, Finset.mem_union_right _ h4, h5⟩
  have h3 : U.card ≤ 2 * k :=
    ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      ((Finset.card_union_le _ _).trans (by omega))
  have h4 : ((A \ B).filter (K p n n)).card ≤ L p n i * U.card := by
    refine Finset.card_le_mul_card_image _ _ fun u _ => ?_
    refine (Finset.card_le_card (t := Finset.Ico (u * L p n i) (u * L p n i + L p n i)) ?_).trans
      (by simp)
    intro t ht
    have := (Finset.mem_filter.1 ht).2
    rw [Finset.mem_Ico, ← this]
    have := Nat.div_add_mod' t (L p n i)
    have := Nat.mod_lt t hL
    omega
  have h5 := Nat.mul_le_mul_left (L p n i) h3
  rw [mul_comm] at h5
  have : L p n i * U.card ≤ 2 * k * L p n i := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h3
  omega

open Classical in
/-- the signs -/
noncomputable def sg (p n t : ℕ) : ℤ := if K p n n t then -1 else 1

open Classical in
theorem sum_sg (D : Finset ℕ) :
    ∑ t ∈ D, sg p n t = D.card - 2 * (D.filter (K p n n)).card := by
  have h1 : ∀ t, sg p n t = 1 - 2 * (if K p n n t then 1 else 0) := by
    intro t; unfold sg; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  simp

theorem sum_all (hp : 0 < p) (hn : 0 < n) : ∑ t ∈ Finset.range (L p n n), sg p n t = 0 := by
  classical
  have h := count_K (n := n) hp n
  have h2 : n * (2 * ((Finset.range (L p n n)).filter (K p n n)).card) = n * L p n n := by
    rw [← h]; ring
  have h3 := Nat.eq_of_mul_eq_mul_left hn h2
  rw [sum_sg, Finset.card_range]
  omega

/-- A sequence of decreasing sets that starts with everything and ends with nothing, in steps of at
most `X`, with at most `k` boundaries and sums of signs bounded by `C`. -/
structure Chain (ℓ : ℕ) (s : ℕ → ℤ) (k X C m : ℕ) (S : ℕ → Finset ℕ) : Prop where
  first : S 0 = Finset.range ℓ
  last : S m = ∅
  anti : ∀ i < m, S (i + 1) ⊆ S i
  step : ∀ i < m, (S i \ S (i + 1)).card ≤ X
  bound : ∀ i ≤ m, (bd ℓ (S i)).card ≤ k
  sum : ∀ i ≤ m, |∑ t ∈ S i, s t| ≤ C

theorem Chain.mono {ℓ : ℕ} {s : ℕ → ℤ} {k X C m : ℕ} {S : ℕ → Finset ℕ} (h : Chain ℓ s k X C m S)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : S j ⊆ S i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih => exact (h.anti j (by omega)).trans (ih (by omega))

open Classical in
/-- the boundaries that lie in gaps of level at least `l` -/
noncomputable def gbd (p n l : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (bd (L p n n) S).filter fun t => ∃ j, l ≤ j ∧ j < n ∧ Gap p n j t

/-- The state of the search: between the times `i` and `j` a whole block of level `l` is erased,
and at all these times there are boundaries in `n - l` different gaps. -/
def State (p n m : ℕ) (S : ℕ → Finset ℕ) (l : ℕ) : Prop :=
  ∃ i j, i ≤ j ∧ j ≤ m ∧ (∃ u, Real p n l u ∧ ∀ t, t / L p n l = u → t ∈ S i \ S j) ∧
    ∀ r, i ≤ r → r ≤ j → n - l ≤ (gbd p n l (S r)).card

theorem state_step {k X C m : ℕ} {S : ℕ → Finset ℕ} (hp : p = 4 * k + 2 * X + 2 * C + 1)
    (h : Chain (L p n n) (sg p n) k X C m S) {l : ℕ} (hl : l < n) (hS : State p n m S (l + 1)) :
    State p n m S l := by
  classical
  have hp0 : 0 < p := by omega
  have hL := L_pos (n := n) hp0 l
  obtain ⟨i, j, hij, hjm, ⟨u, hu, hblock⟩, hcount⟩ := hS
  -- the gap of this block
  set a := u * L p n (l + 1) + p * (n + l) * L p n l with ha
  set b := (u + 1) * L p n (l + 1) with hb
  have hab : b = a + p * L p n l := by
    rw [ha, hb, Nat.succ_mul, add_assoc]; congr 1; simp only [L]; ring
  have hpL : p ≤ p * L p n l := Nat.le_mul_of_pos_right _ hL
  set g := Finset.Ico a b with hg
  have hgc : g.card = p * L p n l := by rw [hg, Nat.card_Ico, hab]; omega
  have hgap : ∀ t ∈ g, Gap p n l t := fun t ht =>
    gap_interval hp0 hu (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2
  have hgD : ∀ t ∈ g, t ∈ S i \ S j := by
    intro t ht
    have ht := Finset.mem_Ico.1 ht
    exact hblock t (Nat.div_eq_of_lt_le ((Nat.le_add_right _ _).trans ht.1) ht.2)
  have hgℓ : ∀ t ∈ g, t < L p n n := fun t ht => by
    have h1 := (Finset.mem_sdiff.1 (hgD t ht)).1
    have h2 := h.mono (Nat.zero_le i) (hij.trans hjm) h1
    rw [h.first] at h2; exact Finset.mem_range.1 h2
  -- the last time at which the gap is full, the first time at which it is empty
  have hfull : ∃ i', i ≤ i' ∧ i' < j ∧ g ⊆ S i' ∧ ¬ g ⊆ S (i' + 1) := by
    by_contra hno
    push Not at hno
    have key : ∀ r, i ≤ r → r ≤ j → g ⊆ S r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact fun _ t ht => (Finset.mem_sdiff.1 (hgD t ht)).1
      | succ r hr ih => exact fun h1 => hno r hr (by omega) (ih (by omega))
    have hag : a ∈ g := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    exact (Finset.mem_sdiff.1 (hgD a hag)).2 (key j hij le_rfl hag)
  obtain ⟨i', hi1, hi2, hi3, hi4⟩ := hfull
  have hempty : ∃ j', i' < j' ∧ j' < j ∧ (∃ t ∈ g, t ∈ S j') ∧ ∀ t ∈ g, t ∉ S (j' + 1) := by
    by_contra hno
    push Not at hno
    have h1 : ∃ t ∈ g, t ∈ S (i' + 1) := by
      by_contra h2
      push Not at h2
      have h3 : g ⊆ S i' \ S (i' + 1) := fun t ht => Finset.mem_sdiff.2 ⟨hi3 ht, h2 t ht⟩
      have h4 := (Finset.card_le_card h3).trans (h.step i' (by omega))
      omega
    have key : ∀ r, i' + 1 ≤ r → r ≤ j → ∃ t ∈ g, t ∈ S r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact fun _ => h1
      | succ r hr ih => exact fun h2 => hno r (by omega) (by omega) (ih (by omega))
    obtain ⟨t, ht, ht'⟩ := key j (by omega) le_rfl
    exact (Finset.mem_sdiff.1 (hgD t ht)).2 ht'
  obtain ⟨j', hj1, hj2, hj3, hj4⟩ := hempty
  -- between these times many positions are erased
  have hcard : p * L p n l ≤ (S (i' + 1) \ S j').card + 2 * X := by
    have h1 : g ⊆ (S i' \ S (i' + 1)) ∪ ((S (i' + 1) \ S j') ∪ (S j' \ S (j' + 1))) := by
      intro t ht
      have h2 := hi3 ht
      have h3 := hj4 t ht
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le (S (i' + 1) \ S j') (S j' \ S (j' + 1))
    have h4 := h.step i' (by omega)
    have h5 := h.step j' (by omega)
    omega
  have hsubS : S j' ⊆ S (i' + 1) := h.mono hj1 (by omega)
  have hsum : ((S (i' + 1) \ S j').card : ℤ) ≤
      2 * ((S (i' + 1) \ S j').filter (K p n n)).card + 2 * C := by
    have h1 := Finset.sum_sdiff (f := sg p n) hsubS
    have h2 := abs_le.1 (h.sum (i' + 1) (by omega))
    have h3 := abs_le.1 (h.sum j' (by omega))
    rw [sum_sg] at h1
    linarith [h2.2, h3.1]
  obtain ⟨u', hu', hblock'⟩ := exists_block (p := p) (n := n) (k := k) hp0 hl.le
    (A := S (i' + 1)) (B := S j')
    (by rw [← h.first]; exact h.mono (Nat.zero_le _) (by omega))
    (h.bound _ (by omega)) (h.bound _ (by omega)) (by
      have h1 : 4 * k * L p n l + (2 * X + 2 * C + 1) * L p n l = p * L p n l := by rw [hp]; ring
      have h2 : 2 * X + 2 * C + 1 ≤ (2 * X + 2 * C + 1) * L p n l := Nat.le_mul_of_pos_right _ hL
      have h3 : 2 * (2 * k * L p n l) = 4 * k * L p n l := by ring
      omega)
  refine ⟨i' + 1, j', hj1, by omega, ⟨u', hu', hblock'⟩, fun r hr1 hr2 => ?_⟩
  -- one more boundary, in the new gap
  have hnotfull : ∃ t ∈ g, t ∉ S r := by
    obtain ⟨t, ht, ht'⟩ := Finset.not_subset.1 hi4
    exact ⟨t, ht, fun h1 => ht' (h.mono hr1 (by omega) h1)⟩
  have hnotempty : ∃ t ∈ g, t ∈ S r := by
    obtain ⟨t, ht, ht'⟩ := hj3
    exact ⟨t, ht, h.mono hr2 (by omega) ht'⟩
  obtain ⟨x, hx, hx'⟩ := hnotfull
  obtain ⟨y, hy, hy'⟩ := hnotempty
  have hnew : ∃ t ∈ bd (L p n n) (S r), t ∈ g := by
    have hx1 := Finset.mem_Ico.1 hx
    have hy1 := Finset.mem_Ico.1 hy
    rcases le_total x y with h1 | h1
    · obtain ⟨t, h2, h3, h4⟩ := exists_bd (S := S r) h1 (hgℓ y hy) (by tauto)
      exact ⟨t, h2, Finset.mem_Ico.2 (by omega)⟩
    · obtain ⟨t, h2, h3, h4⟩ := exists_bd (S := S r) h1 (hgℓ x hx) (by tauto)
      exact ⟨t, h2, Finset.mem_Ico.2 (by omega)⟩
  obtain ⟨t, ht, htg⟩ := hnew
  have hsub : insert t (gbd p n (l + 1) (S r)) ⊆ gbd p n l (S r) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨ht, l, le_rfl, hl, hgap _ htg⟩
    · obtain ⟨h1, q, h2, h3, h4⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨h1, q, by omega, h3, h4⟩
  have hnotin : t ∉ gbd p n (l + 1) (S r) := by
    intro hz
    obtain ⟨-, q, h2, h3, h4⟩ := Finset.mem_filter.1 hz
    exact gap_level hp0 h3 (by omega) (hgap _ htg) h4
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotin] at h1
  have := hcount r (by omega) (by omega)
  omega

/-- **The erasing lemma.** -/
theorem no_chain (k X C : ℕ) : ∃ (ℓ : ℕ) (s : ℕ → ℤ), 0 < ℓ ∧ (∀ t, s t = 1 ∨ s t = -1) ∧
    ∑ t ∈ Finset.range ℓ, s t = 0 ∧ ∀ m S, ¬ Chain ℓ s k X C m S := by
  obtain ⟨p, hp⟩ : ∃ p, p = 4 * k + 2 * X + 2 * C + 1 := ⟨_, rfl⟩
  have hp0 : 0 < p := by omega
  refine ⟨L p (k + 1) (k + 1), sg p (k + 1), L_pos hp0 _, fun t => ?_, sum_all hp0 (by omega), ?_⟩
  · unfold sg; split_ifs <;> simp
  intro m S h
  have hL := L_pos (n := k + 1) hp0
  have zero : ∀ i, K p (k + 1) i 0 := by
    intro i
    induction i with
    | zero => trivial
    | succ i ih => exact ⟨by rw [Nat.zero_div]; positivity, by rwa [Nat.zero_mod]⟩
  have h0 : State p (k + 1) m S (k + 1) := by
    refine ⟨0, m, Nat.zero_le _, le_rfl, ⟨0, ⟨0, hL _, zero _, Nat.zero_div _⟩, fun t ht => ?_⟩, ?_⟩
    · rw [h.first, h.last, Finset.sdiff_empty, Finset.mem_range]
      exact (Nat.div_eq_zero_iff_lt (hL _)).1 ht
    · intro r _ _; simp
  have h1 : ∀ d ≤ k + 1, State p (k + 1) m S (k + 1 - d) := by
    intro d hd
    induction d with
    | zero => exact h0
    | succ d ih =>
      refine state_step hp h (by omega) ?_
      rw [show k + 1 - (d + 1) + 1 = k + 1 - d by omega]
      exact ih (by omega)
  obtain ⟨i, j, hij, hjm, -, h2⟩ := h1 (k + 1) le_rfl
  have h3 := h2 i le_rfl hij
  have h4 : (gbd p (k + 1) 0 (S i)).card ≤ k := by
    refine le_trans (Finset.card_le_card ?_) (h.bound i (hij.trans hjm))
    classical
    intro t ht
    unfold gbd at ht
    exact (Finset.mem_filter.1 ht).1
  rw [Nat.sub_self, Nat.sub_zero] at h3
  exact absurd (h3.trans h4) (by omega)

end Et0l.Erase
