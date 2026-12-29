import Et0l.Grammar

/-! # The word in the plane

The word consists of blocks. Block number `i < ℓ` is `(x^{±1} y^{r i}) ^ N`, where the sign is
given by `s i`. After the blocks a power of `y⁻¹` leads back to the start. -/

namespace Et0l.Plane

/-- The group `ℤ²`, written multiplicatively. -/
abbrev Z2 := Multiplicative (ℤ × ℤ)

/-- the horizontal and the vertical displacement of the four letters `x, x⁻¹, y, y⁻¹` -/
def hx : Fin 4 → ℤ := ![1, -1, 0, 0]
def vy : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- The generators of `ℤ²`. -/
def gen (c : Fin 4) : Z2 := Multiplicative.ofAdd (hx c, vy c)

theorem eval_gen (w : List (Fin 4)) :
    eval gen w = Multiplicative.ofAdd ((w.map hx).sum, (w.map vy).sum) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have : eval gen (c :: w) = gen c * eval gen w := by simp [eval]
    rw [this, ih, gen, ← ofAdd_add]; simp

theorem isSymmGen_gen : IsSymmGen gen where
  symm := by
    intro a
    refine ⟨![1, 0, 3, 2] a, ?_⟩
    fin_cases a <;> rfl
  gen := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, b⟩ := g
    have h1 : gen 0 ∈ Subgroup.closure (Set.range gen) := Subgroup.subset_closure ⟨0, rfl⟩
    have h2 : gen 2 ∈ Subgroup.closure (Set.range gen) := Subgroup.subset_closure ⟨2, rfl⟩
    have h3 := mul_mem (zpow_mem h1 a) (zpow_mem h2 b)
    have e : ((a, b) : ℤ × ℤ) = Multiplicative.toAdd (gen 0 ^ a * gen 2 ^ b) := by
      simp only [toAdd_mul, toAdd_zpow, gen, toAdd_ofAdd]
      ext <;> simp [hx, vy]
    have e' : (Multiplicative.ofAdd ((a, b) : ℤ × ℤ) : Z2) = gen 0 ^ a * gen 2 ^ b := by
      rw [e, ofAdd_toAdd]
    change (Multiplicative.ofAdd ((a, b) : ℤ × ℤ) : Z2) ∈ _
    rw [e']; exact h3

/-! ## Counting multiples -/

theorem count_mult {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n ≤ q * ((Finset.range n).filter fun u => u % q = 0).card ∧
      q * ((Finset.range n).filter fun u => u % q = 0).card < n + q := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    set f := ((Finset.range n).filter fun u => u % q = 0).card
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      have h1 : f = m := by
        have h2 := Nat.le_of_mul_le_mul_left ih.1 hq
        have h3 : q * f < q * (m + 1) := by rw [Nat.mul_succ]; exact ih.2
        have := Nat.lt_of_mul_lt_mul_left h3
        omega
      change _ ≤ q * (f + 1) ∧ q * (f + 1) < _
      rw [h1, Nat.mul_succ]; omega
    · refine ⟨?_, by change q * f < _; omega⟩
      change n + 1 ≤ q * f
      have : n ≠ q * f := fun e => h (by rw [e]; exact Nat.mul_mod_right _ _)
      have := ih.1
      omega

/-! ## The word -/

section
variable (ℓ N R : ℕ) (s : ℕ → ℤ)

/-- the slope of block `i` -/
def r (i : ℕ) : ℕ := R ^ (i + 1)

/-- the position at which block `i` begins -/
def o : ℕ → ℕ
  | 0 => 0
  | i + 1 => o i + N * (1 + r R i)

/-- letter number `u` of block `i` -/
def lett (i u : ℕ) : Fin 4 := if u % (1 + r R i) = 0 then (if s i = 1 then 0 else 1) else 2

open Classical in
/-- the letter at position `t` -/
noncomputable def w (t : ℕ) : Fin 4 :=
  if h : ∃ i < ℓ, o N R i ≤ t ∧ t < o N R (i + 1) then lett R s h.choose (t - o N R h.choose) else 3

/-- the length of the word -/
def T : ℕ := o N R ℓ + N * ∑ i ∈ Finset.range ℓ, r R i

noncomputable def W : List (Fin 4) := (List.range (T ℓ N R)).map (w ℓ N R s)

noncomputable def H (a b : ℕ) : ℤ := ∑ t ∈ Finset.Ico a b, hx (w ℓ N R s t)
noncomputable def Hn (a b : ℕ) : ℤ := ∑ t ∈ Finset.Ico a b, |hx (w ℓ N R s t)|
noncomputable def Ve (a b : ℕ) : ℤ := ∑ t ∈ Finset.Ico a b, vy (w ℓ N R s t)
end

variable {ℓ N R : ℕ} {s : ℕ → ℤ}

theorem o_mono {i j : ℕ} (h : i ≤ j) : o N R i ≤ o N R j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem o_lt {i j : ℕ} (hN : 0 < N) (h : i < j) : o N R i < o N R j := by
  refine lt_of_lt_of_le ?_ (o_mono h)
  simp only [o]; have : 0 < N * (1 + r R i) := by positivity
  omega

theorem o_inj {i j : ℕ} (hN : 0 < N) (h : o N R i = o N R j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (o_lt hN h1).ne
  · exact h1
  · exact absurd h (o_lt hN h1).ne'

/-- the block of a position is unique -/
theorem block_unique {i j t : ℕ} (h1 : o N R i ≤ t) (h2 : t < o N R (i + 1)) (h3 : o N R j ≤ t)
    (h4 : t < o N R (j + 1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := o_mono (N := N) (R := R) (show i + 1 ≤ j from h); omega
  · exact h
  · have := o_mono (N := N) (R := R) (show j + 1 ≤ i from h); omega

theorem w_block {i t : ℕ} (hi : i < ℓ) (h1 : o N R i ≤ t) (h2 : t < o N R (i + 1)) :
    w ℓ N R s t = lett R s i (t - o N R i) := by
  have h : ∃ i < ℓ, o N R i ≤ t ∧ t < o N R (i + 1) := ⟨i, hi, h1, h2⟩
  have e : h.choose = i := block_unique h.choose_spec.2.1 h.choose_spec.2.2 h1 h2
  rw [w, dite_eq_left h, e]

theorem w_tail {t : ℕ} (h : o N R ℓ ≤ t) : w ℓ N R s t = 3 := by
  rw [w, dite_eq_right]
  rintro ⟨i, hi, -, h2⟩
  have := o_mono (N := N) (R := R) (show i + 1 ≤ ℓ from hi); omega

theorem exists_block_of_lt {t : ℕ} (h : t < o N R ℓ) : ∃ i < ℓ, o N R i ≤ t ∧ t < o N R (i + 1) := by
  induction ℓ with
  | zero => simp [o] at h
  | succ ℓ ih =>
    by_cases h1 : t < o N R ℓ
    · obtain ⟨i, h2, h3⟩ := ih h1; exact ⟨i, by omega, h3⟩
    · exact ⟨ℓ, by omega, not_lt.1 h1, h⟩

theorem sum_slice (f : Fin 4 → ℤ) {a b : ℕ} (hb : b ≤ T ℓ N R) :
    ((slice (W ℓ N R s) a b).map f).sum = ∑ t ∈ Finset.Ico a b, f (w ℓ N R s t) := by
  have h1 : slice (W ℓ N R s) a b = (List.range' a (b - a)).map (w ℓ N R s) := by
    apply List.ext_getElem
    · simp [slice, W]; omega
    · intro n h1 h2
      simp [slice, W]
  rw [h1, List.map_map, Finset.sum_Ico_eq_sum_range]
  generalize b - a = d
  clear h1 hb
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', add_comm]
    simp only [Function.comp, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show a + 1 + i = a + (i + 1) by ring]

theorem eval_slice {a b : ℕ} (hb : b ≤ T ℓ N R) : eval gen (slice (W ℓ N R s) a b) =
    Multiplicative.ofAdd (H ℓ N R s a b, Ve ℓ N R s a b) := by
  rw [eval_gen, sum_slice _ hb, sum_slice _ hb]; rfl

/-! ## Inside one block -/

theorem lett_hx (hs : ∀ i, s i = 1 ∨ s i = -1) (i u : ℕ) :
    hx (lett R s i u) = s i * (if u % (1 + r R i) = 0 then 1 else 0) := by
  unfold lett
  rcases hs i with h | h <;> split_ifs <;> simp_all [hx]

theorem lett_vy (i u : ℕ) : vy (lett R s i u) = 1 - (if u % (1 + r R i) = 0 then 1 else 0) := by
  unfold lett; split_ifs <;> simp [vy]

/-- The number `c` of horizontal letters determines the other quantities up to the slope. -/
theorem block_part (hs : ∀ i, s i = 1 ∨ s i = -1) {i a b : ℕ} (hi : i < ℓ) (h1 : o N R i ≤ a)
    (hab : a ≤ b) (h2 : b ≤ o N R (i + 1)) : ∃ c : ℕ, Hn ℓ N R s a b = c ∧
      H ℓ N R s a b = s i * c ∧ (r R i : ℤ) * c - r R i ≤ Ve ℓ N R s a b ∧
      Ve ℓ N R s a b ≤ r R i * c + r R i ∧ (a = o N R i → b = o N R (i + 1) → c = N) := by
  set q := 1 + r R i with hq
  have hq0 : 0 < q := by omega
  let f : ℕ → ℕ := fun n => ((Finset.range n).filter fun u => u % q = 0).card
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (h1.trans hab)
  have hab' : a' ≤ b' := by omega
  have hw : ∀ u ∈ Finset.Ico a' b', w ℓ N R s (o N R i + u) = lett R s i u := by
    intro u hu
    have := Finset.mem_Ico.1 hu
    rw [w_block hi (by omega) (by omega)]; congr 1; omega
  have hf : ∑ u ∈ Finset.Ico a' b', (if u % q = 0 then (1 : ℤ) else 0) = (f b' : ℤ) - f a' := by
    rw [Finset.sum_Ico_eq_sub _ hab', Finset.sum_boole, Finset.sum_boole]
  have shift : ∀ g : Fin 4 → ℤ, ∑ t ∈ Finset.Ico (o N R i + a') (o N R i + b'), g (w ℓ N R s t) =
      ∑ u ∈ Finset.Ico a' b', g (lett R s i u) := by
    intro g
    rw [add_comm (o N R i) a', add_comm (o N R i) b',
      ← Finset.sum_Ico_add (fun t => g (w ℓ N R s t)) a' b' (o N R i)]
    exact Finset.sum_congr rfl fun u hu => by rw [hw u hu]
  have ha := count_mult hq0 a'
  have hb := count_mult hq0 b'
  have hle : f a' ≤ f b' := Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono hab'))
  have hc : ((f b' - f a' : ℕ) : ℤ) = (f b' : ℤ) - f a' := by push_cast [hle]; ring
  have hV : Ve ℓ N R s (o N R i + a') (o N R i + b') = ((b' : ℤ) - a') - (f b' - f a') := by
    unfold Ve
    rw [shift, Finset.sum_congr rfl fun u _ => lett_vy i u, Finset.sum_sub_distrib, hf]
    simp [hab']
  change a' ≤ q * f a' ∧ q * f a' < a' + q at ha
  change b' ≤ q * f b' ∧ q * f b' < b' + q at hb
  have hqz : (q : ℤ) = 1 + r R i := by rw [hq]; push_cast; ring
  have ha1 : (a' : ℤ) ≤ (1 + r R i) * f a' := by rw [← hqz]; exact_mod_cast ha.1
  have ha2 : (1 + (r R i : ℤ)) * f a' + 1 ≤ a' + (1 + r R i) := by
    rw [← hqz]; exact_mod_cast ha.2
  have hb1 : (b' : ℤ) ≤ (1 + r R i) * f b' := by rw [← hqz]; exact_mod_cast hb.1
  have hb2 : (1 + (r R i : ℤ)) * f b' + 1 ≤ b' + (1 + r R i) := by
    rw [← hqz]; exact_mod_cast hb.2
  refine ⟨f b' - f a', ?_, ?_, ?_, ?_, ?_⟩
  · unfold Hn
    rw [shift fun c => |hx c|, hc, ← hf]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [lett_hx hs]
    rcases hs i with h | h <;> rw [h] <;> split_ifs <;> simp
  · unfold H
    rw [shift, hc, ← hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => lett_hx hs i u
  · rw [hV, hc]; nlinarith
  · rw [hV, hc]; nlinarith
  · intro e1 e2
    have e1 : a' = 0 := by omega
    have e2 : b' = N * q := by simp only [o] at e2; rw [hq]; omega
    have h3 : f a' = 0 := by simp [f, e1]
    have h4 : f b' = N := by
      rw [e2, mul_comm N q] at hb
      have h5 := Nat.le_of_mul_le_mul_left hb.1 hq0
      have h6 : q * f b' < q * (N + 1) := by rw [Nat.mul_succ]; rw [e2, mul_comm N q]; exact hb.2
      have h7 := Nat.lt_of_mul_lt_mul_left h6
      rw [e2, mul_comm N q] at h7 ⊢
      omega
    omega

end Et0l.Plane
