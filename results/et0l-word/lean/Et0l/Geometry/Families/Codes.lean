import Et0l.Geometry.Families.Choice

/-!
# The scales and the places of the letters

The place of the letter number `q` of the infinite word is the pair of its level and a residue.
The level is the largest `l` such that `mu l` divides `q + 1`.
-/

namespace Et0l.Families

/-- The scales plus one, with `1` in front. -/
def mu : ℕ → ℕ
  | 0 => 1
  | i + 1 => scale i + 1

/-- The quotients of successive members of `mu`. -/
def ra : ℕ → ℕ
  | 0 => 11
  | i + 1 => 10 * ((scale i + 9) / 10)

theorem scale_ge (i : ℕ) : 10 ≤ scale i := by
  induction i with
  | zero => simp [scale]
  | succ i ih =>
    rw [scale]
    have h1 : 1 ≤ (scale i + 9) / 10 := by omega
    have h2 : 10 * 1 * 11 ≤ 10 * ((scale i + 9) / 10) * (scale i + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    omega

theorem mu_succ (i : ℕ) : mu (i + 1) = ra i * mu i := by
  cases i with
  | zero => simp [mu, ra, scale]
  | succ i =>
    simp only [mu, ra, scale]
    have h0 := scale_ge i
    have h1 : 1 ≤ (scale i + 9) / 10 := by omega
    have h2 : 0 < 10 * ((scale i + 9) / 10) * (scale i + 1) := by positivity
    omega

theorem mu_pos (i : ℕ) : 0 < mu i := by cases i <;> simp [mu]

theorem mu_ge (i : ℕ) : 11 ≤ mu (i + 1) := by have := scale_ge i; simp only [mu]; omega

theorem ra_ge (i : ℕ) : 10 ≤ ra i := by
  cases i with
  | zero => simp [ra]
  | succ i => have := scale_ge i; simp only [ra]; omega

theorem le_ra (i : ℕ) : mu i ≤ ra i + 1 := by
  cases i with
  | zero => simp [ra, mu]
  | succ i => simp only [ra, mu]; omega

theorem ra_le (i : ℕ) : ra i ≤ mu i + 10 := by
  cases i with
  | zero => simp [ra, mu]
  | succ i => simp only [ra, mu]; omega

theorem mu_strictMono : StrictMono mu := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [mu_succ]
  have h1 := ra_ge i; have h2 := mu_pos i
  nlinarith

theorem mu_dvd {i j : ℕ} (h : i ≤ j) : mu i ∣ mu j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => rw [mu_succ]; exact ih.mul_left _

theorem scale_eq (i : ℕ) : scale i = mu (i + 1) - 1 := by simp [mu]

theorem scale_strictMono : StrictMono scale := fun i j h => by
  have := mu_strictMono (Nat.succ_lt_succ h)
  simp only [mu] at this
  omega

theorem mu_succ_le (i : ℕ) (hi : 1 ≤ i) : mu (i + 1) ≤ mu i ^ 3 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 := mu_ge i
  have h2 := ra_le (i + 1)
  rw [mu_succ]
  calc ra (i + 1) * mu (i + 1) ≤ (mu (i + 1) * mu (i + 1)) * mu (i + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

theorem mu_succ2_le (i : ℕ) (hi : 1 ≤ i) : mu (i + 2) ≤ mu i ^ 9 := by
  calc mu (i + 2) ≤ mu (i + 1) ^ 3 := mu_succ_le (i + 1) (by omega)
    _ ≤ (mu i ^ 3) ^ 3 := Nat.pow_le_pow_left (mu_succ_le i hi) 3
    _ = _ := by rw [← pow_mul]

/-- The level of a place. -/
def lev (q : ℕ) : ℕ := Nat.findGreatest (fun l => mu l ∣ q + 1) (q + 1)

theorem mu_dvd_iff {l q : ℕ} : mu l ∣ q + 1 ↔ l ≤ lev q := by
  constructor
  · intro h
    exact Nat.le_findGreatest ((mu_strictMono.id_le l).trans (Nat.le_of_dvd (by omega) h)) h
  · intro h
    refine (mu_dvd h).trans ?_
    exact Nat.findGreatest_spec (P := fun l => mu l ∣ q + 1) (m := 0) (by omega) (by simp [mu])

/-- The place of the letter number `q` of the infinite word. -/
def kap (q : ℕ) : ℕ × ℕ := (lev q, q % mu (lev q + 2))

theorem kap_congr {J q q' : ℕ} (hJ : ¬ mu (J + 1) ∣ q + 1) (h : q ≡ q' [MOD mu (J + 2)]) :
    kap q = kap q' := by
  have h1 : ∀ l, l ≤ J + 2 → (mu l ∣ q + 1 ↔ mu l ∣ q' + 1) := fun l hl =>
    ((h.of_dvd (mu_dvd hl)).add_right 1).dvd_iff dvd_rfl
  have h2 : ¬ mu (J + 1) ∣ q' + 1 := fun h' => hJ ((h1 _ (by omega)).2 h')
  have h3 : lev q = lev q' := by
    rw [mu_dvd_iff] at hJ h2
    refine le_antisymm ?_ ?_
    · exact mu_dvd_iff.1 ((h1 _ (by omega)).1 (mu_dvd_iff.2 le_rfl))
    · exact mu_dvd_iff.1 ((h1 _ (by omega)).2 (mu_dvd_iff.2 le_rfl))
  have h4 : lev q ≤ J := by rw [mu_dvd_iff] at hJ; omega
  unfold kap
  rw [← h3]
  congr 1
  exact h.of_dvd (mu_dvd (by omega))

theorem kap_inj {i p t r r' : ℕ} (ht : t < mu (i + 2)) (hr : r < t) (hr' : r' < t)
    (hi : i ≤ lev (p + r)) (h : kap (p + r') = kap (p + r)) : r' = r := by
  have h1 : lev (p + r') = lev (p + r) := congrArg Prod.fst h
  have h2 : (p + r') % mu (lev (p + r) + 2) = (p + r) % mu (lev (p + r) + 2) := by
    have := congrArg Prod.snd h
    simpa [kap, h1] using this
  have h3 : t < mu (lev (p + r) + 2) := ht.trans_le (mu_strictMono.monotone (by omega))
  have h4 : r' ≡ r [MOD mu (lev (p + r) + 2)] := Nat.ModEq.add_left_cancel' p h2
  exact h4.eq_of_lt_of_lt (by omega) (by omega)

/-- The places of letters: those of the infinite word, and new ones for the words at a scale. -/
abbrev Pl := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

variable {a : ℕ}

/-- The code of the letter number `q` of the word number `k` of size `scale j`. -/
def wcode (j k q : ℕ) : Pl ⊕ Fin a :=
  if mu j ∣ q + 1 then Sum.inl (Sum.inr (j, k, q)) else Sum.inl (Sum.inl (kap q))

/-- The names of the factors with size in `[mu (i + 1), mu (i + 2))`. -/
abbrev Nm (a : ℕ) := (ℕ × Fin a) ⊕ (ℕ × ℕ)

/-- The first place of a named factor. -/
def start : Nm a → ℕ
  | Sum.inl x => x.1
  | Sum.inr x => x.2

/-- The codes of a named factor. -/
def wc (i : ℕ) : Nm a → ℕ → Pl ⊕ Fin a
  | Sum.inl x, r =>
      if mu (i + 2) ∣ x.1 + r + 1 then Sum.inr x.2 else Sum.inl (Sum.inl (kap (x.1 + r)))
  | Sum.inr x, r => wcode (i + 1) x.1 (x.2 + r)

/-- All names that are needed. -/
def names (a P i : ℕ) : Finset (Nm a) :=
  (Finset.range (mu (i + 3)) ×ˢ (Finset.univ : Finset (Fin a))).disjSum
    (Finset.range (scale (i + 1) ^ P) ×ˢ Finset.range (mu (i + 2)))

theorem card_names (a P i : ℕ) :
    (names a P i).card = mu (i + 3) * a + scale (i + 1) ^ P * mu (i + 2) := by
  simp [names, Finset.card_disjSum]

/-- Every factor of a listed word has a name. -/
theorem exists_name (x : Pl → Fin a) (ha : 0 < a) {P i j k p t : ℕ} (h1 : mu (i + 1) ≤ t)
    (h2 : t < mu (i + 2)) (hk : k < scale j ^ P) (hp : p + t ≤ scale j) :
    ∃ m ∈ names a P i, ∀ r < t, letter x (wcode j k (p + r)) = letter x (wc i m r) := by
  have hj : i + 1 ≤ j := by
    have h3 : mu (i + 1) < mu (j + 1) := by
      have := scale_eq j; have := mu_pos (j + 1); omega
    have := mu_strictMono.lt_iff_lt.1 h3
    omega
  rcases hj.eq_or_lt with rfl | hj
  · refine ⟨Sum.inr (k, p), ?_, fun r _ => rfl⟩
    simp only [names, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_range]
    refine ⟨hk, ?_⟩
    have : scale (i + 1) = mu (i + 2) - 1 := scale_eq (i + 1)
    have := mu_pos (i + 2); have := mu_pos (i + 1)
    omega
  classical
  have hd : ∀ r, (mu (i + 2) ∣ p + r + 1 ↔ mu (i + 2) ∣ p % mu (i + 3) + r + 1) := by
    intro r
    have h3 : p ≡ p % mu (i + 3) [MOD mu (i + 3)] := (Nat.mod_modEq _ _).symm
    exact (((h3.of_dvd (mu_dvd (by omega))).add_right r).add_right 1).dvd_iff dvd_rfl
  let c : Fin a := if h : ∃ r < t, mu (i + 2) ∣ p + r + 1 then
    letter x (wcode j k (p + h.choose)) else ⟨0, ha⟩
  refine ⟨Sum.inl (p % mu (i + 3), c), ?_, fun r hr => ?_⟩
  · simp only [names, Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true]
    exact Nat.mod_lt _ (mu_pos _)
  · by_cases hr' : mu (i + 2) ∣ p + r + 1
    · have h : ∃ r < t, mu (i + 2) ∣ p + r + 1 := ⟨r, hr, hr'⟩
      have h3 : h.choose = r := by
        have h4 := h.choose_spec
        have h5 : p + h.choose + 1 ≡ p + r + 1 [MOD mu (i + 2)] :=
          ((Nat.modEq_zero_iff_dvd.2 h4.2)).trans (Nat.modEq_zero_iff_dvd.2 hr').symm
        have h6 : h.choose ≡ r [MOD mu (i + 2)] :=
          Nat.ModEq.add_left_cancel' p (Nat.ModEq.add_right_cancel' 1 h5)
        exact h6.eq_of_lt_of_lt (h4.1.trans h2) (hr.trans h2)
      have h4 : wc i (Sum.inl (p % mu (i + 3), c)) r = Sum.inr c := by
        simp only [wc]
        exact ite_eq_left ((hd r).1 hr')
      rw [h4]
      simp only [letter, Sum.elim_inr, id, c]
      rw [dite_eq_left h, h3]
    · have h3 : wc i (Sum.inl (p % mu (i + 3), c)) r =
          Sum.inl (Sum.inl (kap (p % mu (i + 3) + r))) := by
        simp only [wc]
        exact ite_eq_right fun h => hr' ((hd r).2 h)
      have h4 : wcode (a := a) j k (p + r) = Sum.inl (Sum.inl (kap (p + r))) := by
        unfold wcode
        exact ite_eq_right fun h => hr' ((mu_dvd (by omega)).trans h)
      rw [h3, h4, kap_congr (J := i + 1) hr' ((Nat.mod_modEq _ _).symm.add_right r)]

open Classical in
/-- The places of level `i` in a factor. -/
noncomputable def lvl (i p t : ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun r => mu i ∣ p + r + 1 ∧ ¬ mu (i + 1) ∣ p + r + 1

theorem card_lvl {i t : ℕ} (p : ℕ) (ht : mu (i + 1) ≤ t) : ra i ≤ (lvl i p t).card + 1 := by
  classical
  have hm := mu_pos i
  have hs := mu_succ i
  set k := p / mu i + 1 with hk
  have hk1 : p + 1 ≤ k * mu i := by
    have := Nat.lt_div_mul_add (a := p) hm
    rw [hk, add_mul, one_mul]; omega
  have hk2 : k * mu i ≤ p + mu i := by
    have := Nat.div_mul_le_self p (mu i)
    rw [hk, add_mul, one_mul]; omega
  have hpos : ∀ j, j < ra i → p + ((k + j) * mu i - 1 - p) + 1 = (k + j) * mu i ∧
      (k + j) * mu i - 1 - p < t := by
    intro j hj
    have h1 : (k + j) * mu i = k * mu i + j * mu i := by ring
    have h2 : (j + 1) * mu i ≤ ra i * mu i := Nat.mul_le_mul_right _ hj
    have h3 : (j + 1) * mu i = j * mu i + mu i := by ring
    omega
  have h1 : (Finset.range (ra i)).card =
      ((Finset.range (ra i)).filter fun j => ra i ∣ k + j).card +
      ((Finset.range (ra i)).filter fun j => ¬ ra i ∣ k + j).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h2 : ((Finset.range (ra i)).filter fun j => ra i ∣ k + j).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have h3 : k + x ≡ k + y [MOD ra i] :=
      (Nat.modEq_zero_iff_dvd.2 hx.2).trans (Nat.modEq_zero_iff_dvd.2 hy.2).symm
    exact (Nat.ModEq.add_left_cancel' k h3).eq_of_lt_of_lt hx.1 hy.1
  have h3 : ((Finset.range (ra i)).filter fun j => ¬ ra i ∣ k + j).card ≤ (lvl i p t).card := by
    refine Finset.card_le_card_of_injOn
      (fun j => if h : (k + j) * mu i - 1 - p < t then ⟨_, h⟩ else ⟨0, by
        have := mu_pos (i + 1); omega⟩) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      obtain ⟨h4, h5⟩ := hpos j hj.1
      simp only [dite_eq_left h5, lvl, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, h4]
      refine ⟨dvd_mul_left _ _, ?_⟩
      rw [hs]
      exact fun h => hj.2 (Nat.dvd_of_mul_dvd_mul_right hm h)
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
      obtain ⟨h4, h5⟩ := hpos x hx.1
      obtain ⟨h6, h7⟩ := hpos y hy.1
      simp only [dite_eq_left h5, dite_eq_left h7, Fin.mk.injEq] at hxy
      have h8 : (k + x) * mu i = (k + y) * mu i := by rw [← h4, ← h6, hxy]
      have := Nat.eq_of_mul_eq_mul_right hm h8
      omega
  rw [Finset.card_range] at h1
  omega

/-- The letters of level `i` in a named factor occur once. -/
theorem single_lvl {i t : ℕ} (ht : t < mu (i + 2)) (m : Nm a) :
    Single (fun r : Fin t => wc i m r) (lvl i (start m) t) := by
  classical
  have key : ∀ r : ℕ, ¬ mu (i + 1) ∣ start m + r + 1 →
      wc i m r = Sum.inl (Sum.inl (kap (start m + r))) := by
    intro r hr
    rcases m with x | x
    · exact ite_eq_right fun h => hr ((mu_dvd (by omega)).trans h)
    · exact ite_eq_right hr
  have back : ∀ (r : ℕ) (z : ℕ × ℕ), wc i m r = Sum.inl (Sum.inl z) → z = kap (start m + r) := by
    intro r z h
    rcases m with x | x
    · simp only [wc] at h
      split_ifs at h
      exact (Sum.inl.inj (Sum.inl.inj h)).symm
    · simp only [wc, wcode] at h
      split_ifs at h
      · exact absurd (Sum.inl.inj h) (by simp)
      · exact (Sum.inl.inj (Sum.inl.inj h)).symm
  constructor
  · intro r hr
    simp only [lvl, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨_, key r hr.2⟩
  · intro r hr r' h
    simp only [lvl, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    change wc i m r' = wc i m r at h
    rw [key r hr.2] at h
    have := back r' _ h
    exact Fin.ext (kap_inj ht r.2 r'.2 (mu_dvd_iff.1 hr.1) this.symm)

open Classical in
/-- The new letters of a word. -/
noncomputable def fresh (j : ℕ) : Finset (Fin (scale j)) :=
  Finset.univ.filter fun r => mu j ∣ r + 1

theorem card_fresh (j : ℕ) : ra j ≤ (fresh j).card + 1 := by
  classical
  have hm := mu_pos j
  have hs := mu_succ j
  have hsc := scale_eq j
  have hra := ra_ge j
  have hpos : ∀ s, s < ra j - 1 → (s + 1) * mu j - 1 < scale j ∧
      (s + 1) * mu j - 1 + 1 = (s + 1) * mu j := by
    intro s hs'
    have h1 : (s + 2) * mu j ≤ ra j * mu j := Nat.mul_le_mul_right _ (by omega)
    have h2 : (s + 2) * mu j = (s + 1) * mu j + mu j := by ring
    have h3 : 0 < (s + 1) * mu j := by positivity
    omega
  have h1 : (Finset.range (ra j - 1)).card ≤ (fresh j).card := by
    refine Finset.card_le_card_of_injOn
      (fun s => if h : (s + 1) * mu j - 1 < scale j then ⟨_, h⟩ else ⟨0, by
        have := scale_ge j; omega⟩) ?_ ?_
    · intro s hs'
      obtain ⟨h4, h5⟩ := hpos s (by simpa using hs')
      simp only [dite_eq_left h4, fresh, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, h5]
      exact dvd_mul_left _ _
    · intro x hx y hy hxy
      obtain ⟨h4, h5⟩ := hpos x (by simpa using hx)
      obtain ⟨h6, h7⟩ := hpos y (by simpa using hy)
      simp only [dite_eq_left h4, dite_eq_left h6, Fin.mk.injEq] at hxy
      have h8 : (x + 1) * mu j = (y + 1) * mu j := by rw [← h5, ← h7, hxy]
      have := Nat.eq_of_mul_eq_mul_right hm h8
      omega
  rw [Finset.card_range] at h1
  omega

theorem single_fresh (j k : ℕ) :
    Single (fun r : Fin (scale j) => wcode (a := a) j k r) (fresh j) := by
  classical
  constructor
  · intro r hr
    simp only [fresh, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨Sum.inr (j, k, r), ite_eq_left hr⟩
  · intro r hr r' h
    simp only [fresh, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [wcode, ite_eq_left hr] at h
    split_ifs at h
    · have := Sum.inr.inj (Sum.inl.inj h)
      simp only [Prod.mk.injEq, true_and] at this
      exact Fin.ext this
    · exact absurd (Sum.inl.inj h) (by simp)

theorem fresh_other {j k k' : ℕ} (hk : k ≠ k') {r : Fin (scale j)} (hr : r ∈ fresh j) (r' : ℕ) :
    wcode (a := a) j k' r' ≠ wcode j k r := by
  classical
  simp only [fresh, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  intro h
  simp only [wcode, ite_eq_left hr] at h
  split_ifs at h
  · have := Sum.inr.inj (Sum.inl.inj h)
    simp only [Prod.mk.injEq, true_and] at this
    exact hk this.1.symm
  · exact absurd (Sum.inl.inj h) (by simp)

end Et0l.Families
