import Hks.Defs

/-! Two-sided tilings and local cut rules. -/

namespace HKS.Proof
open HKS

section seg
variable {α : Type}

@[simp] theorem seg_length (x : ℤ → α) (c : ℤ) (n : ℕ) : (seg x c n).length = n := by
  simp [seg]

theorem seg_getElem? (x : ℤ → α) (c : ℤ) (n k : ℕ) (hk : k < n) :
    (seg x c n)[k]? = some (x (c + k)) := by
  simp [seg, hk]

@[simp] theorem seg_getElem (x : ℤ → α) (c : ℤ) (n k : ℕ) (hk : k < (seg x c n).length) :
    (seg x c n)[k] = x (c + k) := by
  simp [seg]

theorem seg_eq_iff (x x' : ℤ → α) (c c' : ℤ) (n : ℕ) :
    seg x c n = seg x' c' n ↔ ∀ k : ℕ, k < n → x (c + k) = x' (c' + k) := by
  constructor
  · intro e k hk
    have := congrArg (fun l : List α => l[k]?) e
    simpa [seg_getElem?, hk] using this
  · intro e
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simpa using e k (by simpa using h1)

theorem seg_eq_list (x : ℤ → α) (c : ℤ) (w : List α) :
    seg x c w.length = w ↔ ∀ k (hk : k < w.length), x (c + k) = w[k] := by
  constructor
  · intro e k hk
    have := congrArg (fun l : List α => l[k]?) e
    simpa [seg_getElem?, hk] using this
  · intro e
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simpa using e k h2

theorem seg_add (x : ℤ → α) (c : ℤ) (m n : ℕ) :
    seg x c (m + n) = seg x c m ++ seg x (c + m) n := by
  simp [seg, List.range_add, add_assoc, Function.comp_def]

theorem seg_sub (x : ℤ → α) (c : ℤ) (n d m : ℕ) (hd : d + m ≤ n) :
    ((seg x c n).drop d).take m = seg x (c + d) m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [seg_add, seg_add, List.append_assoc, List.drop_append_of_le_length (by simp),
    List.drop_eq_nil_of_le (by simp), List.nil_append, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

theorem seg_infix (x : ℤ → α) (c : ℤ) (n d m : ℕ) (hd : d + m ≤ n) :
    seg x (c + d) m <:+: seg x c n := by
  rw [← seg_sub x c n d m hd]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem seg_reverse (x : ℤ → α) (σ c : ℤ) (n : ℕ) (hs : Sym x σ) :
    seg x (σ + 1 - c - n) n = (seg x c n).reverse := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < n := by simpa using h1
  simp only [List.getElem_reverse, seg_getElem, seg_length]
  rw [← hs]
  congr 1
  push_cast [Nat.sub_sub, Nat.cast_sub (show k + 1 ≤ n by omega), Nat.cast_sub (show 1 + k ≤ n by omega)]
  ring

end seg

/-- Two strictly increasing integer sequences with the same range and the same start agree. -/
theorem mono_unique {f g : ℤ → ℤ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ c, (∃ k, f k = c) ↔ ∃ k, g k = c) (h0 : f 0 = g 0) : f = g := by
  have key : ∀ {f g : ℤ → ℤ}, StrictMono f → StrictMono g →
      (∀ c, (∃ k, f k = c) ↔ ∃ k, g k = c) → ∀ n, f n = g n → g (n + 1) ≤ f (n + 1) := by
    intro f g hf hg hr n hn
    obtain ⟨j, hj⟩ := (hr (f (n + 1))).1 ⟨_, rfl⟩
    rw [← hj]
    apply hg.monotone
    have : g n < g j := by rw [hj, ← hn]; exact hf (by omega)
    have := hg.lt_iff_lt.1 this
    omega
  have key' : ∀ {f g : ℤ → ℤ}, StrictMono f → StrictMono g →
      (∀ c, (∃ k, f k = c) ↔ ∃ k, g k = c) → ∀ n, f n = g n → f (n - 1) ≤ g (n - 1) := by
    intro f g hf hg hr n hn
    obtain ⟨j, hj⟩ := (hr (f (n - 1))).1 ⟨_, rfl⟩
    rw [← hj]
    apply hg.monotone
    have : g j < g n := by rw [hj, ← hn]; exact hf (by omega)
    have := hg.lt_iff_lt.1 this
    omega
  funext n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact le_antisymm (key hg hf (fun c => (hr c).symm) _ ih.symm) (key hf hg hr _ ih)
  | pred n ih =>
    exact le_antisymm (key' hf hg hr _ ih) (key' hg hf (fun c => (hr c).symm) _ ih.symm)

section img
variable {α β : Type} {φ : α → List β} {y : ℤ → α} {x : ℤ → β} {κ : ℤ → ℤ}

theorem Img.at (I : Img φ y x κ) (c : ℤ) (k : ℕ) (hk : k < (φ (y c)).length) :
    x (κ c + k) = (φ (y c))[k] :=
  (seg_eq_list x (κ c) (φ (y c))).1 (I.read c) k hk

theorem Img.strictMono (I : Img φ y x κ) (ne : ∀ l, φ l ≠ []) : StrictMono κ := by
  apply strictMono_int_of_lt_succ
  intro c
  have := List.length_pos_iff.2 (ne (y c))
  rw [I.step]; omega

theorem Img.tile (I : Img φ y x κ) (ne : ∀ l, φ l ≠ []) (c : ℤ) :
    ∃ k, κ k ≤ c ∧ c < κ (k + 1) := by
  have hm := I.strictMono ne
  have up : ∀ n : ℕ, κ 0 + n ≤ κ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hm (show (n : ℤ) < n + 1 by omega); push_cast; omega
  have dn : ∀ n : ℕ, κ (-n) ≤ κ 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hm (show (-(n + 1 : ℤ)) < -n by omega); push_cast; omega
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => κ k ≤ c)
    ⟨(c - κ 0).toNat, fun z hz => by
      by_contra hlt
      push Not at hlt
      have h1 := up (c - κ 0).toNat
      have h2 := hm hlt
      omega⟩
    ⟨-(κ 0 - c).toNat, by have := dn (κ 0 - c).toNat; omega⟩
  refine ⟨k, hk, ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmax (k + 1) hlt
  omega

/-- The image of a window is the word image, and it occupies the expected interval. -/
theorem Img.window (I : Img φ y x κ) (c : ℤ) (n : ℕ) :
    κ (c + n) = κ c + ((seg y c n).flatMap φ).length ∧
      seg x (κ c) ((seg y c n).flatMap φ).length = (seg y c n).flatMap φ := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : seg y (c + n) 1 = [y (c + n)] := by simp [seg]
    rw [seg_add, List.flatMap_append, List.length_append, e]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨?_, ?_⟩
    · push_cast
      rw [← add_assoc, I.step, h1]; ring
    · rw [seg_add, h2, ← h1, I.read]

end img

/-! ### The cut rule for `h` -/

theorem h_ne (l : Y) : h l ≠ [] := by cases l <;> decide
theorem e_ne (l : Y) : e l ≠ [] := by cases l <;> decide

theorem tile_eq {f : ℤ → ℤ} (hm : StrictMono f) {k k' c : ℤ} (h1 : f k ≤ c) (h2 : c < f (k + 1))
    (hc : f k' = c) : k' = k := by
  have a := hm.lt_iff_lt.1 (hc ▸ h2 : f k' < f (k + 1))
  have b := hm.le_iff_le.1 (hc ▸ h1 : f k ≤ f k')
  omega

/-- Three consecutive tiles read as one word. -/
theorem Img.three {α β : Type} {φ : α → List β} {y : ℤ → α} {x : ℤ → β} {κ : ℤ → ℤ}
    (I : Img φ y x κ) (k : ℤ) (d m : ℕ)
    (hd : d + m ≤ (φ (y (k - 1)) ++ φ (y k) ++ φ (y (k + 1))).length) :
    seg x (κ k - (φ (y (k - 1))).length + d) m =
      ((φ (y (k - 1)) ++ φ (y k) ++ φ (y (k + 1))).drop d).take m := by
  have e : seg y (k - 1) 3 = [y (k - 1), y k, y (k + 1)] := by
    simp [seg, List.range_succ]
    ring_nf
  have w := (I.window (k - 1) 3).2
  have s := I.step (k - 1)
  rw [e] at w
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc] at w
  have s' : κ (k - 1) = κ k - (φ (y (k - 1))).length := by
    rw [sub_add_cancel] at s; omega
  rw [s'] at w
  rw [← w, seg_sub _ _ _ _ _ (by simpa using hd)]

theorem cutH_words : ∀ a b c : Y, ∀ d : ℕ, d < (h b).length →
    ((((h a ++ h b ++ h c).drop ((h a).length + d - 2)).take 4 = [Y.i, Y.j, Y.j, Y.i]) ↔ d = 0) := by
  intro a b c d hd
  have hd' : d < 17 := lt_of_lt_of_le hd (by cases b <;> decide)
  interval_cases d <;> cases a <;> cases b <;> first | (exact absurd hd (by decide)) | (cases c <;> decide)

theorem B4_cutH : ∀ y x κ, Img h y x κ → ∀ c, (∃ k, κ k = c) ↔ seg x (c - 2) 4 = [.i, .j, .j, .i] := by
  intro y x κ I c
  obtain ⟨k, h1, h2⟩ := I.tile h_ne c
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - κ k by omega)
  have hlt : d < (h (y k)).length := by have := I.step k; omega
  have la : ∀ l, 4 ≤ (h l).length := by intro l; cases l <;> decide
  have l1 := la (y (k - 1)); have l3 := la (y (k + 1))
  have t := I.three k ((h (y (k - 1))).length + d - 2) 4 (by simp only [List.length_append]; omega)
  have p : κ k - ((h (y (k - 1))).length : ℤ) + ((h (y (k - 1))).length + d - 2 : ℕ) = c - 2 := by
    omega
  rw [p] at t
  rw [t, cutH_words _ _ _ _ hlt]
  constructor
  · rintro ⟨k', hk'⟩
    have := tile_eq (I.strictMono h_ne) h1 h2 hk'
    subst this; omega
  · intro h0; exact ⟨k, by omega⟩

end HKS.Proof
