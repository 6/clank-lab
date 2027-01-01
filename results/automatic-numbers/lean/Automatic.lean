/-
  Automatic.lean: automatic sequences (finite `k`-kernel), MSD-first automata with output,
  the class `InG` of codings of prime-base automatic tuples, digit functions, and equality of
  real numbers given by base-`b` digit sequences.
-/
import Core
namespace CDM26

/-! ### Automatic sequences: Eilenberg's finite-kernel definition -/

/-- `u` is `k`-automatic: it has finite range and finite `k`-kernel. -/
def IsAuto (k : Nat) {α : Type} (u : Nat → α) : Prop :=
  ∃ (F : List (Nat → α)) (R : List α), (∀ n, u n ∈ R) ∧
    ∀ e r, r < k ^ e → (fun m => u (k ^ e * m + r)) ∈ F

theorem IsAuto.map {k : Nat} {α β : Type} {u : Nat → α} (h : IsAuto k u) (g : α → β) :
    IsAuto k (fun n => g (u n)) := by
  obtain ⟨F, R, hR, hF⟩ := h
  refine ⟨F.map fun f => fun m => g (f m), R.map g, fun n => List.mem_map.2 ⟨u n, hR n, rfl⟩, ?_⟩
  intro e r hr
  exact List.mem_map.2 ⟨_, hF e r hr, rfl⟩

theorem IsAuto.pair {k : Nat} {α β : Type} {u : Nat → α} {v : Nat → β}
    (hu : IsAuto k u) (hv : IsAuto k v) : IsAuto k (fun n => (u n, v n)) := by
  obtain ⟨F, R, hR, hF⟩ := hu
  obtain ⟨F', R', hR', hF'⟩ := hv
  refine ⟨F.flatMap fun f => F'.map fun g => fun m => (f m, g m),
    R.flatMap fun x => R'.map fun y => (x, y), fun n => ?_, fun e r hr => ?_⟩
  · exact List.mem_flatMap.2 ⟨u n, hR n, List.mem_map.2 ⟨v n, hR' n, rfl⟩⟩
  · exact List.mem_flatMap.2 ⟨_, hF e r hr, List.mem_map.2 ⟨_, hF' e r hr, rfl⟩⟩

theorem isAuto_const (k : Nat) {α : Type} (c : α) : IsAuto k (fun _ => c) :=
  ⟨[fun _ => c], [c], fun _ => by simp, fun _ _ _ => by simp⟩

/-- Affine subsequences of automatic sequences are automatic. -/
theorem IsAuto.affine {k : Nat} (hk : 1 ≤ k) {α : Type} {u : Nat → α} (h : IsAuto k u)
    (A B : Nat) : IsAuto k (fun n => u (A * n + B)) := by
  obtain ⟨F, R, hR, hF⟩ := h
  refine ⟨F.flatMap fun f => (List.range (A + B + 1)).map fun c => fun m => f (A * m + c), R,
    fun n => hR _, fun e r hr => ?_⟩
  have hpos : 0 < k ^ e := Nat.pow_pos (by omega)
  refine List.mem_flatMap.2 ⟨_, hF e ((A * r + B) % k ^ e) (Nat.mod_lt _ hpos),
    List.mem_map.2 ⟨(A * r + B) / k ^ e, ?_, ?_⟩⟩
  · rw [List.mem_range, Nat.lt_succ_iff]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_add, Nat.mul_comm (k ^ e) A]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left _ hpos)
  · funext m
    have h1 := Nat.div_add_mod (A * r + B) (k ^ e)
    have h2 : k ^ e * (A * m + (A * r + B) / k ^ e) + (A * r + B) % k ^ e
        = A * (k ^ e * m + r) + B := by
      rw [Nat.mul_add, Nat.add_assoc, h1]
      grind
    simp only [h2]

/-- The backward shift `n ↦ n - 1` (truncated at `0`) preserves automaticity. -/
theorem IsAuto.pred {k : Nat} {α : Type} {u : Nat → α} (h : IsAuto k u) :
    IsAuto k (fun n => u (n - 1)) := by
  obtain ⟨F, R, hR, hF⟩ := h
  refine ⟨F ++ F.map fun f => fun m => if m = 0 then u 0 else f (m - 1), R, fun n => hR _,
    fun e r hr => ?_⟩
  rw [List.mem_append]
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · right
    subst h0
    refine List.mem_map.2 ⟨_, hF e (k ^ e - 1) (by omega), ?_⟩
    funext m
    by_cases hm : m = 0
    · subst hm; simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h2 : k ^ e * (m' + 1 - 1) + (k ^ e - 1) = k ^ e * (m' + 1) + 0 - 1 := by
        rw [Nat.mul_add, Nat.add_sub_cancel]; omega
      simp only [h2, hm, ite_false]
  · left
    have := hF e (r - 1) (by omega)
    have h2 : (fun m => u (k ^ e * m + (r - 1))) = fun m => u (k ^ e * m + r - 1) := by
      funext m
      rw [Nat.add_sub_assoc h0]
    rwa [h2] at this

/-- Purely periodic sequences are automatic in every base. -/
theorem isAuto_periodic (k : Nat) {α : Type} {M : Nat} (hM : 0 < M) (g : Nat → α) :
    IsAuto k (fun n => g (n % M)) := by
  refine ⟨(List.range M).flatMap fun a => (List.range M).map fun b => fun m => g ((a * m + b) % M),
    (List.range M).map g, fun n => List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ hM), rfl⟩,
    fun e r _ => ?_⟩
  refine List.mem_flatMap.2 ⟨k ^ e % M, List.mem_range.2 (Nat.mod_lt _ hM),
    List.mem_map.2 ⟨r % M, List.mem_range.2 (Nat.mod_lt _ hM), ?_⟩⟩
  funext m
  congr 1
  exact mod_add_congr (mod_mul_congr (Nat.mod_mod _ _) rfl) (Nat.mod_mod _ _)

/-- Positive prime-power inclusion: a `p ^ a`-automatic sequence is `p`-automatic. -/
theorem isAuto_of_pow {p a : Nat} {α : Type} {u : Nat → α} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (h : IsAuto (p ^ a) u) : IsAuto p u := by
  obtain ⟨F, R, hR, hF⟩ := h
  refine ⟨F.flatMap fun f => (List.range a).flatMap fun b => (List.range (p ^ a)).map fun c =>
    fun m => f (p ^ b * m + c), R, hR, fun e r hr => ?_⟩
  have hpos : ∀ n, 0 < p ^ n := fun n => Nat.pow_pos (by omega)
  have he : p ^ e = (p ^ a) ^ (e / a) * p ^ (e % a) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have hb : e % a < a := Nat.mod_lt _ ha
  have hQ : 0 < (p ^ a) ^ (e / a) := Nat.pow_pos (hpos a)
  refine List.mem_flatMap.2 ⟨_, hF (e / a) (r % (p ^ a) ^ (e / a)) (Nat.mod_lt _ hQ),
    List.mem_flatMap.2 ⟨e % a, List.mem_range.2 hb,
      List.mem_map.2 ⟨r / (p ^ a) ^ (e / a), List.mem_range.2 ?_, ?_⟩⟩⟩
  · refine Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (he ▸ hr)) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · funext m
    have h1 := Nat.div_add_mod r ((p ^ a) ^ (e / a))
    have h2 : (p ^ a) ^ (e / a) * (p ^ (e % a) * m + r / (p ^ a) ^ (e / a)) +
        r % (p ^ a) ^ (e / a) = p ^ e * m + r := by
      rw [Nat.mul_add, Nat.add_assoc, h1, he, Nat.mul_assoc]
    simp only [h2]

/-! ### Base-`k` digits -/

/-- Standard base-`k` expansion, most significant digit first; `toDigits k 0 = []`. -/
def toDigits (k n : Nat) : List Nat :=
  if _h : 2 ≤ k ∧ 0 < n then toDigits k (n / k) ++ [n % k] else []
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 (by omega)

/-- Value of a digit word, most significant digit first. -/
def evalDigits (k : Nat) (w : List Nat) : Nat := w.foldl (fun x d => k * x + d) 0

/-- The `k`-adic valuation (with junk value `0` at `n = 0`). -/
def v_k (k n : Nat) : Nat :=
  if _h : (2 ≤ k ∧ 0 < n) ∧ n % k = 0 then v_k k (n / k) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.1.2 (by omega)

/-- The least significant nonzero base-`k` digit. -/
def d_k (k n : Nat) : Nat := n / k ^ v_k k n % k

/-- Sum of base-`k` digits. -/
def sumDigits (k n : Nat) : Nat := (toDigits k n).sum

/-- Weighted digit sum. -/
def weightedSum (k : Nat) (w : Nat → Nat) (n : Nat) : Nat := ((toDigits k n).map w).sum

/-- Number of digits equal to `c`. -/
def countDigit (k c n : Nat) : Nat := (toDigits k n).count c

theorem toDigits_zero (k : Nat) : toDigits k 0 = [] := by
  rw [toDigits]; simp

theorem toDigits_pos {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    toDigits k n = toDigits k (n / k) ++ [n % k] := by
  rw [toDigits]; simp [hk, hn]

theorem evalDigits_snoc (k : Nat) (w : List Nat) (d : Nat) :
    evalDigits k (w ++ [d]) = k * evalDigits k w + d := by
  simp [evalDigits]

theorem evalDigits_nil (k : Nat) : evalDigits k [] = 0 := rfl

theorem evalDigits_toDigits {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    evalDigits k (toDigits k n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [toDigits_zero]; rfl
    · rw [toDigits_pos hk h, evalDigits_snoc, ih _ (Nat.div_lt_self h (by omega)),
        Nat.div_add_mod]

theorem toDigits_lt {k : Nat} (hk : 2 ≤ k) (n : Nat) : ∀ d ∈ toDigits k n, d < k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [toDigits_zero]; simp
    · rw [toDigits_pos hk h]
      intro d hd
      rcases List.mem_append.1 hd with h1 | h1
      · exact ih _ (Nat.div_lt_self h (by omega)) d h1
      · rw [List.mem_singleton.1 h1]; exact Nat.mod_lt _ (by omega)

/-- The expansion has no leading zero. -/
theorem toDigits_head_ne_zero {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    (toDigits k n).head? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [toDigits_zero]; simp
    · rw [toDigits_pos hk h]
      have h1 := ih _ (Nat.div_lt_self h (show 1 < k by omega))
      rcases Nat.eq_zero_or_pos (n / k) with h2 | h2
      · rw [h2, toDigits_zero]
        have : n < k := (Nat.div_eq_zero_iff_lt (by omega)).1 h2
        rw [Nat.mod_eq_of_lt this]
        simp; omega
      · rw [toDigits_pos hk h2] at h1 ⊢
        cases hD : toDigits k (n / k / k) with
        | nil => rw [hD] at h1; simpa using h1
        | cons x l => rw [hD] at h1; simpa using h1

theorem evalDigits_lt {k : Nat} (w : List Nat) (h : ∀ d ∈ w, d < k) :
    evalDigits k w < k ^ w.length := by
  induction hn : w.length generalizing w with
  | zero => simp [List.length_eq_zero_iff.1 hn, evalDigits]
  | succ n ih =>
    have hne : w ≠ [] := by intro h; subst h; simp at hn
    have hw := (List.dropLast_concat_getLast hne).symm
    have h1 := ih w.dropLast (fun d hd => h d ((List.dropLast_sublist w).subset hd)) (by simp [hn])
    have h2 := h _ (List.getLast_mem hne)
    rw [hw, evalDigits_snoc, Nat.pow_succ]
    calc _ < k * evalDigits k w.dropLast + k := by omega
      _ = (evalDigits k w.dropLast + 1) * k := by grind
      _ ≤ _ := Nat.mul_le_mul_right _ h1

/-! ### The `k`-adic valuation -/

theorem v_k_of_not_dvd {k n : Nat} (h : ¬ k ∣ n) : v_k k n = 0 := by
  rw [v_k]
  have : n % k ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
  simp [this]

theorem v_k_mul {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) : v_k k (k * n) = v_k k n + 1 := by
  rw [v_k]
  have h1 : 0 < k * n := Nat.mul_pos (by omega) hn
  have h2 : k * n / k = n := Nat.mul_div_cancel_left _ (by omega)
  simp only [Nat.mul_mod_right, h2]
  simp [hk]
  omega

theorem v_k_pow_mul {k n : Nat} (hk : 2 ≤ k) (hn : ¬ k ∣ n) (e : Nat) :
    v_k k (k ^ e * n) = e := by
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (Nat.dvd_zero k) hn
    · exact h
  induction e with
  | zero => simpa using v_k_of_not_dvd hn
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (k ^ e) k, Nat.mul_assoc,
      v_k_mul hk (Nat.mul_pos (Nat.pow_pos (by omega)) hpos), ih]

/-- Defining property of the valuation. -/
theorem v_k_spec {k : Nat} (hk : 2 ≤ k) : ∀ n, 0 < n → ∃ x, n = k ^ v_k k n * x ∧ ¬ k ∣ x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : k ∣ n
    · obtain ⟨c, rfl⟩ := h
      have hc : 0 < c := Nat.pos_of_mul_pos_left hn
      obtain ⟨x, h1, h2⟩ := ih c (by
        have := Nat.mul_le_mul_right c hk; omega) hc
      refine ⟨x, ?_, h2⟩
      rw [v_k_mul hk hc, Nat.pow_succ, Nat.mul_comm (k ^ _) k, Nat.mul_assoc, ← h1]
    · exact ⟨n, by simp [v_k_of_not_dvd h], h⟩

theorem v_k_iff {k n e : Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    v_k k n = e ↔ k ^ e ∣ n ∧ ¬ k ^ (e + 1) ∣ n := by
  obtain ⟨x, h1, h2⟩ := v_k_spec hk n hn
  have hpos : ∀ j, 0 < k ^ j := fun j => Nat.pow_pos (by omega)
  have key : k ^ v_k k n ∣ n ∧ ¬ k ^ (v_k k n + 1) ∣ n := by
    refine ⟨⟨x, h1⟩, fun ⟨c, hc⟩ => h2 ⟨c, ?_⟩⟩
    refine Nat.eq_of_mul_eq_mul_left (hpos (v_k k n)) ?_
    rw [← h1, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact hc
  refine ⟨fun h => h ▸ key, fun ⟨h3, h4⟩ => ?_⟩
  rcases Nat.lt_trichotomy (v_k k n) e with h | h | h
  · exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow k h) h3) key.2
  · exact h
  · exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow k h) key.1) h4

/-- Reading off valuation and low block of `Y ≡ u * k ^ e (mod k ^ (e + s))`. -/
theorem v_k_low_block {k e s u Y : Nat} (hk : 2 ≤ k) (hs : 1 ≤ s) (hu : u < k ^ s)
    (hku : ¬ k ∣ u) (h : Y % k ^ (e + s) = u * k ^ e % k ^ (e + s)) :
    v_k k Y = e ∧ Y / k ^ v_k k Y % k ^ s = u := by
  have hpos : 0 < k ^ e := Nat.pow_pos (by omega)
  have h1 : Y % k ^ (e + s) = k ^ e * u := by
    rw [h, Nat.pow_add, Nat.mul_comm u, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hu]
  have h2 : Y = k ^ e * (k ^ s * (Y / k ^ (e + s)) + u) := by
    have := Nat.div_add_mod Y (k ^ (e + s))
    rw [h1] at this
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, this]
  have h3 : ¬ k ∣ k ^ s * (Y / k ^ (e + s)) + u := by
    intro hd
    refine hku ((Nat.dvd_add_right ?_).1 hd)
    exact Nat.dvd_trans (by simpa using Nat.pow_dvd_pow k hs) (Nat.dvd_mul_right _ _)
  have h4 : v_k k Y = e := by rw [h2]; exact v_k_pow_mul hk h3 e
  refine ⟨h4, ?_⟩
  rw [h4]
  conv => lhs; rw [h2]
  rw [Nat.mul_div_cancel_left _ hpos, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

/-- The last `s` base-`k` digits of `x`, padded with zeros. -/
def padDigits (k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | s + 1, x => padDigits k s (x / k) ++ [x % k]

theorem padDigits_length (k : Nat) : ∀ s x, (padDigits k s x).length = s
  | 0, _ => rfl
  | s + 1, x => by simp [padDigits, padDigits_length k s]

/-- Splitting a block of digits. -/
theorem step_split {k t m r : Nat} (hk : 0 < k) :
    (k ^ (t + 1) * m + r) / k = k ^ t * m + r / k ∧ (k ^ (t + 1) * m + r) % k = r % k := by
  have h1 : k ^ (t + 1) * m + r = k * (k ^ t * m) + r := by
    rw [Nat.pow_succ, Nat.mul_comm (k ^ t) k, Nat.mul_assoc]
  rw [h1]
  exact ⟨Nat.mul_add_div hk _ _, Nat.mul_add_mod _ _ _⟩

theorem div_lt_pow {k t r : Nat} (hr : r < k ^ (t + 1)) : r / k < k ^ t := by
  refine Nat.div_lt_of_lt_mul ?_
  rwa [Nat.mul_comm, ← Nat.pow_succ]

theorem padDigits_append {k : Nat} (hk : 0 < k) (s : Nat) : ∀ t m r, r < k ^ t →
    padDigits k (s + t) (k ^ t * m + r) = padDigits k s m ++ padDigits k t r
  | 0, m, r, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [padDigits]
  | t + 1, m, r, hr => by
    obtain ⟨h1, h2⟩ := step_split (t := t) (m := m) (r := r) hk
    rw [← Nat.add_assoc, padDigits, h1, h2, padDigits_append hk s t m _ (div_lt_pow hr), padDigits,
      List.append_assoc]

theorem toDigits_append {k : Nat} (hk : 2 ≤ k) : ∀ t m r, 0 < m → r < k ^ t →
    toDigits k (k ^ t * m + r) = toDigits k m ++ padDigits k t r
  | 0, m, r, _, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [padDigits]
  | t + 1, m, r, hm, hr => by
    obtain ⟨h1, h2⟩ := step_split (t := t) (m := m) (r := r) (show 0 < k by omega)
    have h3 : 0 < k ^ (t + 1) * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm
    rw [toDigits_pos hk (by omega), h1, h2, toDigits_append hk t m _ hm (div_lt_pow hr), padDigits,
      List.append_assoc]

theorem evalDigits_padDigits (k : Nat) : ∀ s r, r < k ^ s → evalDigits k (padDigits k s r) = r
  | 0, r, hr => by
    have : r = 0 := by simpa using hr
    subst this
    rfl
  | s + 1, r, hr => by
    rw [padDigits, evalDigits_snoc, evalDigits_padDigits k s _ (div_lt_pow hr), Nat.div_add_mod]

theorem padDigits_evalDigits {k : Nat} : ∀ (s : Nat) (w : List Nat), w.length = s →
    (∀ d ∈ w, d < k) → padDigits k s (evalDigits k w) = w
  | 0, w, hs, _ => by rw [List.length_eq_zero_iff.1 hs]; rfl
  | s + 1, w, hs, h => by
    have hne : w ≠ [] := by intro h; subst h; simp at hs
    have hw := (List.dropLast_concat_getLast hne).symm
    have h1 := padDigits_evalDigits s w.dropLast (by simp [hs])
      (fun d hd => h d ((List.dropLast_sublist w).subset hd))
    have h2 := h _ (List.getLast_mem hne)
    conv => lhs; rw [hw]
    rw [evalDigits_snoc, padDigits, Nat.mul_add_div (by omega), Nat.mul_add_mod,
      Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2, Nat.add_zero, h1, ← hw]

/-! ### MSD-first automata with output -/

/-- Deterministic finite automaton with output reading base-`k` digits, most significant digit
first; leading zeros do not matter. -/
structure MsdDfao (k : Nat) (α : Type) where
  states : Nat
  init : Fin states
  trans : Fin states → Fin k → Fin states
  out : Fin states → α
  init_zero : (hk : 0 < k) → trans init ⟨0, hk⟩ = init

/-- Run the automaton on a digit word (letters are reduced mod `k`, which does nothing on
base-`k` digits, see `toDigits_lt`). -/
def MsdDfao.run {k : Nat} {α : Type} (A : MsdDfao k α) (hk : 2 ≤ k) (q : Fin A.states)
    (w : List Nat) : Fin A.states :=
  w.foldl (fun q d => A.trans q ⟨d % k, Nat.mod_lt d (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩) q

/-- The sequence computed by the automaton. -/
def MsdDfao.eval {k : Nat} {α : Type} (A : MsdDfao k α) (hk : 2 ≤ k) (n : Nat) : α :=
  A.out (A.run hk A.init (toDigits k n))

theorem MsdDfao.run_append {k : Nat} {α : Type} (A : MsdDfao k α) (hk : 2 ≤ k)
    (q : Fin A.states) (v w : List Nat) :
    A.run hk q (v ++ w) = A.run hk (A.run hk q v) w := by
  simp [MsdDfao.run]

/-- One step of the automaton, valid for all `n` (also `n = 0`). -/
theorem MsdDfao.run_step {k : Nat} {α : Type} (A : MsdDfao k α) (hk : 2 ≤ k) (n : Nat) :
    A.run hk A.init (toDigits k n) =
      A.trans (A.run hk A.init (toDigits k (n / k))) ⟨n % k, Nat.mod_lt _ (by omega)⟩ := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [Nat.zero_div, toDigits_zero, Nat.zero_mod]
    exact (A.init_zero (by omega)).symm
  · rw [toDigits_pos hk h, A.run_append]
    simp [MsdDfao.run]

theorem MsdDfao.run_split {k : Nat} {α : Type} (A : MsdDfao k α) (hk : 2 ≤ k) :
    ∀ (e m r : Nat), r < k ^ e → A.run hk A.init (toDigits k (k ^ e * m + r)) =
      A.run hk (A.run hk A.init (toDigits k m)) (padDigits k e r)
  | 0, m, r, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [padDigits, MsdDfao.run]
  | e + 1, m, r, hr => by
    obtain ⟨h2, h3⟩ := step_split (t := e) (m := m) (r := r) (show 0 < k by omega)
    have h4 := div_lt_pow hr
    rw [A.run_step, padDigits, A.run_append]
    simp only [h2, h3, A.run_split hk e m (r / k) h4]
    simp [MsdDfao.run]

/-- Every sequence computed by an MSD-first automaton has a finite `k`-kernel. -/
theorem msdDfao_isAuto {k : Nat} {α : Type} (hk : 2 ≤ k) (A : MsdDfao k α) :
    IsAuto k (A.eval hk) := by
  obtain ⟨T, hT⟩ := finite_pi A.states (fun _ => α) (fun _ => (List.finRange A.states).map A.out)
  refine ⟨T.map fun g => fun m => g (A.run hk A.init (toDigits k m)),
    (List.finRange A.states).map A.out,
    fun n => List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩, fun e r hr => ?_⟩
  refine List.mem_map.2 ⟨fun q => A.out (A.run hk q (padDigits k e r)),
    hT _ fun q => List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
  funext m
  simp only [MsdDfao.eval, A.run_split hk e m r hr]

/-! ### The class `𝒢` -/

/-- `a` is a pointwise coding of a finite tuple of automatic sequences in distinct prime bases. -/
def InG {α : Type} (a : Nat → α) : Prop :=
  ∃ (r : Nat) (ℓ : Fin r → Nat) (Δ : Fin r → Nat) (u : ∀ i, Nat → Fin (Δ i))
    (φ : (∀ i, Fin (Δ i)) → α),
    (∀ i, IsPrime (ℓ i)) ∧ Function.Injective ℓ ∧ (∀ i, IsAuto (ℓ i) (u i)) ∧
      ∀ n, a n = φ (fun i => u i n)

/-- An automatic sequence can be recoded over an alphabet `Fin N`. -/
theorem IsAuto.recode {k : Nat} {α : Type} {u : Nat → α} (h : IsAuto k u) :
    ∃ (N : Nat) (c : Nat → Fin N) (g : Fin N → α), IsAuto k c ∧ ∀ n, u n = g (c n) := by
  have h0 := h
  obtain ⟨F, R, hR, hF⟩ := h
  have hidx : ∀ x : α, ∃ i : Fin R.length, x ∈ R → R.get i = x := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨i, hi⟩ := List.get_of_mem hx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, List.length_pos_of_mem (hR 0)⟩, fun h => absurd h hx⟩
  exact ⟨R.length, fun n => Classical.choose (hidx (u n)), R.get,
    h0.map (fun x => Classical.choose (hidx x)),
    fun n => (Classical.choose_spec (hidx (u n)) (hR n)).symm⟩

/-- `𝒢` may be presented with arbitrary (finite-range) alphabets. -/
theorem InG.of_auto {α : Type} {a : Nat → α} {r : Nat} (ℓ : Fin r → Nat) (β : Fin r → Type)
    (u : ∀ i, Nat → β i) (φ : (∀ i, β i) → α) (hp : ∀ i, IsPrime (ℓ i))
    (hinj : Function.Injective ℓ) (hu : ∀ i, IsAuto (ℓ i) (u i))
    (ha : ∀ n, a n = φ (fun i => u i n)) : InG a := by
  have h := fun i => (hu i).recode
  refine ⟨r, ℓ, fun i => Classical.choose (h i),
    fun i => Classical.choose (Classical.choose_spec (h i)),
    fun x => φ fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (h i))) (x i),
    hp, hinj,
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h i)))).1,
    fun n => ?_⟩
  rw [ha n]
  congr 1
  funext i
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h i)))).2 n

theorem InG.congr {α : Type} {a b : Nat → α} (h : InG a) (hab : ∀ n, b n = a n) : InG b := by
  have : b = a := funext hab
  rwa [this]

/-- Closure under pointwise coding. -/
theorem InG.map {α β : Type} {a : Nat → α} (h : InG a) (g : α → β) : InG (fun n => g (a n)) := by
  obtain ⟨r, ℓ, Δ, u, φ, h1, h2, h3, h4⟩ := h
  exact ⟨r, ℓ, Δ, u, fun x => g (φ x), h1, h2, h3, fun n => congrArg g (h4 n)⟩

/-- Constant sequences belong to `𝒢`. -/
theorem InG.const {α : Type} (c : α) : InG (fun _ => c) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => c, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩

/-- A sequence automatic in a prime base belongs to `𝒢`. -/
theorem IsAuto.inG {p : Nat} {α : Type} {u : Nat → α} (hp : IsPrime p) (h : IsAuto p u) :
    InG u :=
  InG.of_auto (r := 1) (fun _ => p) (fun _ => α) (fun _ => u) (fun x => x 0) (fun _ => hp)
    (fun i j _ => Subsingleton.elim i j) (fun _ => h) (fun _ => rfl)

/-- Periodic sequences belong to `𝒢`. -/
theorem InG.periodic {α : Type} {M : Nat} (hM : 0 < M) (g : Nat → α) :
    InG (fun n => g (n % M)) :=
  (isAuto_periodic 2 hM g).inG isPrime_two

/-- Closure under affine maps `n ↦ A * n + B`. -/
theorem InG.affine {α : Type} {a : Nat → α} (h : InG a) (A B : Nat) (_hA : 1 ≤ A) :
    InG (fun n => a (A * n + B)) := by
  obtain ⟨r, ℓ, Δ, u, φ, h1, h2, h3, h4⟩ := h
  exact ⟨r, ℓ, Δ, fun i n => u i (A * n + B), φ, h1, h2,
    fun i => (h3 i).affine (h1 i).pos A B, fun n => h4 _⟩

/-- Closure under forward shifts. -/
theorem InG.shift {α : Type} {a : Nat → α} (h : InG a) (c : Nat) : InG (fun n => a (n + c)) := by
  simpa using h.affine 1 c (Nat.le_refl 1)

/-- Joint closure: the pair `(a n, a (n - 1))` belongs to `𝒢`. -/
theorem InG.pair_pred {α : Type} {a : Nat → α} (h : InG a) :
    InG (fun n => (a n, a (n - 1))) := by
  obtain ⟨r, ℓ, Δ, u, φ, h1, h2, h3, h4⟩ := h
  exact InG.of_auto ℓ (fun i => Fin (Δ i) × Fin (Δ i)) (fun i n => (u i n, u i (n - 1)))
    (fun x => (φ fun i => (x i).1, φ fun i => (x i).2)) h1 h2
    (fun i => (h3 i).pair (h3 i).pred) (fun n => by rw [h4 n, h4 (n - 1)])

/-- Closure under the backward shift `n ↦ n - 1`. -/
theorem InG.pred {α : Type} {a : Nat → α} (h : InG a) : InG (fun n => a (n - 1)) :=
  h.pair_pred.map Prod.snd

/-! ### Real numbers in base `b` -/

/-- `∑_{t < n} a t * b ^ (n - 1 - t)`, i.e. `b ^ n` times the `n`-th partial sum of
`∑ a t * b ^ (-t-1)`. -/
def partialSumInt (b : Nat) (a : Nat → Nat) (n : Nat) : Int :=
  ((List.range n).map fun t => (a t : Int) * (b : Int) ^ (n - 1 - t)).sum

/-- `∑ a t * b ^ (-t-1) = ∑ a' t * b ^ (-t-1)`: the difference of the `n`-th partial sums,
which is `(partialSumInt b a n - partialSumInt b a' n) / b ^ n`, tends to `0`. -/
def SameBaseReal (b : Nat) (a a' : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ N : Nat, ∀ n, n ≥ N →
    Int.natAbs ((partialSumInt b a n : Int) - (partialSumInt b a' n : Int)) * m < b ^ n

theorem partialSumInt_succ (b : Nat) (a : Nat → Nat) (n : Nat) :
    partialSumInt b a (n + 1) = b * partialSumInt b a n + a n := by
  have key : ∀ (c : Int) (l : List Nat) (f g : Nat → Int), (∀ t ∈ l, f t = c * g t) →
      (l.map f).sum = c * (l.map g).sum := by
    intro c l f g
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun t ht => h t (by simp [ht]), h x (by simp), Int.mul_add]
  unfold partialSumInt
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [key b (List.range n) _ (fun t => (a t : Int) * (b : Int) ^ (n - 1 - t))]
  · simp
  · intro t ht
    have ht := List.mem_range.1 ht
    have : n + 1 - 1 - t = (n - 1 - t) + 1 := by omega
    rw [this, Int.pow_succ]
    grind

theorem sameBaseReal_refl {b : Nat} (hb : 1 ≤ b) (a : Nat → Nat) : SameBaseReal b a a := by
  intro m
  refine ⟨0, fun n _ => ?_⟩
  simp only [Int.sub_self, Int.natAbs_zero, Nat.zero_mul]
  exact Nat.pow_pos hb

/-- Growth lemma: an integer sequence that stays essentially `b`-expanding and is strictly
expanding once has size at least `b ^ (n - N)`. -/
theorem expanding_growth {b : Nat} (hb : 2 ≤ b) (D : Nat → Int) (N0 : Nat) (h0 : 1 ≤ D N0)
    (h1 : ∀ n, N0 ≤ n → b * D n - (b - 1) ≤ D (n + 1))
    (h2 : ∃ n, N0 ≤ n ∧ b * D n - (b - 2) ≤ D (n + 1)) :
    ∃ N, ∀ n, N ≤ n → (b : Int) ^ n ≤ D n * (b : Int) ^ N := by
  have hb' : (2 : Int) ≤ b := by exact_mod_cast hb
  have hge : ∀ j, 1 ≤ D (N0 + j) := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have := h1 (N0 + j) (by omega)
      have h3 : (b : Int) * 1 ≤ b * D (N0 + j) := Int.mul_le_mul_of_nonneg_left ih (by omega)
      rw [← Nat.add_assoc]
      omega
  obtain ⟨n, hn, h2⟩ := h2
  have hn1 : 2 ≤ D (n + 1) := by
    have := hge (n - N0)
    rw [Nat.add_sub_cancel' hn] at this
    have h3 : (b : Int) * 1 ≤ b * D n := Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  refine ⟨n + 1, ?_⟩
  have key : ∀ j, (b : Int) ^ j ≤ D (n + 1 + j) - 1 := by
    intro j
    induction j with
    | zero => simp; omega
    | succ j ih =>
      have := h1 (n + 1 + j) (by omega)
      have h3 := Int.mul_le_mul_of_nonneg_left ih (show (0 : Int) ≤ b by omega)
      rw [Int.pow_succ, Int.mul_comm]
      rw [Int.mul_sub] at h3
      rw [← Nat.add_assoc]
      omega
  intro m hm
  have h4 := key (m - (n + 1))
  rw [Nat.add_sub_cancel' hm] at h4
  have h5 : (b : Int) ^ m = (b : Int) ^ (m - (n + 1)) * (b : Int) ^ (n + 1) := by
    rw [← Int.pow_add, Nat.sub_add_cancel hm]
  rw [h5]
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.pow_nonneg (by omega))

/-- Uniqueness of base-`b` expansions that are neither eventually `0` nor eventually `b - 1`. -/
theorem sameBaseReal_eq_of_not_eventually_const {b : Nat} (hb : 2 ≤ b) {a a' : Nat → Nat}
    (hd : ∀ t, a t < b ∧ a' t < b) (h : SameBaseReal b a a')
    (h0 : ∀ N, ∃ t, t ≥ N ∧ a t ≠ 0) (h1 : ∀ N, ∃ t, t ≥ N ∧ a t ≠ b - 1) :
    ∀ t, a t = a' t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    refine Classical.byContradiction fun hne => ?_
    have heq : ∀ n, n ≤ t → partialSumInt b a n = partialSumInt b a' n := by
      intro n
      induction n with
      | zero => intro _; simp [partialSumInt]
      | succ n ihn =>
        intro hn
        rw [partialSumInt_succ, partialSumInt_succ, ihn (by omega), ih n (by omega)]
    -- a growing difference contradicts equality of the reals
    have contra : ∀ D : Nat → Int,
        (∀ n, (D n).natAbs = (partialSumInt b a n - partialSumInt b a' n).natAbs) →
        ¬ ∃ N, ∀ n, N ≤ n → (b : Int) ^ n ≤ D n * (b : Int) ^ N := by
      rintro D hD ⟨N, hN⟩
      obtain ⟨N', hN'⟩ := h (b ^ N)
      have h3 := hN (N + N') (by omega)
      have h4 := hN' (N + N') (by omega)
      rw [← hD] at h4
      have h5 : D (N + N') * (b : Int) ^ N ≤ (D (N + N')).natAbs * (b : Int) ^ N :=
        Int.mul_le_mul_of_nonneg_right Int.le_natAbs (Int.pow_nonneg (by omega))
      have h6 : (b : Int) ^ (N + N') ≤ (D (N + N')).natAbs * (b : Int) ^ N :=
        Int.le_trans h3 h5
      have h7 : b ^ (N + N') ≤ (D (N + N')).natAbs * b ^ N := by exact_mod_cast h6
      omega
    have hs := partialSumInt_succ b a
    have hs' := partialSumInt_succ b a'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · -- `a t < a' t`: use a later digit `a t ≠ b - 1`
      refine contra (fun n => partialSumInt b a' n - partialSumInt b a n) (fun n => by omega)
        (expanding_growth hb _ (t + 1) ?_ ?_ ?_)
      · show 1 ≤ partialSumInt b a' (t + 1) - partialSumInt b a (t + 1)
        rw [hs, hs', heq t (Nat.le_refl t)]; omega
      · intro n _
        show _ ≤ partialSumInt b a' (n + 1) - partialSumInt b a (n + 1)
        rw [hs, hs', Int.mul_sub]
        have := hd n
        omega
      · obtain ⟨n, hn, hn1⟩ := h1 (t + 1)
        refine ⟨n, hn, ?_⟩
        show _ ≤ partialSumInt b a' (n + 1) - partialSumInt b a (n + 1)
        rw [hs, hs', Int.mul_sub]
        have := hd n
        omega
    · refine contra (fun n => partialSumInt b a n - partialSumInt b a' n) (fun n => rfl)
        (expanding_growth hb _ (t + 1) ?_ ?_ ?_)
      · show 1 ≤ partialSumInt b a (t + 1) - partialSumInt b a' (t + 1)
        rw [hs, hs', heq t (Nat.le_refl t)]; omega
      · intro n _
        show _ ≤ partialSumInt b a (n + 1) - partialSumInt b a' (n + 1)
        rw [hs, hs', Int.mul_sub]
        have := hd n
        omega
      · obtain ⟨n, hn, hn1⟩ := h0 (t + 1)
        refine ⟨n, hn, ?_⟩
        show _ ≤ partialSumInt b a (n + 1) - partialSumInt b a' (n + 1)
        rw [hs, hs', Int.mul_sub]
        have := hd n
        omega

end CDM26
