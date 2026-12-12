import HuovaSaarelaCounting.Words

namespace HuovaSaarela

variable {α : Type}

abbrev BoundedWord (α : Type) (b : ℕ) := {w : List α // w.length ≤ b}

def takeWord (b : ℕ) (w : List α) : BoundedWord α b :=
  ⟨w.take b, by simp⟩

noncomputable instance [Fintype α] (b : ℕ) : Fintype (BoundedWord α b) := by
  classical
  apply Fintype.ofInjective (f := fun w : BoundedWord α b =>
    (⟨⟨w.val.length, by have := w.property; omega⟩, w.val.get⟩ :
      Σ i : Fin (b + 1), Fin i.val → α))
  intro u v eh
  have hh := congrArg (fun t : Σ i : Fin (b + 1), Fin i.val → α => List.ofFn t.2) eh
  exact Subtype.ext (by simpa [List.ofFn_get] using hh)

/-- A count capped above all tested thresholds, paired with its residue. -/
abbrev Counter (p b : ℕ) := Fin (b + 2) × Fin p

def encodeCounter {p : ℕ} (hp : 0 < p) (b n : ℕ) : Counter p b :=
  (⟨min n (b + 1), by omega⟩, ⟨n % p, Nat.mod_lt _ hp⟩)

def bumpCounter {p b : ℕ} (hp : 0 < p) (x : Counter p b) : Counter p b :=
  (⟨min (x.1.val + 1) (b + 1), by omega⟩,
   ⟨(x.2.val + 1) % p, Nat.mod_lt _ hp⟩)

theorem bump_encode {p : ℕ} (hp : 0 < p) (b n : ℕ) :
    bumpCounter hp (encodeCounter hp b n) = encodeCounter hp b (n + 1) := by
  apply Prod.ext
  · apply Fin.ext
    change min (min n (b + 1) + 1) (b + 1) = min (n + 1) (b + 1)
    omega
  · apply Fin.ext
    exact Nat.mod_add_mod n p 1

@[ext] structure Summary (α : Type) (h p : ℕ) where
  front : BoundedWord α (p * h + h)
  back : BoundedWord α h
  size : Counter p (p * h)
  counts : Edge α h → Counter p ((p - 1) * h)

noncomputable instance [Fintype α] (h p : ℕ) : Fintype (Summary α h p) := by
  classical
  exact Fintype.ofEquiv
    (BoundedWord α (p * h + h) × BoundedWord α h ×
      Counter p (p * h) × (Edge α h → Counter p ((p - 1) * h)))
    { toFun := fun ⟨f, b, n, e⟩ => ⟨f, b, n, e⟩
      invFun := fun F => ⟨F.front, F.back, F.size, F.counts⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def summarize {h p : ℕ} (hp : 0 < p) (w : List α) : Summary α h p :=
  ⟨takeWord _ w, ⟨suffix h w, by simp⟩,
    encodeCounter hp _ w.length, fun e => encodeCounter hp _ (edgeCount w e)⟩

/-- Update the capped summary by prepending a letter. Each new edge
occurrence starts at that letter, so the first `h` old letters suffice. -/
noncomputable def prepend {h p : ℕ} (hp : 0 < p) (F : Summary α h p) (a : α) :
    Summary α h p :=
  open Classical in
  { front := takeWord _ (a :: F.front.val)
    back := if hw : F.back.val.length < h then ⟨a :: F.back.val, by simp; omega⟩
        else F.back
    size := bumpCounter hp F.size
    counts := fun e =>
      if (a :: F.front.val).take (h + 1) = List.ofFn e
      then bumpCounter hp (F.counts e)
      else F.counts e }

theorem prepend_summarize {h p : ℕ} (hp : 0 < p) (w : List α) (a : α) :
    prepend hp (summarize (h := h) hp w) a = summarize hp (a :: w) := by
  classical
  apply Summary.ext
  · apply Subtype.ext
    change (a :: w.take (p * h + h)).take (p * h + h) = (a :: w).take (p * h + h)
    generalize he : p * h + h = n
    cases n with
    | zero => rfl
    | succ n => simp [List.take_take]
  · apply Subtype.ext
    change (if hw : (suffix h w).length < h then
      (⟨a :: suffix h w, Nat.succ_le_of_lt hw⟩ : BoundedWord α h)
      else ⟨suffix h w, by simp⟩).val = suffix h (a :: w)
    split
    · rename_i hw
      have hlen : w.length < h := by simp at hw; omega
      have hfull : (a :: w).length ≤ h := by simp; omega
      simp [suffix_eq_self hlen.le, suffix_eq_self hfull]
    · rename_i hw
      have hlen : h ≤ w.length := by simp at hw; omega
      exact (suffix_cons_of_le a w hlen).symm
  · exact bump_encode hp _ _
  · funext e
    have htake :
        (a :: w.take (p * h + h)).take (h + 1) = (a :: w).take (h + 1) := by
      simp [List.take_take]
    simp only [prepend, summarize, takeWord, htake, edgeCount, factorCount]
    by_cases he : (a :: w).take (h + 1) = List.ofFn e
    · simp only [List.length_ofFn, ite_eq_left he, bump_encode, Nat.add_comm 1]
    · simp only [List.length_ofFn, ite_eq_right he, zero_add]

theorem run_prepend {h p : ℕ} (hp : 0 < p) (u w : List α) :
    run (prepend (h := h) hp) (summarize hp u) w = summarize hp (w.reverse ++ u) := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    change run (prepend hp) (prepend hp (summarize hp u) a) w = _
    rw [prepend_summarize, ih]
    simp

/-- The finite classifier stores the entire word below the cutoff and uses the
residue, threshold, and marked support tests above it. -/
def acceptsSummary {h p : ℕ} (F : Summary α h p) : Prop :=
  if F.size.1.val ≤ p * h then StrongPower (h + 1) p F.front.val else
    let s := F.front.val.take h
    let t := F.back.val
    let c := fun e : Edge α h => (p - 1) * seamCount s t e
    F.size.2.val = 0 ∧
      (∀ e, c e ≤ (F.counts e).1.val ∧ (F.counts e).2.val = c e % p) ∧
      ConnectedSupport s t (fun e => c e < (F.counts e).1.val)

def CappedTest (h p : ℕ) (w : List α) : Prop :=
  if w.length ≤ p * h then StrongPower (h + 1) p w else LongTest h p w

theorem accepts_summarize {h p : ℕ} (hp : 0 < p) (w : List α) :
    acceptsSummary (summarize (h := h) hp w) ↔ CappedTest h p w := by
  have hsize : min w.length (p * h + 1) ≤ p * h ↔ w.length ≤ p * h := by omega
  change (if min w.length (p * h + 1) ≤ p * h then _ else _) ↔ _
  unfold CappedTest
  by_cases hw : w.length ≤ p * h
  · simp only [ite_eq_left hw, ite_eq_left (hsize.mpr hw)]
    have hfront : w.length ≤ p * h + h := by omega
    simp [summarize, takeWord, List.take_of_length_le hfront]
  · simp only [ite_eq_right hw, ite_eq_right (fun h => hw (hsize.mp h))]
    have htake : (w.take (p * h + h)).take h = w.take h := by
      simp [List.take_take]
    simp only [summarize, takeWord, htake, encodeCounter, LongTest, ← Nat.dvd_iff_mod_eq_zero]
    have hb (e : Edge α h) : (p - 1) * seamCount (w.take h) (suffix h w) e ≤ (p - 1) * h :=
      Nat.mul_le_mul_left _ (seamCount_le (by simp) (by simp) e)
    have hle (e : Edge α h) :
        (p - 1) * seamCount (w.take h) (suffix h w) e ≤
          min (edgeCount w e) ((p - 1) * h + 1) ↔
        (p - 1) * seamCount (w.take h) (suffix h w) e ≤ edgeCount w e := by
      have := hb e
      omega
    have hlt (e : Edge α h) :
        (p - 1) * seamCount (w.take h) (suffix h w) e <
          min (edgeCount w e) ((p - 1) * h + 1) ↔
        (p - 1) * seamCount (w.take h) (suffix h w) e < edgeCount w e := by
      have := hb e
      omega
    have hsupport : (fun e : Edge α h => (p - 1) * seamCount (w.take h) (suffix h w) e <
          min (edgeCount w e) ((p - 1) * h + 1)) =
        (fun e => (p - 1) * seamCount (w.take h) (suffix h w) e < edgeCount w e) :=
      funext (fun e => propext (hlt e))
    rw [hsupport]
    simp only [hle]

theorem rational_capped_series [Fintype α] (h p : ℕ) (hp : 0 < p) :
    HasRationalSeries (fun L => (numberOfWords (CappedTest (α := α) h p) L : ℚ)) := by
  classical
  convert rational_acceptance_series (prepend (α := α) (h := h) hp) acceptsSummary
    (summarize hp []) using 1
  funext L
  unfold numberOfWords acceptanceCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, ← (reverseIndex L).sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [ofFn_reverseIndex, run_prepend]
  simp only [List.append_nil, Nat.cast_one]
  rw [accepts_summarize]

end HuovaSaarela
