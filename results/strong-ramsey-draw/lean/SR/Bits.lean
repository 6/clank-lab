namespace SR
/-! Bit tricks used by the certificate check. A graph on at most 16 vertices is one number:
bit `16*i+j` says whether `ij` is an edge. -/

def bit (M i j : Nat) : Bool := M.testBit (16*i+j)
def row (M i : Nat) : Nat := (M >>> (16*i)) % 65536
def addM (M u v : Nat) : Nat := M ||| ((1 <<< (16*u+v)) ||| (1 <<< (16*v+u)))

/-- `has r x`: at least `r` bits of `x` are set -/
def has : Nat → Nat → Bool
  | 0, _ => true
  | r+1, x => x != 0 && has r (x &&& (x-1))

theorem row_bit {M i j : Nat} (h : j < 16) : (row M i).testBit j = bit M i j := by
  have : (65536:Nat) = 2^16 := rfl
  rw [row, this, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bit]; simp [h]

theorem bit_addM {M u v i j : Nat} (hu : u < 16) (hv : v < 16) (hi : i < 16) (hj : j < 16) :
    bit (addM M u v) i j = (bit M i j || (i == u && j == v) || (i == v && j == u)) := by
  simp only [bit, addM, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have e1 : decide (16*u+v = 16*i+j) = (i == u && j == v) := by
    rw [Bool.eq_iff_iff]; simp; omega
  have e2 : decide (16*v+u = 16*i+j) = (i == v && j == u) := by
    rw [Bool.eq_iff_iff]; simp; omega
  rw [e1, e2, Bool.or_assoc]

theorem clr (x : Nat) : ∃ j, ∀ i, i ≠ j → x.testBit i = true → (x &&& (x-1)).testBit i = true := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    by_cases h0 : x = 0
    · subst h0; exact ⟨0, by simp⟩
    by_cases ho : x % 2 = 1
    · refine ⟨0, fun i hi h => ?_⟩
      cases i with
      | zero => omega
      | succ i =>
        rw [Nat.testBit_and, h, Bool.true_and, Nat.testBit_succ]
        rw [Nat.testBit_succ] at h
        have : (x-1)/2 = x/2 := by omega
        rw [this]; exact h
    · obtain ⟨j, hj⟩ := ih (x/2) (by omega)
      refine ⟨j+1, fun i hi h => ?_⟩
      cases i with
      | zero => rw [Nat.testBit_zero] at h; simp at h; omega
      | succ i =>
        have := hj i (by omega) (by rw [← Nat.testBit_succ]; exact h)
        rw [Nat.testBit_and] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have e : (x-1)/2 = x/2 - 1 := by omega
        rw [e]; exact this

theorem has_of : ∀ (r x : Nat) (l : List Nat), l.Nodup → (∀ i ∈ l, x.testBit i = true) → r ≤ l.length →
    has r x = true := by
  intro r
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro x l hn hl hr
    have x0 : x ≠ 0 := by
      rintro rfl
      cases l with
      | nil => simp at hr
      | cons a l => have := hl a (by simp); simp at this
    simp only [has, Bool.and_eq_true, bne_iff_ne]
    refine ⟨x0, ?_⟩
    obtain ⟨j, hj⟩ := clr x
    refine ih _ (l.erase j) (hn.erase j) ?_ ?_
    · intro i hi
      have := (hn.mem_erase_iff).1 hi
      exact hj i this.1 (hl i this.2)
    · have := List.length_erase (a := j) (l := l); split at this <;> omega

def allLt (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i r => f i && r) n
def anyLt (n : Nat) (f : Nat → Bool) : Bool := Nat.rec false (fun i r => f i || r) n

theorem allLt_iff {n f} (h : allLt n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have h' : (f n && allLt n f) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases e : i = n
    · exact e ▸ h'.1
    · exact ih h'.2 i (by omega)
end SR
