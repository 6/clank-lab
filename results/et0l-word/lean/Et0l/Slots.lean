import Et0l.Count
import Et0l.Grammar

/-! # Positions in the word of a tour -/

namespace Et0l

theorem port_vtx (d : Dart) (s : Bool) : Port.vtx (d.1, s) = d.src ∨ Port.vtx (d.1, s) = d.tgt := by
  obtain ⟨c, b⟩ := d
  cases b <;> cases s <;> simp [Port.vtx, Dart.src, Dart.tgt]

/-- A port of a slot that does not traverse `f` is on the side of the walk before and after it. -/
theorem port_side {o : Vtx → Bool} {H i : ℕ} {f : Vtx} (hi : i < nn o H) (h : (dt o H i).1 ≠ f)
    (s : Bool) : (f <:+ Port.vtx ((dt o H i).1, s) ↔ f <:+ cor o H i) ∧
      (f <:+ Port.vtx ((dt o H i).1, s) ↔ f <:+ cor o H (i + 1)) := by
  have h1 := dart_side (dt_edge hi).1 h
  rw [← dt_src hi, ← dt_tgt hi]
  rcases port_vtx (dt o H i) s with e | e <;> rw [e] <;> simp [h1]

namespace Tour
variable {A G : Type*} [Group G] {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ} {F : Families φ H P rank}
  {n : ℕ} {x : Port → Fin (n ^ P)} (τ : Tour F n x)

/-- the position at which slot `s` starts -/
def pos (s : ℕ) : ℕ := ((List.range s).flatMap τ.sl).length

/-- the point after `r` letters -/
def PT (r : ℕ) : G := τ.st 0 * eval φ (τ.word.take r)

theorem pos_succ (s : ℕ) : τ.pos (s + 1) = τ.pos s + (τ.sl s).length := by
  simp [pos, List.range_succ]

theorem pos_mono : StrictMono τ.pos :=
  strictMono_nat_of_lt_succ fun s => by rw [pos_succ]; have := τ.two_le s; omega

theorem pos_two (s : ℕ) : τ.pos s + 2 ≤ τ.pos (s + 1) := by
  rw [pos_succ]; have := τ.two_le s; omega

theorem pos_zero : τ.pos 0 = 0 := rfl

theorem pos_N : τ.pos (nn τ.o H) = τ.word.length := rfl

theorem st_eq (s : ℕ) : τ.st s = τ.st 0 * eval φ ((List.range s).flatMap τ.sl) := by
  induction s with
  | zero => simp [eval]
  | succ s ih => rw [τ.st_succ, ih, List.range_succ, List.flatMap_append, eval_append]
                 simp [mul_assoc]

theorem PT_eq {s r : ℕ} (hs : s < nn τ.o H) (h1 : τ.pos s ≤ r) (h2 : r ≤ τ.pos (s + 1)) :
    τ.PT r = τ.pt s (r - τ.pos s) := by
  obtain ⟨l, hl⟩ : ∃ l, τ.word = (List.range s).flatMap τ.sl ++ (τ.sl s ++ l) := by
    obtain ⟨j, hj⟩ : ∃ j, nn τ.o H = s + 1 + j := ⟨nn τ.o H - s - 1, by omega⟩
    refine ⟨((List.range j).map (s + 1 + ·)).flatMap τ.sl, ?_⟩
    have : τ.word = (List.range (s + 1 + j)).flatMap τ.sl := by rw [← hj]; rfl
    rw [this, List.range_add, List.range_succ]; simp
  unfold PT pt
  rw [st_eq τ s, hl, List.take_append, eval_append, mul_assoc]
  rw [List.take_of_length_le h1]
  congr 2
  rw [pos_succ] at h2
  rw [List.take_append_of_le_length (by unfold pos at *; omega)]; rfl

theorem slice_val {r r' : ℕ} (h : r ≤ r') :
    eval φ (slice τ.word r r') = (τ.PT r)⁻¹ * τ.PT r' := by
  unfold PT slice
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, eval_append]
  simp

theorem PT_last : τ.PT τ.word.length = τ.PT 0 := by
  have h := τ.closed
  have h2 := τ.st_eq (nn τ.o H)
  unfold PT
  rw [List.take_length]
  have h3 : τ.word = (List.range (nn τ.o H)).flatMap τ.sl := rfl
  rw [h3, ← h2]
  change τ.st (nn τ.o H) = τ.st 0 at h
  rw [h]; simp [eval]

/-- the slot of the letter `r` -/
def so (r : ℕ) : ℕ := Nat.findGreatest (fun s => τ.pos s ≤ r) (nn τ.o H)

theorem le_so {t r : ℕ} (ht : t ≤ nn τ.o H) : t ≤ τ.so r ↔ τ.pos t ≤ r := by
  constructor
  · intro h
    have h1 : τ.pos (τ.so r) ≤ r :=
      Nat.findGreatest_spec (P := fun s => τ.pos s ≤ r) (Nat.zero_le _) (by simp [pos_zero])
    exact (τ.pos_mono.monotone h).trans h1
  · intro h; exact Nat.le_findGreatest ht h

theorem so_le (r : ℕ) : τ.so r ≤ nn τ.o H := Nat.findGreatest_le _

theorem pos_so (r : ℕ) : τ.pos (τ.so r) ≤ r := (τ.le_so (τ.so_le r)).1 le_rfl

theorem so_lt {r : ℕ} (h : r < τ.word.length) : τ.so r < nn τ.o H := by
  have := τ.le_so (t := nn τ.o H) (r := r) le_rfl
  rw [pos_N] at this
  by_contra h2
  exact absurd (this.1 (by omega)) (by omega)

theorem lt_pos {r : ℕ} (h : r < τ.word.length) : r < τ.pos (τ.so r + 1) := by
  by_contra h2
  have := (τ.le_so (t := τ.so r + 1) (r := r) (τ.so_lt h)).2 (by omega)
  omega

theorem so_mono {r r' : ℕ} (h : r ≤ r') : τ.so r ≤ τ.so r' :=
  (τ.le_so (τ.so_le r)).2 ((τ.pos_so r).trans h)

theorem so_pos {t : ℕ} (h : t < nn τ.o H) : τ.so (τ.pos t) = t := by
  refine le_antisymm ?_ ((τ.le_so h.le).2 le_rfl)
  by_contra h2
  have := (τ.le_so (t := t + 1) (r := τ.pos t) h).1 (by omega)
  have := τ.pos_two t
  omega

/-- The factor from `r` to `r'` contains a whole slot and parts of the slots around it. -/
def Wide (r r' : ℕ) : Prop := τ.so r + 2 ≤ τ.so (r' - 1)

variable {τ}

theorem Wide.lt {r r' : ℕ} (h : τ.Wide r r') : r < r' := by
  by_contra h1
  have := τ.so_mono (r := r' - 1) (r' := r) (by omega)
  unfold Wide at h; omega

/-- slots of factors that follow each other -/
theorem so_disj {r' u : ℕ} (h : r' ≤ u) : τ.so (r' - 1) ≤ τ.so u := τ.so_mono (by omega)

variable {t : ℕ}

/-- Description of the starting point of a factor. -/
theorem desc_start (hτ : τ.Good t) {r : ℕ} (hr : r < τ.word.length) :
    ∃ s : Bool, ∃ m ≤ n, ∃ b, wlen φ b ≤ F.R (max (rank (dt τ.o H (τ.so r)).1)
      (rank (dt τ.o H (τ.so r)).1.tail)) ∧
      τ.PT r = F.half n x ((dt τ.o H (τ.so r)).1, s) m b := by
  rw [τ.PT_eq (τ.so_lt hr) (τ.pos_so r) (τ.lt_pos hr).le]
  exact hτ.global _ (τ.so_lt hr) _

/-- Description of the end point of a factor. -/
theorem desc_stop (hτ : τ.Good t) {r : ℕ} (h0 : 0 < r) (hr : r ≤ τ.word.length) :
    ∃ s : Bool, ∃ m ≤ n, ∃ b, wlen φ b ≤ F.R (max (rank (dt τ.o H (τ.so (r - 1))).1)
      (rank (dt τ.o H (τ.so (r - 1))).1.tail)) ∧
      τ.PT r = F.half n x ((dt τ.o H (τ.so (r - 1))).1, s) m b := by
  have h1 : r - 1 < τ.word.length := by omega
  have h2 := τ.lt_pos h1
  have h3 := τ.pos_so (r - 1)
  rw [τ.PT_eq (τ.so_lt h1) (by omega) (by omega)]
  exact hτ.global _ (τ.so_lt h1) _

end Tour
end Et0l
