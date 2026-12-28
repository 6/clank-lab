import ScheduleScore
import PairGain

/-! Charging isolated crossings of the keys at a single mesh step. -/

namespace Traffic.V2.Schedule
noncomputable section

private theorem split_before {α β : Type} [LinearOrder β] {f : α → β}
    {xs : List α} {a b : α} (ho : xs.Pairwise (fun u v => f u < f v))
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : f a < f b) :
    ∃ U V, xs = U ++ a :: V ∧ b ∈ V := by
  obtain ⟨U, V, rfl⟩ := List.mem_iff_append.mp ha
  refine ⟨U, V, rfl, ?_⟩
  rcases List.mem_append.mp hb with h | h
  · exact (hab.not_ge ((List.pairwise_append.mp ho).2.2 b h a List.mem_cons_self).le).elim
  rcases List.mem_cons.mp h with rfl | h
  · exact (lt_irrefl _ hab).elim
  · exact h

private theorem consecutive {α β : Type} [LinearOrder β] {f : α → β}
    {xs : List α} {a b : α} (ho : xs.Pairwise (fun u v => f u < f v))
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : f a < f b)
    (clear : ∀ c ∈ xs, f a < f c → f c < f b → False) :
    ∃ U V, xs = U ++ a :: b :: V := by
  obtain ⟨U, V, rfl, hb'⟩ := split_before ho ha hb hab
  cases V with
  | nil => cases hb'
  | cons c V =>
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact ⟨U, V, rfl⟩
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1
    exact (clear c (List.mem_append_right U (List.mem_cons_of_mem _ List.mem_cons_self))
      (h₁ c List.mem_cons_self) ((List.pairwise_cons.mp h₂).1 b hb')).elim

variable {g : Grid} {α : Type} (C : Config g α) (x : Fin g.m → α)

def keyTime (j : ℕ) (a : Keys.Label g.m) : ℝ :=
  y C x a + (j * C.ν) * a.1.val

/-- The later site comes first at mesh index j. A tie at j+1 suffices
for reversal because lexicographic order then favors the earlier site. -/
structure Marked (k j : ℕ) (a b : Keys.Label g.m) : Prop where
  left : a ∈ E C x
  right : b ∈ E C x
  later : b.1 < a.1
  same : Margins.block C.D k a.1 = Margins.block C.D k b.1
  pos : 0 < keyTime C x j b - keyTime C x j a
  small : keyTime C x j b - keyTime C x j a ≤ ((a.1.val : ℝ) - b.1.val) * C.ν
  isolated : ∀ c ∈ E C x, keyTime C x j c ∈ Set.Icc (keyTime C x j a) (keyTime C x j b) →
    c = a ∨ c = b

variable {C x} {k j : ℕ} {a b : Keys.Label g.m}

private theorem mem_steps_of_E (s : Stage) (ha : a ∈ E C x) : a ∈ steps C s x := by
  rw [← List.mem_toFinset, steps, Keys.listed]
  exact ha

theorem Marked.adjacent (h : Marked C x k j a b) (z : ℝ) (q : ℕ) :
    ∃ U V, steps C (mesh C z k j q) x = U ++ a :: b :: V := by
  refine consecutive (Keys.ordered (E C x) C.D k (y C x) (j * C.ν))
    (mem_steps_of_E (mesh C z k j q) h.left) (mem_steps_of_E (mesh C z k j q) h.right)
    ((Keys.before ..).mpr (Or.inr ⟨h.same, Or.inl (sub_pos.mp h.pos)⟩)) ?_
  intro c hc hac hcb
  have hca : c ≠ a := fun e => hac.ne (congrArg _ e.symm)
  have hcb' : c ≠ b := fun e => hcb.ne (congrArg _ e)
  have hn := h.isolated c (by rw [← List.mem_toFinset, steps, Keys.listed] at hc; exact hc)
  rw [Keys.before] at hac hcb
  have hs := h.same
  rcases hac with h₁ | ⟨h₁, ha⟩ <;> rcases hcb with h₂ | ⟨h₂, hb⟩
  · omega
  · omega
  · omega
  · have lo := ha.elim LT.lt.le (fun e => e.1.le)
    have hi := hb.elim LT.lt.le (fun e => e.1.le)
    exact (hn ⟨lo, hi⟩).elim hca hcb'

theorem Marked.reversed (h : Marked C x k j a b) (z : ℝ) (q : ℕ) :
    [b, a].Sublist (steps C (mesh C z k (j+1) q) x) := by
  have htime : keyTime C x (j+1) b ≤ keyTime C x (j+1) a := by
    have hs := h.small
    unfold keyTime at *
    push_cast
    linarith
  have hkey : Keys.key C.D k (y C x) ((↑(j+1 : ℕ)) * C.ν) b <
      Keys.key C.D k (y C x) ((↑(j+1 : ℕ)) * C.ν) a := by
    refine (Keys.before ..).mpr (Or.inr ⟨h.same.symm, ?_⟩)
    rcases htime.lt_or_eq with ht | ht
    · exact Or.inl ht
    · exact Or.inr ⟨ht, Prod.Lex.lt_iff.mpr (Or.inl h.later)⟩
  obtain ⟨U, V, he, ha⟩ := split_before
    (Keys.ordered (E C x) C.D k (y C x) ((↑(j+1 : ℕ)) * C.ν))
    (mem_steps_of_E (mesh C z k (j+1) q) h.right)
    (mem_steps_of_E (mesh C z k (j+1) q) h.left) hkey
  change [b, a].Sublist (Keys.steps (E C x) C.D k (y C x) ((↑(j+1 : ℕ)) * C.ν))
  rw [he]
  exact ((List.singleton_sublist.mpr ha).cons_cons b).trans (List.sublist_append_right U _)

variable (C x) {Y : Prices g.m}

/-- Charge every marked swap at its actual old prefix. The unmarked
inversions can only increase the score further. -/
theorem sum_marked_gain_le_change (ht : Tests g Y) (r : Regular C) (hν : 0 < C.ν)
    {z : ℝ} (hz : z ∈ g.S) (k j q : ℕ)
    (S : Finset (Keys.Label g.m × Keys.Label g.m)) (hd : PairGain.Separate S)
    (hm : ∀ p ∈ S, Marked C x k j p.1 p.2) :
    ∑ p ∈ S, PairGain.gain Y C.τ
      (PairGain.before Prod.fst C.τ (start C (mesh C z k j q))
        (steps C (mesh C z k j q) x) p.1) p.1.1 p.2.1 ≤
      change C x Y z k j q := by
  rw [change, ← scored, ← scored]
  have hv := mul_le_mul_of_nonneg_right
    (show (j : ℝ) ≤ ↑(j+1 : ℕ) by exact_mod_cast Nat.le_succ j) hν.le
  refine PairGain.sum_gain_le Prod.fst
    (xs := steps C (mesh C z k j q) x) (ys := steps C (mesh C z k (j+1) q) x)
    ht r.ht ((Keys.perm ..).trans (Keys.perm ..).symm) (Keys.nodup ..) ?_
    (legal C (mesh C z k j q) x r hz) S hd
    (fun p hp => (hm p hp).adjacent z q) (fun p hp => (hm p hp).reversed z q)
  intro a b hab hba
  have old := (Keys.ordered (E C x) C.D k (y C x) (j * C.ν)).forall_sublist hab
  have new := (Keys.ordered (E C x) C.D k (y C x) (↑(j+1 : ℕ) * C.ν)).forall_sublist hba
  exact lt_of_not_ge fun hle =>
    new.not_ge (Keys.preserve C.D (y C x) (dvd_refl k) hv old hle).le

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.Marked.adjacent
#print axioms Traffic.V2.Schedule.Marked.reversed
#print axioms Traffic.V2.Schedule.sum_marked_gain_le_change
