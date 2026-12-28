import Speed.Play

/-! Hypergraphs whose incidence graph has no cycle, and the two halves of a
two-coloured forest. -/

namespace Forest
open Graph

/-- The incidence graph of a hypergraph: hyperedge `i` is `inl i`, vertex `x` is `inr x`. -/
def Board.inc (b : Board) : Nat ⊕ Nat → Nat ⊕ Nat → Prop
  | .inl i, .inr x => b.live i ∧ b.row i x
  | .inr x, .inl i => b.live i ∧ b.row i x
  | _, _ => False

/-- No simple path joins two distinct neighbours of a vertex outside the path. -/
def NoCycle {α : Type} (r : α → α → Prop) : Prop :=
  ∀ ⦃x a b path⦄, r x a → r x b → a ≠ b →
    Walk r a path b → (a :: path).Nodup → x ∉ a :: path → False

/-- Hyperedges `i` and `j` are joined in the incidence graph without vertex `x`. -/
private def Joined (b : Board) (x i j : Nat) : Prop :=
  ∃ vs, Walk (fun m n => m ≠ .inr x ∧ n ≠ .inr x ∧ b.inc m n) (.inl i) vs (.inl j)

private theorem incSymm {b : Board} {m n} (h : b.inc m n) : b.inc n m := by
  cases m <;> cases n <;> exact h

private theorem flip {α : Type} {r : α → α → Prop} (s : ∀ m n, r m n → r n m) {a b vs}
    (w : Walk r a vs b) : ∃ ws, Walk r b ws a := by
  induction w with
  | nil => exact ⟨_, .nil⟩
  | step e _ ih =>
    obtain ⟨ws, w⟩ := ih
    exact ⟨_, w.append (.step (s _ _ e) .nil)⟩

private noncomputable def part (b : Board) (x i : Nat) : Nat :=
  Classical.epsilon (Joined b x i)

private theorem partIff {b : Board} {x i j : Nat} : part b x i = part b x j ↔ Joined b x i j := by
  have mem (i) : Joined b x i (part b x i) := Classical.epsilon_spec ⟨i, [], .nil⟩
  have symm {i j} (h : Joined b x i j) : Joined b x j i := by
    obtain ⟨_, w⟩ := h
    exact flip (fun _ _ e => ⟨e.2.1, e.1, incSymm e.2.2⟩) w
  have trans {i j k} (h : Joined b x i j) (g : Joined b x j k) : Joined b x i k := by
    obtain ⟨_, w⟩ := h
    obtain ⟨_, v⟩ := g
    exact ⟨_, w.append v⟩
  constructor
  · intro e
    exact trans (mem i) (symm (e ▸ mem j))
  · intro h
    exact congrArg Classical.epsilon (funext fun k => propext ⟨trans (symm h), trans h⟩)

theorem acyclic_of_noCycle {b : Board} (h : NoCycle b.inc) : Acyclic b := by
  intro x
  refine ⟨part b x, ?_, ?_⟩
  · intro i j y li lj ri rj
    refine partIff.mpr ⟨[.inr y, .inl j], .step ⟨by simp, ?_, li, ri.1⟩
      (.step ⟨?_, by simp, lj, rj.1⟩ .nil)⟩
    · simpa using ri.2
    · simpa using ri.2
  · intro i j li lj ri rj e
    apply Classical.byContradiction
    intro ne
    obtain ⟨_, w⟩ := partIff.mp e
    obtain ⟨path, w, d⟩ := w.simplify
    refine h (x := .inr x) (a := .inl i) (b := .inl j) ⟨li, ri⟩ ⟨lj, rj⟩ (by simpa using ne)
      (w.map fun _ _ e => e.2.2) d fun m => ?_
    exact w.all_vertices (keep := (· ≠ .inr x)) (fun _ _ e => e.2.1) (by simp) _ m rfl

theorem speed {b : Board} {free : Nat → Prop} (h : NoCycle b.inc) (z : Positive b)
    (v : Available b free) (k : Nat) :
    Legal b free (k+1) ↔ ∃ c, Incl c b ∧ Witness c k :=
  (legal v (k+1)).symm.trans (characterization (acyclic_of_noCycle h) z)

namespace Graph

theorem oneColour {g : Graph} (hf : g.Acyclic) {col : Nat → Bool} (hc : g.Proper col)
    (centres : Nat → Bool) (moves : Nat) :
    g.StallerWins centres moves ↔
      ∃ t, g.StallerWins (fun i => centres i && col i == t) moves := by
  have free (c : Nat → Bool) : Available (g.closedNbhdBoard c) (· < g.order) :=
    fun _ _ _ r => r.2.1
  unfold StallerWins
  rw [← legal (free centres)]
  constructor
  · intro h
    obtain ⟨t, w⟩ := colorWin (closedNbhdBoard_wood hf hc centres) h
    refine ⟨t, (legal (free _) _).mp (w.lift fun i l => ⟨⟨l.1.1, ?_⟩, fun _ => Iff.rfl⟩)⟩
    simp [l.1.2, l.2]
  · rintro ⟨t, w⟩
    refine ((legal (free _) _).mpr w).lift fun i l => ⟨⟨l.1, ?_⟩, fun _ => Iff.rfl⟩
    have := l.2
    simp only [Bool.and_eq_true] at this
    exact this.1

end Graph
end Forest
