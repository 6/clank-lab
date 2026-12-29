import Staircase

namespace TwoAnchors
variable {α β : Type}

def tip (u : Bool) (e : α × β) : α ⊕ β :=
  if u then .inl e.1 else .inr e.2

/-- The two ends of each edge agree with consecutive vertices, the vertices
    are distinct, and independent edges do not cross. The start of the
    index interval is zero, and k counts moves between edges. -/
def PlanePath (cross : α × β → α × β → Prop) (k : ℕ)
    (verts : ℕ → α ⊕ β) (edges : ℕ → α × β) : Prop :=
  (∀ i ≤ k, ∃ u, verts i = tip u (edges i) ∧ verts (i+1) = tip (!u) (edges i)) ∧
  (∀ i j, i < j → j ≤ k+1 → verts i ≠ verts j) ∧
  ∀ i j, i+2 ≤ j → j ≤ k → ¬cross (edges i) (edges j)

/-- Close the path with two spokes at a fresh vertex. Adjacent edges,
    including the two spokes, are noncrossing in the ambient simple drawing. -/
def Closed (spoke : α ⊕ β → α × β → Prop) (k : ℕ)
    (verts : ℕ → α ⊕ β) (edges : ℕ → α × β) : Prop :=
  ∀ i ≤ k, ¬spoke (verts 0) (edges i) ∧ ¬spoke (verts (k+1)) (edges i)

variable [LinearOrder α] [LinearOrder β]
  {E : Finset (α × β)} {b : Bool} {k i j : ℕ}

def Walk.verts (w : Walk E b k) (i : ℕ) : α ⊕ β :=
  if i ≤ k then tip (phase b i) (w.edges i) else tip (!(phase b k)) (w.edges k)

theorem Walk.ends (w : Walk E b k) (hi : i ≤ k) :
    w.verts i = tip (phase b i) (w.edges i) ∧
    w.verts (i+1) = tip (!(phase b i)) (w.edges i) := by
  refine ⟨by simp [Walk.verts, hi], ?_⟩
  rcases hi.eq_or_lt with rfl | h
  · simp [Walk.verts]
  have hm := w.step i h
  simp only [Walk.verts, show i + 1 ≤ k from h, ↓reduceIte, phase]
  cases he : phase b i <;> rw [he] at hm
  · simp [tip, hm.1]
  · simp [tip, hm.2]

theorem Walk.separate (w : Walk E b k) (h : i < j) (hj : j ≤ k) (v : Bool) :
    w.verts i ≠ tip v (w.edges j) := by
  rw [(w.ends (by omega : i ≤ k)).1]
  have hm := w.step i (by omega)
  obtain ⟨hp, hq⟩ := w.ordered h hj
  cases he : phase b i <;> rw [he] at hm
  · have ht := (hm.2.trans_le hq).ne
    cases v <;> simp [tip, ht]
  · have ht := (hm.1.trans_le hp).ne
    cases v <;> simp [tip, ht]

theorem Walk.distinct (w : Walk E b k) (h : i < j) (hj : j ≤ k+1) :
    w.verts i ≠ w.verts j := by
  by_cases h' : j ≤ k
  · rw [(w.ends h').1]
    exact w.separate h h' _
  rw [show j = k+1 by omega, (w.ends le_rfl).2]
  rcases (show i ≤ k by omega).eq_or_lt with rfl | hlt
  · rw [(w.ends le_rfl).1]
    cases phase b i <;> simp [tip]
  · exact w.separate hlt le_rfl _

theorem Walk.plane (w : Walk E b k) {cross : α × β → α × β → Prop}
    (safe : ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → e.2 < f.2 → ¬cross e f) :
    PlanePath cross k w.verts w.edges := by
  refine ⟨fun i h => ⟨_, w.ends h⟩, fun _ _ h hj => w.distinct h hj, ?_⟩
  intro i j h hj
  obtain ⟨hr, hc⟩ := w.nested h hj
  exact safe _ (w.mem i (by omega)) _ (w.mem j hj) hr hc

theorem phase_even (b : Bool) (n : ℕ) : phase b (2*n) = b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.mul_succ, phase, ih]

/-- A true flag means the first (minimum) end of its coordinate
    is visible. Otherwise it is the last (maximum) end. -/
def Exposed (E : Finset (α × β)) (spoke : α ⊕ β → α × β → Prop)
    (u v : Bool) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E,
    ((if u then e.1 ≤ f.1 else f.1 ≤ e.1) → ¬spoke (.inl e.1) f) ∧
    ((if v then e.2 ≤ f.2 else f.2 ≤ e.2) → ¬spoke (.inr e.2) f)

theorem Walk.close {spoke : α ⊕ β → α × β → Prop} (w : Walk E b (2*k))
    (hexp : Exposed E spoke b (!b)) : Closed spoke (2*k) w.verts w.edges := by
  intro i hi
  rw [(w.ends (Nat.zero_le _)).1, (w.ends le_rfl).2, phase_even, phase]
  have start := hexp _ (w.mem 0 (Nat.zero_le _)) _ (w.mem i hi)
  have finish := hexp _ (w.mem _ le_rfl) _ (w.mem i hi)
  have lo := w.ordered (Nat.zero_le i) hi
  have up := w.ordered hi le_rfl
  cases b
  · exact ⟨start.2 lo.2, finish.1 up.1⟩
  · exact ⟨start.1 lo.1, finish.2 up.2⟩

#print axioms Walk.plane
#print axioms Walk.close

end TwoAnchors
