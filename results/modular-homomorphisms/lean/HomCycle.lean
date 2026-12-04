import HomTransfer
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace HomTransfer

universe u v

variable {A : Type u} {X : Type v} {n : ℕ}

/-- A square has four distinct vertices. Its diagonals are unrestricted. -/
def SquareFree (H : SimpleGraph A) : Prop :=
  ∀ ⦃a b c d : A⦄, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False

theorem SquareFree.commonNeighbor_unique {H : SimpleGraph A} (hs : SquareFree H)
    {u v a b : A} (huv : u ≠ v) (hua : H.Adj u a) (hva : H.Adj v a)
    (hub : H.Adj u b) (hvb : H.Adj v b) : a = b := by
  by_contra hab
  exact hs hua.ne huv hub.ne hva.ne.symm hab hvb.ne hua hva.symm hvb hub.symm

/-- An injective cyclic list with every consecutive pair adjacent. -/
structure Cycle (H : SimpleGraph A) (n : ℕ) where
  vertex : ZMod n → A
  injective : Function.Injective vertex
  edge : ∀ i, H.Adj (vertex i) (vertex (i + 1))

/-- The restriction to the cycle vertices of a homomorphism with a leaf pinned
to the corresponding target cycle vertex at every index. -/
def PinnedCycleColors (H : SimpleGraph A) (c f : ZMod n → A) : Prop :=
  (∀ i, H.Adj (f i) (f (i + 1))) ∧ (∀ i, H.Adj (f i) (c i))

private theorem two_ne_zero (h3 : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change ((2 : ℕ) : ZMod n).val = (0 : ZMod n).val at hval
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem sub_one_ne_add_one (h3 : 3 ≤ n) (r : ZMod n) :
    r - 1 ≠ r + 1 := by
  intro hr
  apply two_ne_zero h3
  calc
    (2 : ZMod n) = (r + 1) - (r - 1) := by ring
    _ = 0 := by rw [hr, sub_self]

private theorem adj_step {H : SimpleGraph A} {f : ZMod n → A}
    (hf : ∀ i, H.Adj (f i) (f (i + 1))) {d : ZMod n} (hd : d = 1 ∨ d = -1)
    (i : ZMod n) : H.Adj (f i) (f (i + d)) := by
  rcases hd with rfl | rfl
  · exact hf i
  · have hi : i + -1 + 1 = i := by ring
    simpa only [hi] using (hf (i + -1)).symm

private theorem forced_rotation [NeZero n] {H : SimpleGraph A} (hs : SquareFree H)
    (h3 : 3 ≤ n) (c : Cycle H n) {f : ZMod n → A}
    (hf : PinnedCycleColors H c.vertex f) (root d : ZMod n) (hd : d = 1 ∨ d = -1)
    (hroot : f root ≠ c.vertex (root + d)) :
    ∀ i, f i = c.vertex (i - d) := by
  have htwo : d + d ≠ 0 := by
    intro h
    apply two_ne_zero h3
    rcases hd with rfl | rfl
    · calc
        (2 : ZMod n) = 1 + 1 := by ring
        _ = 0 := h
    · calc
        (2 : ZMod n) = -(-1 + -1) := by ring
        _ = 0 := by rw [h, neg_zero]
  have hstart : f (root + d) = c.vertex root :=
    hs.commonNeighbor_unique hroot (adj_step hf.1 hd root) (hf.2 (root + d)).symm
      (hf.2 root) (adj_step c.edge hd root).symm
  have hstep (i : ZMod n) (hi : f i = c.vertex (i - d)) :
      f (i + d) = c.vertex ((i + d) - d) := by
    have hdist : c.vertex (i - d) ≠ c.vertex (i + d) := by
      intro he
      apply htwo
      have hij := c.injective he
      calc
        d + d = (i + d) - (i - d) := by ring
        _ = 0 := by rw [hij, sub_self]
    have hleft : H.Adj (c.vertex (i - d)) (c.vertex i) := by
      simpa only [sub_add_cancel] using adj_step c.edge hd (i - d)
    have hright : H.Adj (c.vertex (i + d)) (c.vertex i) :=
      (adj_step c.edge hd i).symm
    have hedge : H.Adj (c.vertex (i - d)) (f (i + d)) := hi ▸ adj_step hf.1 hd i
    simpa only [add_sub_cancel_right] using
      hs.commonNeighbor_unique hdist hedge (hf.2 (i + d)).symm hleft hright
  have hall (k : ℕ) :
      f (root + ((k : ZMod n) + 1) * d) = c.vertex (root + ((k : ZMod n) + 1) * d - d) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_add, one_mul, add_sub_cancel_right] using hstart
    | succ k hk =>
      have hidx : root + (((k + 1 : ℕ) : ZMod n) + 1) * d =
          root + ((k : ZMod n) + 1) * d + d := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hidx]
      exact hstep _ hk
  intro i
  have hcover : ∃ k : ℕ, root + ((k : ZMod n) + 1) * d = i := by
    rcases hd with rfl | rfl
    · refine ⟨(i - root - 1).val, ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨(root - i - 1).val, ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
  obtain ⟨k, hk⟩ := hcover
  rw [← hk]
  exact hall k

/-- The only cycle colorings surviving all leaf pins are the two cyclic rotations. -/
theorem pinnedCycle_iff [NeZero n] {H : SimpleGraph A} (hs : SquareFree H)
    (h3 : 3 ≤ n) (c : Cycle H n) (f : ZMod n → A) :
    PinnedCycleColors H c.vertex f ↔
      f = (fun i => c.vertex (i - 1)) ∨ f = (fun i => c.vertex (i + 1)) := by
  constructor
  · intro hf
    by_cases h : f 0 = c.vertex (0 + 1)
    · right
      have hne : f 0 ≠ c.vertex (0 + -1) := by
        rw [h, ← sub_eq_add_neg]
        exact fun he => sub_one_ne_add_one h3 0 (c.injective he).symm
      exact funext fun i => by
        simpa only [sub_neg_eq_add] using forced_rotation hs h3 c hf 0 (-1) (Or.inr rfl) hne i
    · exact Or.inl (funext (forced_rotation hs h3 c hf 0 1 (Or.inl rfl) h))
  · rintro (rfl | rfl) <;> constructor
    · intro i
      have hi : i + 1 - 1 = i - 1 + 1 := by ring
      change H.Adj (c.vertex (i - 1)) (c.vertex (i + 1 - 1))
      rw [hi]
      exact c.edge (i - 1)
    · intro i
      simpa only [sub_add_cancel] using c.edge (i - 1)
    · intro i
      exact c.edge (i + 1)
    · exact fun i => (c.edge i).symm

/-- No other root color is feasible, at any of the cycle vertices. -/
theorem pinnedCycle_feasible_iff [NeZero n] {H : SimpleGraph A} (hs : SquareFree H)
    (h3 : 3 ≤ n) (c : Cycle H n) (r : ZMod n) (a : A) :
    (∃ f : ZMod n → A, PinnedCycleColors H c.vertex f ∧ f r = a) ↔
      a = c.vertex (r - 1) ∨ a = c.vertex (r + 1) := by
  constructor
  · rintro ⟨f, hf, hfr⟩
    rcases (pinnedCycle_iff hs h3 c f).mp hf with rfl | rfl
    · exact Or.inl hfr.symm
    · exact Or.inr hfr.symm
  · rintro (rfl | rfl)
    · exact ⟨_, (pinnedCycle_iff hs h3 c _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, (pinnedCycle_iff hs h3 c _).mpr (Or.inr rfl), rfl⟩

/-- At any root, each feasible color extends in exactly one way. -/
theorem pinnedCycle_unique_iff [NeZero n] {H : SimpleGraph A} (hs : SquareFree H)
    (h3 : 3 ≤ n) (c : Cycle H n) (r : ZMod n) (a : A) :
    (∃! f : ZMod n → A, PinnedCycleColors H c.vertex f ∧ f r = a) ↔
      a = c.vertex (r - 1) ∨ a = c.vertex (r + 1) := by
  have hne : c.vertex (r - 1) ≠ c.vertex (r + 1) :=
    fun he => sub_one_ne_add_one h3 r (c.injective he)
  constructor
  · rintro ⟨f, ⟨hf, hfr⟩, _⟩
    rcases (pinnedCycle_iff hs h3 c f).mp hf with rfl | rfl
    · exact Or.inl hfr.symm
    · exact Or.inr hfr.symm
  · rintro (rfl | rfl)
    · refine ⟨_, ⟨(pinnedCycle_iff hs h3 c _).mpr (Or.inl rfl), rfl⟩, ?_⟩
      rintro f ⟨hf, hfr⟩
      rcases (pinnedCycle_iff hs h3 c f).mp hf with h | rfl
      · exact h
      · exact (hne hfr.symm).elim
    · refine ⟨_, ⟨(pinnedCycle_iff hs h3 c _).mpr (Or.inr rfl), rfl⟩, ?_⟩
      rintro f ⟨hf, hfr⟩
      rcases (pinnedCycle_iff hs h3 c f).mp hf with rfl | h
      · exact (hne hfr).elim
      · exact h

/-- The two chosen colors attached at consecutive vertices cannot share an edge. -/
theorem cycle_chosen_not_adj {H : SimpleGraph A} (hs : SquareFree H) (h3 : 3 ≤ n)
    (c : Cycle H n) (r : ZMod n) : ¬ H.Adj (c.vertex (r - 1)) (c.vertex (r + 1 + 1)) := by
  intro hedge
  have hends : c.vertex r ≠ c.vertex (r + 1 + 1) := by
    intro he
    have he' := c.injective he
    apply two_ne_zero h3
    calc
      (2 : ZMod n) = (r + 1 + 1) - r := by ring
      _ = 0 := by rw [← he', sub_self]
  have hfirst : H.Adj (c.vertex r) (c.vertex (r - 1)) := by
    simpa only [sub_add_cancel] using (c.edge (r - 1)).symm
  have heq := hs.commonNeighbor_unique hends hfirst hedge.symm (c.edge r) (c.edge (r + 1)).symm
  exact sub_one_ne_add_one h3 r (c.injective heq)

/-- Source vertices are disjoint cycle vertices and pinned leaves for every input vertex. -/
abbrev CycleGadgetVertex (X : Type v) (n : ℕ) := X × (ZMod n ⊕ ZMod n)

/-- Inside each copy there are only cycle edges and the pinned leaf edges.
Input edges survive between the vertices at index zero. -/
inductive CycleGadgetAdj (G : SimpleGraph X) : CycleGadgetVertex X n → CycleGadgetVertex X n → Prop
  | cycle (x : X) (i : ZMod n) : CycleGadgetAdj G (x, .inl i) (x, .inl (i + 1))
  | cycleRev (x : X) (i : ZMod n) : CycleGadgetAdj G (x, .inl (i + 1)) (x, .inl i)
  | leaf (x : X) (i : ZMod n) : CycleGadgetAdj G (x, .inl i) (x, .inr i)
  | leafRev (x : X) (i : ZMod n) : CycleGadgetAdj G (x, .inr i) (x, .inl i)
  | source {x y : X} : G.Adj x y → CycleGadgetAdj G (x, .inl 0) (y, .inl 0)

/-- The simple source graph of the pinned reduction. -/
def cycleGadget (G : SimpleGraph X) (h3 : 3 ≤ n) : SimpleGraph (CycleGadgetVertex X n) where
  Adj := CycleGadgetAdj G
  symm := by
    intro a b h
    cases h with
    | cycle x i => exact .cycleRev x i
    | cycleRev x i => exact .cycle x i
    | leaf x i => exact .leafRev x i
    | leafRev x i => exact .leaf x i
    | source h => exact .source h.symm
  loopless := by
    have hstep (i : ZMod n) : i ≠ i + 1 := by
      intro h
      apply two_ne_zero h3
      calc
        (2 : ZMod n) = (i + 1 - i) + (i + 1 - i) := by ring
        _ = 0 := by rw [← h, sub_self, zero_add]
    have hne : ∀ ⦃a b : CycleGadgetVertex X n⦄, CycleGadgetAdj G a b → a ≠ b := by
      intro a b h he
      have hs := congrArg Prod.snd he
      cases h with
      | cycle x i => exact hstep i (Sum.inl.inj hs)
      | cycleRev x i => exact hstep i (Sum.inl.inj hs).symm
      | leaf x i => cases hs
      | leafRev x i => cases hs
      | source h => exact h.ne (congrArg Prod.fst he)
    exact fun a h => hne h rfl

private def cycleBase (n : ℕ) (right : Bool) : ZMod n :=
  if right then 1 else 0

private def rotationStep (n : ℕ) (right chosen : Bool) : ZMod n :=
  if right = chosen then 1 else -1

private def Cycle.shift {H : SimpleGraph A} (c : Cycle H n) (r : ZMod n) : Cycle H n where
  vertex i := c.vertex (r + i)
  injective := fun _ _ h => add_left_cancel (c.injective h)
  edge i := by simpa only [add_assoc] using c.edge (r + i)

private theorem leftRight_rootAdj_iff {H : SimpleGraph A} (hs : SquareFree H) (h3 : 3 ≤ n)
    (c : Cycle H n) (a b : Bool) :
    H.Adj (c.vertex (cycleBase n false + (0 + rotationStep n false a)))
      (c.vertex (cycleBase n true + (0 + rotationStep n true b))) ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> simp [cycleBase, rotationStep]
  · simpa only [zero_add] using (c.edge 0).symm
  · exact c.edge 1
  · simpa only [neg_add_cancel] using c.edge (-1)
  · simpa only [zero_sub, zero_add] using cycle_chosen_not_adj hs h3 c 0

private theorem rootAdj_iff {H : SimpleGraph A} (hs : SquareFree H) (h3 : 3 ≤ n)
    (c : Cycle H n) {left right : Bool} (hside : left ≠ right) (a b : Bool) :
    H.Adj (c.vertex (cycleBase n left + (0 + rotationStep n left a)))
      (c.vertex (cycleBase n right + (0 + rotationStep n right b))) ↔ ¬ (a = true ∧ b = true) := by
  cases left <;> cases right
  · exact (hside rfl).elim
  · exact leftRight_rootAdj_iff hs h3 c a b
  · rw [H.adj_comm, leftRight_rootAdj_iff hs h3 c b a, and_comm]
  · exact (hside rfl).elim

/-- A graph homomorphism from the gadget with every leaf prescribed by its cycle position. -/
abbrev CycleGadgetPinnedHom {H : SimpleGraph A} (c : Cycle H n) (G : SimpleGraph X)
    (h3 : 3 ≤ n) (side : X → Bool) :=
  {f : CycleGadgetVertex X n → A //
    (∀ ⦃a b⦄, (cycleGadget G h3).Adj a b → H.Adj (f a) (f b)) ∧
    (∀ x i, f (x, .inr i) = c.vertex (cycleBase n (side x) + i))}

/-- Sets of vertices containing no two endpoints of a source edge. -/
abbrev CycleIndependentSets (G : SimpleGraph X) :=
  {s : Set X // ∀ ⦃x y⦄, G.Adj x y → ¬ (x ∈ s ∧ y ∈ s)}

private abbrev IndependentChoices (G : SimpleGraph X) :=
  {p : X → Bool // ∀ ⦃x y⦄, G.Adj x y → ¬ (p x = true ∧ p y = true)}

private noncomputable def setToChoices {G : SimpleGraph X} (s : CycleIndependentSets G) :
    IndependentChoices G := by
  classical
  refine ⟨fun x => if x ∈ s.1 then true else false, ?_⟩
  intro x y hxy h
  apply s.2 hxy
  by_cases hx : x ∈ s.1 <;> by_cases hy : y ∈ s.1 <;> simp_all

private noncomputable def independentChoicesEquiv (G : SimpleGraph X) :
    IndependentChoices G ≃ CycleIndependentSets G where
  toFun p := ⟨{x | p.1 x = true}, p.2⟩
  invFun := setToChoices
  left_inv p := by
    apply Subtype.ext
    funext x
    simp only [setToChoices, Set.mem_setOf_eq]
    split <;> simp_all
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [setToChoices, Set.mem_setOf_eq]
    split <;> simp_all

private def gadgetColors {H : SimpleGraph A} (c : Cycle H n)
    (side p : X → Bool) : CycleGadgetVertex X n → A
  | (x, .inl i) => c.vertex (cycleBase n (side x) + (i + rotationStep n (side x) (p x)))
  | (x, .inr i) => c.vertex (cycleBase n (side x) + i)

private theorem gadgetColors_isRotation {H : SimpleGraph A} (c : Cycle H n)
    (right chosen : Bool) :
    ((fun i => c.vertex (cycleBase n right + (i + rotationStep n right chosen))) =
      (fun i => (c.shift (cycleBase n right)).vertex (i - 1))) ∨
    ((fun i => c.vertex (cycleBase n right + (i + rotationStep n right chosen))) =
      (fun i => (c.shift (cycleBase n right)).vertex (i + 1))) := by
  cases right <;> cases chosen <;> simp [Cycle.shift, rotationStep, sub_eq_add_neg]

private def choicesToPinnedHom [NeZero n] {H : SimpleGraph A} (hs : SquareFree H) (h3 : 3 ≤ n)
    (c : Cycle H n) (G : SimpleGraph X) (side : X → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (p : IndependentChoices G) : CycleGadgetPinnedHom c G h3 side := by
  refine ⟨gadgetColors c side p.1, ?_, fun _ _ => rfl⟩
  have hcycle (x : X) :
      PinnedCycleColors H (c.shift (cycleBase n (side x))).vertex
        (fun i => gadgetColors c side p.1 (x, .inl i)) :=
    (pinnedCycle_iff hs h3 _ _).mpr (gadgetColors_isRotation c (side x) (p.1 x))
  intro a b h
  change CycleGadgetAdj G a b at h
  cases h with
  | cycle x i => exact (hcycle x).1 i
  | cycleRev x i => exact ((hcycle x).1 i).symm
  | leaf x i => exact (hcycle x).2 i
  | leafRev x i => exact ((hcycle x).2 i).symm
  | source h =>
    exact (rootAdj_iff hs h3 c (hside h) _ _).mpr (p.2 h)

private theorem pinnedHom_core [NeZero n] {H : SimpleGraph A} (hs : SquareFree H) (h3 : 3 ≤ n)
    {c : Cycle H n} {G : SimpleGraph X} {side : X → Bool}
    (f : CycleGadgetPinnedHom c G h3 side) (x : X) :
    (fun i => f.1 (x, .inl i)) = (fun i => (c.shift (cycleBase n (side x))).vertex (i - 1)) ∨
    (fun i => f.1 (x, .inl i)) = (fun i => (c.shift (cycleBase n (side x))).vertex (i + 1)) := by
  apply (pinnedCycle_iff hs h3 _ _).mp
  refine ⟨fun i => f.2.1 (.cycle x i), ?_⟩
  intro i
  simpa only [f.2.2 x i] using f.2.1 (.leaf x i)

private theorem gadgetColors_choice_injective {H : SimpleGraph A} (h3 : 3 ≤ n) (c : Cycle H n)
    (right : Bool) :
    Function.Injective (fun chosen =>
      c.vertex (cycleBase n right + (0 + rotationStep n right chosen))) := by
  have hneq : (-1 : ZMod n) ≠ 1 := by simpa using sub_one_ne_add_one (n := n) h3 0
  have hstep : Function.Injective (rotationStep n right) := by
    cases right <;> intro a b h <;> cases a <;> cases b
    all_goals first | rfl | simp only [rotationStep, if_pos rfl, if_neg Bool.false_ne_true,
      if_neg (Ne.symm Bool.false_ne_true)] at h
    all_goals first | exact (hneq h).elim | exact (hneq h.symm).elim
  intro a b h
  exact hstep (by simpa only [zero_add] using add_left_cancel (c.injective h))

private noncomputable def chosenFromRoot {H : SimpleGraph A} (c : Cycle H n) (side : X → Bool)
    (f : CycleGadgetVertex X n → A) (x : X) : Bool := by
  classical
  exact if f (x, .inl 0) =
    c.vertex (cycleBase n (side x) + (0 + rotationStep n (side x) true)) then true else false

private theorem chosenFromRoot_eq {H : SimpleGraph A} (h3 : 3 ≤ n) (c : Cycle H n) (side : X → Bool)
    (f : CycleGadgetVertex X n → A) (x : X) (b : Bool)
    (hb : f (x, .inl 0) = c.vertex (cycleBase n (side x) + (0 + rotationStep n (side x) b))) :
    chosenFromRoot c side f x = b := by
  unfold chosenFromRoot
  rw [hb]
  cases b
  · exact if_neg (fun he => Bool.false_ne_true (gadgetColors_choice_injective h3 c (side x) he))
  · exact if_pos rfl

private theorem pinnedHom_eq_gadgetColors [NeZero n] {H : SimpleGraph A} (hs : SquareFree H)
    (h3 : 3 ≤ n) {c : Cycle H n} {G : SimpleGraph X} {side : X → Bool}
    (f : CycleGadgetPinnedHom c G h3 side) :
    ∀ a, f.1 a = gadgetColors c side (chosenFromRoot c side f.1) a := by
  rintro ⟨x, i | i⟩
  · have hlocal : ∃ b : Bool, ∀ j, f.1 (x, .inl j) =
        c.vertex (cycleBase n (side x) + (j + rotationStep n (side x) b)) := by
      rcases pinnedHom_core hs h3 f x with h | h
      · refine ⟨!side x, fun j => ?_⟩
        cases hr : side x <;>
          simpa [Cycle.shift, rotationStep, hr, sub_eq_add_neg] using congrFun h j
      · refine ⟨side x, fun j => ?_⟩
        simpa [Cycle.shift, rotationStep] using congrFun h j
    obtain ⟨b, hb⟩ := hlocal
    change f.1 (x, .inl i) = c.vertex (cycleBase n (side x) +
      (i + rotationStep n (side x) (chosenFromRoot c side f.1 x)))
    rw [chosenFromRoot_eq h3 c side f.1 x b (hb 0)]
    exact hb i
  · exact f.2.2 x i

private noncomputable def pinnedHomToChoices [NeZero n] {H : SimpleGraph A}
    (hs : SquareFree H) (h3 : 3 ≤ n) {c : Cycle H n} {G : SimpleGraph X} {side : X → Bool}
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (f : CycleGadgetPinnedHom c G h3 side) : IndependentChoices G := by
  refine ⟨chosenFromRoot c side f.1, ?_⟩
  intro x y hedge
  have hfedge := f.2.1 (CycleGadgetAdj.source hedge)
  rw [pinnedHom_eq_gadgetColors hs h3 f (x, .inl 0),
    pinnedHom_eq_gadgetColors hs h3 f (y, .inl 0)] at hfedge
  exact (rootAdj_iff hs h3 c (hside hedge) _ _).mp hfedge

/-- Root colors identify independent sets of any bipartite graph, and each
independent set has exactly one extension to a homomorphism of the pinned gadget. -/
noncomputable def cycleGadgetIndependentSetEquiv [NeZero n] {H : SimpleGraph A}
    (hs : SquareFree H) (h3 : 3 ≤ n) (c : Cycle H n) (G : SimpleGraph X)
    (side : X → Bool) (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) :
    CycleGadgetPinnedHom c G h3 side ≃ CycleIndependentSets G :=
  (show CycleGadgetPinnedHom c G h3 side ≃ IndependentChoices G from
    { toFun := pinnedHomToChoices hs h3 hside
      invFun := choicesToPinnedHom hs h3 c G side hside
      left_inv := fun f => Subtype.ext (funext (pinnedHom_eq_gadgetColors hs h3 f)).symm
      right_inv := fun p => Subtype.ext (funext fun x =>
        chosenFromRoot_eq h3 c side (gadgetColors c side p.1) x (p.1 x) rfl) }).trans
    (independentChoicesEquiv G)

/-- The pinned reduction preserves the exact count on every finite bipartite source. -/
theorem cycleGadget_count [Finite A] [Finite X] [NeZero n] {H : SimpleGraph A}
    (hs : SquareFree H) (h3 : 3 ≤ n) (c : Cycle H n) (G : SimpleGraph X)
    (side : X → Bool) (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) :
    Nat.card (CycleGadgetPinnedHom c G h3 side) = Nat.card (CycleIndependentSets G) :=
  Nat.card_congr (cycleGadgetIndependentSetEquiv hs h3 c G side hside)

/-- The relational signature used to give a simple graph its binary edge relation. -/
def simpleGraphSignature : Signature :=
  ⟨Unit, fun _ => 2, fun _ => show 0 < (2 : ℕ) from by decide⟩

/-- Every undirected edge is represented in both tuple orders. -/
def simpleGraphRelations {Y : Type*} (G : SimpleGraph Y) : Relations simpleGraphSignature Y :=
  fun _ t => G.Adj (t (0 : Fin 2)) (t (1 : Fin 2))

theorem graphPreserves_iff {H : SimpleGraph A} {G : SimpleGraph X} {f : X → A} :
    Preserves (simpleGraphRelations G) (simpleGraphRelations H) f ↔
      (∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) := by
  constructor
  · intro hf x y hxy
    let t : Fin 2 → X := Fin.cases x (fun _ => y)
    exact hf () t hxy
  · intro hf _ t hxy
    exact hf hxy

/-- Only the leaf vertices, including the leaf at index zero, are pinned. -/
def cycleGadgetPinSet (X : Type v) (n : ℕ) : Set (CycleGadgetVertex X n) :=
  {z | ∃ x : X, ∃ i : ZMod n, z = (x, .inr i)}

/-- A left copy uses the original cycle and a right copy uses its shift by one. -/
def cycleGadgetPin {H : SimpleGraph A} (c : Cycle H n) (side : X → Bool) :
    cycleGadgetPinSet X n → A :=
  fun z => c.vertex (cycleBase n (side z.1.1) + z.1.2.elim id id)

/-- Viewing the gadget as a binary relational instance gives the same pinned maps. -/
def cycleGadgetRelationalEquiv {H : SimpleGraph A} (c : Cycle H n)
    (G : SimpleGraph X) (h3 : 3 ≤ n) (side : X → Bool) :
    PinnedHom (simpleGraphRelations (cycleGadget G h3)) (simpleGraphRelations H)
      (cycleGadgetPin c side) ≃ CycleGadgetPinnedHom c G h3 side where
  toFun f := ⟨f.1, graphPreserves_iff.mp f.2.1, fun x i =>
    f.2.2 ⟨(x, .inr i), x, i, rfl⟩⟩
  invFun f := ⟨f.1, graphPreserves_iff.mpr f.2.1, by
    rintro ⟨z, hz⟩
    rcases hz with ⟨x, i, rfl⟩
    exact f.2.2 x i⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The pinned oracle for the binary edge relation counts independent sets exactly. -/
theorem cycleGadget_relational_count [Finite A] [Finite X] [NeZero n] {H : SimpleGraph A}
    (hs : SquareFree H) (h3 : 3 ≤ n) (c : Cycle H n) (G : SimpleGraph X)
    (side : X → Bool) (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) :
    Nat.card (PinnedHom (simpleGraphRelations (cycleGadget G h3))
      (simpleGraphRelations H) (cycleGadgetPin c side)) = Nat.card (CycleIndependentSets G) :=
  (Nat.card_congr (cycleGadgetRelationalEquiv c G h3 side)).trans
    (cycleGadget_count hs h3 c G side hside)

#print axioms pinnedCycle_iff
#print axioms pinnedCycle_feasible_iff
#print axioms pinnedCycle_unique_iff
#print axioms cycle_chosen_not_adj
#print axioms cycleGadgetIndependentSetEquiv
#print axioms cycleGadget_count
#print axioms cycleGadget_relational_count

end HomTransfer
