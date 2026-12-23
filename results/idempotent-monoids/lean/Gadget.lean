import Digraph
import Mathlib.Algebra.Order.Group.End
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-! A graph with 14 vertices that replaces the arcs of a digraph with two colors. -/

namespace IdempotentMonoid

/-- The neighbors in the gadget with one further vertex. The gadget `H` has the
vertices `0, ..., 13`, the edges of the cycle `0, 1, ..., 13` and the chords
`0-4`, `1-6`, `2-8`, `7-11` and `9-13`. The further vertex `14` is joined to
`3`, `5`, `10` and `12`. -/
def nbrs : Fin 15 → List (Fin 15) :=
  ![[1, 4, 13], [0, 2, 6], [1, 3, 8], [2, 4, 14], [0, 3, 5], [4, 6, 14], [1, 5, 7], [6, 8, 11], [2, 7, 9], [8, 10, 13], [9, 11, 14], [7, 10, 12], [11, 13, 14], [0, 9, 12], [3, 5, 10, 12]]

def adj (i j : Fin 15) : Bool := (nbrs i).contains j

theorem adj_symm : ∀ i j, adj i j = adj j i := by decide

theorem adj_irrefl : ∀ i, adj i i = false := by decide

/-- A vertex of `H`, seen in the larger graph. -/
abbrev up (i : Fin 14) : Fin 15 := i.castSucc

/-- In `H`, the vertices `3`, `5`, `10` and `12` have degree 2 and the others degree 3. -/
theorem gadget_degree : ∀ i : Fin 14, (Finset.univ.filter fun j => adj (up i) (up j) = true).card =
    if i = 3 ∨ i = 5 ∨ i = 10 ∨ i = 12 then 2 else 3 := by decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
theorem gadget_search :
    ∀ x0 : Fin 15,
      ∀ x1 : Fin 15, adj x0 x1 →
      ∀ x2 : Fin 15, adj x1 x2 →
      ∀ x3 : Fin 15, adj x2 x3 →
      ∀ x4 : Fin 15, adj x0 x4 → adj x3 x4 →
      ∀ x5 : Fin 15, adj x4 x5 →
      ∀ x6 : Fin 15, adj x1 x6 → adj x5 x6 →
      ∀ x7 : Fin 15, adj x6 x7 →
      ∀ x8 : Fin 15, adj x2 x8 → adj x7 x8 →
      ∀ x9 : Fin 15, adj x8 x9 →
      ∀ x10 : Fin 15, adj x9 x10 →
      ∀ x11 : Fin 15, adj x7 x11 → adj x10 x11 →
      ∀ x12 : Fin 15, adj x11 x12 →
      ∀ x13 : Fin 15, adj x0 x13 → adj x9 x13 → adj x12 x13 →
      x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3 ∧ x4 = 4 ∧ x5 = 5 ∧ x6 = 6 ∧
        x7 = 7 ∧ x8 = 8 ∧ x9 = 9 ∧ x10 = 10 ∧ x11 = 11 ∧ x12 = 12 ∧ x13 = 13 := by
  decide +kernel

/-- The inclusion is the only homomorphism from `H` to `H` with the further vertex. -/
theorem gadget_rigid (h : Fin 14 → Fin 15)
    (hh : ∀ i j, adj (up i) (up j) = true → adj (h i) (h j) = true) : ∀ i, h i = up i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    gadget_search (h 0) (h 1) (hh 0 1 rfl) (h 2) (hh 1 2 rfl) (h 3) (hh 2 3 rfl) (h 4) (hh 0 4
      rfl) (hh 3 4 rfl) (h 5) (hh 4 5 rfl) (h 6) (hh 1 6 rfl) (hh 5 6 rfl) (h 7) (hh 6
      7 rfl) (h 8) (hh 2 8 rfl) (hh 7 8 rfl) (h 9) (hh 8 9 rfl) (h 10) (hh 9 10 rfl)
      (h 11) (hh 7 11 rfl) (hh 10 11 rfl) (h 12) (hh 11 12 rfl) (h 13) (hh 0 13 rfl)
      (hh 9 13 rfl) (hh 12 13 rfl)
  intro i
  fin_cases i <;> assumption

/-- The vertex of `H` joined to the tail of an arc of color `b`. -/
def tailEnd (b : Bool) : Fin 14 := if b then 5 else 3

/-- The vertex of `H` joined to the head of an arc of color `b`. -/
def headEnd (b : Bool) : Fin 14 := if b then 12 else 10

theorem adj_last : ∀ i : Fin 14, adj 14 (up i) = true ↔ ∃ b, i = tailEnd b ∨ i = headEnd b := by
  decide

theorem ends_apart : ∀ (i : Fin 14) (b c : Bool),
    adj (up i) (up (tailEnd b)) = true → adj (up i) (up (headEnd c)) = true → False := by
  decide

theorem adj_degree : ∀ i : Fin 14, (Finset.univ.filter fun j => adj (up i) j = true).card ≤ 3 := by
  decide

theorem adj_next : ∀ i : Fin 13, adj (up i.castSucc) (up i.succ) = true := by
  decide

namespace ColoredDigraph
variable {V : Type} (D : ColoredDigraph V Bool)

/-- The arcs of `D`: color, tail and head. -/
abbrev Arcs := {p : Bool × V × V // D.arc p.1 p.2.1 p.2.2}

/-- Replace each arc by a copy of `H`, joined to its tail and to its head. -/
def replaceArcs : SimpleGraph (V ⊕ D.Arcs × Fin 14) where
  Adj
    | .inl _, .inl _ => False
    | .inl v, .inr (a, i) =>
      (v = a.1.2.1 ∧ i = tailEnd a.1.1) ∨ (v = a.1.2.2 ∧ i = headEnd a.1.1)
    | .inr (a, i), .inl v =>
      (v = a.1.2.1 ∧ i = tailEnd a.1.1) ∨ (v = a.1.2.2 ∧ i = headEnd a.1.1)
    | .inr (a, i), .inr (b, j) => a = b ∧ adj (up i) (up j) = true
  symm := ⟨by
    rintro (v | ⟨a, i⟩) (w | ⟨b, j⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [adj_symm]; exact h.2⟩⟩
  loopless := ⟨by
    rintro (v | ⟨a, i⟩) h
    · exact h
    · exact Bool.noConfusion ((adj_irrefl (up i)).symm.trans h.2)⟩

variable {D}

/-- All copies of `H` are folded onto one, and the old vertices onto one vertex. -/
def fold : V ⊕ D.Arcs × Fin 14 → Fin 15
  | .inl _ => 14
  | .inr (_, i) => up i

theorem fold_adj {x y : V ⊕ D.Arcs × Fin 14} (h : D.replaceArcs.Adj x y) :
    adj (fold x) (fold y) = true := by
  rcases x with v | ⟨a, i⟩ <;> rcases y with w | ⟨b, j⟩
  · exact h.elim
  · exact (adj_last j).mpr ⟨b.1.1, h.imp And.right And.right⟩
  · rw [adj_symm]
    exact (adj_last i).mpr ⟨a.1.1, h.imp And.right And.right⟩
  · exact h.2

/-- An endomorphism maps the copy of `H` at an arc onto the copy at some arc,
vertex by vertex. -/
theorem copy_to_copy (φ : D.replaceArcs →g D.replaceArcs) (a : D.Arcs) :
    ∃ b : D.Arcs, ∀ i, φ (.inr (a, i)) = .inr (b, i) := by
  have hr := gadget_rigid (fun i => fold (φ (.inr (a, i)))) fun i j h =>
    fold_adj (φ.map_adj (show D.replaceArcs.Adj (.inr (a, i)) (.inr (a, j)) from ⟨rfl, h⟩))
  have each : ∀ i, ∃ b : D.Arcs, φ (.inr (a, i)) = .inr (b, i) := by
    intro i
    have h := hr i
    rcases e : φ (.inr (a, i)) with v | ⟨b, j⟩
    · rw [e] at h
      exact absurd (congrArg Fin.val h) (by simp only [fold, up, Fin.val_castSucc]; omega)
    · rw [e] at h
      exact ⟨b, by rw [Fin.castSucc_injective _ h]⟩
  obtain ⟨b, hb⟩ := each 0
  refine ⟨b, ?_⟩
  rintro ⟨i, hi⟩
  induction i with
  | zero => exact hb
  | succ i ih =>
    obtain ⟨c, hc⟩ := each ⟨i + 1, hi⟩
    have e := φ.map_adj (show D.replaceArcs.Adj (.inr (a, ⟨i, by omega⟩)) (.inr (a, ⟨i + 1, hi⟩))
      from ⟨rfl, adj_next ⟨i, by omega⟩⟩)
    rw [ih (by omega), hc] at e
    rw [hc, e.1]

/-- The endomorphism of the graph induced by an endomorphism of `D`. -/
def induced (f : D.End) : D.replaceArcs →g D.replaceArcs where
  toFun
    | .inl v => .inl (f.1 v)
    | .inr (a, i) => .inr (⟨(a.1.1, f.1 a.1.2.1, f.1 a.1.2.2), f.2 _ _ _ a.2⟩, i)
  map_rel' := by
    rintro (v | ⟨a, i⟩) (w | ⟨b, j⟩) h
    · exact h
    · exact h.imp (And.imp_left (congrArg f.1)) (And.imp_left (congrArg f.1))
    · exact h.imp (And.imp_left (congrArg f.1)) (And.imp_left (congrArg f.1))
    · obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, h⟩

theorem tailEnd_inj : ∀ b c, tailEnd b = tailEnd c → b = c := by decide
theorem headEnd_inj : ∀ b c, headEnd b = headEnd c → b = c := by decide
theorem tailEnd_ne : ∀ b c, tailEnd b ≠ headEnd c := by decide

/-- Every endomorphism of the graph is induced by one of `D`, if every vertex of
`D` has an outgoing and an incoming arc. -/
theorem eq_induced (out : ∀ v, Nonempty (D.Out v)) (inn : ∀ v, Nonempty (D.In v))
    (φ : D.replaceArcs →g D.replaceArcs) : ∃ f, induced f = φ := by
  choose t ht using copy_to_copy φ
  have tail : ∀ a : D.Arcs, D.replaceArcs.Adj (φ (.inl a.1.2.1)) (.inr (t a, tailEnd a.1.1)) := by
    intro a
    rw [← ht]
    exact φ.map_adj (show D.replaceArcs.Adj (.inl a.1.2.1) (.inr (a, tailEnd a.1.1))
      from .inl ⟨rfl, rfl⟩)
  have head : ∀ a : D.Arcs, D.replaceArcs.Adj (φ (.inl a.1.2.2)) (.inr (t a, headEnd a.1.1)) := by
    intro a
    rw [← ht]
    exact φ.map_adj (show D.replaceArcs.Adj (.inl a.1.2.2) (.inr (a, headEnd a.1.1))
      from .inr ⟨rfl, rfl⟩)
  have old : ∀ v, ∃ w, φ (.inl v) = .inl w := by
    intro v
    obtain ⟨⟨⟨b, y⟩, h⟩⟩ := out v
    obtain ⟨⟨⟨c, x⟩, g⟩⟩ := inn v
    have h1 := tail ⟨(b, v, y), h⟩
    have h2 := head ⟨(c, x, v), g⟩
    dsimp only at h1 h2
    rcases e : φ (.inl v) with w | ⟨a, i⟩
    · exact ⟨w, rfl⟩
    · rw [e] at h1 h2
      exact (ends_apart i b c h1.2 h2.2).elim
  choose f hf using old
  have ends : ∀ a : D.Arcs, (t a).1 = (a.1.1, f a.1.2.1, f a.1.2.2) := by
    intro a
    have h1 := tail a
    have h2 := head a
    rw [hf] at h1 h2
    rcases h1 with ⟨p, q⟩ | ⟨-, q⟩
    · rcases h2 with ⟨-, q'⟩ | ⟨p', -⟩
      · exact absurd q'.symm (tailEnd_ne _ _)
      · exact Prod.ext (tailEnd_inj _ _ q.symm) (Prod.ext p.symm p'.symm)
    · exact absurd q (tailEnd_ne _ _)
  have hf' : (f : Function.End V) ∈ D.End := by
    intro c u v h
    have := (t ⟨(c, u, v), h⟩).2
    rw [ends] at this
    exact this
  refine ⟨⟨f, hf'⟩, RelHom.ext ?_⟩
  rintro (v | ⟨a, i⟩)
  · exact (hf v).symm
  · rw [ht]
    exact congrArg (fun b => Sum.inr (b, i)) (Subtype.ext (ends a).symm)

theorem replaceArcs_end (out : ∀ v, Nonempty (D.Out v)) (inn : ∀ v, Nonempty (D.In v)) :
    Nonempty (D.End ≃* (D.replaceArcs →g D.replaceArcs)) := by
  let φ : D.End →* (D.replaceArcs →g D.replaceArcs) :=
    { toFun := induced
      map_one' := RelHom.ext <| by rintro (v | ⟨a, i⟩) <;> rfl
      map_mul' := fun f g => RelHom.ext <| by rintro (v | ⟨a, i⟩) <;> rfl }
  refine ⟨MulEquiv.ofBijective φ ⟨fun f g h => ?_, eq_induced out inn⟩⟩
  exact Subtype.ext (funext fun v => Sum.inl_injective (DFunLike.congr_fun h (.inl v)))

theorem replaceArcs_degree_old [Finite V] (v : V) :
    Nat.card (D.replaceArcs.neighborSet (.inl v)) ≤
      Nat.card (D.Out v) + Nat.card (D.In v) := by
  classical
  rw [← Nat.card_sum]
  let f : D.replaceArcs.neighborSet (.inl v) → D.Out v ⊕ D.In v
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr (a, i), h⟩ =>
      if e : v = a.1.2.1 ∧ i = tailEnd a.1.1 then .inl ⟨(a.1.1, a.1.2.2), e.1 ▸ a.2⟩
      else .inr ⟨(a.1.1, a.1.2.1), (h.resolve_left e).1 ▸ a.2⟩
  refine Nat.card_le_card_of_injective f ?_
  rintro ⟨w | ⟨⟨⟨b, x, y⟩, p⟩, i⟩, h⟩ ⟨w' | ⟨⟨⟨b', x', y'⟩, p'⟩, i'⟩, h'⟩ e
  · exact h.elim
  · exact h.elim
  · exact h'.elim
  · simp only [f] at e
    split_ifs at e with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      cases e
      rfl
    · obtain ⟨rfl, rfl⟩ := h.resolve_left h1
      obtain ⟨rfl, rfl⟩ := h'.resolve_left h2
      cases e
      rfl

theorem replaceArcs_degree_new (a : D.Arcs) (i : Fin 14) :
    Nat.card (D.replaceArcs.neighborSet (.inr (a, i))) ≤ 3 := by
  let f : D.replaceArcs.neighborSet (.inr (a, i)) → {j // adj (up i) j = true} :=
    fun x => ⟨fold x.1, fold_adj x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨w | ⟨b, j⟩, h⟩ ⟨w' | ⟨b', j'⟩, h'⟩ e
    · -- a vertex of a copy has at most one neighbor among the old vertices
      have : w = w' := by
        rcases h with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h' with ⟨p', q'⟩ | ⟨p', q'⟩
        · exact p.trans p'.symm
        · exact absurd (q.symm.trans q') (tailEnd_ne _ _)
        · exact absurd (q'.symm.trans q) (tailEnd_ne _ _)
        · exact p.trans p'.symm
      subst this
      rfl
    · exact absurd (congrArg (fun x => x.1.val) e)
        (by simp only [f, fold, up, Fin.val_castSucc]; omega)
    · exact absurd (congrArg (fun x => x.1.val) e)
        (by simp only [f, fold, up, Fin.val_castSucc]; omega)
    · have hj : j = j' := Fin.castSucc_injective _ (congrArg Subtype.val e)
      obtain ⟨rfl, -⟩ := h
      obtain ⟨rfl, -⟩ := h'
      subst hj
      rfl
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact adj_degree i

/-- If `D` is finite with at least one vertex, and every vertex has an outgoing
arc, an incoming arc and at most three arcs, then some finite simple graph of
maximum degree 3 has the same endomorphism monoid. -/
theorem exists_graph [Finite V] [Nonempty V]
    (out : ∀ v, Nonempty (D.Out v)) (inn : ∀ v, Nonempty (D.In v))
    (deg : ∀ v, Nat.card (D.Out v) + Nat.card (D.In v) ≤ 3) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.maxDegree = 3 ∧ Nonempty (D.End ≃* (G →g G)) := by
  classical
  have _ : Fintype (V ⊕ D.Arcs × Fin 14) := Fintype.ofFinite _
  refine ⟨_, inferInstance, D.replaceArcs, inferInstance, le_antisymm ?_ ?_,
    replaceArcs_end out inn⟩
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (v | ⟨a, i⟩) <;>
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    · exact (replaceArcs_degree_old v).trans (deg v)
    · exact replaceArcs_degree_new a i
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨⟨⟨b, y⟩, h⟩⟩ := out v
    let a : D.Arcs := ⟨(b, v, y), h⟩
    refine le_trans ?_ (D.replaceArcs.degree_le_maxDegree (.inr (a, 0)))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.two_lt_card_iff.mpr ⟨.inr (a, 1), .inr (a, 4), .inr (a, 13), ?_⟩
    simp only [SimpleGraph.mem_neighborFinset]
    refine ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_, ?_, ?_⟩ <;>
      exact fun e => absurd (congrArg Prod.snd (Sum.inr_injective e)) (by simp only; decide)

end ColoredDigraph
end IdempotentMonoid
