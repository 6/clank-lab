import HomBISBridge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace HomTransfer
open SimpleGraph
universe u
variable {V : Type u} {H : SimpleGraph V}

/-- A mathlib graph cycle gives the injective cyclic target list used by the gadget. -/
noncomputable def cycleOfWalk {a : V} (w : H.Walk a a) (hw : w.IsCycle) : Cycle H w.length := by
  letI : NeZero w.length := ⟨by have := hw.three_le_length; omega⟩
  refine ⟨fun i => w.getVert i.val, ?_, ?_⟩
  · intro i j hij
    apply ZMod.val_injective w.length
    exact hw.getVert_injOn' (by change i.val ≤ w.length - 1; have := i.val_lt; omega)
      (by change j.val ≤ w.length - 1; have := j.val_lt; omega) hij
  · intro i
    have hh := w.adj_getVert_succ i.val_lt
    have hc : ((i.val + 1 : ℕ) : ZMod w.length) = i + 1 := by simp
    change H.Adj (w.getVert i.val) (w.getVert (i + 1).val)
    rw [← hc, ZMod.val_natCast]
    by_cases hi : i.val + 1 < w.length
    · rw [Nat.mod_eq_of_lt hi]
      exact hh
    · have he : i.val + 1 = w.length := by have := i.val_lt; omega
      rw [he, Nat.mod_self, Walk.getVert_zero]
      simpa [he] using hh

/-- No finiteness assumption is needed to extract a genuine cycle from nonacyclicity. -/
theorem exists_cycle_of_not_acyclic (hn : ¬ H.IsAcyclic) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (Cycle H n) := by
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hn
  obtain ⟨a, w, hw⟩ := hn
  exact ⟨w.length, hw.three_le_length, ⟨cycleOfWalk w hw⟩⟩

theorem exists_cycle_neZero_of_not_acyclic (hn : ¬ H.IsAcyclic) :
    ∃ n : ℕ, 3 ≤ n ∧ NeZero n ∧ Nonempty (Cycle H n) := by
  obtain ⟨n, h3, hc⟩ := exists_cycle_of_not_acyclic hn
  exact ⟨n, h3, ⟨by omega⟩, hc⟩

/-- Literal four-distinct-vertices square-freeness survives every induced restriction. -/
theorem SquareFree.induce (hs : SquareFree H) (s : Set V) : SquareFree (H.induce s) := by
  intro a b c d hab hac had hbc hbd hcd h1 h2 h3 h4
  exact hs (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h))
    (fun h => had (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    (fun h => hbd (Subtype.ext h)) (fun h => hcd (Subtype.ext h)) h1 h2 h3 h4

/-- In particular the induced graph of a connected component is square-free. -/
theorem SquareFree.component (hs : SquareFree H) (C : H.ConnectedComponent) :
    SquareFree (H.induce C.supp) := hs.induce C.supp

end HomTransfer

namespace HomHardness.BipartiteInput
open HomTransfer
variable {V : Type} [Finite V] {H : SimpleGraph V}

/-- Every cyclic square-free target admits the actual legal independent-set query.
The designated bipartition includes isolated vertices on either side. -/
theorem cyclic_query_recovery (p : ℕ) (hs : SquareFree H) (hn : ¬ H.IsAcyclic) :
    ∃ n : ℕ, ∃ h3 : 3 ≤ n, ∃ c : Cycle H n,
      ∀ g : BipartiteInput,
        Nat.card (PinnedHom (simpleGraphRelations (cycleGadget g.graph h3))
          (simpleGraphRelations H) (cycleGadgetPin c g.side)) % p = weightedBIS p 1 1 g := by
  obtain ⟨n, h3, ⟨c⟩⟩ := exists_cycle_of_not_acyclic hn
  letI : NeZero n := ⟨by omega⟩
  exact ⟨n, h3, c, fun g => cycleQuery_value p h3 hs c g⟩

end HomHardness.BipartiteInput
#print axioms HomTransfer.cycleOfWalk
#print axioms HomTransfer.exists_cycle_of_not_acyclic
#print axioms HomTransfer.exists_cycle_neZero_of_not_acyclic
#print axioms HomTransfer.SquareFree.induce
#print axioms HomTransfer.SquareFree.component
#print axioms HomHardness.BipartiteInput.cyclic_query_recovery
