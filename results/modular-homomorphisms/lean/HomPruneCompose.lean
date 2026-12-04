import HomPruneComponents

open SimpleGraph

namespace HomPrune

universe u w

namespace Pruning
variable {p : ℕ}

def Vertex : {V : Type u} → {G : SimpleGraph V} → Pruning p G → Type u
  | V, _, .done _ _ => V
  | _, _, .step _ _ _ _ _ next => next.Vertex

def graph : {V : Type u} → {G : SimpleGraph V} → (pr : Pruning p G) → SimpleGraph pr.Vertex
  | _, G, .done _ _ => G
  | _, _, .step _ _ _ _ _ next => next.graph

theorem target_terminal {V : Type u} {G : SimpleGraph V} (pr : Pruning p G) :
    Terminal p pr.graph := by
  induction pr with
  | done G ht => exact ht
  | step G D parent hs hc next ih => exact ih

theorem target_finite {V : Type u} {G : SimpleGraph V} (pr : Pruning p G) :
    ∀ [Finite V], Finite pr.Vertex := by
  induction pr with
  | done G ht => intro inst; exact inst
  | step G D parent hs hc next ih => intro; exact ih

theorem target_acyclic {V : Type u} {G : SimpleGraph V} (pr : Pruning p G)
    (hG : G.IsAcyclic) : pr.graph.IsAcyclic := by
  induction pr with
  | done G ht => exact hG
  | step G D parent hs hc next ih => exact ih (acyclic_induce hG Dᶜ)

/-- The finite sequence implements arbitrary-pin transfer to its actual terminal
target. A rejected pin instance returns zero; otherwise it returns one instance. -/
theorem count_to_terminal {V : Type u} {G : SimpleGraph V} (pr : Pruning p G)
    (hp : p.Prime) :
    ∀ [Finite V] {X : Type w} [Finite X] (S : SimpleGraph X) (pins : X → Option V),
      Nat.card (PinnedColoring S G pins) ≡ 0 [MOD p] ∨
      ∃ (X' : Type w) (_ : Finite X') (S' : SimpleGraph X')
        (pins' : X' → Option pr.Vertex),
        Nat.card (PinnedColoring S G pins) ≡ Nat.card (PinnedColoring S' pr.graph pins') [MOD p] := by
  induction pr with
  | done G ht =>
    intro _ X _ S pins
    exact Or.inr ⟨X, inferInstance, S, pins, Nat.ModEq.refl _⟩
  | step G D parent hs hc next ih =>
    intro _ X _ S pins
    classical
    by_cases hconsistent : preprocessingConsistent S pins D parent
    · let S' := S.induce {x | ¬removed pins D x}
      let pins' := restrictPins (prePins S pins D parent) (prePins_outside hs)
      have hstep := arbitrary_pins_delete hp hs hc hconsistent
      rcases ih S' pins' with hz | ⟨X'', hX'', S'', pins'', he⟩
      · exact Or.inl (hstep.trans hz)
      · exact Or.inr ⟨X'',hX'',S'',pins'',hstep.trans he⟩
    · left
      rw [inconsistent_zero hs hconsistent]


def embed : {V : Type u} → {G : SimpleGraph V} → (pr : Pruning p G) → pr.Vertex → V
  | _, _, .done _ _, v => v
  | _, _, .step _ _ _ _ _ next, v => (next.embed v).val

theorem embed_injective {V : Type u} {G : SimpleGraph V} (pr : Pruning p G) :
    Function.Injective pr.embed := by
  induction pr with
  | done G ht => exact Function.injective_id
  | step G D parent hs hc next ih =>
    exact Subtype.val_injective.comp ih

theorem embed_adj {V : Type u} {G : SimpleGraph V} (pr : Pruning p G) (a b : pr.Vertex) :
    pr.graph.Adj a b ↔ G.Adj (pr.embed a) (pr.embed b) := by
  induction pr with
  | done G ht => rfl
  | step G D parent hs hc next ih => exact ih a b

/-- If pins already belong to the terminal target, the original instance
and the terminal instance have the same count modulo the prime. -/
theorem count_terminal_pins {V : Type u} {G : SimpleGraph V} (pr : Pruning p G)
    (hp : p.Prime) :
    ∀ [Finite V] {X : Type w} [Finite X] (S : SimpleGraph X) (pins : X → Option pr.Vertex),
      Nat.card (PinnedColoring S G (fun x => (pins x).map pr.embed)) ≡
        Nat.card (PinnedColoring S pr.graph pins) [MOD p] := by
  induction pr with
  | done G ht =>
    intro _ X _ S pins
    simp only [embed,graph]
    simpa using (Nat.ModEq.refl (Nat.card (PinnedColoring S G pins)) : _ ≡ _ [MOD p])
  | step G D parent hs hc next ih =>
    intro _ X _ S pins
    classical
    let lifted := fun x : X => (pins x).map
      ((Pruning.step G D parent hs hc next).embed)
    have outside : ∀ x v, lifted x = some v → v ∉ D := by
      intro x v hv
      cases hpin : pins x with
      | none => simp [lifted,hpin] at hv
      | some z =>
        dsimp only [lifted] at hv
        rw [hpin] at hv
        change some ((next.embed z).val) = some v at hv
        have he := Option.some.inj hv
        exact he ▸ (next.embed z).property
    have hre : restrictPins lifted outside = fun x => (pins x).map next.embed := by
      funext x
      cases hpin : pins x with
      | none =>
        change restrictPins lifted outside x = none
        unfold restrictPins
        split
        · rfl
        · rename_i v hv
          have hl : lifted x = none := by dsimp only [lifted]; rw [hpin]; rfl
          rw [hl] at hv
          cases hv
      | some z =>
        change restrictPins lifted outside x = some (next.embed z)
        apply (restrictPins_eq_some outside x (next.embed z)).mpr
        dsimp only [lifted]
        rw [hpin]
        rfl
    have hstep := card_modEq_delete_sibling_leaves (S := S) (pins := lifted) hp hs hc outside
    rw [hre] at hstep
    exact hstep.trans (ih S pins)

#print axioms target_terminal
#print axioms target_finite
#print axioms target_acyclic
#print axioms count_to_terminal
#print axioms count_terminal_pins

end Pruning
end HomPrune
