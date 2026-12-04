import HomCycleSource
namespace HomHardness.Blocks.CycleEncoding
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput GeneralPathEncoding
variable (g : BipartiteInput) (k : ℕ) [NeZero k]
theorem preserves_iff {h : ℕ} (H : SimpleGraph (Fin h)) (f : Fin (N g k) → Fin h) :
    Preserves (source (fun _ : simpleGraphSignature.Symbol => (outputRows g k).map pairRow))
      (simpleGraphRelations H) f ↔
      ∀ u v : GV g k, CycleGadgetAdj g.graph u v → H.Adj (f (code g k u)) (f (code g k v)) := by
  constructor
  · intro hf u v huv
    have ht : pairRow (code g k u,code g k v) ∈ (outputRows g k).map pairRow := List.mem_map.mpr ⟨(code g k u,code g k v),(outputRows_adj g k u v).mpr huv,rfl⟩
    simpa [simpleGraphRelations,pairRow,Function.comp_def] using hf () (pairRow (code g k u,code g k v)) ht
  · intro hf r t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    have hh := hf ((code g k).symm e.1) ((code g k).symm e.2)
      ((outputRows_adj g k _ _).mp (by simpa using he))
    simpa [simpleGraphRelations,pairRow,Function.comp_def] using hh

theorem pin_constraints {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k)
    (f : Fin (N g k) → Fin h) :
    (∀ x : pinDomain (fixAt g k c), f x.1=pinValue (fixAt g k c) x) ↔
      ∀ x : Base g, ∀ i : ZMod k, f (code g k (x,.inr i))=c.vertex ((if g.side x then 1 else 0)+i) := by
  constructor
  · intro hf x i
    have hm : code g k (x,.inr i) ∈ pinDomain (fixAt g k c) := by simp [pinDomain,fixAt_leaf]
    simpa [pinValue,fixAt_leaf] using hf ⟨_,hm⟩
  · intro hf ⟨x,hx⟩
    have he := (code g k).apply_symm_apply x
    cases hz : (code g k).symm x with
    | mk b z =>
      cases z with
      | inl i => simp [pinDomain,fixAt,hz] at hx
      | inr i =>
        have hb : code g k (b,.inr i)=x := by simpa [hz] using he
        have hh := hf b i
        rw [hb] at hh
        cases b <;> simpa [pinValue,fixAt,hz,BipartiteInput.side] using hh

def encodedEquiv {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) (hk : 3 ≤ k) :
    PinnedHom (source (outputQuery g k c).query.rows) (simpleGraphRelations H)
      (pinValue (outputQuery g k c).fixAt) ≃ CycleGadgetPinnedHom c g.graph hk g.side where
  toFun f := ⟨f.1 ∘ code g k, by
    intro u v huv
    exact (preserves_iff g k H f.1).mp f.2.1 u v huv, by
    intro x i
    exact (pin_constraints g k c f.1).mp f.2.2 x i⟩
  invFun f := ⟨f.1 ∘ (code g k).symm, (preserves_iff g k H _).mpr (by
    intro u v huv
    simpa [Function.comp_def] using f.2.1 huv),
    (pin_constraints g k c _).mpr (by
      intro x i
      simpa [Function.comp_def] using f.2.2 x i)⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
theorem output_value {h : ℕ} (H : SimpleGraph (Fin h)) (p : ℕ) (hk : 3 ≤ k)
    (hs : SquareFree H) (c : Cycle H k)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad=simpleGraphRelations H) :
    (pinnedProblem (σ := simpleGraphSignature) (m := h) [()] bad p).value (outputQuery g k c)=weightedBIS p 1 1 g := by
  change Nat.card (PinnedHom _ (target bad) _) % p = _
  rw [hbad,Nat.card_congr (encodedEquiv g k c hk)]
  rw [←Nat.card_congr (cycleGadgetRelationalEquiv c g.graph hk g.side)]
  exact cycleQuery_value p hk hs c g

theorem output_word_answer {h : ℕ} (H : SimpleGraph (Fin h)) (p : ℕ) (hk : 3 ≤ k)
    (hs : SquareFree H) (c : Cycle H k)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad=simpleGraphRelations H) :
    standardOracle (pinnedProblem (σ := simpleGraphSignature) (m := h) [()] bad p) ((outputQuery g k c).encode [()])=some (weightedBIS p 1 1 g) := by
  apply (pinnedOracle [()] (by intro r; cases r; simp) bad p _ _).2
  exact ⟨outputQuery g k c,rfl,output_value g k H p hk hs c bad hbad⟩
end HomHardness.Blocks.CycleEncoding
