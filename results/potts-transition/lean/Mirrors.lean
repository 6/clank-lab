import Reflection

/- Selection among tied maximizers. -/
namespace Potts.Cut
variable {σ : Type}

private theorem best (Z : σ → Rat) (bad : σ → Nat) (s : σ) (ss : List σ) :
    ∃ x ∈ s :: ss, ∀ y ∈ s :: ss, Z y ≤ Z x ∧ (Z y = Z x → bad x ≤ bad y) := by
  induction ss generalizing s with
  | nil => exact ⟨s, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨x,hx,hm⟩ := ih t
    by_cases h : Z s ≤ Z x ∧ (Z s = Z x → bad x ≤ bad s)
    · refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hm y hy
    · refine ⟨s,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · have := hm y hy
        grind

/-- A witness for a cut crossing at least one unequal pair. The counts
    refer to disagreeing edges, so the two copied seams contribute zero. -/
def Split (Z : σ → Rat) (bad : σ → Nat) (ss : List σ) (x : σ) : Prop :=
  ∃ u ∈ ss, ∃ v ∈ ss, ∃ p l r : Nat,
    p+l+r < bad x ∧ bad u = p+l+l ∧ bad v = p+r+r ∧
    ∃ (α β : Type) (b : Rat) (_ : 1 ≤ b) (n : Nat)
      (labels : List (α → Fin (n+1))) (w : α → Rat)
      (ps : List β) (c : β → Rat) (_ : ∀ t, 0 ≤ c t)
      (L R : β → List α),
      let K := fun a a' => seam b labels a a' * (1*w a*w a')
      let A := fun (f g : β → List α) => total ps fun t => c t * pair K (f t) (g t)
      Z x = A L R ∧ Z u = A L L ∧ Z v = A R R

theorem maximize (Z : σ → Rat) (bad : σ → Nat) (ss : List σ)
    (cuts : ∀ x ∈ ss, 0 < bad x → Split Z bad ss x)
    (B : Rat) (base : ∀ x ∈ ss, bad x = 0 → Z x ≤ B) :
    ∀ x ∈ ss, Z x ≤ B := by
  cases ss with
  | nil => simp
  | cons t ts =>
    obtain ⟨x,hx,hm⟩ := best Z bad t ts
    suffices bad x = 0 from fun y hy => Rat.le_trans (hm y hy).1 (base x hx this)
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,hu,v,hv,p,l,r,gt,eu,ev,α,β,b,hb,n,f,w,ps,c,hc,L,R,h⟩ :=
      cuts x hx (by omega)
    obtain ⟨e,e',e''⟩ := h
    have hz := plane b hb f w ps c hc L R
    dsimp only at hz e e' e''
    rw [← e, ← e', ← e''] at hz
    have h₁ := hm u hu
    have h₂ := hm v hv
    have h₃ : Z u = Z x := by grind
    have h₄ : Z v = Z x := by grind
    have := h₁.2 h₃
    have := h₂.2 h₄
    omega

#print axioms maximize
end Potts.Cut
