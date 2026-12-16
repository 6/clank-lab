import Swaps

/- In each chart choose the sign dictated by the
   height order. Adjacent swaps then realize all changes of ordering. -/
namespace Marin.Paths.Diagram
open Subgroup
noncomputable section
def letters := closure ({xiOne,xiTwo,xiThree} : Set Four)

def Reach (w f g : Perm) := ∃ x ∈ letters, Draw w f g x

lemma adjacent (w f : Perm) {i j : Fin 4} (ne : i ≠ j) {x : Four}
    (mem : x ∈ letters)
    (a : ∀ {v : Perm}, v i < v j → Draw v 1 (Equiv.swap i j) x) :
    Reach w f (Equiv.swap i j*f) := by
  rcases lt_or_gt_of_ne ((w.injective.comp (f⁻¹).injective).ne ne) with h|h
  · exact ⟨x,mem,step f a h⟩
  · have e : w ((Equiv.swap i j*f)⁻¹ i) < w ((Equiv.swap i j*f)⁻¹ j) := by
      simpa using (show w (f⁻¹ j) < w (f⁻¹ i) from h)
    have d := (step (Equiv.swap i j*f) a e).inv
    rw [← mul_assoc,Equiv.swap_mul_self,one_mul] at d
    exact ⟨_,letters.inv_mem mem,d⟩

lemma Reach.thenSwap {w f g s : Perm} (h : Reach w f g)
    (a : ∀ k, Reach w k (s*k)) : Reach w f (s*g) := by
  obtain ⟨x,hx,d⟩ := h
  obtain ⟨y,hy,e⟩ := a g
  exact ⟨_,letters.mul_mem hy hx,e.mul d⟩

lemma allSwaps (w : Perm) (i j : Fin 4) (ne : i ≠ j) (f : Perm) :
    Reach w f (Equiv.swap i j*f) := by
  have a (k) : Reach w k (s₁*k) :=
    adjacent w k (by decide) (x := xiOne) (subset_closure (by simp)) one_draw
  have b (k) : Reach w k (s₂*k) :=
    adjacent w k (by decide) (x := xiTwo) (subset_closure (by simp)) two_draw
  have c (k) : Reach w k (s₃*k) :=
    adjacent w k (by decide) (x := xiThree) (subset_closure (by simp)) three_draw
  have d (k) : Reach w k (Equiv.swap 0 2*k) := by
    have h := ((a k).thenSwap b).thenSwap a
    rw [← mul_assoc,← mul_assoc,show s₁*s₂*s₁ = Equiv.swap 0 2 by ext l; fin_cases l <;> rfl] at h
    exact h
  have e (k) : Reach w k (Equiv.swap 1 3*k) := by
    have h := ((b k).thenSwap c).thenSwap b
    rw [← mul_assoc,← mul_assoc,show s₂*s₃*s₂ = Equiv.swap 1 3 by ext l; fin_cases l <;> rfl] at h
    exact h
  have u (k) : Reach w k (Equiv.swap 0 3*k) := by
    have h := ((a k).thenSwap e).thenSwap a
    rw [← mul_assoc,← mul_assoc,
      show s₁*Equiv.swap 1 3*s₁ = Equiv.swap 0 3 by ext l; fin_cases l <;> rfl] at h
    exact h
  fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim | exact a f | exact b f | exact c f | exact d f | exact e f | exact u f
          | (rw [Equiv.swap_comm]; first | exact a f | exact b f | exact c f | exact d f | exact e f | exact u f)

lemma reach (w f g : Perm) : Reach w f g := by
  have h (r : Perm) : Reach w f (r*f) := by
    induction r using Equiv.Perm.swap_induction_on with
    | one => rw [one_mul]; exact ⟨_,letters.one_mem,still w f⟩
    | swap_mul r i j ne ih =>
      rw [mul_assoc]
      exact ih.thenSwap (allSwaps w i j ne)
  simpa using h (g*f⁻¹)

lemma local_word {w f g : Perm} {p : Path (home f) (home g)}
    (h : ∀ t, p t ∈ zone w) : fourCls (down p) ∈ letters := by
  obtain ⟨x,hx,e⟩ := reach w f g
  exact e.unique (show Draw w f g (fourCls (down p)) from ⟨p,h,rfl⟩) ▸ hx

#print axioms local_word
end
end Marin.Paths.Diagram
