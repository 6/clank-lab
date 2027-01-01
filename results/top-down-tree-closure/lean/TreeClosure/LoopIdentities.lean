/-! Loop identities in a transformation semigroup that satisfies condition (S). -/
namespace Comb

/-- Let `E` be an idempotent set of maps satisfying (S), and `a, b` in `E`. After `m' a b`, loops are idempotent and commute. -/
theorem lemma4 {A : Type} (E : (A → A) → Prop)
    (S1 : ∀ e k, E e → E k → e ∘ k ∘ k = e ∘ k)
    (S2 : ∀ e k k', E e → E k → E k' → e ∘ k ∘ k' = e ∘ k' ∘ k)
    (m' a b l₁ l₂ : A → A) (ha : E a) (hb : E b)
    (h₁ : E (b ∘ l₁)) (h₂ : E (b ∘ l₂)) :
    (m' ∘ a ∘ b) ∘ l₁ ∘ l₁ = (m' ∘ a ∘ b) ∘ l₁ ∧
    (m' ∘ a ∘ b) ∘ l₁ ∘ l₂ = (m' ∘ a ∘ b) ∘ l₂ ∘ l₁ := by
  have key : ∀ l l', E (b ∘ l) → E (b ∘ l') → ∀ x, a (b (l (l' x))) = a (b (l (b (l' x)))) := by
    intro l l' hl _ x
    have p := fun y => congrFun (S2 a b (b ∘ l) ha hb hl) y
    have q := fun y => congrFun (S1 a b ha hb) y
    simp only [Function.comp] at p q
    -- a b b l = a b l b, and a b b = a b
    rw [← p (l' x), q]
  have s1 := fun k hk y => congrFun (S1 a k ha hk) y
  have s2 := fun k k' hk hk' y => congrFun (S2 a k k' ha hk hk') y
  simp only [Function.comp] at s1 s2
  constructor
  · funext x
    show m' (a (b (l₁ (l₁ x)))) = m' (a (b (l₁ x)))
    rw [key l₁ l₁ h₁ h₁ x]
    exact congrArg m' (s1 (b ∘ l₁) h₁ x)
  · funext x
    show m' (a (b (l₁ (l₂ x)))) = m' (a (b (l₂ (l₁ x))))
    rw [key l₁ l₂ h₁ h₂ x, key l₂ l₁ h₂ h₁ x]
    exact congrArg m' (s2 (b ∘ l₁) (b ∘ l₂) h₁ h₂ x)

end Comb
