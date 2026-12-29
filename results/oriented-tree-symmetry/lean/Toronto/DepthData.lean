import Toronto.Base

namespace Toronto.Tree

variable {V : Type} (T : Tree V)

/-- Projected depths measured at the original extreme vertices. -/
structure DepthData (l h : ℤ) (r : V) where
  d : V → ℕ
  bot : ∀ {x y}, T.z x = l → T.z y = l → T.Conn l (h-1) x y → d x = d y
  top : ∀ {x y}, T.z x = h → T.z y = h → T.Conn (l+1) h x y → d x = d y
  step : ∀ {x y}, T.Conn l h r x → T.Cross l h x y → d x + 1 = d y ∨ d y + 1 = d x
  botParents : ∀ {x y u v}, T.Conn l h r x → T.Cross l h x y → T.Cross l h u v →
    T.Conn (l+1) h y v → d x < d y → d u < d v → T.Conn l (h-1) x u
  topParents : ∀ {x y u v}, T.Conn l h r x → T.Cross l h x y → T.Cross l h u v →
    T.Conn l (h-1) x u → d y < d x → d v < d u → T.Conn (l+1) h y v
  strong : ∀ {A : Set V} {i : ℤ}, T.Strong A → T.AtLevel A i → (i = l ∨ i = h) →
    (∀ ⦃x⦄, x ∈ A → T.Conn l h r x) → ∀ ⦃x y⦄, x ∈ A → y ∈ A → d x = d y

end Toronto.Tree
