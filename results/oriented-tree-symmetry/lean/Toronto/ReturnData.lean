import Toronto.Paths

namespace Toronto.Tree

variable {V : Type} (T : Tree V)

/-- A missing side can be deleted, including all tags touching that side. -/
def Peel : Prop :=
  ∀ ⦃l h : ℤ⦄ ⦃p : Pt T⦄, l < h → T.InBand l h p.x →
    ((¬ ∃ q, Path l h p q ∧ q.z = l) → ∀ ⦃q⦄, Path l h p q → Path (l+1) h p q) ∧
    ((¬ ∃ q, Path l h p q ∧ q.z = h) → ∀ ⦃q⦄, Path l h p q → Path l (h-1) p q)

/-- At a minimum-depth list, returns stay in class. If the list lies in
one class, they can be realized in the smaller band. -/
def Control (l h a b : ℤ) (q : Pt T) : Prop :=
  ∀ ⦃x y⦄ (hx : x ∈ q.A) (hy : y ∈ q.A),
    Path l h (q.pick x hx) (q.pick y hy) →
    T.Conn a b x y ∧
      (T.InComp a b q.x q.A → Path a b (q.pick x hx) (q.pick y hy))

def Extreme : Prop :=
  ∀ ⦃l h : ℤ⦄ ⦃p : Pt T⦄, l < h → T.InComp l h p.x p.A →
    (∃ q, Path l h p q ∧ q.z = l) → (∃ q, Path l h p q ∧ q.z = h) →
    ∃ q, Path l h p q ∧
      ((q.z = l ∧ T.Control l h l (h-1) q) ∨ (q.z = h ∧ T.Control l h (l+1) h q))

end Toronto.Tree
