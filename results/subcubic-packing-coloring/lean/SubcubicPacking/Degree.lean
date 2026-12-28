-- Extending a coloring across a vertex of degree at most two.
import SubcubicPacking.TriangleRestriction
namespace TriangleRestriction
variable {V : Type} {G : Graph V} {v a b : V}

theorem extendTwo (L : List V) (all : ∀ y, y ∈ L)
    (branches : ∀ z, G.E v z → z = a ∨ z = b)
    (outside : ∃ f, Valid G (· ≠ v) f) : ¬ Bad G := by
  classical
  obtain ⟨f,h⟩ := outside
  obtain ⟨g,m,_⟩ := maximize h L (fun y _ => all y)
  have two : ∀ z, ∃ i j, G.E v z → ∀ y, Via G (· ≠ v) g z y → g y = i ∨ g y = j := by
    intro z
    by_cases e : G.E v z
    · obtain ⟨i,j,k⟩ := pairVia m (u := v) (by simp) e (G.irr (G.sym e))
      exact ⟨i,j,fun _ => k⟩
    exact ⟨0,0,fun ez => (e ez).elim⟩
  obtain ⟨i,j,A⟩ := two a
  obtain ⟨s,t,B⟩ := two b
  obtain ⟨p,np,pi,pj,ps,pt⟩ := free i j s t
  have safe : ∀ y, y ≠ v → Near G v y → g y ≠ p := by
    intro y yv n eq
    have gp : g y ≠ 0 := eq ▸ np
    have : ∃ z, G.E v z ∧ Via G (· ≠ v) g z y := by
      rcases n with e|⟨z,e,k⟩
      · exact ⟨y,e,yv,gp,.inl rfl⟩
      exact ⟨z,e,yv,gp,.inr k⟩
    obtain ⟨z,e,k⟩ := this
    rcases branches z e with rfl|rfl
    · have := A e y k
      grind
    have := B e y k
    grind
  let c := fun y => if y = v then p else g y
  intro bad
  apply bad c
  have diff : ∀ {y z}, y ≠ z → Near G y z → (G.E y z ∨ c y ≠ 0) → c y ≠ c z := by
    intro y z yz n e
    by_cases hy : y = v
    · subst y
      have := safe z (Ne.symm yz) n
      simp [c,Ne.symm yz,Ne.symm this]
    by_cases hz : z = v
    · subst z
      have := safe y hy n.sym
      simp [c,hy,this]
    simp only [c,hy,hz] at e ⊢
    exact e.elim (m.edge hy hz) (m.two hy hz yz n)
  exact ⟨fun _ _ e => diff (G.irr e) (.inl e) (.inl e),
    fun _ _ yz n py => diff yz n (.inr py)⟩

-- Suppression adds both orientations of the new edge on the exterior.
def Supp (G : Graph V) (a b x y : V) :=
  G.E x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem fromSuppression {f : V → Color}
    (branches : ∀ z, G.E v z → z = a ∨ z = b)
    (edge : ∀ x y, x ≠ v → y ≠ v → Supp G a b x y → f x ≠ f y)
    (walk : ∀ x y z, x ≠ v → y ≠ v → z ≠ v → x ≠ z →
      G.E x y → G.E y z → f x ≠ 0 → f x ≠ f z) : Valid G (· ≠ v) f := by
  constructor
  · exact fun hx hy e => edge _ _ hx hy (.inl e)
  intro x z hx hz xz n p
  rcases n with e|⟨y,e,k⟩
  · exact edge x z hx hz (.inl e)
  by_cases h : y = v
  · subst y
    have := branches x (G.sym e)
    have := branches z k
    apply edge x z hx hz
    unfold Supp
    grind
  exact walk x y z hx h hz xz e k p

-- Petersen is the disjointness graph on 12,13,14,15,23,24,25,34,35,45.
-- Replace the edge 12--34 by the path through vertex 10.
def mask (x : Fin 11) : Nat := #[3,5,9,17,6,10,18,12,20,24,0][x.val]!
def subEdge (x y : Fin 11) : Bool :=
  if x == 10 then y == 0 || y == 7
  else if y == 10 then x == 0 || x == 7
  else (mask x &&& mask y == 0) && !(x == 0 && y == 7 || x == 7 && y == 0)
def subColor (x : Fin 11) : Color := #[0,0,0,0,2,3,4,1,1,5,2][x.val]!
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem subdividedPetersen :
    (∀ x y, subEdge x y = true → subColor x ≠ subColor y) ∧
    (∀ x y, x ≠ y → subColor x ≠ 0 → subColor x = subColor y →
      ∀ z, subEdge x z = true → subEdge z y = false) := by decide +kernel
end TriangleRestriction
