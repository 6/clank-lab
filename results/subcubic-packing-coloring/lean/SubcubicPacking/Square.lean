-- Extending a coloring across a 4-cycle.
import SubcubicPacking.One
import SubcubicPacking.Two
import SubcubicPacking.Repeat

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

theorem leading (s : G.Frame x z y w) (g : G.Good c) (h : G.Pair c x z) (k : G.Pair c y w)
    (a : c z ≠ 0) (b : c w ≠ 0) : G.Win x z y w := by
  by_cases i : c x = 0
  · by_cases j : c y = 0
    · exact bothWhite s g h k i a j b
    exact oneWhite s g h k i a j b
  by_cases j : c y = 0
  · exact rotate (oneWhite s.rotate g k h j b i a)
  exact noneWhite s g h k i a j b

theorem distinct (s : G.Frame x z y w) (g : G.Good c) (h : G.Pair c x z) (k : G.Pair c y w) :
    G.Win x z y w := by
  have aux : ∀ {x z}, G.Frame x z y w → G.Pair c x z → c z ≠ 0 → G.Win x z y w := by
    intro r t i j a
    rcases k.nz with b|b
    · exact rotate (swap (leading i.rotate.swap g k.flip j b a))
    exact leading i g j k a b
  rcases h.nz with a|a
  · exact swap (aux s.swap h.flip a)
  exact aux s h a

structure Geometry (G : Graph V) (x z y w : V) : Prop where
  sx : G.Spot x
  sz : G.Spot z
  sy : G.Spot y
  sw : G.Spot w
  xy : x ≠ y
  xw : x ≠ w
  zy : z ≠ y
  zw : z ≠ w
  tx : x = z → G.Thin x
  ty : y = w → G.Thin y

theorem extend (s : G.Geometry x z y w) (g : G.Good c)
    (h : x ≠ z → G.Pair c x z) (k : y ≠ w → G.Pair c y w) : G.Win x z y w := by
  by_cases i : x = z
  · subst z
    by_cases j : y = w
    · subst w; exact repeatedBoth g (s.tx rfl) (s.ty rfl)
    exact repeated g (s.tx rfl) s.sy s.sw s.xy s.xw (k j).nz
  by_cases j : y = w
  · subst w
    exact rotate (repeated g (s.ty rfl) s.sx s.sz s.xy.symm s.zy.symm (h i).nz)
  exact distinct ⟨s.sx,s.sz,s.sy,s.sw,i,j,s.xy,s.xw,s.zy,s.zw⟩ g (h i) (k j)

variable {F : Graph V}
def Dominated (F : Graph V) (c : V → B) (x : V) :=
  c x = 0 ∨ ∃ t, F.E x t ∧ c t = 0
theorem saturate (g : F.Good c) (l : List V) :
    ∃ f, F.Good f ∧ (∀ t, c t = 0 → f t = 0) ∧ ∀ t ∈ l, F.Dominated f t := by
  induction l with
  | nil => exact ⟨c,g,fun _ => id,by simp⟩
  | cons v l ih =>
    obtain ⟨d,k,m,n⟩ := ih
    by_cases h : F.CanZero d v
    · have r : ∀ t, d t = 0 → put d v 0 t = 0 := by
        intro t e
        by_cases i : t = v
        · subst t; exact here
        rw [away i,e]
      refine ⟨_,white k h,fun t e => r t (m t e),?_⟩
      intro t e
      rcases List.mem_cons.mp e with eq|j
      · subst t; exact .inl here
      rcases n t j with i|⟨u,i,o⟩
      · exact .inl (r t i)
      exact .inr ⟨u,i,r u o⟩
    refine ⟨d,k,m,?_⟩
    intro t e
    rcases List.mem_cons.mp e with eq|j
    · subst t
      right; apply Classical.byContradiction
      exact fun r => h fun u i o => r ⟨u,i,o⟩
    exact n t j

-- F is the augmented exterior after any exceptional edges were omitted.
def Joined (G F : Graph V) (c : V → B) (x z : V) :=
  x ≠ z → (∀ t, F.E x t → G.E x t ∨ t = z) ∧ (∀ t, F.E z t → G.E z t ∨ t = x) ∧
    (F.E x z ∨ ((∃ u, G.E x u) ∧ (∃ v, G.E z v) ∧
      (∀ t, G.E x t → c t = 0) ∧ (∀ t, G.E z t → c t = 0)))

theorem joinedPair (sub : ∀ {u v}, G.E u v → F.E u v)
    (sx : G.Spot x) (sz : G.Spot z) (k : G.Joined F c x z)
    {f : V → B} (g : F.Good f) (m : ∀ t, c t = 0 → f t = 0)
    (dx : F.Dominated f x) (dz : F.Dominated f z)
    (gg : G.Good f) (ne : x ≠ z) : G.Pair f x z := by
  obtain ⟨ex,ez,h⟩ := k ne
  rcases h with e|⟨⟨u,i⟩,⟨v,j⟩,p,q⟩
  · constructor
    · by_cases r : f x = 0
      · exact .inr (fun a => g.edge e (r.trans a.symm))
      exact .inl r
    · intro a b
      obtain ⟨u,i,o⟩ := dx.resolve_left a
      obtain ⟨v,j,l⟩ := dz.resolve_left b
      exact ⟨oneOfZero sx gg ((ex u i).resolve_right (fun eq => b (eq ▸ o))) o,
        oneOfZero sz gg ((ez v j).resolve_right (fun eq => a (eq ▸ l))) l⟩
    · intro n
      have cross : ∀ {u v}, F.E u v → ¬G.E u v → Apart (f u) (G.N f v) := by
        intro u v ed no
        have a : Sub (G.N f v) (~~~(f u)) := by
          apply cover; intro t i
          have neq : u ≠ t := by rintro rfl; exact no (G.sym i)
          have := g.near neq (.inr ⟨v,ed,sub i⟩); bits
        bits
      exact ⟨cross e n,cross (F.sym e) (fun i => n (G.sym i)),.inl (g.edge e)⟩
  have a : f x ≠ 0 := fun h => gg.edge i (h.trans (m u (p u i)).symm)
  have b : Sub (G.N f x) 0 := cover fun t r => by rw [m t (p t r)]; exact refl _
  have d : Sub (G.N f z) 0 := cover fun t r => by rw [m t (q t r)]; exact refl _
  exact ⟨.inl a,fun _ _ => by bits,fun _ => by bits⟩

theorem square (s : G.Geometry x z y w) (sub : ∀ {u v}, G.E u v → F.E u v)
    (h : G.Joined F c x z) (k : G.Joined F c y w) (g : F.Good c) : G.Win x z y w := by
  obtain ⟨f,l,m,n⟩ := saturate g [x,z,y,w]
  have gg : G.Good f := by
    refine ⟨l.atom,fun e => l.edge (sub e),?_⟩
    rintro u v a (e|⟨i,e,j⟩)
    · exact l.near a (.inl (sub e))
    exact l.near a (.inr ⟨i,sub e,sub j⟩)
  exact extend s gg
    (joinedPair sub s.sx s.sz h l m (n x (by simp)) (n z (by simp)) gg)
    (joinedPair sub s.sy s.sw k l m (n y (by simp)) (n w (by simp)) gg)
