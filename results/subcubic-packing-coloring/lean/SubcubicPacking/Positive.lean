-- Opposite outer neighbors that are both nonwhite.
import SubcubicPacking.Cycle

namespace Square.Graph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

theorem Link.keep (h : G.Link c x z) {d : V → B} (m : ∀ t, c t = 0 → d t = 0) :
    G.Link d x z :=
  ⟨h.edge,fun t i n => m t (h.left t i n),fun t i n => m t (h.right t i n)⟩
theorem remains {p : B} (h : c x ≠ 0) (t : V) (m : c t = 0) : put c x p t = 0 := by
  rw [away (show t ≠ x by rintro rfl; contradiction),m]

theorem repeatedColor (g : G.Good c) (h : G.Link c x z) (a : c y ≠ 0) (b : c w ≠ 0)
    (r : c x = c y ∨ c x = c w) : G.Win x z y w := by
  apply pair g a b
  have m := h.bound
  have n := (flip h).bound
  have i := g.atom x
  have j := g.atom z
  have k := g.atom y
  have l := g.atom w
  unfold L; bits

theorem stuck (s : G.Frame x z y w) (g : G.Good c) (h : G.Link c x z)
    (a : c x ≠ 0) (b : c y ≠ 0) (d : c w ≠ 0) (nowin : ¬G.Win x z y w) :
    ¬G.Safe c x (c y) ∧ ¬G.Safe c x (c w) := by
  have change : ∀ p, Pick p → (p = c y ∨ p = c w) → ¬G.Safe c x p := by
    intro p hp r u
    apply nowin
    apply repeatedColor (positive g hp u) (h.keep (remains a))
    · rw [away s.xy.symm]; exact b
    · rw [away s.xw.symm]; exact d
    rw [here,away s.xy.symm,away s.xw.symm]; exact r
  exact ⟨change _ ⟨g.atom y,b⟩ (.inl rfl),change _ ⟨g.atom w,d⟩ (.inr rfl)⟩

theorem spare (s : G.Spot x) (g : G.Good c) (h : G.Link c x z)
    (a : c y ≠ c w) (b : c z ≠ c y) (d : c z ≠ c w)
    (st : ¬G.Safe c x (c y) ∧ ¬G.Safe c x (c w))
    {p : B} (e : Apart p (c x ||| c z ||| c y ||| c w)) : G.Safe c x p := by
  obtain ⟨k,m,n⟩ := h.menu s g
  have i := g.atom y
  have j := g.atom z
  have l := g.atom w
  have o : ¬ Apart (c y) (c z ||| k) := fun f => st.1 (n _ f)
  have r : ¬ Apart (c w) (c z ||| k) := fun f => st.2 (n _ f)
  apply n; bits

theorem common {u v : V} (s : G.Spot x) (h : G.Link c x z)
    (i : G.E x u) (j : u ≠ z)
    (d : ∀ t, G.E u t → t ≠ x → t = y ∨ t = v)
    (a : Apart (c w) (c z ||| c y ||| c v)) : G.Safe c x (c w) := by
  apply combine _ a
  intro t e
  by_cases q : t = z
  · subst t
    exact ⟨by bits,fun l r f => by rw [h.right l r f]; exact zero _⟩
  have eq := third s h.edge e i q j
  subst t
  refine ⟨by rw [h.left u i j]; exact zero _,?_⟩
  intro l r f
  rcases d l r f with rfl|rfl <;> bits

theorem far (s : G.Frame x z y w) (g : G.Good c) (h : G.Link c x z) (k : G.Link c y w)
    (b : c y ≠ 0) (d : c z ≠ 0) (f : c w ≠ 0) (j : c z ≠ c w)
    (r : ¬G.Safe c x (c w)) (t : ¬G.Safe c y (c z)) : ¬ G.Near x y := by
  rintro (e|⟨u,i,l⟩)
  · exact b (h.left y e s.zy.symm)
  have m : u ≠ z := by rintro rfl; exact b (h.right y l s.xy.symm)
  have n : u ≠ w := by intro eq; exact f (eq ▸ h.left u i m)
  obtain ⟨a,v,o⟩ := G.deg x u i
  obtain ⟨p,op⟩ : ∃ p, ∀ t, G.E u t → t ≠ x → t = y ∨ t = p := by
    rcases o y l s.xy.symm with eq|eq
    · subst a; exact ⟨v,o⟩
    · subst v; exact ⟨a,fun t e nt => (o t e nt).symm⟩
  have op' : ∀ t, G.E u t → t ≠ y → t = x ∨ t = p := by
    intro t' e nt
    by_cases a' : t' = x
    · exact .inl a'
    exact .inr ((op t' e a').resolve_left nt)
  have oa : ¬Apart (c w) (c z ||| c y ||| c p) := fun aa => r (common s.sx h i m op aa)
  have ob : ¬Apart (c z) (c w ||| c x ||| c p) := fun aa => t (common s.sy k (G.sym l) n op' aa)
  have qa := g.near (ne h.edge) (.inl h.edge)
  have qb := g.near (ne k.edge) (.inl k.edge)
  have qc := g.atom p
  have qd := g.atom w
  have qe := g.atom z
  bits

theorem noneWhite (s : G.Frame x z y w) (g : G.Good c)
    (h : G.Pair c x z) (k : G.Pair c y w)
    (a : c x ≠ 0) (b : c z ≠ 0) (d : c y ≠ 0) (e : c w ≠ 0) : G.Win x z y w := by
  apply Classical.byContradiction
  intro nw
  obtain ⟨i,yw,xy,xw,zy,zw⟩ := locked g h a b ⟨g.atom y,d⟩ ⟨g.atom w,e⟩
    (refl _) (refl _) (fun f => nw (pair g d e f))
  obtain ⟨j,xz,yx,yz,wx,wz⟩ := locked g k d e ⟨g.atom x,a⟩ ⟨g.atom z,b⟩
    (refl _) (refl _) (fun f => nw (rotate (pair g a b f)))
  have r := stuck s g i a d e nw
  have t := stuck s.rotate g j d a b (fun f => nw (rotate f))
  have u := far s g i j d b e zw r.2 t.2
  have aa := g.atom x
  have ab := g.atom z
  have ac := g.atom y
  have ad := g.atom w
  obtain ⟨p,m,n⟩ := free (x := c x ||| c z ||| c y ||| c w) (by bits)
  have rx := spare s.sx g i yw zy zw r n
  have ry := spare s.sy g j xz wx wz t (p := p) (by bits)
  have gy := positive g m ry
  have gx : G.Safe (put c y p) x p := by
    intro v nv l
    rw [away (show v ≠ y by rintro rfl; contradiction)]
    exact rx v nv l
  have ny : put c y p x ≠ 0 := by rw [away s.xy]; exact a
  apply nw
  apply repeatedColor (positive gy m gx) ((i.keep (remains d)).keep (remains ny))
  · rw [away s.xy.symm,here]; exact m.2
  · rw [away s.xw.symm,away s.yw.symm]; exact e
  left; rw [here,away s.xy.symm,here]
