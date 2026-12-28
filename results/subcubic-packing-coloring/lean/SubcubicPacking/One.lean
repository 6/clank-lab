-- One white outer neighbor.
import SubcubicPacking.OneBase

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

theorem Bad.extra {a b d m n f : B} (h : Bad a b d m n)
    (ab : a ≠ b) (db : d ≠ b) (fp : Pick f) (af : a ≠ f) (df : d ≠ f) (bf : f ≠ b)
    (pp : Pick p) (pa : p ≠ a) (pd : p ≠ d) (pf : p ≠ f) (pb : p ≠ b)
    (t : Apart b m ∨ Apart f m) (n1 : At1 n) : Sub p m := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  bits

theorem turn (s : G.Frame x z y w) (g : G.Good c)
    (h : Bad (c y) (c z) (c w) (G.N c x) (G.N c z)) (edge : G.Pair c x z)
    (a : c x = 0) (b : c z ≠ 0) (d : c y ≠ 0) (e : c w ≠ 0) :
    ∃ (τ : V → B) (f : B), Pick f ∧ G.Good (put τ x f) ∧
    τ y = c y ∧ τ w = c w ∧ τ z = c z ∧ (∀ t, Sub (τ t) (c t)) ∧
    (Apart (c z) (G.N c x) ∨ Apart f (G.N c x)) ∧
    (G.Link c y w → ∀ p, G.Safe (put τ x f) y p → G.Safe c y p) := by
  have i := avoids d h.avoid.1
  have j := avoids e h.avoid.2
  by_cases ed : G.E x z
  · have sub := h.direct (mem ed) (oneOfZero s.sz g (G.sym ed) a)
    obtain ⟨f,hf,gf⟩ := direct s.sx g ed sub
    have df := dis gf x
    rw [here,stable G.irr] at df
    refine ⟨c,f,hf,gf,rfl,rfl,rfl,fun _ => refl _,.inr df,?_⟩
    intro _ p l t n et
    by_cases o : t = x
    · subst t; rw [a]; bits
    have := l t n et; rwa [away o] at this
  obtain ⟨f,hf,gf⟩ := washed s.sx g a
  exact ⟨G.wash c x,f,hf,gf,dry i,dry j,dry ed,G.less c x,
    .inl (edge.added ed).2.1,fun l _ r => undo l i j g a r⟩

theorem oneWhite (s : G.Frame x z y w) (g : G.Good c)
    (h : G.Pair c x z) (k : G.Pair c y w)
    (a : c x = 0) (b : c z ≠ 0) (d : c y ≠ 0) (e : c w ≠ 0) : G.Win x z y w := by
  apply Classical.byContradiction
  intro nw
  have bad := badLists s g a b d e nw
  obtain ⟨τ,f,hf,gf,ty,tw,tz,sub,other,undoMove⟩ := turn s g bad h a b d e
  have ny : ¬G.E y x := fun i => avoids d bad.avoid.1 (G.sym i)
  have nw' : ¬G.E w x := fun i => avoids e bad.avoid.2 (G.sym i)
  have no : ¬G.Win y w x z := fun q => nw (rotate q)
  have fx : put τ x f x ≠ 0 := by rw [here]; exact hf.2
  have fz : put τ x f z ≠ 0 := by rw [away s.xz.symm,tz]; exact b
  have fail : ¬Use (G.L (put τ x f) y x z) (G.L (put τ x f) w x z) :=
    fun u => no (pair gf fx fz u)
  unfold L at fail
  rw [here,away s.xy.symm,away s.xz.symm,away s.xw.symm,ty,tw,tz,stable ny,stable nw'] at fail
  obtain ⟨link,fb,af,ab,df,db⟩ := locked g k d e hf ⟨g.atom z,b⟩
    (shrinks sub y) (shrinks sub w) fail
  have zeroT : ∀ t, t ≠ x → c t = 0 → put τ x f t = 0 := by
    intro t o ht; rw [away o]; have := sub t; bits
  have link' : G.Link (put τ x f) y w :=
    ⟨link.edge,fun t i j => zeroT t (by rintro rfl; contradiction) (link.left t i j),
      fun t i j => zeroT t (by rintro rfl; contradiction) (link.right t i j)⟩
  have fy : put τ x f y ≠ 0 := by rw [away s.xy.symm,ty]; exact d
  have st := stuck s.rotate gf link' fy fx fz no
  rw [here,away s.xz.symm,tz] at st
  obtain ⟨u,hu,r⟩ := link'.menu s.sy gf
  rw [away s.xw.symm,tw] at r
  have aa := g.atom y
  have ac := g.atom w
  obtain ⟨p,pp,pm⟩ := free (x := c y ||| c w ||| u) (by bits)
  have safe := r p (by bits)
  have pf : p ≠ f := fun eq => st.1 (eq ▸ safe)
  have pb : p ≠ c z := fun eq => st.2 (eq ▸ safe)
  have pa : p ≠ c y := by bits
  have pd : p ≠ c w := by bits
  have ext := bad.extra ab db hf af df fb pp pa pd pf pb other
  exact nw (bringBack s g a d e bad ab db pp pb pa pd ext (undoMove link p safe))
