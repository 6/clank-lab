-- Recoloring near an outer neighbor.
import SubcubicPacking.Cycle

namespace Square.Graph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

variable {u v : V} {D : B}
-- Both spokes of an original opposite edge have a second neighbor
-- of color D. Their two second neighbors are different by Spot.
structure Bar (G : Graph V) (c : V → B) (x z u v : V) (D : B) : Prop where
  e : G.E x z
  l : G.E x u
  r : G.E z v
  lu : u ≠ z
  rv : v ≠ x
  a : c u = D
  b : c v = D

theorem Bar.rev (h : G.Bar c x z u v D) : G.Bar c z x v u D :=
  ⟨G.sym h.e,h.r,h.l,h.rv,h.lu,h.b,h.a⟩

theorem extra (s : G.Spot x) (g : G.Good c) (e : G.E x z)
    (nz : D ≠ 0) (sub : Sub D (G.N c x)) (disj : Apart D (c z))
    (eq : Sub (G.N c x) (c z ||| D)) :
    ∃ u, G.E x u ∧ u ≠ z ∧ c u = D := by
  by_cases h : ∃ u, G.E x u ∧ u ≠ z
  · obtain ⟨u,i,n⟩ := h
    have j : Sub (G.N c x) (c z ||| c u) := by
      apply cover; intro t l
      by_cases r : t = z
      · rw [r]; bits
      rw [third s e l i r n]; bits
    have m := mem (c := c) i
    have l := g.near n (.inr ⟨x,G.sym i,e⟩)
    exact ⟨u,i,n,by bits⟩
  have m : Sub (G.N c x) (c z) := by
    apply cover; intro t i
    have zt : t = z := Classical.byContradiction fun n => h ⟨t,i,n⟩
    rw [zt]; exact refl _
  bits

theorem Bar.bound (h : G.Bar c x z u v D) (s : G.Spot x) : Sub (G.N c x) (c z ||| D) := by
  apply cover; intro t i
  by_cases j : t = z
  · rw [j]; bits
  rw [third s h.e i h.l j h.lu,h.a]; bits

theorem Bar.menu (h : G.Bar c x z u v D) (s : G.Spot x) (t : G.Spot z)
    (a : c x = 0) {k : B} (b : ∀ i, G.E v i → i ≠ z → Sub (c i) k)
    {p : B} (m : Apart p (D ||| k)) : G.Safe c z p := by
  apply combine _ m
  intro i e
  by_cases j : i = x
  · subst i
    refine ⟨by rw [a]; exact zero _,?_⟩
    intro r l n
    rw [third s h.e l h.l n h.lu,h.a]; bits
  rw [third t (G.sym h.e) e h.r j h.rv]
  exact ⟨by rw [h.b]; bits,fun r l n => mono (b r l n) (by bits)⟩

theorem Bar.small (h : G.Bar c x z u v D) (g : G.Good c)
    (a : ∃ t, G.E v t ∧ t ≠ z ∧ c t = 0) :
    ∃ k, At1 k ∧ ∀ i, G.E v i → i ≠ z → Sub (c i) k := by
  obtain ⟨t,e,n,l⟩ := a
  obtain ⟨p,q,b⟩ := G.deg z v h.r
  have m := g.atom p
  have o := g.atom q
  refine ⟨c p ||| c q,?_,?_⟩
  · rcases b t e n with rfl|rfl <;> bits
  intro i f j; rcases b i f j with rfl|rfl <;> bits

theorem matchWin (s : G.Frame x z y w) (g : G.Good c)
    (ex : G.E x z) (ey : G.E y w)
    (a : c x = 0) (d : c y = 0) (b : c z ≠ 0) (e : c z = c w) : G.Win x z y w := by
  apply triple g (by rw [← e]; exact b : c w ≠ 0)
  have j := oneOfZero s.sz g (G.sym ex) a
  have o := g.atom z
  obtain ⟨k,r,_,f⟩ := other s.sx g ex
  obtain ⟨l,m,_,t⟩ := other s.sy g ey
  unfold L
  bits

variable {u' v' : V}
theorem align (s : G.Frame x z y w) (g : G.Good c)
    (h : G.Bar c x z u v D) (k : G.Bar c y w u' v' D)
    (a : c x = 0) (d : c y = 0) (b : c z ≠ 0) (e : c w ≠ 0)
    (n : v ≠ v') (small : ∃ t, G.E v' t ∧ t ≠ w ∧ c t = 0) : G.Win x z y w := by
  have nd : D ≠ 0 := by rw [← h.a,← a]; exact (g.edge h.l).symm
  have far : ¬G.Near z w := by
    have vw : v ≠ w := fun eq => g.edge k.r (by rw [← eq,h.b,k.b])
    rintro (l|⟨i,l,r⟩)
    · exact vw (third s.sz (G.sym h.e) h.r l h.rv s.xw.symm)
    by_cases j : i = x
    · subst i
      have eq := third s.sw (G.sym k.e) (G.sym r) k.r s.xy k.rv
      exact nd (by rw [← k.b,← eq,a])
    have eq := third s.sz (G.sym h.e) l h.r j h.rv
    subst i
    have vy : v ≠ y := fun m => nd (by rw [← h.b,m,d])
    exact n (third s.sw (G.sym k.e) (G.sym r) k.r vy k.rv)
  obtain ⟨i,j,o⟩ := G.deg z v h.r
  obtain ⟨l,t,r⟩ := k.small g small
  have af := g.atom i
  have ag := g.atom j
  have ad : At1 D := h.b ▸ g.atom v
  obtain ⟨p,pf,pm⟩ := free (x := D ||| c i ||| c j ||| l) (by bits)
  have q := h.menu s.sx s.sz a (k := c i ||| c j)
    (fun t e n => by rcases o t e n with rfl|rfl <;> bits) (p := p) (by bits)
  have r' := k.menu s.sy s.sw d r (p := p) (by bits)
  have gg := positive g pf q
  have ss : G.Safe (put c z p) w p := by
    intro t e l
    rw [away (show t ≠ z by rintro rfl; exact far (rev l))]
    exact r' t e l
  apply matchWin s (positive gg pf ss) h.e k.e
  · rw [away s.xw,away s.xz,a]
  · rw [away s.yw,away s.zy.symm,d]
  · rw [away s.zw,here]; exact pf.2
  rw [away s.zw,here,here]

theorem repair (s : G.Frame x z y w) (g : G.Good c)
    (h : G.Bar c x z u v D) (k : G.Bar c y w u' v' D)
    (a : c x = 0) (d : c y = 0) (b : c z ≠ 0) (e : c w ≠ 0) : G.Win x z y w := by
  have nd : D ≠ 0 := by rw [← h.a,← a]; exact (g.edge h.l).symm
  have dz : c z ≠ D := by rw [← h.b]; exact g.edge h.r
  have xq : x ≠ v' := fun eq => nd (by rw [← k.b,← eq,a])
  have zq : z ≠ v' := fun eq => dz (eq ▸ k.b)
  by_cases nv : v ≠ v'
  · by_cases sm : ∃ t, G.E v' t ∧ t ≠ w ∧ c t = 0
    · exact align s g h k a d b e nv sm
    have can : G.CanZero c v' := by
      intro t l eq
      by_cases j : t = w
      · subst t; contradiction
      exact sm ⟨t,l,j,eq⟩
    have gf := white g can
    have m : G.N (put c v' 0) w = 0 := by
      have sub : Sub (G.N (put c v' 0) w) 0 := by
        apply cover; intro t l
        by_cases j : t = y
        · subst t; rw [away k.rv.symm,d]; exact refl _
        rw [third s.sw (G.sym k.e) l k.r j k.rv,here]; exact refl _
      bits
    apply rotate
    apply triple gf (by rw [away zq]; exact b : put c v' 0 z ≠ 0)
    have i := cap s.sx gf
    have l := cap s.sy gf
    have o := g.atom z
    have p := g.atom w
    unfold L
    rw [away xq,away zq,away k.rv.symm,away (ne k.r)]
    bits
  have eq := Classical.byContradiction nv
  subst v'
  have uv : u ≠ v := by
    intro eq; subst u
    exact s.sx.2 h.e h.l h.r
  have nx := h.rev.bound s.sz
  have ox := mem (c := c) h.l
  rw [h.a] at ox
  have bound : Sub (G.N c z) (G.N c x) := by bits
  obtain ⟨f,pf,gf⟩ := direct s.sx g h.e bound
  have can : G.CanZero (put c x f) z := by
    intro t l
    by_cases j : t = x
    · subst t; rw [here]; exact pf.2
    rw [third s.sz (G.sym h.e) l h.r j h.rv,away h.rv,h.b]; exact nd
  have gg := white gf can
  have same : ∀ t, c t = D → put (put c x f) z 0 t = D := by
    intro t o
    rw [away (show t ≠ z by rintro rfl; contradiction),
        away (show t ≠ x by rintro rfl; exact nd (o.symm.trans a)),o]
  apply swap
  apply align s.swap gg
    ⟨G.sym h.e,h.r,h.l,h.rv,h.lu,same _ h.b,same _ h.a⟩
    ⟨k.e,k.l,k.r,k.lu,k.rv,same _ k.a,same _ k.b⟩ _ _ _ _ uv
  · exact ⟨z,G.sym h.r,s.zw,here⟩
  · exact here
  · rw [away s.zy.symm,away s.xy.symm,d]
  · rw [away s.xz,here]; exact pf.2
  · rw [away s.zw.symm,away s.xw.symm]; exact e
