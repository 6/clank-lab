-- Two white outer neighbors.
import SubcubicPacking.Repair

namespace Square.Graph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

theorem bothWhite (s : G.Frame x z y w) (g : G.Good c)
    (h : G.Pair c x z) (k : G.Pair c y w)
    (a : c x = 0) (b : c z ≠ 0) (d : c y = 0) (e : c w ≠ 0) : G.Win x z y w := by
  apply Classical.byContradiction
  intro nw
  have t : ¬Trio (G.L c x y w) (G.L c z y w) (G.L c y x z) :=
    fun f => nw (triple g e f)
  have r : ¬Trio (G.L c y x z) (G.L c w x z) (G.L c x y w) :=
    fun f => nw (rotate (triple g b f))
  unfold L at t r
  have i := cap s.sx g
  have j := cap s.sz g
  have l := cap s.sy g
  have m := cap s.sw g
  have o := g.atom z
  have p := g.atom w
  by_cases q : c z = c w
  · have fw : ¬ At1 (G.N c w) := by bits
    have gw := white g (full g s.sw fw)
    apply nw
    apply rotate
    apply triple gw (by rw [away s.zw]; exact b : put c w 0 z ≠ 0)
    have i' := cap s.sx gw
    have l' := cap s.sy gw
    have m' := cap s.sw gw
    unfold L
    rw [away s.xw,away s.yw,away s.zw,here]
    clear t r
    bits
  have ex : G.E x z := by
    apply Classical.byContradiction
    intro n
    have := (h.added n).2.1
    bits
  have ey : G.E y w := by
    apply Classical.byContradiction
    intro n
    have := (k.added n).2.1
    bits
  have j' := oneOfZero s.sz g (G.sym ex) a
  have m' := oneOfZero s.sw g (G.sym ey) d

  have mz := mem (c := c) ex
  have mw := mem (c := c) ey
  have nz : G.N c z ≠ 0 := by bits
  have az : Apart (G.N c z) (c z) := by bits
  have aw : Apart (G.N c z) (c w) := by bits
  obtain ⟨u,h1,h2,h3⟩ := extra s.sx g ex nz (by bits) az (by bits)
  obtain ⟨v,h4,h5,h6⟩ := extra s.sz g (G.sym ex) nz (refl _) (by bits) (by bits)
  obtain ⟨u',k1,k2,k3⟩ := extra s.sy g ey nz (by bits) aw (by bits)
  obtain ⟨v',k4,k5,k6⟩ := extra s.sw g (G.sym ey) nz (by bits) (by bits) (by bits)
  exact nw (repair s g ⟨ex,h1,h4,h2,h5,h3,h6⟩ ⟨ey,k1,k4,k2,k5,k3,k6⟩ a d b e)
