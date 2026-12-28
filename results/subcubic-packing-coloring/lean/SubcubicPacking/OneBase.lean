-- One white outer neighbor: the cases without recoloring.
import SubcubicPacking.Positive

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

-- Constraints on the two opposite lists after testing both the
-- given coloring and, when possible, whitening z.
structure Bad (a b d m n : B) : Prop where
  pa : Pick a
  pb : Pick b
  pd : Pick d
  cx : At2 m
  cz : At2 n
  dz : Apart b n
  main : ¬Use (avail 0 a d m) (avail b a d n)
  test : ¬At1 n → ¬Use (avail 0 a d m) (avail 0 a d n)

variable {a b d m n p : B}
theorem Bad.avoid (h : Bad a b d m n) : Apart a m ∧ Apart d m := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  bits
theorem Bad.direct (h : Bad a b d m n) (x : Sub b m) (z : At1 n) : Sub n m := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  bits

theorem Bad.last (h : Bad a b d m n) (ab : a ≠ b) (db : d ≠ b)
    (u : Pick p) (v : p ≠ b) (w : p ≠ a) (l : p ≠ d) (extra : At1 n → Sub p m) :
    Apart a n ∧
    ((At1 n ∧ Use (avail 0 p d m) (avail b p d n)) ∨
      (¬At1 n ∧ Use (avail 0 p d m) (avail 0 p d n))) := by
  rcases h with ⟨_,_,_,_,_,_,_,_⟩
  bits

theorem badLists (s : G.Frame x z y w) (g : G.Good c)
    (a : c x = 0) (b : c z ≠ 0) (d : c y ≠ 0) (e : c w ≠ 0) (nw : ¬G.Win x z y w) :
    Bad (c y) (c z) (c w) (G.N c x) (G.N c z) := by
  have main : ¬Use (G.L c x y w) (G.L c z y w) := fun u => nw (pair g d e u)
  unfold L at main
  rw [a] at main
  refine ⟨⟨g.atom y,d⟩,⟨g.atom z,b⟩,⟨g.atom w,e⟩,cap s.sx g,cap s.sz g,
    dis g z,main,?_⟩
  intro n u
  have nzx : ¬G.E x z := fun i => n (oneOfZero s.sz g (G.sym i) a)
  apply nw
  have gg := white g (full g s.sz n)
  apply pair gg (by rw [away s.zy.symm]; exact d : put c z 0 y ≠ 0)
    (by rw [away s.zw.symm]; exact e : put c z 0 w ≠ 0)
  unfold L
  rw [here,away s.xz,away s.zy.symm,away s.zw.symm,a,stable nzx,stable G.irr]
  exact u

theorem bringBack (s : G.Frame x z y w) (g : G.Good c)
    (a : c x = 0) (d : c y ≠ 0) (e : c w ≠ 0)
    (h : Bad (c y) (c z) (c w) (G.N c x) (G.N c z))
    (ab : c y ≠ c z) (db : c w ≠ c z) (u : Pick p) (v : p ≠ c z) (m : p ≠ c y)
    (l : p ≠ c w) (extra : At1 (G.N c z) → Sub p (G.N c x)) (r : G.Safe c y p) : G.Win x z y w := by
  obtain ⟨j,t⟩ := h.last ab db u v m l extra
  have i := avoids d h.avoid.1
  have k := avoids d j
  have gp := positive g u r
  rcases t with ⟨_,good⟩|⟨n,good⟩
  · apply pair gp (by rw [here]; exact u.2 : put c y p y ≠ 0)
      (by rw [away s.yw.symm]; exact e : put c y p w ≠ 0)
    unfold L
    rw [away s.xy,away s.zy,here,away s.yw.symm,stable i,stable k,a]
    exact good
  · have nzx : ¬G.E x z := fun l => n (oneOfZero s.sz g (G.sym l) a)
    have gc := white gp (full gp s.sz (x := z) (by rw [stable k]; exact n))
    apply pair gc (by rw [away s.zy.symm,here]; exact u.2 : put (put c y p) z 0 y ≠ 0)
      (by rw [away s.zw.symm,away s.yw.symm]; exact e : put (put c y p) z 0 w ≠ 0)
    unfold L
    rw [here,away s.xz,away s.zy.symm,away s.zw.symm,stable nzx,stable G.irr,
      away s.xy,here,away s.yw.symm,stable i,stable k,a]
    exact good
