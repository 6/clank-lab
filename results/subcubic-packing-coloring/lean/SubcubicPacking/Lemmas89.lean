-- Lemmas 8 and 9 of the paper, for a smallest counterexample, from the theorems of the other files.
import PaperLemmas

/-!
`l : Least Γ` says that `Γ` is a smallest counterexample, and `l.X` is the same graph in the form used by `Exchange.Graph`.
`M : IsMin l.X i K` says that `i` marks the chosen independent set and that `K` is a minimal set with `H[K]` not
5-colorable. The main theorem shows that no smallest counterexample exists, so these are steps of a proof by contradiction.
-/

namespace SubcubicPacking.Paper
open Classical Exchange Exchange.Graph Deficits
open Crit (Nor Exch)
set_option linter.all false
set_option autoImplicit false

section General
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}
variable {v w u x y z a b c d h m : V}

/-- The second half of Lemma 8(c), for any cubic graph without 4-cycles: `b` does not share its other target `g`. -/
theorem IsMin.otherTarget (M : IsMin G i K) (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1) (wh : G.A w h = 1)
    (uh : G.A u h = 1) (xv : XC G i K v) (xb : XC G i K b) (bad : Bad G i K h) :
    ∀ g, G.A u g = 1 → G.paint i g = 1 → g ≠ h → ∀ d k, Nor G i K d k → Exch G i K d → d ≠ b → G.A k g ≠ 1 := by
  intro g ug eg gh d k n' ed db kg
  have C := M.isCore
  have hb : h ≠ b := by rintro rfl; have := m.p; have := bad.1; omega
  have gb : g ≠ b := by rintro rfl; have := m.p; omega
  obtain ⟨z,t⟩ := two C.geo uh m.own hb
  have t' : G.Triple u h b g := by
    rcases t.casesOf ug with q|q|q
    · exact absurd q gh
    · exact absurd q gb
    · subst q; exact t
  refine M.toCrit.jOther (.inl xv) n xb m vb t' wh bad.1 (C.bad_n bad) ed n' kg ?_
  rintro rfl
  exact db (uniqueOne C.geo (pFlag (G.paint i)) (C.facts m).2.1 n'.own m.own (by simp [P,bit,n'.p]) (by simp [P,bit,m.p]))

end General

section Smallest
variable {V : Type} [Fintype V] {Γ : SimpleGraph V} {i : V → Int} {K : V → Prop}
variable {v w u x b h m : V}

/-- Lemma 8(a): `v` and `b` are adjacent normal vertices with owners `w` and `u` that share `h`. -/
theorem adjacent_a (l : Least Γ) (M : IsMin l.X i K) (n : Nor l.X i K v w) (m : Nor l.X i K b u) (vb : l.X.A v b = 1)
    (wh : l.X.A w h = 1) (uh : l.X.A u h = 1) (eh : l.X.paint i h = 1) (t : tight l.X i K v ∨ tight l.X i K b) :
    Good l.X i K h :=
  M.adjacent_a n m vb wh uh eh t

/-- Lemma 8(b): `v` and `b` are adjacent normal vertices with owners `w` and `u` that share the good vertex `h`. The roles of
`v` and `b` may be exchanged. -/
theorem adjacent_b (l : Least Γ) (M : IsMin l.X i K) (n : Nor l.X i K v w) (m : Nor l.X i K b u) (vb : l.X.A v b = 1)
    (wh : l.X.A w h = 1) (uh : l.X.A u h = 1) (g : Good l.X i K h) :
    ¬ (l.X.nP i v = 1 ∧ l.X.nP i b = 1) ∧
    (l.X.nP i v = 1 → l.X.nP i b = 2 →
      (∀ d, i d = 0 → l.X.A b d = 1 → d ≠ v → K d ∧ l.X.paint i d = 2 ∧ l.X.nP i d = 2) ∧
      ∀ s, l.X.A u s = 1 → l.X.paint i s = 1 → s ≠ h → Bad l.X i K s) :=
  M.adjacent_b n m vb wh uh g

/-- Lemma 8(c): `v` and `b` are adjacent normal `X`s with owners `w` and `u` that share the bad vertex `h`. Neither `v` nor `b`
shares its other target `g` with an exchangeable vertex `d`, whose owner is `k`. -/
theorem adjacent_c (l : Least Γ) (M : IsMin l.X i K) (n : Nor l.X i K v w) (m : Nor l.X i K b u) (vb : l.X.A v b = 1)
    (wh : l.X.A w h = 1) (uh : l.X.A u h = 1) (xv : XC l.X i K v) (xb : XC l.X i K b) (bad : Bad l.X i K h) :
    (∀ g, l.X.A w g = 1 → l.X.paint i g = 1 → g ≠ h →
      ∀ d k, Nor l.X i K d k → Exch l.X i K d → d ≠ v → l.X.A k g ≠ 1) ∧
    (∀ g, l.X.A u g = 1 → l.X.paint i g = 1 → g ≠ h →
      ∀ d k, Nor l.X i K d k → Exch l.X i K d → d ≠ b → l.X.A k g ≠ 1) :=
  ⟨M.otherTarget m n (rev vb) uh wh xb xv bad,M.otherTarget n m vb wh uh xv xb bad⟩

/-- Lemma 9: the vertex `x` of type `Z` has the owner `w` of type `ZZZ`, and `u` and `m` are its other owners. -/
theorem zzz (l : Least Γ) (M : IsMin l.X i K) (kx : K x) (zx : l.X.paint i x = 0) (o : ZZZ l.X i K w) (wx : l.X.A w x = 1)
    (iu : i u = 1) (ux : l.X.A u x = 1) (im : i m = 1) (mx : l.X.A m x = 1) (wu : w ≠ u) (wm : w ≠ m) (um : u ≠ m)
    (nu : ¬ mixed l.X i K u) (nm : ¬ mixed l.X i K m) (au : ¬ EEZ l.X i K u) (am : ¬ EEZ l.X i K m) :
    ∃ v z y, Nor l.X i K v u ∧ tight l.X i K v ∧ Nor l.X i K z m ∧ tight l.X i K z ∧ v ≠ z ∧
      XC l.X i K y ∧ l.X.A v y = 1 ∧ l.X.A z y = 1 := by
  have C := M.isCore
  obtain ⟨a,b,tw,_,_,_,q⟩ := o.at_ wx
  obtain ⟨c,d,tu⟩ := first C.geo ux
  obtain ⟨c',d',tm⟩ := first C.geo mx
  obtain ⟨p,t⟩ := two C.geo (rev wx) (rev ux) wu
  have pm : p = m := by
    rcases t.casesOf (rev mx) with q|q|q
    · exact absurd q.symm wm
    · exact absurd q.symm um
    · exact q.symm
  subst pm
  have all : ∀ {s y}, i s = 1 → l.X.A s x = 1 → ¬ mixed l.X i K s → l.X.A s y = 1 → K y := by
    intro s y is sx no sy
    by_contra ky
    exact no ⟨is,⟨x,sx,kx⟩,⟨y,sy,ky⟩⟩
  have kc := all iu ux nu tu.xb; have kd := all iu ux nu tu.xc
  have kc' := all im mx nm tm.xb; have kd' := all im mx nm tm.xc
  exact M.toCrit.withC ⟨kx,zx⟩ t o.1 iu im tw (by omega) (by omega) tu tm kc kd kc' kd'
    (fun q => au ⟨iu,c,d,x,rotate tu,kc,kd,kx,q.1,q.2,zx⟩) (fun q => am ⟨im,c',d',x,rotate tm,kc',kd',kx,q.1,q.2,zx⟩)

end Smallest
end SubcubicPacking.Paper

/-! ### Axioms -/

/-- info: 'SubcubicPacking.Paper.adjacent_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SubcubicPacking.Paper.adjacent_a

/-- info: 'SubcubicPacking.Paper.adjacent_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SubcubicPacking.Paper.adjacent_b

/-- info: 'SubcubicPacking.Paper.adjacent_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SubcubicPacking.Paper.adjacent_c

/-- info: 'SubcubicPacking.Paper.zzz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SubcubicPacking.Paper.zzz
