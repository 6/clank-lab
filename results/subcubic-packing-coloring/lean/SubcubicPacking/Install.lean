-- Gluing the coloring of a 4-cycle to the outside.
import SubcubicPacking.Petersen

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

inductive Corner | x | z | y | w deriving DecidableEq
def side : Corner → Bool
  | .x | .z => true
  | .y | .w => false
def slot {α : Type} (x z y w : α) : Corner → α
  | .x => x | .z => z | .y => y | .w => w
def attach (G : Graph V) (u : Corner → V) : V ⊕ Corner → V ⊕ Corner → Prop
  | .inl a, .inl b => G.E a b
  | .inl a, .inr i => a = u i
  | .inr i, .inl a => a = u i
  | .inr i, .inr j => side i ≠ side j

structure Local (G : Graph V) (u : Corner → V) (c : V → B) (r : Corner → B) : Prop where
  ext : G.Good c
  atom : ∀ i, At1 (r i)
  rim : ∀ i j, side i ≠ side j → r i ≠ r j
  spoke : ∀ i, r i ≠ c (u i)
  diff : ∀ i j, i ≠ j → Apart (r i) (r j)
  near : ∀ i j, i = j ∨ side i ≠ side j → Apart (r i) (c (u j))
  next : ∀ i t, G.E (u i) t → Apart (r i) (c t)

theorem fromFit (g : G.Good c) (h : G.Fits c x y w p) :
    At1 p ∧ p ≠ c x ∧ Apart p (c x) ∧ Apart p (c y) ∧ Apart p (c w) ∧
    ∀ t, G.E x t → Apart p (c t) := by
  have i : At1 p ∧ p ≠ c x ∧ Apart p (c x) ∧ Apart p (c y) ∧ Apart p (c w) ∧
      Apart p (G.N c x) := by unfold Fits L at h; bits
  exact ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,fun _ e => sep i.2.2.2.2.2 (mem e)⟩
theorem diffOf {a b : B} (i : At1 a) (j : At1 b) (d : a ≠ b) : Apart a b := by bits
theorem comm {a b : B} (i : Apart a b) : Apart b a := by bits

theorem install (h : G.Win x z y w) :
    ∃ c r, G.Local (slot x z y w) c r := by
  obtain ⟨f,a,b,d,e,g,ha,hb,hd,he,ab,de,ad,ae,bd,be⟩ := h
  obtain ⟨aa,ax,ax',ay,aw,na⟩ := fromFit g ha
  obtain ⟨bb,bz,bz',by',bw,nb⟩ := fromFit g hb
  obtain ⟨dd,dy,dy',dx,dz,nd⟩ := fromFit g hd
  obtain ⟨ee,ew,ew',ex,ez,ne⟩ := fromFit g he
  refine ⟨f,slot a b d e,g,?_,?_,?_,?_,?_,?_⟩
  · intro i; cases i <;> simp only [slot] <;> assumption
  · intro i j; cases i <;> cases j <;> simp [slot,side] <;> grind
  · intro i; cases i <;> simp only [slot] <;> assumption
  · have ba := comm ab
    have ed := comm de
    intro i j
    cases i <;> cases j <;> simp [slot] <;>
      first | assumption | apply diffOf <;> first | assumption | exact Ne.symm (by assumption)
  · intro i j; cases i <;> cases j <;> simp [slot,side] <;> assumption
  · intro i; cases i <;> simp only [slot] <;> assumption

def joined (c : V → B) (r : Corner → B) : V ⊕ Corner → B := Sum.elim c r
variable {u : Corner → V} {r : Corner → B}
theorem Local.edge (h : G.Local u c r) {i j} (e : G.attach u i j) :
    joined c r i ≠ joined c r j := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact h.ext.edge e
    | inr j => change a = u j at e; subst a; exact (h.spoke j).symm
  | inr i =>
    cases j with
    | inl b => change b = u i at e; subst b; exact h.spoke i
    | inr j => exact h.rim i j e

theorem Local.path (h : G.Local u c r) {i j k} (n : i ≠ k)
    (e : G.attach u i j) (l : G.attach u j k) :
    Apart (joined c r i) (joined c r k) := by
  cases i <;> cases j <;> cases k <;> simp only [attach,joined,Sum.elim_inl,Sum.elim_inr,
    ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact h.ext.near n (.inr ⟨_,e,l⟩)
  · subst_vars; exact comm (h.next _ _ (G.sym e))
  · exact (n (e.trans l.symm)).elim
  · subst_vars; exact comm (h.near _ _ (.inr (Ne.symm l)))
  · subst_vars; exact h.next _ _ l
  · exact h.diff _ _ n
  · subst_vars; exact h.near _ _ (.inr e)
  · exact h.diff _ _ n

open Omitted in
theorem realize (p : B) (h : At1 p) : ∃ n : Fin 6, encode n.val = p := by
  have f : p = 0 ∨ p = encode 1 ∨ p = encode 2 ∨ p = encode 3 ∨ p = encode 4 ∨ p = encode 5 := by
    simp [same,encode,nil_a,nil_b,nil_c,nil_d,nil_e,At1] at *
    tiny
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by change encode 0 = 0; simp [same,encode,nil_a,nil_b,nil_c,nil_d,nil_e]⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩

theorem empty (p : B) (h : Apart p p) : p = 0 := by bits

def Packing {A : Type} (E : A → A → Prop) (f : A → Fin 6) :=
  (∀ i j, E i j → f i ≠ f j) ∧
  (∀ i j k, i ≠ k → E i j → E j k → f i = f k → f i = 0)

theorem Local.packing (h : G.Local u c r) :
    ∃ f, Packing (G.attach u) f := by
  have all : ∀ i, ∃ n : Fin 6, Omitted.encode n.val = joined c r i := by
    intro i
    apply realize
    cases i with
    | inl a => exact h.ext.atom a
    | inr b => exact h.atom b
  let f := fun i => (all i).choose
  have eq : ∀ i, Omitted.encode (f i).val = joined c r i := fun i => (all i).choose_spec
  refine ⟨f,?_,?_⟩
  · intro i j e ij
    apply h.edge e
    rw [← eq,← eq,ij]
  intro i j k n e l ik
  have a := h.path n e l
  rw [← eq,← eq,← ik] at a
  have b := empty _ a
  have z : Omitted.encode 0 = 0 := by
    simp [same,Omitted.encode,nil_a,nil_b,nil_c,nil_d,nil_e]
  apply Fin.ext
  exact Omitted.inj _ 0 (by omega) (by decide) (b.trans z.symm)

-- x,z,y,w stand for positions 0,2,1,3. G is the exterior, F the
-- augmented exterior without the exceptional Petersen edges.
theorem squareExtension {F : Graph V}
    (s : G.Geometry x z y w) (sub : ∀ {u v}, G.E u v → F.E u v)
    (h : G.Joined F c x z) (k : G.Joined F c y w) (g : F.Good c) :
    ∃ f, Packing (G.attach (slot x z y w)) f := by
  obtain ⟨_,_,l⟩ := install (square s sub h k g)
  exact l.packing
