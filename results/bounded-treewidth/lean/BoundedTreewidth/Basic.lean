import Mathlib

/-!
# Pieces of decorated blocks: definitions

A *piece* is a finite coloured graph on its interior `U`, together with adjacencies from `U`
to a set `τ` of named terminals. Edges between terminals are not part of a piece.
Colours are isomorphism classes of rooted connected graphs in a fixed graph class.
-/

namespace BTW

open scoped ENNReal

/-- `G` has a tree decomposition whose bags have at most `t + 1` vertices. -/
def WidthLE {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset V),
    T.IsTree ∧
    (∀ v, ∃ i, v ∈ bag i) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Preconnected) ∧
    (∀ i, (bag i).card ≤ t + 1)

/-- A block: at least two vertices, connected, and no cut vertex. -/
def IsBlock {V : Type} (K : SimpleGraph V) : Prop :=
  Nontrivial V ∧ K.Connected ∧ ∀ w : V, (K.induce {w}ᶜ).Preconnected

/-- Attach to every vertex `a` of `J` the graph `c a`, identifying its vertex `0` with `a`. -/
inductive AttachAdj {A : Type} (J : SimpleGraph A) (s : A → ℕ)
    (c : ∀ a, SimpleGraph (Fin (s a + 1))) :
    (Σ a, Fin (s a + 1)) → (Σ a, Fin (s a + 1)) → Prop
  | color {a : A} {i j : Fin (s a + 1)} (h : (c a).Adj i j) : AttachAdj J s c ⟨a, i⟩ ⟨a, j⟩
  | base {a b : A} (h : J.Adj a b) : AttachAdj J s c ⟨a, 0⟩ ⟨b, 0⟩

def attach {A : Type} (J : SimpleGraph A) (s : A → ℕ) (c : ∀ a, SimpleGraph (Fin (s a + 1))) :
    SimpleGraph (Σ a, Fin (s a + 1)) where
  Adj := AttachAdj J s c
  symm := ⟨by
    rintro _ _ (h | h)
    · exact .color h.symm
    · exact .base h.symm⟩
  loopless := ⟨by
    intro x h
    generalize hy : x = y at h
    cases h with
    | color h => cases hy; exact (c _).loopless.irrefl _ h
    | base h => cases hy; exact J.loopless.irrefl _ h⟩

/-- A class of finite graphs closed under (not necessarily induced) subgraphs, which includes
isomorphism, and under attaching members at vertices. -/
structure GClass where
  mem : ∀ {V : Type} [Finite V], SimpleGraph V → Prop
  of_embed : ∀ {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V ↪ W), (∀ a b, G.Adj a b → H.Adj (f a) (f b)) → mem H → mem G
  attach_mem : ∀ {A : Type} [Finite A] (J : SimpleGraph A) (s : A → ℕ)
    (c : ∀ a, SimpleGraph (Fin (s a + 1))), mem J → (∀ a, mem (c a)) → mem (attach J s c)

variable (𝒢 : GClass)

/-- A connected graph of the class rooted at the vertex `0`. -/
structure RG where
  n : ℕ
  G : SimpleGraph (Fin (n + 1))
  conn : G.Connected
  mem : 𝒢.mem G

instance RG.setoid : Setoid (RG 𝒢) where
  r x y := ∃ φ : x.G ≃g y.G, φ 0 = 0
  iseqv :=
    { refl := fun _ => ⟨SimpleGraph.Iso.refl, rfl⟩
      symm := fun ⟨φ, h⟩ => ⟨φ.symm, by rw [← h]; exact φ.symm_apply_apply 0⟩
      trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, by
        change ψ (φ 0) = 0; rw [h, h']⟩ }

/-- Colours: rooted connected graphs of the class up to isomorphism. -/
def Col : Type := Quotient (RG.setoid 𝒢)

variable {𝒢}

/-- The number of vertices of a colour. -/
def Col.size : Col 𝒢 → ℕ :=
  Quotient.lift (fun x => x.n + 1) (by
    rintro x y ⟨φ, -⟩
    simpa using Fintype.card_congr φ.toEquiv)

theorem Col.size_out (c : Col 𝒢) : (Quotient.out c).n + 1 = c.size := by
  conv_rhs => rw [← Quotient.out_eq c]
  rfl

/-- A piece with interior `U` and terminals named by `τ`. -/
structure Piece (C U τ : Type) where
  G : SimpleGraph U
  att : U → τ → Prop
  col : U → C

namespace Piece

variable {C U U' U'' τ : Type}

/-- Isomorphisms fix every terminal and preserve colours. -/
structure Iso (p : Piece C U τ) (p' : Piece C U' τ) where
  e : U ≃ U'
  adj : ∀ u v, p.G.Adj u v ↔ p'.G.Adj (e u) (e v)
  att : ∀ u x, p.att u x ↔ p'.att (e u) x
  col : ∀ u, p.col u = p'.col (e u)

def Iso.refl (p : Piece C U τ) : Iso p p := ⟨Equiv.refl _, by simp, by simp, by simp⟩
def Iso.symm {p : Piece C U τ} {p' : Piece C U' τ} (i : Iso p p') : Iso p' p :=
  ⟨i.e.symm, by simp [i.adj], by simp [i.att], by simp [i.col]⟩
def Iso.trans {p : Piece C U τ} {p' : Piece C U' τ} {p'' : Piece C U'' τ}
    (i : Iso p p') (j : Iso p' p'') : Iso p p'' :=
  ⟨i.e.trans j.e, by simp [i.adj, j.adj], by simp [i.att, j.att], by simp [i.col, j.col]⟩

instance setoid : Setoid (Piece C U τ) where
  r p p' := Nonempty (Iso p p')
  iseqv := ⟨fun p => ⟨.refl p⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- The graph of a piece on interior and terminals. -/
def graph (p : Piece C U τ) : SimpleGraph (U ⊕ τ) where
  Adj
    | .inl u, .inl v => p.G.Adj u v
    | .inl u, .inr x => p.att u x
    | .inr x, .inl u => p.att u x
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | x) (v | y) h <;> first | exact p.G.symm.symm _ _ h | exact h⟩
  loopless := ⟨by rintro (u | x) h; exacts [p.G.loopless.irrefl _ h, h]⟩

/-- `p` is a piece of some block of the class: there is a block `K` of the class and distinct
vertices of `K` for the interior and the terminals such that `p` records exactly the edges of `K`
with an end in the interior, and every neighbour of the interior is in it or is a terminal. -/
def Real (𝒢 : GClass) (p : Piece C U τ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (K : SimpleGraph V) (f : U ⊕ τ ↪ V), 𝒢.mem K ∧ IsBlock K ∧
    (∀ u v, p.G.Adj u v ↔ K.Adj (f (.inl u)) (f (.inl v))) ∧
    (∀ u x, p.att u x ↔ K.Adj (f (.inl u)) (f (.inr x))) ∧
    (∀ u w, K.Adj (f (.inl u)) w → w ∈ Set.range f)

/-- The weight of a piece: the product of `r ^ size` over the colours of the interior. -/
noncomputable def wt [Fintype U] (r : ℝ≥0∞) (p : Piece (Col 𝒢) U τ) : ℝ≥0∞ :=
  ∏ u, r ^ (p.col u).size

theorem Iso.wt_eq [Fintype U] [Fintype U'] (r : ℝ≥0∞) {p : Piece (Col 𝒢) U τ}
    {p' : Piece (Col 𝒢) U' τ} (i : Iso p p') : p.wt r = p'.wt r := by
  unfold wt
  exact Fintype.prod_equiv i.e _ _ (fun u => by rw [i.col])

end Piece

/-- Isomorphism classes of pieces with `N` interior vertices and `q` terminals. -/
def PCl (𝒢 : GClass) (N q : ℕ) : Type :=
  Quotient (Piece.setoid (C := Col 𝒢) (U := Fin N) (τ := Fin q))

noncomputable def PCl.wt {N q : ℕ} (r : ℝ≥0∞) : PCl 𝒢 N q → ℝ≥0∞ :=
  Quotient.lift (fun p => p.wt r) (fun _ _ ⟨i⟩ => i.wt_eq r)

/-- The classes that come from blocks of the class. -/
def PCl.Real {N q : ℕ} (c : PCl 𝒢 N q) : Prop :=
  ∃ p : Piece (Col 𝒢) (Fin N) (Fin q), (Quotient.mk _ p : PCl 𝒢 N q) = c ∧ p.Real 𝒢

/-- Graphs of the class on `n` vertices up to isomorphism. -/
instance GClass.setoid (𝒢 : GClass) (n : ℕ) :
    Setoid {G : SimpleGraph (Fin n) // 𝒢.mem G} where
  r x y := Nonempty (x.1 ≃g y.1)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

def GCl (𝒢 : GClass) (n : ℕ) : Type := Quotient (𝒢.setoid n)

end BTW
