import Boundary

/- Lift and oneBand are the second-route lead’s definitions and proof. -/
namespace Triad

/-- The algebra of solutions, restricted to an inclusion-minimal
    subalgebra surjecting onto the labels. -/
structure Lift (S L : Type) where
  sym : Nat → Type
  op : {n : Nat} → sym n → (Fin n → S) → S
  label : S → L
  onto : ∀ l, ∃ s, label s = l
  minimal : ∀ U : S → Prop,
    (∀ {n} (f : sym n) (a : Fin n → S), (∀ i, U (a i)) → U (op f a)) →
    (∀ l, ∃ s, U s ∧ label s = l) → ∀ s, U s

variable {S L V : Type} (A : Lift S L)

/-- Two different end lines suffice to fill the band.
    E and F are coset equivalence on the corresponding labels. -/
theorem oneBand (U : S → Prop)
    (closed : ∀ {n} (f : A.sym n) (a : Fin n → S), (∀ i, U (a i)) → U (A.op f a))
    (seed : ∃ s, U s) (E F : L → L → Prop)
    (span : ∀ l k, ∃ j, E l j ∧ F j k)
    (left : ∀ s, U s → ∀ j, E (A.label s) j → ∃ t, U t ∧ A.label t = j)
    (right : ∀ s, U s → ∀ k, F (A.label s) k → ∃ t, U t ∧ A.label t = k) :
    ∀ s, U s := by
  apply A.minimal U closed
  obtain ⟨s, hs⟩ := seed
  intro k
  obtain ⟨j, hj, hk⟩ := span (A.label s) k
  obtain ⟨t, ht, r⟩ := left s hs j hj
  exact right t ht k (by rw [r]; exact hk)

variable {h : Int} {G : Graph V}

namespace Graph

theorem Walk.chain {x y z : V} (a : Nonempty (G.Walk h x y)) (b : Nonempty (G.Walk h y z)) :
    Nonempty (G.Walk h x z) := by
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := b
  obtain ⟨w,_⟩ := u.append v (fun _ => True) (by simp) (by simp)
  exact ⟨w⟩

theorem Walk.rev {x y : V} (a : Nonempty (G.Walk h x y)) : Nonempty (G.Walk h y x) := by
  obtain ⟨w⟩ := a
  exact ⟨w.reverse⟩

/-- Take the entire band component of the first vertex. -/
def component (pos : 0 < h) {x y : V} (w : G.Walk h x y) (t : Through w.t) : G.Band h where
  pos := pos
  mem z := Nonempty (G.Walk h x z)
  low := ⟨x,Walk.chain ⟨w⟩ ⟨w.reverse⟩,by
    unfold Bottom
    have e := w.level 0 (Nat.zero_le _)
    rw [w.start] at e
    exact e.trans t.1⟩
  high := ⟨y,⟨w⟩,by
    unfold Top
    have e := w.level _ (Nat.le_refl _)
    rw [w.finish] at e
    exact e.trans t.2⟩
  connected _ _ a b := Walk.chain (Walk.rev a) b
  whole _ _ a := ⟨fun b => Walk.chain b a,fun b => Walk.chain b (Walk.rev a)⟩

end Graph

/-- A family following one signed path. The initial levels may differ.
The ambient height function can be translated to put one minimum at zero. -/
structure Track (G : Graph V) (c : Trace h) (S : Type) where
  v : S → Nat → V
  offset : S → Int
  shifted : ∀ s i, i ≤ c.n → G.z (v s i) = c.z i + offset s
  adj : ∀ s i, i < c.n → G.Adj (v s i) (v s (i+1))

namespace Track
variable {c : Trace h} (W : Track G c S)

def piece (s : S) (aligned : W.offset s = 0) (i : Nat) (hi : i ≤ c.n) :
    G.Walk h (W.v s 0) (W.v s i) where
  t := ⟨i,c.z,fun k hk => c.bounds k (by omega),fun k hk => c.step k (by omega)⟩
  v := W.v s
  start := rfl
  finish := rfl
  level k hk := by
    change k ≤ i at hk
    change _ = c.z k
    rw [W.shifted s k (by omega),aligned,Int.add_zero]
  adj k hk := W.adj s k (Nat.lt_of_lt_of_le hk hi)

theorem between (s : S) (aligned : W.offset s = 0)
    (i j : Nat) (hi : i ≤ c.n) (hj : j ≤ c.n) : Nonempty (G.Walk h (W.v s i) (W.v s j)) :=
  Graph.Walk.chain ⟨(W.piece s aligned i hi).reverse⟩ ⟨W.piece s aligned j hj⟩

theorem componentExists (pos : 0 < h) (s : S) (aligned : W.offset s = 0)
    (lo hi : Nat) (l : lo ≤ c.n) (u : hi ≤ c.n) (bottom : c.z lo = 0) (top : c.z hi = h) :
    ∃ K : G.Band h, K.Side (W.v s lo) := by
  obtain ⟨w⟩ := W.between s aligned lo hi l u
  have x : G.Bottom (W.v s lo) := by unfold Graph.Bottom; rw [W.shifted s lo l,bottom,aligned]; rfl
  have y : G.Top h (W.v s hi) := by unfold Graph.Top; rw [W.shifted s hi u,top,aligned,Int.add_zero]
  exact ⟨Graph.component pos w (w.through x y),Graph.Walk.chain ⟨w⟩ ⟨w.reverse⟩,x⟩

/-- A fixed endpoint pins the offset and the component, even if the
chosen minimum lies strictly between the two ends. -/
theorem share (K : G.Band h) (lo : Nat) (l : lo ≤ c.n) (bottom : c.z lo = 0)
    (s t : S) (hs : K.Side (W.v s lo)) (i : Nat) (hi : i ≤ c.n) (eq : W.v s i = W.v t i) :
    K.Side (W.v t lo) := by
  have e := W.shifted s lo l
  have zero := hs.2
  unfold Graph.Bottom at zero
  have f := W.shifted s i hi
  rw [eq,W.shifted t i hi] at f
  have a : W.offset s = 0 := by omega
  have b : W.offset t = 0 := by omega
  have path := W.between s a lo i l hi
  rw [eq] at path
  have walk := Graph.Walk.chain path (W.between t b i lo hi l)
  exact ⟨(K.whole _ _ walk).mp hs.1,by unfold Graph.Bottom; rw [W.shifted t lo l]; omega⟩

/-- Hypotheses on the labels are exactly the two end-fiber moves and
their spanning property. No assumption of synchronized offsets or common
component is made for the other members of the lift. -/
theorem commonBand (pos : 0 < h) (lo hi : Nat) (l : lo ≤ c.n) (u : hi ≤ c.n)
    (bottom : c.z lo = 0) (top : c.z hi = h)
    (seed : ∃ s, W.offset s = 0)
    (pointwise : ∀ {n} (f : A.sym n), ∃ P : G.Poly n, ∀ a,
      W.v (A.op f a) lo = P.f (fun i => W.v (a i) lo))
    (E F : L → L → Prop) (span : ∀ x y, ∃ z, E x z ∧ F z y)
    (left : ∀ s j, E (A.label s) j → ∃ t, W.v s 0 = W.v t 0 ∧ A.label t = j)
    (right : ∀ s j, F (A.label s) j → ∃ t, W.v s c.n = W.v t c.n ∧ A.label t = j) :
    ∃ K : G.Band h, ∀ s, W.offset s = 0 ∧ ∀ i, i ≤ c.n → K.mem (W.v s i) := by
  obtain ⟨s₀,hs⟩ := seed
  obtain ⟨K,base⟩ := W.componentExists pos s₀ hs lo hi l u bottom top
  have all : ∀ s, K.Side (W.v s lo) := by
    refine oneBand A (fun s => K.Side (W.v s lo)) ?_ ⟨s₀,base⟩ E F span ?_ ?_
    · intro n f a ha
      obtain ⟨P,w⟩ := pointwise f
      rw [w]
      exact K.closed P _ ha
    · intro s ok j e
      obtain ⟨t,eq,lab⟩ := left s j e
      exact ⟨t,W.share K lo l bottom s t ok 0 (Nat.zero_le _) eq,lab⟩
    · intro s ok j e
      obtain ⟨t,eq,lab⟩ := right s j e
      exact ⟨t,W.share K lo l bottom s t ok c.n (Nat.le_refl _) eq,lab⟩
  refine ⟨K,fun s => ?_⟩
  obtain ⟨mem,zero⟩ := all s
  unfold Graph.Bottom at zero
  have e := W.shifted s lo l
  have a : W.offset s = 0 := by omega
  exact ⟨a,fun i hi' => (K.whole _ _ (W.between s a lo i l hi')).mp mem⟩

#print axioms commonBand
end Track
end Triad
