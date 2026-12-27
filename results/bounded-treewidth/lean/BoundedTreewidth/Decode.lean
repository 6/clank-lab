import BoundedTreewidth.Basic

/-!
# The decoding lemma

A coloured graph `K` with an automorphism `σ` is split recursively. At each split a set `Y` of the
receiving part is described as a copy, along `σ`, of a set `X` of the donor part. We show that a
description determines the piece it describes up to isomorphism.
-/

namespace BTW

open scoped ENNReal

section geometry

variable {V : Type}

/-- The neighbours of `U` outside `U`. -/
def nbr (K : SimpleGraph V) (U : Set V) : Set V := {w | w ∉ U ∧ ∃ u ∈ U, K.Adj u w}

/-- A split of `U`: a separator `S` and parts without edges between them, two of which are chosen
as donor and receiver. (If there is only one part, add an empty receiver.) -/
structure Split (K : SimpleGraph V) (σ : K ≃g K) (U : Set V) (l : ℕ) where
  S : Set V
  S_sub : S ⊆ U
  P : Fin l → Set V
  P_sub : ∀ i, P i ⊆ U
  P_S : ∀ i, ∀ v ∈ P i, v ∉ S
  cover : ∀ u ∈ U, u ∉ S → ∃ i, u ∈ P i
  disj : ∀ i j v, v ∈ P i → v ∈ P j → i = j
  noEdge : ∀ i j u v, u ∈ P i → v ∈ P j → K.Adj u v → i = j
  don : Fin l
  rcv : Fin l
  ne : don ≠ rcv

namespace Split

variable {K : SimpleGraph V} {σ : K ≃g K} {U : Set V} {l : ℕ} (sp : Split K σ U l)

/-- `F = T ∪ S`, where `T` is the set of terminals of `U`. -/
def F : Set V := nbr K U ∪ sp.S
/-- The copied set, `Y = B₀ ∩ σ(A₀)`. -/
def Y : Set V := {v | v ∈ sp.P sp.rcv ∧ σ.symm v ∈ sp.P sp.don}
/-- `D = B₀ ∩ σ(F)`. -/
def D : Set V := {v | v ∈ sp.P sp.rcv ∧ σ.symm v ∈ sp.F}
/-- `E = A₀ ∩ σ⁻¹(F)`. -/
def E : Set V := {v | v ∈ sp.P sp.don ∧ σ v ∈ sp.F}
/-- `X = σ⁻¹(Y)`. -/
def X : Set V := {v | v ∈ sp.P sp.don ∧ σ v ∈ sp.P sp.rcv}
/-- The children: all parts, with `Y ∪ D` removed from the receiver. -/
def child (i : Fin l) : Set V := {v | v ∈ sp.P i ∧ v ∉ sp.Y ∧ v ∉ sp.D}

theorem part_nbr {i : Fin l} {u v : V} (hu : u ∈ sp.P i) (h : K.Adj u v) :
    v ∈ sp.P i ∨ v ∈ sp.F := by
  by_cases hv : v ∈ U
  · by_cases hS : v ∈ sp.S
    · exact .inr (.inr hS)
    · obtain ⟨j, hj⟩ := sp.cover v hv hS
      exact .inl (sp.noEdge i j u v hu hj h ▸ hj)
  · exact .inr (.inl ⟨hv, u, sp.P_sub i hu, h⟩)

theorem part_not_F {i : Fin l} {v : V} (hv : v ∈ sp.P i) : v ∉ sp.F := by
  rintro (h | h)
  · exact h.1 (sp.P_sub i hv)
  · exact sp.P_S i v hv h

theorem F_disj_Y {v : V} (hv : v ∈ sp.Y) : v ∉ sp.F := sp.part_not_F hv.1

theorem D_disj_Y {v : V} (hv : v ∈ sp.Y) : v ∉ sp.D := fun h => sp.part_not_F hv.2 h.2

theorem mem_X_iff {v : V} : v ∈ sp.X ↔ σ v ∈ sp.Y := by simp [X, Y, and_comm]

/-- Neighbours of `X`: a neighbour is in `X`, or it is in `E ∪ F` and its image is in `F ∪ D`. -/
theorem X_nbr {x w : V} (hx : x ∈ sp.X) (h : K.Adj x w) :
    w ∈ sp.X ∨ ((w ∈ sp.E ∨ w ∈ sp.F) ∧ (σ w ∈ sp.F ∨ σ w ∈ sp.D)) := by
  have h' : K.Adj (σ x) (σ w) := σ.map_adj_iff.2 h
  have hσ := sp.part_nbr hx.2 h'
  rcases sp.part_nbr hx.1 h with hw | hw
  · rcases hσ with h1 | h1
    · exact .inl ⟨hw, h1⟩
    · exact .inr ⟨.inl ⟨hw, h1⟩, .inl h1⟩
  · refine .inr ⟨.inr hw, ?_⟩
    rcases hσ with h1 | h1
    · exact .inr ⟨h1, by simpa using hw⟩
    · exact .inl h1

/-- `X` is a union of components of the donor minus `E`. -/
theorem X_closed {x w : V} (hx : x ∈ sp.X) (h : K.Adj x w) (hw : w ∈ sp.P sp.don)
    (hE : w ∉ sp.E) : w ∈ sp.X := by
  rcases sp.X_nbr hx h with h1 | ⟨h1 | h1, -⟩
  · exact h1
  · exact (hE h1).elim
  · exact (sp.part_not_F hw h1).elim

/-- All neighbours of `Y` outside `Y` are in `F ∪ D`. -/
theorem Y_nbr {y z : V} (hy : y ∈ sp.Y) (h : K.Adj y z) : z ∈ sp.Y ∨ z ∈ sp.F ∨ z ∈ sp.D := by
  have hx : σ.symm y ∈ sp.X := sp.mem_X_iff.2 (by simpa using hy)
  rcases sp.X_nbr hx (σ.symm.map_adj_iff.2 h) with h1 | ⟨-, h1⟩
  · exact .inl (by simpa using sp.mem_X_iff.1 h1)
  · exact .inr (by simpa using h1)

/-- All terminals of a child are in `F ∪ D`. -/
theorem child_nbr {i : Fin l} {w : V} (hw : w ∈ nbr K (sp.child i)) : w ∈ sp.F ∨ w ∈ sp.D := by
  obtain ⟨hw, u, hu, h⟩ := hw
  rcases sp.part_nbr hu.1 h with h1 | h1
  · by_contra hcon
    push Not at hcon
    refine hw ⟨h1, fun hY => ?_, hcon.2⟩
    rcases sp.Y_nbr hY h.symm with h2 | h2 | h2
    · exact hu.2.1 h2
    · exact sp.part_not_F hu.1 h2
    · exact hu.2.2 h2
  · exact .inl h1

theorem S_or_D_sub {v : V} (h : v ∈ sp.S ∨ v ∈ sp.D) : v ∈ U :=
  h.elim (fun h => sp.S_sub h) fun h => sp.P_sub _ h.1

end Split

end geometry

/-! ### Gluing -/

/-- The local data of a split: names `Fin m` for the vertices of `S ∪ D`, with their colours, the
edges among them and to the terminals `Fin q`; for each child the names of its terminals; and a
partial map, given by `σ`, from the names `Fin w` of `E ∪ F` to the names of `F ∪ D`. -/
structure Local (C : Type) (q l : ℕ) where
  m : ℕ
  col : Fin m → C
  G : SimpleGraph (Fin m)
  att : Fin m → Fin q → Prop
  k : Fin l → ℕ
  nm : ∀ i, Fin (k i) → Fin q ⊕ Fin m
  w : ℕ
  tb : Fin w → Option (Fin q ⊕ Fin m)

/-- The interior after gluing: stored vertices, the children, and the new copy. -/
abbrev GlueV (m l : ℕ) (Us : Fin l → Type) (X : Type) : Type := Fin m ⊕ ((Σ i, Us i) ⊕ X)

variable {C : Type}

/-- Glue the children along the names of their terminals and add a copy `x`, whose edges to its
own terminals are transported by the table. -/
def glue {q l : ℕ} (d : Local C q l) {Us : Fin l → Type} {X : Type}
    (p : ∀ i, Piece C (Us i) (Fin (d.k i))) (x : Piece C X (Fin d.w)) :
    Piece C (GlueV d.m l Us X) (Fin q) where
  G :=
    { Adj := fun
        | .inl a, .inl b => d.G.Adj a b
        | .inl a, .inr (.inl u) => ∃ z, d.nm u.1 z = .inr a ∧ (p u.1).att u.2 z
        | .inl a, .inr (.inr y) => ∃ z, d.tb z = some (.inr a) ∧ x.att y z
        | .inr (.inl u), .inl a => ∃ z, d.nm u.1 z = .inr a ∧ (p u.1).att u.2 z
        | .inr (.inl u), .inr (.inl v) => ∃ h : u.1 = v.1, (p v.1).G.Adj (h ▸ u.2) v.2
        | .inr (.inl _), .inr (.inr _) => False
        | .inr (.inr y), .inl a => ∃ z, d.tb z = some (.inr a) ∧ x.att y z
        | .inr (.inr _), .inr (.inl _) => False
        | .inr (.inr y), .inr (.inr y') => x.G.Adj y y'
      symm := ⟨by
        rintro (a | ⟨i, u⟩ | y) (b | ⟨j, v⟩ | y') h
        · exact d.G.symm.symm _ _ h
        · exact h
        · exact h
        · exact h
        · obtain ⟨h1, h2⟩ := h
          simp only at h1
          subst h1
          exact ⟨rfl, (p i).G.symm.symm _ _ h2⟩
        · exact h
        · exact h
        · exact h
        · exact x.G.symm.symm _ _ h⟩
      loopless := ⟨by
        rintro (a | ⟨i, u⟩ | y) h
        · exact d.G.loopless.irrefl _ h
        · obtain ⟨h1, h2⟩ := h
          exact (p i).G.loopless.irrefl _ h2
        · exact x.G.loopless.irrefl _ h⟩ }
  att := fun
    | .inl a, t => d.att a t
    | .inr (.inl u), t => ∃ z, d.nm u.1 z = .inl t ∧ (p u.1).att u.2 z
    | .inr (.inr y), t => ∃ z, d.tb z = some (.inl t) ∧ x.att y z
  col := fun
    | .inl a => d.col a
    | .inr (.inl u) => (p u.1).col u.2
    | .inr (.inr y) => x.col y

/-- Isomorphic children and copies give isomorphic results. -/
theorem glue_congr {q l : ℕ} (d : Local C q l) {Us Us' : Fin l → Type} {X X' : Type}
    {p : ∀ i, Piece C (Us i) (Fin (d.k i))} {p' : ∀ i, Piece C (Us' i) (Fin (d.k i))}
    {x : Piece C X (Fin d.w)} {x' : Piece C X' (Fin d.w)}
    (hp : ∀ i, Nonempty (Piece.Iso (p i) (p' i))) (hx : Nonempty (Piece.Iso x x')) :
    Nonempty (Piece.Iso (glue d p x) (glue d p' x')) := by
  let f := fun i => (hp i).some
  obtain ⟨g⟩ := hx
  refine ⟨⟨(Equiv.refl _).sumCongr ((Equiv.sigmaCongrRight fun i => (f i).e).sumCongr g.e),
    ?_, ?_, ?_⟩⟩
  · rintro (a | ⟨i, u⟩ | y) (b | ⟨j, v⟩ | y')
    · exact Iff.rfl
    · exact exists_congr fun z => and_congr_right fun _ => (f j).att v z
    · exact exists_congr fun z => and_congr_right fun _ => g.att y' z
    · exact exists_congr fun z => and_congr_right fun _ => (f i).att u z
    · constructor
      · rintro ⟨h1, h2⟩
        simp only at h1
        subst h1
        exact ⟨rfl, ((f i).adj _ _).1 h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : i = j := h1
        subst h1'
        exact ⟨rfl, ((f i).adj _ _).2 h2⟩
    · exact Iff.rfl
    · exact exists_congr fun z => and_congr_right fun _ => g.att y z
    · exact Iff.rfl
    · exact g.adj y y'
  · rintro (a | ⟨i, u⟩ | y) t
    · exact Iff.rfl
    · exact exists_congr fun z => and_congr_right fun _ => (f i).att u z
    · exact exists_congr fun z => and_congr_right fun _ => g.att y z
  · rintro (a | ⟨i, u⟩ | y)
    · rfl
    · exact (f i).col u
    · exact g.col y

/-! ### One split -/

section onestep

variable {V : Type}

/-- The piece of `K` on `U`, with terminals named by `t`. -/
def pieceOn (K : SimpleGraph V) (col : V → C) (U : Set V) {τ : Type} (t : τ → V) :
    Piece C U τ where
  G := K.induce U
  att := fun u x => K.Adj u (t x)
  col := fun u => col u

/-- The local data `d` records the split `sp`, with names `s` for `S ∪ D`, `tc` for the terminals
of the children, and `e` for `E ∪ F`. -/
structure Records {K : SimpleGraph V} {σ : K ≃g K} {U : Set V} {q l : ℕ} (col : V → C)
    (t : Fin q → V) (sp : Split K σ U l) (d : Local C q l) (s : Fin d.m → V)
    (tc : ∀ i, Fin (d.k i) → V) (e : Fin d.w → V) : Prop where
  s_inj : Function.Injective s
  s_range : ∀ v, v ∈ Set.range s ↔ v ∈ sp.S ∨ v ∈ sp.D
  col_eq : ∀ a, d.col a = col (s a)
  adj_iff : ∀ a b, d.G.Adj a b ↔ K.Adj (s a) (s b)
  att_iff : ∀ a x, d.att a x ↔ K.Adj (s a) (t x)
  tc_range : ∀ i v, v ∈ Set.range (tc i) ↔ v ∈ nbr K (sp.child i)
  nm_eq : ∀ i z, Sum.elim t s (d.nm i z) = tc i z
  e_range : ∀ v, v ∈ Set.range e ↔ v ∈ sp.E ∨ v ∈ sp.F
  tb_iff : ∀ z y, d.tb z = some y ↔ σ (e z) = Sum.elim t s y

variable {K : SimpleGraph V} {σ : K ≃g K} {U : Set V} {q l : ℕ} {col : V → C}
  {t : Fin q → V} {sp : Split K σ U l} {d : Local C q l} {s : Fin d.m → V}
  {tc : ∀ i, Fin (d.k i) → V} {e : Fin d.w → V}

/-- The vertex of `U` that an element of the glued interior stands for. -/
def place (σ : K ≃g K) (sp : Split K σ U l) (s : Fin d.m → V) :
    GlueV d.m l (fun i => sp.child i) sp.X → V
  | .inl a => s a
  | .inr (.inl u) => u.2
  | .inr (.inr x) => σ x

theorem place_bij (h : Records col t sp d s tc e) :
    Set.BijOn (place (d := d) σ sp s) Set.univ U := by
  have hs : ∀ a, s a ∈ sp.S ∨ s a ∈ sp.D := fun a => (h.s_range _).1 ⟨a, rfl⟩
  have hsc : ∀ a i, s a ∉ sp.child i := fun a i hc =>
    (hs a).elim (fun h1 => sp.P_S i _ hc.1 h1) fun h1 => hc.2.2 h1
  have hsY : ∀ a, s a ∉ sp.Y := fun a hc =>
    (hs a).elim (fun h1 => sp.P_S _ _ hc.1 h1) fun h1 => sp.D_disj_Y hc h1
  have hX : ∀ x : sp.X, σ x ∈ sp.Y := fun x => sp.mem_X_iff.1 x.2
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | u | x) -
    · exact sp.S_or_D_sub (hs a)
    · exact sp.P_sub _ u.2.2.1
    · exact sp.P_sub _ x.2.2
  · rintro (a | ⟨i, u⟩ | x) - (b | ⟨j, v⟩ | y) - hxy
    · exact congrArg _ (h.s_inj hxy)
    · exact (hsc a j (by change s a = _ at hxy; rw [hxy]; exact v.2)).elim
    · exact (hsY a (by change s a = _ at hxy; rw [hxy]; exact hX y)).elim
    · exact (hsc b i (by change _ = s b at hxy; rw [← hxy]; exact u.2)).elim
    · change (u : V) = v at hxy
      have hij : i = j := sp.disj i j u u.2.1 (hxy ▸ v.2.1)
      subst hij
      rw [Subtype.ext hxy]
    · exact (u.2.2.1 (by change (u : V) = _ at hxy; rw [hxy]; exact hX y)).elim
    · exact (hsY b (by change _ = s b at hxy; rw [← hxy]; exact hX x)).elim
    · exact (v.2.2.1 (by change _ = (v : V) at hxy; rw [← hxy]; exact hX x)).elim
    · rw [Subtype.ext (σ.injective hxy)]
  · intro u hu
    by_cases hS : u ∈ sp.S ∨ u ∈ sp.D
    · obtain ⟨a, rfl⟩ := (h.s_range u).2 hS
      exact ⟨.inl a, trivial, rfl⟩
    · push Not at hS
      by_cases hY : u ∈ sp.Y
      · refine ⟨.inr (.inr ⟨σ.symm u, sp.mem_X_iff.2 (by simpa using hY)⟩), trivial, ?_⟩
        exact σ.apply_symm_apply u
      · obtain ⟨i, hi⟩ := sp.cover u hu hS.1
        exact ⟨.inr (.inl ⟨i, u, hi, hY, hS.2⟩), trivial, rfl⟩

/-- **Decoding, one step.** The piece on `U` is isomorphic to the result of gluing the pieces on
the children and a copy of the piece on `X` according to the local data. -/
theorem split_glue (hσ : ∀ v, col (σ v) = col v) (ht : Function.Injective t)
    (htr : ∀ v, v ∈ Set.range t ↔ v ∈ nbr K U) (h : Records col t sp d s tc e) :
    Nonempty (Piece.Iso (glue d (fun i => pieceOn K col (sp.child i) (tc i))
      (pieceOn K col sp.X e)) (pieceOn K col U t)) := by
  have hs : ∀ a, s a ∈ sp.S ∨ s a ∈ sp.D := fun a => (h.s_range _).1 ⟨a, rfl⟩
  have hinj : Function.Injective (Sum.elim t s) := by
    refine Function.Injective.sumElim ht h.s_inj fun x a hxa => ?_
    exact ((htr _).1 ⟨x, rfl⟩).1 (hxa ▸ sp.S_or_D_sub (hs a))
  -- a named vertex adjacent to a vertex of a child is a terminal of the child
  have hchild : ∀ i (u : sp.child i) y, (∃ z, d.nm i z = y ∧ K.Adj u (tc i z)) ↔
      K.Adj u (Sum.elim t s y) := by
    intro i u y
    constructor
    · rintro ⟨z, rfl, h2⟩
      rwa [h.nm_eq]
    · intro hadj
      have hn : Sum.elim t s y ∉ sp.child i := by
        rcases y with x | a
        · exact fun hc => ((htr _).1 ⟨x, rfl⟩).1 (sp.P_sub i hc.1)
        · exact fun hc => (hs a).elim (fun h1 => sp.P_S i _ hc.1 h1) fun h1 => hc.2.2 h1
      obtain ⟨z, hz⟩ := (h.tc_range i _).2 ⟨hn, u, u.2, hadj⟩
      exact ⟨z, hinj (by rw [h.nm_eq, hz]), by rwa [hz]⟩
  -- a named vertex adjacent to the copy is the image of a vertex in `E ∪ F`
  have hcopy : ∀ (x : sp.X) y, (∃ z, d.tb z = some y ∧ K.Adj x (e z)) ↔
      K.Adj (σ x) (Sum.elim t s y) := by
    intro x y
    constructor
    · rintro ⟨z, h1, h2⟩
      rw [← (h.tb_iff z y).1 h1]
      exact σ.map_adj_iff.2 h2
    · intro hadj
      have hadj' : K.Adj x (σ.symm (Sum.elim t s y)) := by
        rw [← σ.map_adj_iff]; simpa using hadj
      have hn : σ.symm (Sum.elim t s y) ∉ sp.X := by
        rw [sp.mem_X_iff, RelIso.apply_symm_apply]
        rcases y with x | a
        · exact fun hc => ((htr _).1 ⟨x, rfl⟩).1 (sp.P_sub _ hc.1)
        · exact fun hc => (hs a).elim (fun h1 => sp.P_S _ _ hc.1 h1) fun h1 => sp.D_disj_Y hc h1
      rcases sp.X_nbr x.2 hadj' with h1 | ⟨h1, -⟩
      · exact (hn h1).elim
      · obtain ⟨z, hz⟩ := (h.e_range _).2 h1
        exact ⟨z, (h.tb_iff z y).2 (by rw [hz]; simp), by rwa [hz]⟩
  have hb := place_bij h
  let g : GlueV d.m l (fun i => sp.child i) sp.X → U := fun x => ⟨place σ sp s x, hb.1 trivial⟩
  have hg : Function.Bijective g :=
    ⟨fun x y hxy => hb.2.1 trivial trivial (congrArg Subtype.val hxy), fun ⟨u, hu⟩ => by
      obtain ⟨x, -, hx⟩ := hb.2.2 hu
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨⟨Equiv.ofBijective g hg, ?_, ?_, ?_⟩⟩
  · rintro (a | ⟨i, u⟩ | x) (b | ⟨j, v⟩ | y)
    · exact h.adj_iff a b
    · exact (hchild j v (.inr a)).trans (K.adj_comm _ _)
    · exact (hcopy y (.inr a)).trans (K.adj_comm _ _)
    · exact hchild i u (.inr b)
    · constructor
      · rintro ⟨h1, h2⟩
        have h1' : i = j := h1
        subst h1'
        exact h2
      · intro h2
        have h2' : K.Adj (u : V) (v : V) := h2
        have hij := sp.noEdge i j u v u.2.1 v.2.1 h2'
        subst hij
        exact ⟨rfl, h2'⟩
    · refine ⟨fun h => h.elim, fun h2 => ?_⟩
      have h2' : K.Adj (σ y) (u : V) := K.symm.symm _ _ h2
      rcases sp.Y_nbr (sp.mem_X_iff.1 y.2) h2' with h3 | h3 | h3
      exacts [u.2.2.1 h3, sp.part_not_F u.2.1 h3, u.2.2.2 h3]
    · exact hcopy x (.inr b)
    · refine ⟨fun h => h.elim, fun h2 => ?_⟩
      have h2' : K.Adj (σ x) (v : V) := h2
      rcases sp.Y_nbr (sp.mem_X_iff.1 x.2) h2' with h3 | h3 | h3
      exacts [v.2.2.1 h3, sp.part_not_F v.2.1 h3, v.2.2.2 h3]
    · exact σ.map_adj_iff.symm
  · rintro (a | ⟨i, u⟩ | x) y
    · exact h.att_iff a y
    · exact hchild i u (.inl y)
    · exact hcopy x (.inl y)
  · rintro (a | ⟨i, u⟩ | x)
    · exact h.col_eq a
    · rfl
    · exact (hσ x).symm

end onestep

/-! ### Descriptions -/

/-- A description of a piece with terminals `Fin q`: the piece itself, or the local data of a
split, descriptions of the children, and the isomorphism type of `X` relative to `E ∪ F`. -/
inductive Desc (C : Type) : ℕ → Type
  | leaf {q : ℕ} (n : ℕ) (p : Piece C (Fin n) (Fin q)) : Desc C q
  | node {q l : ℕ} (d : Local C q l) (ch : ∀ i, Desc C (d.k i)) (n : ℕ)
      (x : Piece C (Fin n) (Fin d.w)) : Desc C q

/-- The piece that a description determines. -/
def Desc.decode : {q : ℕ} → Desc C q → Σ U : Type, Piece C U (Fin q)
  | _, .leaf n p => ⟨Fin n, p⟩
  | _, .node d ch _ x => ⟨_, glue d (fun i => (ch i).decode.2) x⟩

/-- `Describes K col σ δ U t`: the description `δ` arises from the piece of `K` on `U`, whose
terminals are named by `t`, by recursive splitting along `σ`. -/
inductive Describes {V : Type} (K : SimpleGraph V) (col : V → C) (σ : K ≃g K) :
    {q : ℕ} → Desc C q → (U : Set V) → (Fin q → V) → Prop
  | leaf {q n : ℕ} {p : Piece C (Fin n) (Fin q)} {U : Set V} {t : Fin q → V}
      (h : Nonempty (Piece.Iso (pieceOn K col U t) p)) : Describes K col σ (.leaf n p) U t
  | node {q l n : ℕ} {d : Local C q l} {ch : ∀ i, Desc C (d.k i)}
      {x : Piece C (Fin n) (Fin d.w)} {U : Set V} {t : Fin q → V} (sp : Split K σ U l)
      (s : Fin d.m → V) (tc : ∀ i, Fin (d.k i) → V) (e : Fin d.w → V)
      (ht : Function.Injective t) (htr : ∀ v, v ∈ Set.range t ↔ v ∈ nbr K U)
      (h : Records col t sp d s tc e) (hch : ∀ i, Describes K col σ (ch i) (sp.child i) (tc i))
      (hx : Nonempty (Piece.Iso (pieceOn K col sp.X e) x)) :
      Describes K col σ (.node d ch n x) U t

/-- **Decoding lemma.** A piece is isomorphic, fixing its terminals, to the piece decoded from any
of its descriptions. -/
theorem Describes.decode {V : Type} {K : SimpleGraph V} {col : V → C} {σ : K ≃g K}
    (hσ : ∀ v, col (σ v) = col v) {q : ℕ} {δ : Desc C q} {U : Set V} {t : Fin q → V}
    (h : Describes K col σ δ U t) :
    Nonempty (Piece.Iso (pieceOn K col U t) δ.decode.2) := by
  induction h with
  | leaf h => exact h
  | node sp s tc e ht htr h _ hx ih =>
    obtain ⟨i⟩ := split_glue hσ ht htr h
    obtain ⟨j⟩ := glue_congr _ ih hx
    exact ⟨i.symm.trans j⟩

/-- A description determines the piece: two pieces with a common description, possibly in
different graphs and along different automorphisms, are isomorphic by an isomorphism that fixes
the named terminals and preserves colours. -/
theorem decode_unique {V V' : Type} {K : SimpleGraph V} {K' : SimpleGraph V'} {col : V → C}
    {col' : V' → C} {σ : K ≃g K} {σ' : K' ≃g K'} (hσ : ∀ v, col (σ v) = col v)
    (hσ' : ∀ v, col' (σ' v) = col' v) {q : ℕ} {δ : Desc C q} {U : Set V} {U' : Set V'}
    {t : Fin q → V} {t' : Fin q → V'} (h : Describes K col σ δ U t)
    (h' : Describes K' col' σ' δ U' t') :
    Nonempty (Piece.Iso (pieceOn K col U t) (pieceOn K' col' U' t')) := by
  obtain ⟨i⟩ := h.decode hσ
  obtain ⟨j⟩ := h'.decode hσ'
  exact ⟨i.trans j.symm⟩

/-! ### Weights -/

/-- The weight of a description: every stored vertex, every leaf and every copy pays once. -/
noncomputable def Desc.wt {𝒢 : GClass} (r : ℝ≥0∞) : {q : ℕ} → Desc (Col 𝒢) q → ℝ≥0∞
  | _, .leaf _ p => p.wt r
  | _, .node d ch _ x => (∏ a, r ^ (d.col a).size) * ((∏ i, (ch i).wt r) * x.wt r)

/-- The weight of a piece is the weight of each of its descriptions. -/
theorem Describes.wt {𝒢 : GClass} {V : Type} [Fintype V] {K : SimpleGraph V} {col : V → Col 𝒢}
    {σ : K ≃g K} (hσ : ∀ v, col (σ v) = col v) (r : ℝ≥0∞) {q : ℕ} {δ : Desc (Col 𝒢) q}
    {U : Set V} {t : Fin q → V} (h : Describes K col σ δ U t) (inst : Fintype U) :
    (pieceOn K col U t).wt r = δ.wt r := by
  classical
  induction h with
  | leaf h => exact h.some.wt_eq r
  | node sp s tc e ht htr h _ hx ih =>
    obtain ⟨i⟩ := split_glue hσ ht htr h
    rw [← i.wt_eq r]
    simp only [Desc.wt, ← hx.some.wt_eq r, ← fun i => ih i inferInstance]
    simp only [Piece.wt, Fintype.prod_sum_type, Fintype.prod_sigma]
    rfl

/-! ### Weights of colours in general -/

/-- The product of the weights `w c` of the colours `c` of the interior. -/
noncomputable def Piece.prod {C U τ : Type} [Fintype U] (w : C → ℝ≥0∞) (p : Piece C U τ) : ℝ≥0∞ :=
  ∏ u, w (p.col u)

/-- The same product for a description: the colours on the named vertices, the children and the
copied vertices. -/
noncomputable def Desc.prod {C : Type} (w : C → ℝ≥0∞) : {q : ℕ} → Desc C q → ℝ≥0∞
  | _, .leaf _ p => p.prod w
  | _, .node d ch _ x => (∏ a, w (d.col a)) * ((∏ i, (ch i).prod w) * x.prod w)

theorem Piece.Iso.prod_eq {C U U' τ : Type} [Fintype U] [Fintype U'] (w : C → ℝ≥0∞)
    {p : Piece C U τ} {p' : Piece C U' τ} (i : Piece.Iso p p') : p.prod w = p'.prod w :=
  Fintype.prod_equiv i.e _ _ fun u => by rw [i.col]

theorem Describes.prod_eq {C V : Type} [Fintype V] {K : SimpleGraph V} {col : V → C}
    {σ : K ≃g K} (hσ : ∀ v, col (σ v) = col v) (w : C → ℝ≥0∞) {q : ℕ} {δ : Desc C q}
    {U : Set V} {t : Fin q → V} (h : Describes K col σ δ U t) (inst : Fintype U) :
    (pieceOn K col U t).prod w = δ.prod w := by
  classical
  induction h with
  | leaf h => exact h.some.prod_eq w
  | node sp s tc e ht htr h _ hx ih =>
    obtain ⟨i⟩ := split_glue hσ ht htr h
    rw [← i.prod_eq w]
    simp only [Desc.prod, ← hx.some.prod_eq w, ← fun i => ih i inferInstance]
    simp only [Piece.prod, Fintype.prod_sum_type, Fintype.prod_sigma]
    rfl

end BTW
