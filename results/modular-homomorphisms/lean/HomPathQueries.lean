import HomSimpleQueries
import HomTree

namespace HomPathQueries
open SimpleGraph
universe u v w

variable {V : Type u} (G : SimpleGraph V)

/-- An adjacent finite vertex sequence determines its actual graph walk. -/
def chainWalk : (n : ℕ) → (f : Fin (n + 1) → V) →
    (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) →
    G.Walk (f 0) (f (Fin.last n))
  | 0, _f, _ => .nil
  | n + 1, f, h => (chainWalk n (fun i => f i.succ)
      (fun i => h i.succ)).cons (h 0)

@[simp] theorem chainWalk_length (n : ℕ) (f : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) :
    (chainWalk G n f h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainWalk, ih]

@[simp] theorem chainWalk_getVert (n : ℕ) (f : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) (i : Fin (n + 1)) :
    (chainWalk G n f h).getVert i.val = f i := by
  induction n with
  | zero => have hi : i = 0 := Fin.eq_zero i; subst i; rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => f j.succ) (fun j => h j.succ) j

/-- A walk is determined by its length and indexed vertices. -/
theorem walk_ext {a b : V} (p q : G.Walk a b) (hl : p.length = q.length)
    (hv : ∀ i : ℕ, p.getVert i = q.getVert i) : p = q := by
  induction p with
  | nil => cases q with
    | nil => rfl
    | cons h q => simp at hl
  | @cons a c b h p ih =>
    cases q with
    | nil => simp at hl
    | @cons _ d _ hq q =>
      have hcd : c = d := by simpa using hv 1
      subst d
      congr 1
      exact ih q (by simpa using hl) (fun i => hv (i + 1))

section Gadget
variable {L : Type v} {M : Type w}

abbrev Vertex (edges : Finset (L × M)) (n : ℕ) :=
  (L ⊕ M) ⊕ ((L ⊕ M) ⊕ (edges × Fin n))

def root (edges : Finset (L × M)) (n : ℕ) (r : L ⊕ M) : Vertex edges n := .inl r
def leaf (edges : Finset (L × M)) (n : ℕ) (r : L ⊕ M) : Vertex edges n := .inr (.inl r)
def inner (edges : Finset (L × M)) (n : ℕ) (e : edges) (i : Fin n) : Vertex edges n :=
  .inr (.inr (e, i))

def pathVertex (edges : Finset (L × M)) (n : ℕ) (e : edges)
    (i : Fin (n + 2)) : Vertex edges n :=
  if h0 : i.val = 0 then root edges n (.inl e.val.1)
  else if hn : i.val = n + 1 then root edges n (.inr e.val.2)
  else inner edges n e ⟨i.val - 1, by omega⟩

@[simp] theorem pathVertex_zero (edges : Finset (L × M)) (n : ℕ) (e : edges) :
    pathVertex edges n e 0 = root edges n (.inl e.val.1) := by simp [pathVertex]
@[simp] theorem pathVertex_last (edges : Finset (L × M)) (n : ℕ) (e : edges) :
    pathVertex edges n e (Fin.last (n + 1)) = root edges n (.inr e.val.2) := by
  simp [pathVertex]
@[simp] theorem pathVertex_inner (edges : Finset (L × M)) (n : ℕ) (e : edges) (i : Fin n) :
    pathVertex edges n e i.succ.castSucc = inner edges n e i := by
  have hi := i.isLt
  simp [pathVertex, Fin.ext_iff, show i.val ≠ n by omega]

def position (edges : Finset (L × M)) (n : ℕ) : Vertex edges n → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => n + 1
  | .inr (.inl _) => 0
  | .inr (.inr (_, i)) => i.val + 1

@[simp] theorem position_pathVertex (edges : Finset (L × M)) (n : ℕ) (e : edges)
    (i : Fin (n + 2)) : position edges n (pathVertex edges n e i) = i.val := by
  unfold pathVertex
  split_ifs with h0 hn <;> simp [position, root, inner] <;> omega

theorem pathVertex_injective (edges : Finset (L × M)) (n : ℕ) (e : edges) :
    Function.Injective (pathVertex edges n e) := by
  intro i j h
  apply Fin.ext
  simpa using congrArg (position edges n) h

def forward (edges : Finset (L × M)) (n : ℕ) (x y : Vertex edges n) : Prop :=
  (∃ r, x = root edges n r ∧ y = leaf edges n r) ∨
  (∃ e : edges, ∃ i : Fin (n + 1),
    x = pathVertex edges n e i.castSucc ∧ y = pathVertex edges n e i.succ)

def gadget (edges : Finset (L × M)) (n : ℕ) : SimpleGraph (Vertex edges n) where
  Adj x y := forward edges n x y ∨ forward edges n y x
  symm _ _ h := h.symm
  loopless x h := by
    rcases h with h | h <;> rcases h with ⟨r, h1, h2⟩ | ⟨e, i, h1, h2⟩
    · cases h1.symm.trans h2
    · have := pathVertex_injective edges n e (h1.symm.trans h2)
      have := congrArg Fin.val this
      simp at this
    · cases h1.symm.trans h2
    · have := pathVertex_injective edges n e (h1.symm.trans h2)
      have := congrArg Fin.val this
      simp at this

@[simp] theorem gadget_leaf_adj (edges : Finset (L × M)) (n : ℕ) (r : L ⊕ M) :
    (gadget edges n).Adj (root edges n r) (leaf edges n r) :=
  .inl (.inl ⟨r, rfl, rfl⟩)
@[simp] theorem gadget_path_adj (edges : Finset (L × M)) (n : ℕ) (e : edges) (i : Fin (n + 1)) :
    (gadget edges n).Adj (pathVertex edges n e i.castSucc) (pathVertex edges n e i.succ) :=
  .inl (.inr ⟨e, i, rfl, rfl⟩)

def pins (edges : Finset (L × M)) (n : ℕ) : Set (Vertex edges n) :=
  Set.range (leaf edges n)

def pin (edges : Finset (L × M)) (n : ℕ) (a d : V) : pins edges n → V
  | ⟨.inr (.inl (.inl _)), _⟩ => a
  | _ => d

abbrev Pinned (edges : Finset (L × M)) (n : ℕ) (a d : V) :=
  HomTransfer.SimpleQueryPinnedHom (gadget edges n) G (pin edges n a d)

/-- Every root, including an isolated root, retains its own pinned leaf. -/
def leftColor {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) (i : L) : G.neighborSet a :=
  ⟨f.val (root edges n (.inl i)), by
    have h := f.property.1 (gadget_leaf_adj edges n (.inl i))
    have hp := f.property.2 ⟨leaf edges n (.inl i), ⟨.inl i, rfl⟩⟩
    change f.val (leaf edges n (.inl i)) = a at hp
    rw [hp] at h
    exact h.symm⟩

def rightColor {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) (i : M) : G.neighborSet d :=
  ⟨f.val (root edges n (.inr i)), by
    have h := f.property.1 (gadget_leaf_adj edges n (.inr i))
    have hp := f.property.2 ⟨leaf edges n (.inr i), ⟨.inr i, rfl⟩⟩
    change f.val (leaf edges n (.inr i)) = d at hp
    rw [hp] at h
    exact h.symm⟩

def edgeWalk {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) (e : edges) :
    {p : G.Walk (leftColor G f e.val.1) (rightColor G f e.val.2) // p.length = n + 1} := by
  let w := chainWalk G (n + 1) (fun i => f.val (pathVertex edges n e i))
    (fun i => f.property.1 (gadget_path_adj edges n e i))
  exact ⟨w.copy (by simp [leftColor]) (by simp [rightColor]), by simp [w]⟩

@[simp] theorem edgeWalk_getVert {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) (e : edges) (i : Fin (n + 2)) :
    (edgeWalk G f e).val.getVert i.val = f.val (pathVertex edges n e i) := by
  simp [edgeWalk]

def toColorings {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) : HomTree.EdgeWalkColorings G (n + 1) a d edges :=
  ⟨leftColor G f, rightColor G f, edgeWalk G f⟩


def color {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (c : HomTree.EdgeWalkColorings G (n + 1) a d edges) : Vertex edges n → V
  | .inl (.inl i) => c.1 i
  | .inl (.inr j) => c.2.1 j
  | .inr (.inl (.inl _)) => a
  | .inr (.inl (.inr _)) => d
  | .inr (.inr (e, i)) => (c.2.2 e).val.getVert (i.val + 1)

@[simp] theorem color_pathVertex {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (c : HomTree.EdgeWalkColorings G (n + 1) a d edges) (e : edges) (i : Fin (n + 2)) :
    color G c (pathVertex edges n e i) = (c.2.2 e).val.getVert i.val := by
  unfold pathVertex
  split_ifs with h0 hn
  · simp [h0, root, color]
  · simp [hn, root, color, ← (c.2.2 e).property]
  · simp [inner, color, show i.val - 1 + 1 = i.val by omega]

def fromColorings {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (c : HomTree.EdgeWalkColorings G (n + 1) a d edges) : Pinned G edges n a d :=
  ⟨color G c, by
    constructor
    · intro x y h
      suffices hh : ∀ x y, forward edges n x y → G.Adj (color G c x) (color G c y) by
        rcases h with h | h
        · exact hh x y h
        · exact (hh y x h).symm
      intro x y h
      rcases h with ⟨r, rfl, rfl⟩ | ⟨e, i, rfl, rfl⟩
      · cases r with
        | inl i => exact (c.1 i).property.symm
        | inr j => exact (c.2.1 j).property.symm
      · rw [color_pathVertex, color_pathVertex]
        exact (c.2.2 e).val.adj_getVert_succ (by rw [(c.2.2 e).property]; exact i.isLt)
    · rintro ⟨x, r, rfl⟩
      cases r <;> rfl⟩

@[simp] theorem from_to {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (f : Pinned G edges n a d) : fromColorings G (toColorings G f) = f := by
  apply Subtype.ext
  funext x
  rcases x with r | r | ⟨e, i⟩
  · cases r <;> rfl
  · have hp := f.property.2 ⟨leaf edges n r, ⟨r, rfl⟩⟩
    cases r <;> exact hp.symm
  · change (edgeWalk G f e).val.getVert (i.val + 1) = f.val (inner edges n e i)
    simpa using edgeWalk_getVert G f e i.succ.castSucc

@[simp] theorem to_from {edges : Finset (L × M)} {n : ℕ} {a d : V}
    (c : HomTree.EdgeWalkColorings G (n + 1) a d edges) :
    toColorings G (fromColorings G c) = c := by
  rcases c with ⟨f, g, w⟩
  change (⟨f, g, fun e => edgeWalk G (fromColorings G ⟨f, g, w⟩) e⟩ :
    HomTree.EdgeWalkColorings G (n + 1) a d edges) = ⟨f, g, w⟩
  congr 2
  funext e
  apply Subtype.ext
  apply walk_ext G
  · simp [edgeWalk, (w e).property]
  · intro i
    by_cases hi : i < n + 2
    · have he := edgeWalk_getVert G (fromColorings G ⟨f, g, w⟩) e ⟨i, hi⟩
      exact he.trans (color_pathVertex G ⟨f, g, w⟩ e ⟨i, hi⟩)
    · rw [Walk.getVert_of_length_le _ (by simp [edgeWalk]; omega),
          Walk.getVert_of_length_le _ (by rw [(w e).property]; omega)]

/-- A legal simple pinned graph query, with no restriction on isolated roots. -/
def gadgetEquiv (edges : Finset (L × M)) (n : ℕ) (a d : V) :
    Pinned G edges n a d ≃ HomTree.EdgeWalkColorings G (n + 1) a d edges where
  toFun := toColorings G
  invFun := fromColorings G
  left_inv := from_to G
  right_inv := to_from G

def relationalEquiv (edges : Finset (L × M)) (n : ℕ) (a d : V) :
    HomTransfer.PinnedHom (HomTransfer.simpleGraphRelations (gadget edges n))
      (HomTransfer.simpleGraphRelations G) (pin edges n a d) ≃ Pinned G edges n a d where
  toFun f := ⟨f.1, HomTransfer.graphPreserves_iff.mp f.2.1, f.2.2⟩
  invFun f := ⟨f.1, HomTransfer.graphPreserves_iff.mpr f.2.1, f.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The actual simple relational graph query and abstract walk count coincide. -/
def relationalWalkEquiv (edges : Finset (L × M)) (n : ℕ) (a d : V) :
    HomTransfer.PinnedHom (HomTransfer.simpleGraphRelations (gadget edges n))
      (HomTransfer.simpleGraphRelations G) (pin edges n a d) ≃
      HomTree.EdgeWalkColorings G (n + 1) a d edges :=
  (relationalEquiv G edges n a d).trans (gadgetEquiv G edges n a d)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable [Fintype L] [Fintype M]

/-- Constant-length edge subdivision uses only linearly many vertices. -/
theorem vertex_card (edges : Finset (L × M)) (n : ℕ) :
    Fintype.card (Vertex edges n) =
      2 * (Fintype.card L + Fintype.card M) + edges.card * n := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  omega

/-- The pinned vertices are exactly one fresh leaf per input vertex. -/
noncomputable def leafEquiv (edges : Finset (L × M)) (n : ℕ) : (L ⊕ M) ≃ pins edges n :=
  Equiv.ofInjective (leaf edges n) (by intro x y h; simpa [leaf] using h)

theorem pin_card (edges : Finset (L × M)) (n : ℕ) :
    Nat.card (pins edges n) = Fintype.card L + Fintype.card M := by
  rw [← Nat.card_congr (leafEquiv edges n), Nat.card_eq_fintype_card, Fintype.card_sum]

/-- A concrete directed edge list. Repetitions, if any, have no semantic effect. -/
noncomputable def forwardEdges (edges : Finset (L × M)) (n : ℕ) :
    List (Vertex edges n × Vertex edges n) :=
  (Finset.univ : Finset (L ⊕ M)).toList.map (fun r => (root edges n r, leaf edges n r)) ++
  edges.attach.toList.flatMap (fun e =>
    (Finset.univ : Finset (Fin (n + 1))).toList.map
      (fun i => (pathVertex edges n e i.castSucc, pathVertex edges n e i.succ)))

noncomputable def edgeList (edges : Finset (L × M)) (n : ℕ) :
    List (Vertex edges n × Vertex edges n) :=
  forwardEdges edges n ++ (forwardEdges edges n).map Prod.swap

theorem mem_forwardEdges (edges : Finset (L × M)) (n : ℕ) (x y : Vertex edges n) :
    (x, y) ∈ forwardEdges edges n ↔ forward edges n x y := by
  simp only [forwardEdges, forward, List.mem_append, List.mem_map, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, Finset.mem_attach, true_and, exists_prop, Prod.mk.injEq]
  simp only [eq_comm]

theorem mem_edgeList (edges : Finset (L × M)) (n : ℕ) (x y : Vertex edges n) :
    (x, y) ∈ edgeList edges n ↔ (gadget edges n).Adj x y := by
  simp only [edgeList, List.mem_append, List.mem_map]
  rw [mem_forwardEdges]
  change _ ∨ _ ↔ forward edges n x y ∨ forward edges n y x
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨u, v⟩, h, he⟩
    cases he
    exact (mem_forwardEdges edges n _ _).mp h
  · intro h
    exact ⟨(y, x), (mem_forwardEdges edges n _ _).mpr h, rfl⟩

theorem forwardEdges_length (edges : Finset (L × M)) (n : ℕ) :
    (forwardEdges edges n).length =
      Fintype.card L + Fintype.card M + edges.card * (n + 1) := by
  simp [forwardEdges, List.length_flatMap, Finset.sum_const, Nat.mul_comm]

theorem edgeList_length (edges : Finset (L × M)) (n : ℕ) :
    (edgeList edges n).length =
      2 * (Fintype.card L + Fintype.card M + edges.card * (n + 1)) := by
  simp [edgeList, forwardEdges_length, Nat.two_mul]

variable [DecidableEq L] [DecidableEq M]

/-- The length-one path gadget gives both designated activity weights. -/
theorem relational_count_one (R : Type*) [CommRing R] (hG : G.IsAcyclic)
    {a d : V} (h : G.Adj a d) (edges : Finset (L × M)) :
    (Nat.card (HomTransfer.PinnedHom (HomTransfer.simpleGraphRelations (gadget edges 0))
      (HomTransfer.simpleGraphRelations G) (pin edges 0 a d)) : R) =
    HomTree.weightedBIS edges ((G.degree a : R) - 1) ((G.degree d : R) - 1) := by
  classical
  rw [Nat.card_congr (relationalWalkEquiv G edges 0 a d), Nat.card_eq_fintype_card]
  exact HomTree.card_edge_walk_colorings_one R hG h edges

/-- Longer target paths give the same legal query under the internal degree condition. -/
theorem relational_count_add_two (R : Type*) [CommRing R] (hG : G.IsAcyclic)
    {a b c d : V} (hL : G.Adj a b) (hR : G.Adj c d) (q : G.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (G.degree z : R) = 1) (edges : Finset (L × M)) :
    (Nat.card (HomTransfer.PinnedHom
      (HomTransfer.simpleGraphRelations (gadget edges (q.length + 1)))
      (HomTransfer.simpleGraphRelations G) (pin edges (q.length + 1) a d)) : R) =
    HomTree.weightedBIS edges ((G.degree a : R) - 1) ((G.degree d : R) - 1) := by
  classical
  rw [Nat.card_congr (relationalWalkEquiv G edges (q.length + 1) a d),
    Nat.card_eq_fintype_card]
  exact HomTree.card_edge_walk_colorings_add_two R hG hL hR q hp hdeg edges

end Gadget

#print axioms chainWalk_getVert
#print axioms gadget
#print axioms gadgetEquiv
#print axioms relationalWalkEquiv
#print axioms vertex_card
#print axioms pin_card
#print axioms mem_edgeList
#print axioms edgeList_length
#print axioms relational_count_one
#print axioms relational_count_add_two
end HomPathQueries
