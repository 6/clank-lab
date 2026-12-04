import HomPathBISBridge
import Mathlib.Logic.Equiv.Fin.Basic

namespace HomHardness.BipartiteInput.PathEncoding
open HomTransfer HomPathQueries

abbrev Base (g : BipartiteInput) := Fin g.left ⊕ Fin g.right
abbrev N (g : BipartiteInput) := (g.left + g.right) + (g.left + g.right)
abbrev GV (g : BipartiteInput) := HomPathQueries.Vertex g.edgeSet 0

def erase (g : BipartiteInput) : GV g ≃ Base g ⊕ Base g where
  toFun
    | .inl r => .inl r
    | .inr (.inl r) => .inr r
    | .inr (.inr (_, i)) => Fin.elim0 i
  invFun
    | .inl r => .inl r
    | .inr r => .inr (.inl r)
  left_inv := by
    intro x
    cases x with
    | inl r => rfl
    | inr z =>
      cases z with
      | inl r => rfl
      | inr z => exact Fin.elim0 z.2
  right_inv := by rintro (r|r) <;> rfl

/-- Four explicit blocks: left roots, right roots, left leaves, right leaves. -/
def code (g : BipartiteInput) : GV g ≃ Fin (N g) :=
  (erase g).trans ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)

def bases (g : BipartiteInput) : List (Base g) :=
  (List.ofFn fun i : Fin g.left => Sum.inl i) ++
  (List.ofFn fun j : Fin g.right => Sum.inr j)

def positions (g : BipartiteInput) : List (Fin g.left × Fin g.right) :=
  (List.ofFn fun i : Fin g.left => List.ofFn fun j : Fin g.right => (i,j)).flatten

def active (g : BipartiteInput) := (positions g).filter (fun e => g.edge e.1 e.2)

def forwardRows (g : BipartiteInput) : List (GV g × GV g) :=
  (bases g).map (fun r => (root g.edgeSet 0 r, leaf g.edgeSet 0 r)) ++
  (active g).map (fun e => (root g.edgeSet 0 (.inl e.1), root g.edgeSet 0 (.inr e.2)))

def typedRows (g : BipartiteInput) : List (GV g × GV g) :=
  forwardRows g ++ (forwardRows g).map Prod.swap

/-- A completely computable ordered edge table on explicit finite indices. -/
def rows (g : BipartiteInput) : List (Fin (N g) × Fin (N g)) :=
  (typedRows g).map (fun e => (code g e.1, code g e.2))

def pins {h : ℕ} (g : BipartiteInput) (a d : Fin h) : List (Fin (N g) × Fin h) :=
  (bases g).map (fun r => (code g (leaf g.edgeSet 0 r), Sum.elim (fun _ => a) (fun _ => d) r))

@[simp] theorem mem_bases (g : BipartiteInput) (r : Base g) : r ∈ bases g := by
  cases r <;> simp [bases]

@[simp] theorem mem_positions (g : BipartiteInput) (e : Fin g.left × Fin g.right) :
    e ∈ positions g := by simp [positions]

@[simp] theorem mem_active (g : BipartiteInput) (e : Fin g.left × Fin g.right) :
    e ∈ active g ↔ g.edge e.1 e.2 = true := by simp [active]

theorem mem_forwardRows (g : BipartiteInput) (x y : GV g) :
    (x,y) ∈ forwardRows g ↔ forward g.edgeSet 0 x y := by
  simp only [forwardRows, List.mem_append, List.mem_map]
  simp [forward, pathVertex, edgeSet, root, active]
  aesop

theorem mem_typedRows (g : BipartiteInput) (x y : GV g) :
    (x,y) ∈ typedRows g ↔ (gadget g.edgeSet 0).Adj x y := by
  simp only [typedRows, List.mem_append, List.mem_map]
  rw [mem_forwardRows]
  constructor
  · rintro (h | ⟨⟨u,v⟩,h,he⟩)
    · exact Or.inl h
    · cases he
      exact Or.inr ((mem_forwardRows g _ _).mp h)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨(y,x),(mem_forwardRows g _ _).mpr h,rfl⟩

theorem mem_rows (g : BipartiteInput) (x y : Fin (N g)) :
    (x,y) ∈ rows g ↔ (gadget g.edgeSet 0).Adj ((code g).symm x) ((code g).symm y) := by
  simp only [rows,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,h,he⟩
    cases he
    simpa using (mem_typedRows g u v).mp h
  · intro h
    exact ⟨((code g).symm x,(code g).symm y), (mem_typedRows g _ _).mpr h, by simp⟩

/-- The finite edge table is an actual legal simple graph, including empty blocks. -/
theorem rows_loopless (g : BipartiteInput) (x : Fin (N g)) : (x,x) ∉ rows g := by
  intro h
  exact (gadget g.edgeSet 0).loopless _ ((mem_rows g x x).mp h)

theorem rows_symmetric (g : BipartiteInput) (x y : Fin (N g)) :
    (x,y) ∈ rows g ↔ (y,x) ∈ rows g := by
  rw [mem_rows, mem_rows]
  exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩

def Valid {h : ℕ} (g : BipartiteInput) (H : SimpleGraph (Fin h)) (a d : Fin h)
    (f : Fin (N g) → Fin h) : Prop :=
  (∀ e ∈ rows g, H.Adj (f e.1) (f e.2)) ∧
  (∀ e ∈ pins g a d, f e.1 = e.2)

abbrev Colorings {h : ℕ} (g : BipartiteInput) (H : SimpleGraph (Fin h)) (a d : Fin h) :=
  {f : Fin (N g) → Fin h // Valid g H a d f}

theorem pinRows_iff {h : ℕ} (g : BipartiteInput) (a d : Fin h)
    (f : Fin (N g) → Fin h) :
    (∀ e ∈ pins g a d, f e.1 = e.2) ↔
      ∀ r : Base g, f (code g (leaf g.edgeSet 0 r)) = Sum.elim (fun _ => a) (fun _ => d) r := by
  constructor
  · intro h r
    exact h _ (List.mem_map.mpr ⟨r,mem_bases g r,rfl⟩)
  · intro h e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact h r

/-- Every function counted by the encoded row/pin tables is exactly an actual
pinned homomorphism of the previously certified path gadget. -/
def coloringEquiv {h : ℕ} (g : BipartiteInput) (H : SimpleGraph (Fin h)) (a d : Fin h) :
    Colorings g H a d ≃ PinnedHom (simpleGraphRelations (gadget g.edgeSet 0))
      (simpleGraphRelations H) (pin g.edgeSet 0 a d) where
  toFun f := ⟨f.1 ∘ code g,
    graphPreserves_iff.mpr (by
      intro x y hxy
      apply f.2.1 (code g x,code g y)
      exact (mem_rows g _ _).mpr (by simpa using hxy)), by
      rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := hx
      cases r with
      | inl i => exact (pinRows_iff g a d f.1).mp f.2.2 (.inl i)
      | inr j => exact (pinRows_iff g a d f.1).mp f.2.2 (.inr j)⟩
  invFun f := ⟨f.1 ∘ (code g).symm, by
    constructor
    · intro e he
      exact graphPreserves_iff.mp f.2.1 ((mem_rows g _ _).mp he)
    · apply (pinRows_iff g a d _).mpr
      intro r
      have hh := f.2.2 ⟨leaf g.edgeSet 0 r,⟨r,rfl⟩⟩
      cases r <;> simpa [Function.comp_def, pin, leaf] using hh⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

/-- The encoded answer is the exact designated weighted-BIS value, with every
isolated vertex still present as a root with its own pinned leaf. -/
theorem answer_eq_weightedBIS {h : ℕ} (g : BipartiteInput) (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic) {a d : Fin h} (had : H.Adj a d) :
    Nat.card (Colorings g H a d) % p =
      weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g := by
  rw [Nat.card_congr (coloringEquiv g H a d)]
  exact pathQuery_one_value p hH had g

theorem positions_length (g : BipartiteInput) : (positions g).length = g.left*g.right := by
  simp [positions,List.length_flatten,Function.comp_def]

theorem bases_length (g : BipartiteInput) : (bases g).length = g.left+g.right := by
  simp [bases]

theorem active_length_le (g : BipartiteInput) : (active g).length ≤ g.left*g.right := by
  exact (List.length_filter_le _ _).trans_eq (positions_length g)

theorem rows_length (g : BipartiteInput) :
    (rows g).length = 2*((g.left+g.right)+(active g).length) := by
  simp [rows,typedRows,forwardRows,bases_length]
  omega

theorem rows_length_le (g : BipartiteInput) :
    (rows g).length ≤ 2*((g.left+g.right)+g.left*g.right) := by
  rw [rows_length]
  have := active_length_le g
  omega

theorem pins_length {h : ℕ} (g : BipartiteInput) (a d : Fin h) :
    (pins g a d).length = g.left+g.right := by simp [pins,bases_length]

/-- Explicit unary serialization of the finite edge and pin tables. -/
def word {h : ℕ} (g : BipartiteInput) (a d : Fin h) : Word :=
  unary (N g) ++ unary (rows g).length ++
    (rows g).flatMap (fun e => unary e.1.val ++ unary e.2.val) ++
    unary (pins g a d).length ++
    (pins g a d).flatMap (fun e => unary e.1.val ++ unary e.2.val)

private theorem flatMap_length_le {A B : Type} (xs : List A) (f : A → List B) (k : ℕ)
    (hk : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add (hk x (by simp))
      (ih (fun y hy => hk y (by simp [hy])))

theorem word_length_table_bound {h : ℕ} (g : BipartiteInput) (a d : Fin h) :
    (word g a d).length ≤
      (N g+1) + ((rows g).length+1) + (rows g).length*(2*N g+2) +
      ((pins g a d).length+1) + (pins g a d).length*(N g+h+2) := by
  have he := flatMap_length_le (rows g)
    (fun e => unary e.1.val ++ unary e.2.val) (2*N g+2) (by
      intro e he
      have h1 := e.1.isLt
      have h2 := e.2.isLt
      simp only [unary,List.length_append,List.length_replicate,List.length_singleton]
      omega)
  have hp := flatMap_length_le (pins g a d)
    (fun e => unary e.1.val ++ unary e.2.val) (N g+h+2) (by
      intro e he
      have h1 := e.1.isLt
      have h2 := e.2.isLt
      simp only [unary,List.length_append,List.length_replicate,List.length_singleton]
      omega)
  have hu (n : ℕ) : (unary n).length = n + 1 := by simp [unary]
  simp only [word,List.length_append,hu]
  omega

theorem input_length (g : BipartiteInput) :
    g.encode.length = g.left+g.right+g.left*g.right+2 := by
  simp [BipartiteInput.encode,unary,List.length_flatten,Function.comp_def]
  omega

/-- Unary edge/pin serialization has quadratic output length in the published
explicit bipartite input size. h is fixed by the target graph. -/
theorem polynomial_word_length {h : ℕ} (g : BipartiteInput) (a d : Fin h) :
    (word g a d).length ≤ (h+24)*(1+g.encode.length)^2 := by
  have hw := word_length_table_bound g a d
  have hr := rows_length_le g
  rw [pins_length] at hw
  let s := 1+g.encode.length
  have hs : g.left+g.right ≤ s := by dsimp [s]; rw [input_length]; omega
  have hn : N g ≤ 2*s := by dsimp [N]; omega
  have hm : (rows g).length ≤ 2*s := by
    dsimp [s]
    rw [input_length]
    omega
  have he := Nat.mul_le_mul hm (show 2*N g+2 ≤ 4*s+2 by omega)
  have hp := Nat.mul_le_mul hs (show N g+h+2 ≤ 2*s+h+2 by omega)
  change (word g a d).length ≤ (h+24)*s^2
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hss : s ≤ s * s := by nlinarith
  have hh := Nat.mul_le_mul_left h hss
  nlinarith

/-- A sparse presentation can repeat positions; its declared sides retain all
isolates, and the Boolean matrix records membership rather than multiplicity. -/
def ofPositions (l r : ℕ) (es : List (Fin l × Fin r)) : BipartiteInput :=
  ⟨l,r,fun i j => decide ((i,j) ∈ es)⟩

theorem ofPositions_repeat (l r : ℕ) (es : List (Fin l × Fin r)) :
    ofPositions l r (es++es) = ofPositions l r es := by
  unfold ofPositions
  congr 1
  funext i j
  simp

theorem repeated_positions_word {h l r : ℕ} (es : List (Fin l × Fin r)) (a d : Fin h) :
    word (ofPositions l r (es++es)) a d = word (ofPositions l r es) a d :=
  congrArg (fun g => word g a d) (ofPositions_repeat l r es)

#print axioms code
#print axioms rows
#print axioms pins
#print axioms coloringEquiv
#print axioms answer_eq_weightedBIS
#print axioms polynomial_word_length
#print axioms repeated_positions_word

end HomHardness.BipartiteInput.PathEncoding
