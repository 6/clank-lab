import HomPathEncoding
import Mathlib.Data.List.NodupEquivFin
import HomRelCode

namespace HomHardness.BipartiteInput.GeneralPathEncoding
open HomTransfer HomPathQueries
abbrev Base (g : BipartiteInput) := PathEncoding.Base g
def edges (g : BipartiteInput) := (PathEncoding.active g).dedup
@[simp] theorem mem_edges (g : BipartiteInput) (e : Fin g.left × Fin g.right) :
    e ∈ edges g ↔ g.edge e.1 e.2 = true := by simp [edges]

def edgeEquiv (g : BipartiteInput) : Fin (edges g).length ≃ g.edgeSet :=
  (List.Nodup.getEquiv (edges g) (List.nodup_dedup _)).trans
  { toFun := fun e => ⟨e.1, by
      have he := (mem_edges g e.1).mp e.2
      simpa only [edgeSet,Finset.mem_filter,Finset.mem_univ,true_and] using he⟩
    invFun := fun e => ⟨e.1, (mem_edges g e.1).mpr (by
      simpa only [edgeSet,Finset.mem_filter,Finset.mem_univ,true_and] using e.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

abbrev GV (g : BipartiteInput) (n : ℕ) := HomPathQueries.Vertex g.edgeSet n
abbrev N (g : BipartiteInput) (n : ℕ) := (g.left+g.right)+((g.left+g.right)+(edges g).length*n)
def code (g : BipartiteInput) (n : ℕ) : GV g n ≃ Fin (N g n) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr finSumFinEquiv
      ((Equiv.prodCongr (edgeEquiv g).symm (Equiv.refl (Fin n))).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def pathRows (g : BipartiteInput) (n : ℕ) : List (GV g n × GV g n) :=
  (List.ofFn fun e : Fin (edges g).length => List.ofFn fun i : Fin (n+1) =>
    (pathVertex g.edgeSet n (edgeEquiv g e) i.castSucc,
     pathVertex g.edgeSet n (edgeEquiv g e) i.succ)).flatten

def forwardRows (g : BipartiteInput) (n : ℕ) : List (GV g n × GV g n) :=
  (PathEncoding.bases g).map (fun r => (root g.edgeSet n r,leaf g.edgeSet n r)) ++ pathRows g n

def typedRows (g : BipartiteInput) (n : ℕ) := forwardRows g n ++ (forwardRows g n).map Prod.swap

def rows (g : BipartiteInput) (n : ℕ) :=
  (typedRows g n).map (fun e => (code g n e.1,code g n e.2))

def pins {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) :=
  (PathEncoding.bases g).map (fun r =>
    (code g n (leaf g.edgeSet n r),Sum.elim (fun _ => a) (fun _ => d) r))

theorem mem_pathRows (g : BipartiteInput) (n : ℕ) (x y : GV g n) :
    (x,y) ∈ pathRows g n ↔ ∃ e : g.edgeSet, ∃ i : Fin (n+1),
      x = pathVertex g.edgeSet n e i.castSucc ∧ y = pathVertex g.edgeSet n e i.succ := by
  simp only [pathRows,List.mem_flatten]
  constructor
  · rintro ⟨l,hl,hxy⟩
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hxy
    cases he
    exact ⟨edgeEquiv g e,i,rfl,rfl⟩
  · rintro ⟨e,i,rfl,rfl⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨(edgeEquiv g).symm e,rfl⟩,?_⟩
    exact List.mem_ofFn.mpr ⟨i,by simp⟩

theorem mem_forwardRows (g : BipartiteInput) (n : ℕ) (x y : GV g n) :
    (x,y) ∈ forwardRows g n ↔ forward g.edgeSet n x y := by
  simp only [forwardRows,List.mem_append,List.mem_map,mem_pathRows,forward]
  constructor
  · rintro (⟨r,_,he⟩|he)
    · cases he; exact Or.inl ⟨r,rfl,rfl⟩
    · exact Or.inr he
  · rintro (⟨r,rfl,rfl⟩|he)
    · exact Or.inl ⟨r,PathEncoding.mem_bases g r,rfl⟩
    · exact Or.inr he

theorem mem_typedRows (g : BipartiteInput) (n : ℕ) (x y : GV g n) :
    (x,y) ∈ typedRows g n ↔ (gadget g.edgeSet n).Adj x y := by
  simp only [typedRows, List.mem_append, List.mem_map]
  rw [mem_forwardRows]
  constructor
  · rintro (h | ⟨⟨u,v⟩,h,he⟩)
    · exact Or.inl h
    · cases he
      exact Or.inr ((mem_forwardRows g n _ _).mp h)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨(y,x),(mem_forwardRows g n _ _).mpr h,rfl⟩

theorem mem_rows (g : BipartiteInput) (n : ℕ) (x y : Fin (N g n)) :
    (x,y) ∈ rows g n ↔ (gadget g.edgeSet n).Adj ((code g n).symm x) ((code g n).symm y) := by
  simp only [rows,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,h,he⟩
    cases he
    simpa using (mem_typedRows g n u v).mp h
  · intro h
    exact ⟨((code g n).symm x,(code g n).symm y), (mem_typedRows g n _ _).mpr h, by simp⟩

/-- The finite edge table is an actual legal simple graph, including empty blocks. -/
theorem rows_loopless (g : BipartiteInput) (n : ℕ) (x : Fin (N g n)) : (x,x) ∉ rows g n := by
  intro h
  exact (gadget g.edgeSet n).loopless _ ((mem_rows g n x x).mp h)

theorem rows_symmetric (g : BipartiteInput) (n : ℕ) (x y : Fin (N g n)) :
    (x,y) ∈ rows g n ↔ (y,x) ∈ rows g n := by
  rw [mem_rows, mem_rows]
  exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩

def Valid {h : ℕ} (g : BipartiteInput) (n : ℕ) (H : SimpleGraph (Fin h)) (a d : Fin h)
    (f : Fin (N g n) → Fin h) : Prop :=
  (∀ e ∈ rows g n, H.Adj (f e.1) (f e.2)) ∧
  (∀ e ∈ pins g n a d, f e.1 = e.2)

abbrev Colorings {h : ℕ} (g : BipartiteInput) (n : ℕ) (H : SimpleGraph (Fin h)) (a d : Fin h) :=
  {f : Fin (N g n) → Fin h // Valid g n H a d f}

theorem pinRows_iff {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h)
    (f : Fin (N g n) → Fin h) :
    (∀ e ∈ pins g n a d, f e.1 = e.2) ↔
      ∀ r : Base g, f (code g n (leaf g.edgeSet n r)) = Sum.elim (fun _ => a) (fun _ => d) r := by
  constructor
  · intro h r
    exact h _ (List.mem_map.mpr ⟨r,PathEncoding.mem_bases g r,rfl⟩)
  · intro h e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact h r

/-- Every function counted by the encoded row/pin tables is exactly an actual
pinned homomorphism of the previously certified path gadget. -/
def coloringEquiv {h : ℕ} (g : BipartiteInput) (n : ℕ) (H : SimpleGraph (Fin h)) (a d : Fin h) :
    Colorings g n H a d ≃ PinnedHom (simpleGraphRelations (gadget g.edgeSet n))
      (simpleGraphRelations H) (pin g.edgeSet n a d) where
  toFun f := ⟨f.1 ∘ code g n,
    graphPreserves_iff.mpr (by
      intro x y hxy
      apply f.2.1 (code g n x,code g n y)
      exact (mem_rows g n _ _).mpr (by simpa using hxy)), by
      rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := hx
      cases r with
      | inl i => exact (pinRows_iff g n a d f.1).mp f.2.2 (.inl i)
      | inr j => exact (pinRows_iff g n a d f.1).mp f.2.2 (.inr j)⟩
  invFun f := ⟨f.1 ∘ (code g n).symm, by
    constructor
    · intro e he
      exact graphPreserves_iff.mp f.2.1 ((mem_rows g n _ _).mp he)
    · apply (pinRows_iff g n a d _).mpr
      intro r
      have hh := f.2.2 ⟨leaf g.edgeSet n r,⟨r,rfl⟩⟩
      cases r <;> simpa [Function.comp_def, pin, leaf] using hh⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])


theorem answer_eq_weightedBIS {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) :
    Nat.card (Colorings g (q.length+1) H a d) % p =
      weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g := by
  rw [Nat.card_congr (coloringEquiv g (q.length+1) H a d)]
  exact pathQuery_add_two_value p hH hL hR q hp hdeg g

open HomRelCode HomExplicitSAT

def pairRow {k : ℕ} (e : Fin k × Fin k) : Fin 2 → Fin k := ![e.1,e.2]
def input (g : BipartiteInput) (n : ℕ) : HomRelCode.Input simpleGraphSignature :=
  ⟨N g n,fun _ => (rows g n).map pairRow⟩
def fixAt {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) (x : Fin (N g n)) : Option (Fin h) :=
  match (code g n).symm x with
  | .inr (.inl (.inl _)) => some a
  | .inr (.inl (.inr _)) => some d
  | _ => none

def encoded {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) : HomRelCode.Pins simpleGraphSignature h :=
  ⟨input g n,fixAt g n a d⟩

theorem preserves_iff {h : ℕ} (g : BipartiteInput) (n : ℕ)
    (H : SimpleGraph (Fin h)) (f : Fin (N g n) → Fin h) :
    Preserves (source (input g n).rows) (simpleGraphRelations H) f ↔
      ∀ e ∈ rows g n, H.Adj (f e.1) (f e.2) := by
  constructor
  · intro hh e he
    have ht : source (input g n).rows () (pairRow e) := List.mem_map.mpr ⟨e,he,rfl⟩
    simpa [simpleGraphRelations,pairRow,Function.comp_def] using hh () (pairRow e) ht
  · intro hh r t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    simpa [simpleGraphRelations,pairRow,Function.comp_def] using hh e he

theorem fixAt_leaf {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) (r : Base g) :
    fixAt g n a d (code g n (leaf g.edgeSet n r)) =
      some (Sum.elim (fun _ => a) (fun _ => d) r) := by
  cases r <;> simp [fixAt,leaf]

theorem pin_constraints {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h)
    (f : Fin (N g n) → Fin h) :
    (∀ x : pinDomain (fixAt g n a d), f x.1 = pinValue (fixAt g n a d) x) ↔
      ∀ r : Base g, f (code g n (leaf g.edgeSet n r)) = Sum.elim (fun _ => a) (fun _ => d) r := by
  constructor
  · intro hh r
    have hm : (code g n (leaf g.edgeSet n r)) ∈ pinDomain (fixAt g n a d) := by
      simp [pinDomain,fixAt_leaf]
    simpa [pinValue,fixAt_leaf] using hh ⟨_,hm⟩
  · intro hh ⟨x,hx⟩
    have he : code g n ((code g n).symm x) = x := (code g n).apply_symm_apply x
    cases hz : (code g n).symm x with
    | inl r => simp [pinDomain,fixAt,hz] at hx
    | inr z =>
      cases z with
      | inr e => simp [pinDomain,fixAt,hz] at hx
      | inl r =>
        have hv := hh r
        have hleaf : code g n (leaf g.edgeSet n r) = x := by simpa [leaf,hz] using he
        rw [hleaf] at hv
        cases r <;> simpa [pinValue,fixAt,hz] using hv

def encodedEquiv {h : ℕ} (g : BipartiteInput) (n : ℕ)
    (H : SimpleGraph (Fin h)) (a d : Fin h) :
    PinnedHom (source (encoded g n a d).query.rows) (simpleGraphRelations H)
      (pinValue (encoded g n a d).fixAt) ≃ Colorings g n H a d :=
  Equiv.subtypeEquivRight fun f =>
    and_congr (preserves_iff g n H f) ((pin_constraints g n a d f).trans (pinRows_iff g n a d f).symm)

theorem edges_length_le (g : BipartiteInput) : (edges g).length ≤ g.left*g.right :=
  (List.dedup_sublist _).length_le.trans (PathEncoding.active_length_le g)

theorem rows_length (g : BipartiteInput) (n : ℕ) :
    (rows g n).length = 2*((g.left+g.right)+(edges g).length*(n+1)) := by
  simp [rows,typedRows,forwardRows,pathRows,PathEncoding.bases_length,
    List.length_flatten,Function.comp_def]
  omega

private theorem length_blocks {A : Type} (xs : List A) (f : A → Word) (k : ℕ)
    (hk : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add (hk x (by simp))
      (ih (fun y hy => hk y (by simp [hy])))

theorem encoded_length_table_bound {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) :
    ((encoded g n a d).encode [()]).length ≤
      (N g n+1) + ((rows g n).length+1) + (rows g n).length*(2*N g n) + N g n*(h+1) := by
  have hr := length_blocks (rows g n) (fun e => rowCode (pairRow e)) (2*N g n) (by
    intro e he
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    simp [rowCode,pairRow,List.ofFn_succ,vertexCode,unary]
    omega)
  have hp := length_blocks (List.ofFn (fixAt g n a d)) optCode (h+1) (by
    intro c hc
    cases c with
    | none => simp [optCode]
    | some c =>
      have h1 := c.isLt
      simp [optCode,vertexCode,unary]
      omega)
  simp only [List.length_ofFn] at hp
  have hu (k : ℕ) : (unary k).length = k+1 := by simp [unary]
  simpa only [encoded,Pins.encode,Input.encode,input,codeRows,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,tableCode,List.length_map,List.flatMap_map,
    Function.comp_def,List.length_append,hu,Nat.add_assoc] using
      Nat.add_le_add (Nat.add_le_add_left hr ((N g n+1)+((rows g n).length+1))) hp

theorem polynomial_encoded_length {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) :
    ((encoded g n a d).encode [()]).length ≤
      (h+10)*(n+2)^2*(1+g.encode.length)^2 := by
  have hw := encoded_length_table_bound g n a d
  have he := edges_length_le g
  have hl := PathEncoding.input_length g
  let s := 1+g.encode.length
  let t := (n+2)*s
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hls : g.left+g.right ≤ s := by dsimp [s]; omega
  have hes : (edges g).length ≤ s := by dsimp [s]; omega
  have hn : N g n ≤ t := by dsimp [N,t]; nlinarith
  have hr : (rows g n).length ≤ 2*t := by
    rw [rows_length]
    dsimp [t]
    nlinarith
  have hm := Nat.mul_le_mul hr (show 2*N g n ≤ 2*t by omega)
  have hh := Nat.mul_le_mul_right (h+1) hn
  have ht : 1 ≤ t := by dsimp [t]; nlinarith
  have hts : t ≤ t*t := by nlinarith
  have hht := Nat.mul_le_mul_left h hts
  have hb : ((encoded g n a d).encode [()]).length ≤ (h+10)*t^2 := by nlinarith
  calc
    _ ≤ (h+10)*t^2 := hb
    _ = _ := by dsimp [t,s]; ring

local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

/-- The repository's actual self-delimiting pinned-word oracle answers the generated
query, not an auxiliary table semantics. Fixed forbidden rows describe the legal H. -/
theorem word_answer_eq_weightedBIS {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) :
    standardOracle (pinnedProblem [()] bad p) ((encoded g (q.length+1) a d).encode [()]) =
      some (weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g) := by
  apply (pinnedOracle [()] (by intro r; cases r; simp) bad p _ _).2
  refine ⟨encoded g (q.length+1) a d,rfl,?_⟩
  change Nat.card (PinnedHom _ (target bad) _) % p = _
  rw [hbad,Nat.card_congr (encodedEquiv g (q.length+1) H a d)]
  exact answer_eq_weightedBIS g H p hH hL hR q hp hdeg

theorem zero_word_answer_eq_weightedBIS {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a d : Fin h} (had : H.Adj a d) :
    standardOracle (pinnedProblem [()] bad p) ((encoded g 0 a d).encode [()]) =
      some (weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g) := by
  apply (pinnedOracle [()] (by intro r; cases r; simp) bad p _ _).2
  refine ⟨encoded g 0 a d,rfl,?_⟩
  change Nat.card (PinnedHom _ (target bad) _) % p = _
  rw [hbad,Nat.card_congr (encodedEquiv g 0 H a d),Nat.card_congr (coloringEquiv g 0 H a d)]
  exact pathQuery_one_value p hH had g

theorem repeated_positions_encoding {h l r : ℕ} (es : List (Fin l × Fin r))
    (n : ℕ) (a d : Fin h) :
    encoded (PathEncoding.ofPositions l r (es++es)) n a d =
      encoded (PathEncoding.ofPositions l r es) n a d :=
  congrArg (fun g => encoded g n a d) (PathEncoding.ofPositions_repeat l r es)

#print axioms code
#print axioms encodedEquiv
#print axioms polynomial_encoded_length
#print axioms word_answer_eq_weightedBIS
#print axioms zero_word_answer_eq_weightedBIS
end HomHardness.BipartiteInput.GeneralPathEncoding
