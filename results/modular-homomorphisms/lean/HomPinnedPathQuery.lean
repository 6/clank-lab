import HomPinnedPathMachine
namespace HomHardness.Blocks.PinnedPathMachine
open BipartiteInput GeneralPathEncoding HomTransfer HomRelCode HomPathQueries HomExplicitSAT

def finitePathPairs (g : BipartiteInput) (n : ℕ) : List (Fin (N g n) × Fin (N g n)) :=
  ((List.ofFn (fun e : Fin (edges g).length => List.ofFn (fun i : Fin (n+1) =>
    (code g n (pathVertex g.edgeSet n (edgeEquiv g e) i.castSucc),
     code g n (pathVertex g.edgeSet n (edgeEquiv g e) i.succ))))).reverse).flatten

def finiteLeafPairs (g : BipartiteInput) (n : ℕ) : List (Fin (N g n) × Fin (N g n)) :=
  List.ofFn (fun i : Fin (g.left+g.right) =>
    (⟨i.val,by have := i.isLt; dsimp [N]; omega⟩,
     ⟨g.left+g.right+i.val,by have := i.isLt; dsimp [N]; omega⟩))
def both {α : Type} (es : List (α × α)) := es.flatMap (fun e => [e,e.swap])
def outputRows (g : BipartiteInput) (n : ℕ) :=
  both (finiteLeafPairs g n) ++ both (finitePathPairs g n).reverse

def outputQuery {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) : Pins simpleGraphSignature h :=
  ⟨⟨N g n,fun _ => (outputRows g n).map pairRow⟩,fixAt g n a d⟩

theorem finitePathPairs_vals (g : BipartiteInput) (n : ℕ) :
  (finitePathPairs g n).map (fun e => (e.1.val,e.2.val))=pathPairs g n := by
  simp [finitePathPairs,pathPairs,List.map_flatten,List.map_reverse,List.map_ofFn,Function.comp_def]

theorem row_word {k : ℕ} (e : Fin k × Fin k) :
  rowCode (pairRow e)=unary e.1.val++unary e.2.val := by
  simp [rowCode,pairRow,vertexCode,List.ofFn_succ]

theorem both_word {k : ℕ} (es : List (Fin k × Fin k)) :
  ((both es).map pairRow).flatMap rowCode =
    es.flatMap (fun e => PinnedPath.pairWord e.1.val e.2.val) := by
  induction es with
  | nil => rfl
  | cons x xs ih => simpa [both,row_word,PinnedPath.pairWord,List.append_assoc] using congrArg (fun w => PinnedPath.pairWord x.1.val x.2.val++w) ih

theorem outputRows_word (g : BipartiteInput) (n : ℕ) :
  ((outputRows g n).map pairRow).flatMap rowCode =
    Serialize.loopWord (PinnedPath.leafWord g.left g.right) (g.left+g.right)++
      PinnedPath.symmetricRows (pathPairs g n) := by
  rw [outputRows,List.map_append,List.flatMap_append,both_word,both_word]
  congr 1
  · rw [Serialize.loopWord_eq]
    simp [finiteLeafPairs,List.flatMap_def,List.map_ofFn,Function.comp_def,PinnedPath.pairWord,PinnedPath.leafWord]
  · rw [←finitePathPairs_vals]
    unfold PinnedPath.symmetricRows
    rw [←List.map_reverse,List.flatMap_map]

theorem outputRows_length (g : BipartiteInput) (n : ℕ) :
  (outputRows g n).length=2*((g.left+g.right)+(edges g).length*(n+1)) := by
  simp [outputRows,both,finiteLeafPairs,finitePathPairs,List.length_flatten,List.map_reverse,
    List.sum_reverse,List.map_ofFn,List.sum_ofFn,List.flatMap_def,List.map_map]
  ring

theorem pin_word {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) :
  (List.ofFn (fixAt g n a d)).flatMap optCode =
    PinnedPath.pinSuffix n g.left g.right (edges g).length a.val d.val := by
  simp only [N,List.ofFn_add,List.flatMap_append]
  simp only [fixAt,code,Equiv.symm_trans_apply,Equiv.coe_trans,Function.comp_apply,
    Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  simp only [PinnedPath.pinSuffix,PinnedPath.loopWord_const,optCode,vertexCode,
    List.ofFn_const,List.flatMap_replicate,List.flatten_replicate_singleton,
    List.replicate_add,List.flatten_append,List.append_assoc,Nat.mul_comm]

theorem outputQuery_encode {h : ℕ} (g : BipartiteInput) (n : ℕ) (a d : Fin h) :
  (outputQuery g n a d).encode [()]=
    PinnedPath.postWord n g.left g.right (edges g).length a.val d.val (pathPairs g n) := by
  simp only [outputQuery,Pins.encode,Input.encode,codeRows,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,tableCode,List.length_map]
  change unary (N g n)++(unary ((outputRows g n).length)++
    (((outputRows g n).map pairRow).flatMap rowCode))++
    (List.ofFn (fixAt g n a d)).flatMap optCode = _
  rw [outputRows_length,outputRows_word,pin_word]
  have hN : N g n = 2*(g.left+g.right)+n*(edges g).length := by dsimp [N]; ring
  simp only [PinnedPath.postWord,hN,List.append_assoc]

theorem machine_query {h : ℕ} {o : Word → Option ℕ} (n : ℕ) (a d : Fin h) (g : BipartiteInput) :
  (machine n a.val d.val).execute o (work n a.val d.val g+1) g.encode =
    some ((outputQuery g n a d).encode [()]) := by
  rw [outputQuery_encode]
  exact machine_exec n a.val d.val g

theorem finiteLeafPairs_eq (g : BipartiteInput) (n : ℕ) :
  finiteLeafPairs g n = (PathEncoding.bases g).map (fun r =>
    (code g n (root g.edgeSet n r),code g n (leaf g.edgeSet n r))) := by
  simp [finiteLeafPairs,List.ofFn_add,PathEncoding.bases,List.map_ofFn,Function.comp_def,
    code,root,leaf,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  rfl

theorem finitePathPairs_mem (g : BipartiteInput) (n : ℕ) (e : Fin (N g n) × Fin (N g n)) :
  e ∈ finitePathPairs g n ↔ e ∈ (pathRows g n).map (fun z => (code g n z.1,code g n z.2)) := by
  simp [finitePathPairs,pathRows,List.mem_flatten,List.mem_reverse,List.mem_map,List.mem_ofFn]

theorem both_mem {α : Type} (es : List (α × α)) (e : α × α) :
  e ∈ both es ↔ e ∈ es ∨ e.swap ∈ es := by
  simp only [both,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨z,hz,(rfl|rfl)⟩
    · exact Or.inl hz
    · exact Or.inr (by simpa using hz)
  · rintro (h|h)
    · exact ⟨e,h,Or.inl rfl⟩
    · exact ⟨e.swap,h,Or.inr (by simp)⟩

theorem mapped_swap_mem {α β : Type} (f : α → β) (es : List (α × α)) (e : β × β) :
  e ∈ (es.map Prod.swap).map (fun z => (f z.1,f z.2)) ↔
    e.swap ∈ es.map (fun z => (f z.1,f z.2)) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨z,⟨w,hw,rfl⟩,he⟩
    exact ⟨w,hw,by simpa using congrArg Prod.swap he⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w.swap,⟨w,hw,rfl⟩,by simpa using congrArg Prod.swap he⟩

theorem outputRows_mem (g : BipartiteInput) (n : ℕ) (e : Fin (N g n) × Fin (N g n)) :
  e ∈ outputRows g n ↔ e ∈ rows g n := by
  rw [rows,typedRows,List.map_append,List.mem_append,mapped_swap_mem]
  simp only [outputRows,List.mem_append,both_mem,List.mem_reverse,finitePathPairs_mem,
    finiteLeafPairs_eq,forwardRows,List.map_append,List.mem_append,List.map_map,Function.comp_def]
  tauto

theorem outputRows_source (g : BipartiteInput) (n : ℕ) :
  source (fun _ : simpleGraphSignature.Symbol => (outputRows g n).map pairRow) =
    source (input g n).rows := by
  funext r t
  apply propext
  change t ∈ (outputRows g n).map pairRow ↔ t ∈ (rows g n).map pairRow
  simp only [List.mem_map,outputRows_mem]

local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

theorem output_word_answer {h : ℕ} (g : BipartiteInput)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hH : H.IsAcyclic)
    (bad : ∀ r, List (Row simpleGraphSignature r h)) (hbad : target bad = simpleGraphRelations H)
    {a b c d : Fin h} (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) :
    standardOracle (pinnedProblem [()] bad p)
      ((outputQuery g (q.length+1) a d).encode [()]) =
      some (weightedBIS p ((H.degree a : ZMod p)-1) ((H.degree d : ZMod p)-1) g) := by
  apply (pinnedOracle [()] (by intro r; cases r; simp) bad p _ _).2
  refine ⟨outputQuery g (q.length+1) a d,rfl,?_⟩
  change Nat.card (PinnedHom (source (fun _ => (outputRows g (q.length+1)).map pairRow))
    (target bad) (pinValue (fixAt g (q.length+1) a d))) % p = _
  rw [hbad,outputRows_source]
  change Nat.card (PinnedHom (source (encoded g (q.length+1) a d).query.rows)
    (simpleGraphRelations H) (pinValue (encoded g (q.length+1) a d).fixAt)) % p = _
  rw [Nat.card_congr (encodedEquiv g (q.length+1) H a d)]
  exact answer_eq_weightedBIS g H p hH hL hR q hp hdeg


end HomHardness.Blocks.PinnedPathMachine
