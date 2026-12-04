import HomCycleRows
namespace HomHardness.Blocks.CycleEncoding
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput
variable (g : BipartiteInput) (k : ℕ) [NeZero k]
theorem ofFn_code {α : Type} (f : Fin (N g k) → α) :
    List.ofFn f =
      (List.ofFn (fun i : Fin k => List.ofFn (fun x : Fin (g.left+g.right) =>
        f (code g k (base g x,.inl (ZMod.finEquiv k i)))))).flatten++
      (List.ofFn (fun i : Fin k => List.ofFn (fun x : Fin (g.left+g.right) =>
        f (code g k (base g x,.inr (ZMod.finEquiv k i)))))).flatten := by
  have h : List.ofFn f = (List.ofFn (fun i : Fin (k+k) => List.ofFn (fun x : Fin (g.left+g.right) =>
      f (finProdFinEquiv (i,x))))).flatten := by
    rw [List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext x
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]; ring
  rw [h,List.ofFn_add,List.flatten_append]
  congr 1 <;> apply congrArg List.flatten <;> apply congrArg List.ofFn <;> funext i <;>
    apply congrArg List.ofFn <;> funext x <;> congr 1 <;> apply Fin.ext <;>
    simp [code_cycle_val,code_leaf_val,base_code,finEquiv_val,finProdFinEquiv] <;> ring

def fixAt {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) (x : Fin (N g k)) : Option (Fin h) :=
  match (code g k).symm x with
  | (_, .inl _) => none
  | (.inl _, .inr i) => some (c.vertex i)
  | (.inr _, .inr i) => some (c.vertex (1+i))
@[simp] theorem fixAt_cycle {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) (x : Base g) (i : ZMod k) :
    fixAt g k c (code g k (x,.inl i))=none := by simp [fixAt]
@[simp] theorem fixAt_leaf {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) (x : Base g) (i : ZMod k) :
    fixAt g k c (code g k (x,.inr i))=some (c.vertex ((if g.side x then 1 else 0)+i)) := by
  cases x <;> simp [fixAt,BipartiteInput.side]

theorem replicate_blocks {α : Type} (a b : ℕ) (x : α) :
    (List.replicate a (List.replicate b x)).flatten=List.replicate (a*b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]

theorem pin_word {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) :
    (List.ofFn (fixAt g k c)).flatMap optCode=CyclePost.pinsWord g.left g.right (colors c) := by
  rw [ofFn_code,List.flatMap_append]
  unfold CyclePost.pinsWord
  rw [colors_length]
  congr 1
  · simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,List.map_map,Function.comp_def,
      List.flatten_flatten,fixAt_cycle,optCode,List.ofFn_const,List.map_replicate,List.flatten_replicate_singleton]
    exact replicate_blocks k (g.left+g.right) false
  · simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,List.map_map,Function.comp_def,
      List.flatten_flatten,CyclePost.leafPinsWord,colors,List.map_ofFn,Function.comp_def]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [List.ofFn_add,List.flatten_append]
    simp only [base,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      fixAt_leaf,BipartiteInput.side,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,
      zero_add,if_true,optCode,vertexCode,List.ofFn_const]


def outputQuery {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) : Pins simpleGraphSignature h :=
  ⟨⟨N g k,fun _ => (outputRows g k).map GeneralPathEncoding.pairRow⟩,fixAt g k c⟩
theorem outputQuery_encode {h : ℕ} {H : SimpleGraph (Fin h)} (c : Cycle H k) :
    (outputQuery g k c).encode [()]=
      CyclePost.postWord g.left g.right (GeneralPathEncoding.edges g).length (colors c) (layers k)
        (PinnedPathMachine.pathPairs g 0) := by
  simp only [outputQuery,Pins.encode,Input.encode,codeRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    tableCode,List.length_map]
  change unary (N g k)++(unary ((outputRows g k).length)++
    (((outputRows g k).map GeneralPathEncoding.pairRow).flatMap rowCode))++
    (List.ofFn (fixAt g k c)).flatMap optCode=_
  rw [outputRows_length,outputRows_word,pin_word]
  simp only [CyclePost.postWord,colors_length,layers_length,N,List.append_assoc]
  congr 3 <;> congr 1 <;> ring
end HomHardness.Blocks.CycleEncoding
