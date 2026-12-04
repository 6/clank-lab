import HomCycleEncoding
namespace HomHardness.Blocks.CycleEncoding
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput GeneralPathEncoding
open PinnedPathMachine
variable (g : BipartiteInput) (k : ℕ) [NeZero k]
def cyclePairs : List (Fin (N g k) × Fin (N g k)) :=
  (List.ofFn (fun i : Fin k => List.ofFn (fun x : Fin (g.left+g.right) =>
    (code g k (base g x,.inl (ZMod.finEquiv k i)),code g k (base g x,.inl (ZMod.finEquiv k i+1)))))).flatten
def leafPairs : List (Fin (N g k) × Fin (N g k)) :=
  (List.ofFn (fun i : Fin k => List.ofFn (fun x : Fin (g.left+g.right) =>
    (code g k (base g x,.inl (ZMod.finEquiv k i)),code g k (base g x,.inr (ZMod.finEquiv k i)))))).flatten
def sourcePairs : List (Fin (N g k) × Fin (N g k)) :=
  List.ofFn (fun e : Fin (edges g).length =>
    (code g k (.inl (edgeEquiv g e).val.1,.inl 0),code g k (.inr (edgeEquiv g e).val.2,.inl 0)))
def outputRows := both (cyclePairs g k++leafPairs g k)++both (sourcePairs g k)
theorem root_word :
    PinnedPath.symmetricRows (pathPairs g 0)=
      (sourcePairs g k).flatMap (fun e => PinnedPath.pairWord e.1.val e.2.val) := by
  simp only [PinnedPath.symmetricRows,pathPairs,List.reverse_flatten,List.reverse_reverse,
    List.map_ofFn]
  simp [sourcePairs,List.flatMap_def,List.map_ofFn,Function.comp_def,List.ofFn_succ,
    HomPathQueries.pathVertex,HomPathQueries.root,GeneralPathEncoding.code,
    finSumFinEquiv, List.map_flatten,List.map_map,List.flatten_flatten]
  rfl

theorem local_word :
    ((both (cyclePairs g k++leafPairs g k)).map pairRow).flatMap rowCode =
      CyclePost.layersWord g.left g.right (layers k) := by
  rw [both_word]
  simp only [cyclePairs,leafPairs,List.flatMap_append,List.flatMap_def,List.map_flatten,
    List.map_map,List.map_ofFn,Function.comp_def,List.flatten_flatten,
    CyclePost.layersWord,layers,List.flatMap_append,cycleLayers,leafLayers,
    List.flatMap_def,List.map_append,List.flatten_append,List.map_map,List.map_ofFn,Function.comp_def,
    CyclePost.layerWord,Serialize.loopWord_eq]
  simp only [code_cycle_val,code_leaf_val,base_code,finEquiv_val,CyclePost.edgeWord]

theorem outputRows_word :
    ((outputRows g k).map pairRow).flatMap rowCode =
      CyclePost.layersWord g.left g.right (layers k)++PinnedPath.symmetricRows (pathPairs g 0) := by
  rw [outputRows,List.map_append,List.flatMap_append,local_word g k,both_word,root_word g k]

theorem outputRows_length : (outputRows g k).length=4*k*(g.left+g.right)+2*(edges g).length := by
  simp [outputRows,both,cyclePairs,leafPairs,sourcePairs,List.flatMap_def,List.map_append,
    List.map_flatten,List.map_map,List.map_ofFn,Function.comp_def,List.length_flatten,List.sum_append,List.sum_ofFn]
  ring
end HomHardness.Blocks.CycleEncoding
