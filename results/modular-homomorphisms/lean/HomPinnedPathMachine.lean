import HomPinnedPathPost
set_option linter.constructorNameAsVariable false
namespace HomHardness.Blocks.PinnedPathMachine
open Function Serialize.Tape PathAddresses
abbrev T := PathMatrix.Tape ⊕ PinnedPath.T

def postIndex : PinnedPath.T → T
  | .count .left => .inl (PathMatrix.cnt .left)
  | .count .right => .inl (PathMatrix.cnt .right)
  | .count .edges => .inl (PathMatrix.cnt .ordinal)
  | .word .paths => .inl PathMatrix.output
  | t => .inr t

theorem postIndex_injective : Function.Injective postIndex := by
  intro a b h
  cases a with
  | count a => cases a <;> cases b with
    | count b => cases b <;> simp_all [postIndex]
    | word b => cases b <;> simp_all [postIndex]
    | scratch => simp_all [postIndex]
  | word a => cases a <;> cases b with
    | count b => cases b <;> simp_all [postIndex]
    | word b => cases b <;> simp_all [postIndex]
    | scratch => simp_all [postIndex]
  | scratch => cases b with
    | count b => cases b <;> simp_all [postIndex]
    | word b => cases b <;> simp_all [postIndex]
    | scratch => rfl

def countEdges (bs : List Word) := (bs.map (fun w => w.count true)).sum

theorem grid_end (l r i q : ℕ) (bs : List Word) :
  PathMatrix.gridEnd bs (PathMatrix.values l r i 0 q) = PathMatrix.values l r (i+bs.length) 0 (q+countEdges bs) := by
  induction bs generalizing i q with
  | nil => simp [PathMatrix.gridEnd,countEdges]
  | cons b bs ih =>
    rw [PathMatrix.gridEnd,PathMatrix.rowEnd_values,ih]
    simp [countEdges,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem keys_length (bs : List Word) (i : ℕ) : (PathMatrix.keys bs i).length=countEdges bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [PathMatrix.keys,PathMatrix.selected_length,ih,countEdges]

open BipartiteInput GeneralPathEncoding

theorem actual_grid_end (g : BipartiteInput) :
  PathMatrix.gridEnd (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right) =
    PathMatrix.values g.left g.right g.left 0 (edges g).length := by
  have h := congrArg List.length (PathMatrix.keys_edges g)
  simp only [List.length_map,keys_length] at h
  have hi : PathMatrix.initial g.left g.right=PathMatrix.values g.left g.right 0 0 0 := by
    funext c; cases c <;> rfl
  rw [hi,grid_end,PathMatrix.matrix_rows_length,h]
  simp

def pathPairs (g : BipartiteInput) (n : ℕ) : List (ℕ × ℕ) :=
  ((List.ofFn (fun e : Fin (edges g).length => List.ofFn (fun i : Fin (n+1) =>
    ((code g n (HomPathQueries.pathVertex g.edgeSet n (edgeEquiv g e) i.castSucc)).val,
     (code g n (HomPathQueries.pathVertex g.edgeSet n (edgeEquiv g e) i.succ)).val)))).reverse).flatten

theorem pathPairs_length (g : BipartiteInput) (n : ℕ) : (pathPairs g n).length=(n+1)*(edges g).length := by
  simp [pathPairs,List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,List.sum_ofFn]
  exact Nat.mul_comm _ _

theorem pathPairs_word (g : BipartiteInput) (n : ℕ) :
  PinnedPath.inputRows (pathPairs g n)=PathMatrix.gridStream n (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right) := by
  rw [PathMatrix.actual_code_words]
  simp only [PinnedPath.inputRows,pathPairs,List.flatMap_def,List.map_flatten,List.map_reverse,
    List.map_map,List.map_ofFn,Function.comp_def,List.flatten_flatten]
  rfl

def block (n a d : ℕ) : Block T :=
  .seq ((PathMatrix.full n).reindex Sum.inl) ((PinnedPath.post n a d).reindex postIndex)
noncomputable def machine (n a d : ℕ) := (block n a d).machine (.inl PathMatrix.inp) (postIndex (.word .output))
def scanWork (n : ℕ) (g : BipartiteInput) :=
  (4*g.left+5)+((4*g.right+5)+((5*g.left+2)+PathMatrix.gridWork n (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right)))
def work (n a d : ℕ) (g : BipartiteInput) := scanWork n g+
  PinnedPath.postWork n g.left g.right (edges g).length a d (pathPairs g n)

theorem machine_exec {o : Word → Option ℕ} (n a d : ℕ) (g : BipartiteInput) :
  (machine n a d).execute o (work n a d g+1) g.encode =
    some (PinnedPath.postWord n g.left g.right (edges g).length a d (pathPairs g n)) := by
  let z : Store T := update (fun _ => []) (.inl PathMatrix.inp) g.encode
  let mid := extend (Sum.inl : PathMatrix.Tape → T)
    (PathMatrix.state (PathMatrix.gridEnd (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right)) [] 0 0
      (PathMatrix.gridStream n (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right))) z
  have hs := PathMatrix.full_exec (o := o) n g.left g.right (PathMatrix.matrixRows g)
    (by simp [PathMatrix.matrixRows]) (by intro w hw; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw; simp)
  have he := hs.reindex (Sum.inl : PathMatrix.Tape → T) Sum.inl_injective z
  have hstart : extend (Sum.inl : PathMatrix.Tape → T)
      (PathMatrix.state (PathMatrix.initial 0 0) (unary g.left++unary g.right++(PathMatrix.matrixRows g).flatten) 0 0 []) z=z := by
    apply extend_eq_of_frame
    intro t
    cases t with
    | inl t => cases t with
      | count c => cases c <;> simp [z,PathMatrix.state,PathAddresses.state,PathMatrix.initial]
      | output => simp [z,PathMatrix.state,PathAddresses.state]
      | scratch => simp [z,PathMatrix.state,PathAddresses.state]
    | inr t => cases t <;> simp [z,PathMatrix.state,PathMatrix.matrixRows,BipartiteInput.encode]
  rw [hstart] at he
  have hp := PinnedPath.post_exec (o := o) n g.left g.right (edges g).length a d
    (pathPairs g n) (pathPairs_length g n)
  have hpe := hp.reindex postIndex postIndex_injective mid
  have hmid : extend postIndex
      (PinnedPath.σ g.left g.right (edges g).length 0 0 0 (PinnedPath.inputRows (pathPairs g n)) []) mid=mid := by
    apply extend_eq_of_frame
    intro t
    cases t with
    | count c => cases c <;>
      simp [postIndex,PinnedPath.σ,Serialize.state,PinnedPath.vals,mid,extend_apply',Sum.inl_injective.extend_apply,PathMatrix.state,
        PathAddresses.state,actual_grid_end,PathMatrix.values,z]
    | word w => cases w <;>
      simp [postIndex,PinnedPath.σ,Serialize.state,PinnedPath.words,mid,extend_apply',Sum.inl_injective.extend_apply,PathMatrix.state,
        PathAddresses.state,pathPairs_word,z]
    | scratch => simp [postIndex,PinnedPath.σ,Serialize.state,mid,extend_apply',z]
  rw [hmid] at hpe
  have hboth := Executes.seq he hpe
  have hmachine := hboth.machine (inp := .inl PathMatrix.inp) (out := postIndex (.word .output))
  simpa only [machine,block,work,scanWork,z,postIndex_injective.extend_apply,
    PinnedPath.σ,Serialize.state,PinnedPath.words] using hmachine

end HomHardness.Blocks.PinnedPathMachine
