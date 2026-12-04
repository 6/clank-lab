import HomCyclePost
namespace HomHardness.Blocks.CycleMachine
open Function Serialize.Tape PathAddresses PinnedPathMachine BipartiteInput GeneralPathEncoding
abbrev T := PinnedPathMachine.T
def block (cs zs : List (ℕ × ℕ)) : Block T :=
  .seq ((PathMatrix.full 0).reindex Sum.inl) ((CyclePost.post cs zs).reindex postIndex)
noncomputable def machine (cs zs : List (ℕ × ℕ)) := (block cs zs).machine (.inl PathMatrix.inp) (postIndex (.word .output))
def work (cs zs : List (ℕ × ℕ)) (g : BipartiteInput) := PinnedPathMachine.scanWork 0 g+
  CyclePost.postWork g.left g.right (edges g).length cs zs (pathPairs g 0)

theorem machine_exec {o : Word → Option ℕ} (cs zs : List (ℕ × ℕ)) (g : BipartiteInput) :
  (machine cs zs).execute o (work cs zs g+1) g.encode =
    some (CyclePost.postWord g.left g.right (edges g).length cs zs (pathPairs g 0)) := by
  let z : Store T := update (fun _ => []) (.inl PathMatrix.inp) g.encode
  let mid := extend (Sum.inl : PathMatrix.Tape → T)
    (PathMatrix.state (PathMatrix.gridEnd (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right)) [] 0 0
      (PathMatrix.gridStream 0 (PathMatrix.matrixRows g) (PathMatrix.initial g.left g.right))) z
  have hs := PathMatrix.full_exec (o := o) 0 g.left g.right (PathMatrix.matrixRows g)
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
  have hp := CyclePost.post_exec (o := o) g.left g.right (edges g).length cs zs
    (pathPairs g 0) (by simpa using pathPairs_length g 0)
  have hpe := hp.reindex postIndex postIndex_injective mid
  have hmid : extend postIndex
      (PinnedPath.σ g.left g.right (edges g).length 0 0 0 (PinnedPath.inputRows (pathPairs g 0)) []) mid=mid := by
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
  simpa only [machine,block,work,PinnedPathMachine.scanWork,z,postIndex_injective.extend_apply,
    PinnedPath.σ,Serialize.state,PinnedPath.words] using hmachine

end HomHardness.Blocks.CycleMachine
