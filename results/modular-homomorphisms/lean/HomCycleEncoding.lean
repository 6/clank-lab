import HomCycleMachine
namespace HomHardness.Blocks.CycleEncoding
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput GeneralPathEncoding
abbrev Base (g : BipartiteInput) := Fin g.left ⊕ Fin g.right
abbrev GV (g : BipartiteInput) (k : ℕ) := CycleGadgetVertex (Base g) k
abbrev N (g : BipartiteInput) (k : ℕ) := (k+k)*(g.left+g.right)
def code (g : BipartiteInput) (k : ℕ) [NeZero k] : GV g k ≃ Fin (N g k) :=
  ((Equiv.prodCongr (Equiv.refl (Base g))
    (Equiv.sumCongr (ZMod.finEquiv k).toEquiv.symm (ZMod.finEquiv k).toEquiv.symm)).trans
      (Equiv.prodComm _ _)).trans
    ((Equiv.prodCongr finSumFinEquiv finSumFinEquiv).trans finProdFinEquiv)
theorem finEquiv_val (k : ℕ) [NeZero k] (i : Fin k) : ((ZMod.finEquiv k) i).val=i.val := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl
theorem symm_finEquiv_val (k : ℕ) [NeZero k] (i : ZMod k) : ((ZMod.finEquiv k).symm i).val=i.val := by
  rw [←finEquiv_val k ((ZMod.finEquiv k).symm i)]; simp
@[simp] theorem code_cycle_val (g : BipartiteInput) (k : ℕ) [NeZero k] (i : ZMod k) (x : Base g) :
    (code g k (x,.inl i)).val=i.val*(g.left+g.right)+(finSumFinEquiv x).val := by
  change (finSumFinEquiv x).val+(g.left+g.right)*((ZMod.finEquiv k).symm i).val=_
  rw [symm_finEquiv_val]; ring
@[simp] theorem code_leaf_val (g : BipartiteInput) (k : ℕ) [NeZero k] (i : ZMod k) (x : Base g) :
    (code g k (x,.inr i)).val=(k+i.val)*(g.left+g.right)+(finSumFinEquiv x).val := by
  change (finSumFinEquiv x).val+(g.left+g.right)*(k+((ZMod.finEquiv k).symm i).val)=_
  rw [symm_finEquiv_val]; ring
def base (g : BipartiteInput) (i : Fin (g.left+g.right)) : Base g := finSumFinEquiv.symm i
@[simp] theorem base_code (g : BipartiteInput) (i : Fin (g.left+g.right)) : finSumFinEquiv (base g i)=i := by simp [base]
def cycleLayers (k : ℕ) [NeZero k] : List (ℕ × ℕ) :=
  List.ofFn (fun i : Fin k => (i.val,((ZMod.finEquiv k i)+1).val))
def leafLayers (k : ℕ) : List (ℕ × ℕ) := List.ofFn (fun i : Fin k => (i.val,k+i.val))
def layers (k : ℕ) [NeZero k] := cycleLayers k++leafLayers k
def colors {h k : ℕ} [NeZero k] {H : SimpleGraph (Fin h)} (c : Cycle H k) :=
  List.ofFn (fun i : Fin k => ((c.vertex (ZMod.finEquiv k i)).val,(c.vertex (1+ZMod.finEquiv k i)).val))
@[simp] theorem layers_length (k : ℕ) [NeZero k] : (layers k).length=k+k := by simp [layers,cycleLayers,leafLayers]
@[simp] theorem colors_length {h k : ℕ} [NeZero k] {H : SimpleGraph (Fin h)} (c : Cycle H k) : (colors c).length=k := by simp [colors]
end HomHardness.Blocks.CycleEncoding
