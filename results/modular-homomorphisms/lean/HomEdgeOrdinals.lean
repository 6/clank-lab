import HomEdgeStream

namespace HomHardness.Blocks.EdgeStream
open BipartiteInput

def selected : Word → ℕ → List ℕ
  | [], _ => []
  | false::w, k => selected w (k+1)
  | true::w, k => k :: selected w (k+1)

theorem entries_selected (bits : Word) (k q : ℕ) :
    entries bits k q = (((selected bits k).zipIdx q).map Prod.swap).reverse := by
  induction bits generalizing k q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [entries,selected,ih]

theorem selected_map {α : Type} (xs : List α) (f : α → ℕ) (p : α → Bool) (k : ℕ)
    (h : xs.map f = List.range' k xs.length) :
    selected (xs.map p) k = (xs.filter p).map f := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at h
    rcases h with ⟨ha,ht⟩
    cases hp : p a <;> simp [selected,hp,ha,ih (k+1) ht]

def linear (g : BipartiteInput) (e : Fin g.left × Fin g.right) : ℕ :=
  e.1.val*g.right+e.2.val

theorem positions_eq_ofFn (g : BipartiteInput) : PathEncoding.positions g =
    List.ofFn (fun x : Fin (g.left*g.right) => finProdFinEquiv.symm x) := by
  rw [List.ofFn_mul]
  unfold PathEncoding.positions
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he : finProdFinEquiv (i,j) = (⟨i.val*g.right+j.val,by nlinarith [i.isLt,j.isLt]⟩ : Fin (g.left*g.right)) := by
    ext; simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [← he]
  simp

theorem positions_nodup (g : BipartiteInput) : (PathEncoding.positions g).Nodup := by
  rw [positions_eq_ofFn]
  exact List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

theorem active_nodup (g : BipartiteInput) : (PathEncoding.active g).Nodup :=
  (positions_nodup g).filter _

theorem edges_eq_active (g : BipartiteInput) : GeneralPathEncoding.edges g = PathEncoding.active g := by
  exact List.dedup_eq_self.mpr (active_nodup g)

theorem positions_linear (g : BipartiteInput) :
    (PathEncoding.positions g).map (linear g) = List.range' 0 (PathEncoding.positions g).length := by
  rw [positions_eq_ofFn,List.map_ofFn]
  have hf : (fun x : Fin (g.left*g.right) => linear g (finProdFinEquiv.symm x)) = fun x => x.val := by
    funext x
    have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply x)
    simpa [linear,finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using he
  simp only [Function.comp_def]
  rw [hf]
  simp [List.ofFn_eq_map,List.range_eq_range']

theorem matrix_positions (g : BipartiteInput) :
    matrix g = (PathEncoding.positions g).map (fun e => g.edge e.1 e.2) := by
  simp [matrix,PathEncoding.positions,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem selected_edges (g : BipartiteInput) :
    selected (matrix g) 0 = (GeneralPathEncoding.edges g).map (linear g) := by
  rw [edges_eq_active,matrix_positions]
  exact selected_map _ _ _ 0 (positions_linear g)

theorem scanner_edge_ordinals (g : BipartiteInput) :
    entries (matrix g) 0 0 =
      ((GeneralPathEncoding.edges g).zipIdx.map (fun e => (e.2,linear g e.1))).reverse := by
  rw [entries_selected,selected_edges,List.zipIdx_map,List.map_map]
  rfl

#print axioms scanner_edge_ordinals
end HomHardness.Blocks.EdgeStream
