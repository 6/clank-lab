import Thermal

namespace Potts

open SliceFinite

def colourCount {d q : Nat} (N : Nat) (s : V d → Fin q) (x : V d) (a : Fin q) :=
  (((List.finRange d).flatMap fun i => [step x i 1, step x i (-1)]).filter fun y => s (wrap N y) == a).length

theorem count_le {d q : Nat} (N : Nat) (s : V d → Fin q) (x : V d) (a : Fin q) :
    colourCount N s x a ≤ 2*d := by
  unfold colourCount
  simpa [List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm] using
    (List.length_filter_le (fun y => s (wrap N y) == a)
      ((List.finRange d).flatMap fun i => [step x i 1, step x i (-1)]))

private theorem mem_vectors_of_coordinates {α : Type} {xs : List α} {d : Nat}
    (x : Fin d → α) (h : ∀ i, x i ∈ xs) : x ∈ vectors xs d := by
  induction d with
  | zero =>
    have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [vectors, hx]
  | succ d ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨x 0, h 0, List.mem_map.mpr ⟨fun i => x i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem wrap_mem {d : Nat} (N : Nat) (x : V d) : wrap N x ∈ cube d N := by
  apply mem_vectors_of_coordinates
  intro i
  let m : Int := ((2 * N + 1 : Nat) : Int)
  let r := (x i + N) % m
  have hm : 0 < m := by dsimp [m]; omega
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have hr₁ : r < m := Int.emod_lt_of_pos _ hm
  refine List.mem_map.mpr ⟨r.toNat, List.mem_range.mpr ?_, ?_⟩
  · dsimp [m] at hr₁
    omega
  · change (r.toNat : Int) - (N : Int) = r - (N : Int)
    rw [Int.toNat_of_nonneg hr₀]

private abbrev periodicStep {d : Nat} (N : Nat) (i : Fin d) (δ : Int) (x : V d) : V d :=
  wrap N (step x i δ)

private theorem periodicStep_mem {d N : Nat} (i : Fin d) (δ : Int) (x : V d) :
    periodicStep N i δ x ∈ cube d N :=
  wrap_mem N (step x i δ)

private theorem periodicStep_cancel {d N : Nat} {x : V d} (hx : x ∈ cube d N)
    (i : Fin d) (δ : Int) : periodicStep N i (-δ) (periodicStep N i δ x) = x := by
  suffices h : periodicStep N i (-δ) (periodicStep N i δ x) = wrap N x from
    h.trans (wrapCube hx)
  funext j
  by_cases hij : i = j
  · simp only [periodicStep, wrap, step, hij, ite_true]
    rw [show (x j + δ + N) % ((2 * N + 1 : Nat) : Int) - N + -δ + N =
        (x j + δ + N) % ((2 * N + 1 : Nat) : Int) + -δ by omega,
      Int.emod_add_emod]
    congr 2
    omega
  · simp [periodicStep, wrap, step, hij]

private theorem periodicStep_neg_perm {d : Nat} (N : Nat) (i : Fin d) :
    ((cube d N).map (periodicStep N i (-1))).Perm (cube d N) := by
  have hleft {x : V d} (hx : x ∈ cube d N) :
      periodicStep N i 1 (periodicStep N i (-1) x) = x := by
    simpa only [Int.neg_neg] using periodicStep_cancel hx i (-1)
  have hnodup : ((cube d N).map (periodicStep N i (-1))).Nodup := by
    change (_ : List (V d)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (cubeNodup d N).imp_of_mem fun hx hy hxy he =>
      hxy ((hleft hx).symm.trans ((congrArg (periodicStep N i 1) he).trans (hleft hy)))
  apply (List.perm_ext_iff_of_nodup hnodup (cubeNodup d N)).2
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact periodicStep_mem i (-1) y
  · intro hx
    exact List.mem_map.mpr
      ⟨periodicStep N i 1 x, periodicStep_mem i 1 x, periodicStep_cancel hx i 1⟩

private def agreement {d q : Nat} (N : Nat) (s : V d → Fin q) (δ : Int)
    (x : V d) (i : Fin d) : Nat :=
  if s x == s (periodicStep N i δ x) then 1 else 0

private theorem spin_beq_comm {q : Nat} (a b : Fin q) : (a == b) = (b == a) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using (eq_comm : a = b ↔ b = a)

private theorem colourCount_self {d q : Nat} (N : Nat) (s : V d → Fin q) (x : V d) :
    colourCount N s x (s x) =
      ((List.finRange d).map fun i => agreement N s 1 x i + agreement N s (-1) x i).sum := by
  rw [colourCount, ← List.countP_eq_length_filter, List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.countP_cons, List.countP_nil, Nat.zero_add, agreement]
  rw [spin_beq_comm (s (wrap N (step x i 1))) (s x),
    spin_beq_comm (s (wrap N (step x i (-1)))) (s x), Nat.add_comm]

private theorem countP_eq_sum {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.countP_cons, ih, Nat.add_comm]

private theorem energy_sum {d q : Nat} (N : Nat) (s : V d → Fin q) :
    energy N s =
      ((cube d N).map fun x => ((List.finRange d).map (agreement N s 1 x)).sum).sum := by
  rw [energy, ← List.countP_eq_length_filter, edges, List.countP_flatMap]
  simp only [countP_eq_sum, List.map_map, Function.comp_def]
  rfl

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_map_add]

private theorem agreement_neg_sum {d q : Nat} (N : Nat) (s : V d → Fin q) (i : Fin d) :
    ((cube d N).map fun x => agreement N s (-1) x i).sum =
      ((cube d N).map fun x => agreement N s 1 x i).sum := by
  have hmap :
      (cube d N).map (fun x => agreement N s (-1) x i) =
        ((cube d N).map (periodicStep N i (-1))).map (fun x => agreement N s 1 x i) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have hinv : periodicStep N i 1 (periodicStep N i (-1) x) = x := by
      simpa only [Int.neg_neg] using periodicStep_cancel hx i (-1)
    simp only [Function.comp_apply, agreement, hinv]
    rw [spin_beq_comm (s x) (s (periodicStep N i (-1) x))]
  rw [hmap]
  exact ((periodicStep_neg_perm N i).map (fun x => agreement N s 1 x i)).sum_nat

theorem stars_energy {d q : Nat} (N : Nat) (s : V d → Fin q) :
    ((cube d N).map fun x => colourCount N s x (s x)).sum = 2 * energy N s := by
  have hneg :
      ((cube d N).map fun x => ((List.finRange d).map (agreement N s (-1) x)).sum).sum =
      ((cube d N).map fun x => ((List.finRange d).map (agreement N s 1 x)).sum).sum := by
    rw [sum_comm (cube d N) (List.finRange d) (agreement N s (-1)),
      sum_comm (cube d N) (List.finRange d) (agreement N s 1)]
    simp only [agreement_neg_sum]
  simp only [colourCount_self, sum_map_add, hneg, ← energy_sum, Nat.two_mul]

end Potts
