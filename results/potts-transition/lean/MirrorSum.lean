import MirrorParts

/- Odd-cell Gaussian partition function. -/
namespace Potts.Cut
open SliceFinite
variable {d N q m n : Nat}

abbrev Label (q n : Nat) := Fin q → Fin (n+1)
abbrev Shift (d m : Nat) := V d → Fin (m+1)
abbrev Code (q m n : Nat) := Fin (m+1) → Fin q → Label q n

def sq (x y : Nat) := (x-y)^2 + (y-x)^2

def metric (x y : Label q n) :=
  ((List.finRange q).map fun c => sq (x c).val (y c).val).sum

theorem metric_sym (x y : Label q n) : metric x y = metric y x := by
  unfold metric
  congr 1
  apply List.map_congr_left
  intro c _
  exact Nat.add_comm _ _

def action (N : Nat) (g : Code q m n) (f : Shift d m) (s : V d → Fin q) :=
  charge N metric (fun x => g (f x) (s x))

noncomputable def Z (N : Nat) (hq : 0 < q) (b : Rat) (g : Code q m n) (f : Shift d m) :=
  total (ensemble d q N hq) fun s => (b⁻¹)^(action N g f s)

private theorem localAction (N : Nat) (g : Code q m n) (f : Shift d m) (u v : V d → Fin q)
    (h : ∀ x ∈ cube d N, u x = v x) : action N g f u = action N g f v := by
  unfold action charge
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [cost,h _ ((mem_edges _).mp he),h (tip N e) (Transfer.wrapMem _ _)]

abbrev Half (d q n : Nat) := V d → Label q n

def coords (q n : Nat) (es : List (Edge d)) : List (Half d q n → Fin (n+1)) :=
  es.flatMap fun e => (List.finRange q).map fun c x => x e.1 c

private theorem singleSeam (b : Rat) (x y : Label q n) (cs : List (Fin q)) :
    (cs.map fun c => gaussian b (x c).val (y c).val).prod =
    (b⁻¹)^((cs.map fun c => sq (x c).val (y c).val).sum) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,power_add]; rfl

private theorem appendProd (xs ys : List Rat) : (xs ++ ys).prod = xs.prod * ys.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.prod_cons, ih, Rat.mul_assoc]

private theorem sew (b : Rat) (es : List (Edge d)) (x y : Half d q n) :
    seam b (coords q n es) x y =
      (b⁻¹)^((es.map fun e => metric (x e.1) (y e.1)).sum) := by
  induction es with
  | nil => simp [seam, coords]
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,power_add,← ih]
    unfold seam coords
    rw [List.flatMap_cons,List.map_append,appendProd,List.map_map]
    exact congrArg (· * _) (singleSeam b (x e.1) (y e.1) (List.finRange q))

private theorem pull {α : Type} (xs : List α) (f : α → Rat) (c : Rat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

namespace Mirror
variable (M : Mirror d N) (hq : 0 < q) (b : Rat) (g : Code q m n)

noncomputable def ps :=
  spins q hq ((cube d N).filter fun x => M.a x == 0)
noncomputable def hs :=
  spins q hq ((cube d N).filter fun x => decide (0 < M.a x))

def half (l : Shift d m) (p s : V d → Fin q) : Half d q n :=
  fun x => g (l x) (splice M.m M.a p s s x)

noncomputable def halves (l : Shift d m) (p : V d → Fin q) :=
  (M.hs hq).map (M.half g l p)

noncomputable def w (x : Half d q n) := (b⁻¹)^(M.inside metric x)
noncomputable def c (f : Shift d m) (p : V d → Fin q) :=
  (b⁻¹)^(M.planeCost metric (fun x => g (f x) (p x)))

noncomputable def kernel (x y : Half d q n) :=
  seam b (coords q n M.cutEdges) x y * (1*M.w b x*M.w b y)

theorem identify {f t l r : Shift d m} (h : M.Fits f t l r) :
    Z N hq b g f = total (M.ps hq) fun p => M.c b g t p *
      pair (M.kernel (q := q) (n := n) b) (M.halves hq g l p) (M.halves hq g r p) := by
  unfold Z
  rw [enumerate hq M.m M.a M.mem M.inv M.neg _ (fun u v huv =>
    congrArg (fun a : Nat => (b⁻¹)^a) (localAction _ _ _ u v huv))]
  apply congrArg (total (M.ps hq))
  funext p
  unfold pair halves
  rw [show ∀ (xs : List (Half d q n)) (v : Half d q n → Rat),
      M.c b g t p * total xs v = total xs (fun x => M.c b g t p * v x) from
      fun xs v => (pull xs v _).symm]
  simp only [total,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change _ = M.c b g t p * total (M.hs hq) (fun x =>
    M.kernel b (M.half g l p u) (M.half g r p x))
  rw [← pull]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  have eq := M.formula metric metric_sym (h.combine (M.fit_splice p u v) g)
  unfold action
  rw [eq]
  unfold kernel c w half
  rw [sew, power_add, power_add, power_add,Rat.one_mul]
  simp only [Rat.mul_assoc]
  grind

end Mirror
end Potts.Cut
