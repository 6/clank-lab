import Speed.Work

/-! The algorithm for trees with every operation counted.

A program returns its value, the number of operations and the largest integer used. An
operation is an addition, a subtraction or a comparison of two integers, or entering one
clause of a program, which inspects and builds a bounded number of cells. -/

open T

structure Cost (α : Type) where
  val : α
  ops : Nat
  big : Nat

namespace Cost

instance : Monad Cost where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.val).val, x.ops + (f x.val).ops, max x.big (f x.val).big⟩

/-- Entering a clause. -/
def step : Cost Unit := ⟨(), 1, 0⟩
def plus (a b : Nat) : Cost Nat := ⟨a + b, 1, a + b⟩
def minus (a b : Nat) : Cost Nat := ⟨a - b, 1, max a b⟩
def atMost (a b : Nat) : Cost Bool := ⟨decide (a ≤ b), 1, max a b⟩

variable {α β : Type}

@[simp] theorem val_pure (a : α) : (pure a : Cost α).val = a := rfl
@[simp] theorem ops_pure (a : α) : (pure a : Cost α).ops = 0 := rfl
@[simp] theorem big_pure (a : α) : (pure a : Cost α).big = 0 := rfl
@[simp] theorem val_bind (x : Cost α) (f : α → Cost β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem ops_bind (x : Cost α) (f : α → Cost β) :
    (x >>= f).ops = x.ops + (f x.val).ops := rfl
@[simp] theorem big_bind (x : Cost α) (f : α → Cost β) :
    (x >>= f).big = max x.big (f x.val).big := rfl
@[simp] theorem step_ops : step.ops = 1 := rfl
@[simp] theorem step_big : step.big = 0 := rfl
@[simp] theorem plus_val (a b : Nat) : (plus a b).val = a + b := rfl
@[simp] theorem plus_ops (a b : Nat) : (plus a b).ops = 1 := rfl
@[simp] theorem plus_big (a b : Nat) : (plus a b).big = a + b := rfl
@[simp] theorem minus_val (a b : Nat) : (minus a b).val = a - b := rfl
@[simp] theorem minus_ops (a b : Nat) : (minus a b).ops = 1 := rfl
@[simp] theorem minus_big (a b : Nat) : (minus a b).big = max a b := rfl
@[simp] theorem atMost_val (a b : Nat) : (atMost a b).val = decide (a ≤ b) := rfl
@[simp] theorem atMost_ops (a b : Nat) : (atMost a b).ops = 1 := rfl
@[simp] theorem atMost_big (a b : Nat) : (atMost a b).big = max a b := rfl

/-! ## The programs -/

/-- A largest entry and the others. -/
def largest : List Nat → Cost (Nat × List Nat)
  | [] => do step; return (0, [])
  | x :: xs => do
    step
    let r ← largest xs
    if ← atMost r.1 x then return (x, xs) else return (r.1, x :: r.2)

/-- Subtract `p` from a largest entry, stopping at `0`. -/
def pay (p : Nat) (ds : List Nat) : Cost (List Nat) := do
  step
  let r ← largest ds
  let m ← minus r.1 p
  return m :: r.2

def allZero : List Nat → Cost Bool
  | [] => do step; return true
  | x :: xs => do
    step
    if ← atMost x 0 then allZero xs else return false

/-- The greedy procedure with the powers `ps`, the largest first. -/
def greedy : List Nat → List Nat → Cost Bool
  | [], ds => do step; allZero ds
  | p :: ps, ds => do
    step
    let es ← pay p ds
    greedy ps es

/-- The least mask. -/
def low : List Nat → List Nat → Cost Nat
  | [], _ => do step; return 0
  | p :: ps, ds => do
    step
    if ← greedy ps ds then low ps ds
    else
      let es ← pay p ds
      let m ← low ps es
      plus p m

def price (ps ds : List Nat) : Cost (Option Nat) := do
  step
  if ← greedy ps ds then
    let m ← low ps ds
    return some m
  else return none

def priceOption (ps : List Nat) : Option (List Nat) → Cost (Option Nat)
  | none => do step; return none
  | some ds => price ps ds

/-- Add the demand of one more child to the list. -/
def extend : Option (List Nat) → Option Nat → Cost (Option (List Nat))
  | some ds, some m => do
    step
    let d ← plus m 1
    return some (d :: ds)
  | _, _ => do step; return none

def cheaper : Option Nat → Option Nat → Cost (Option Nat)
  | none, y => do step; return y
  | some x, none => do step; return some x
  | some x, some y => do
    step
    if ← atMost x y then return some x else return some y

/-- For a tree with chosen root the list of demands. For a tree whose root is a neighbour of a
chosen vertex the least mask over its children. -/
def eval (ps : List Nat) : T → Cost (Option (List Nat) × Option Nat)
  | tip => do step; return (some [], none)
  | add a b => do
    step
    let x ← eval ps a
    let y ← eval ps b
    let ds ← extend x.1 y.2
    let m ← priceOption ps y.1
    let w ← cheaper m x.2
    return (ds, w)

/-- What lies outside a branch, seen from its root. -/
inductive Outside where
  | nothing
  | left (o : Outside) (b : T)
  | right (a : T) (o : Outside)

/-- The whole tree, rooted at the root of the branch `x`. -/
def plug : Outside → T → Cost T
  | .nothing, x => do step; return x
  | .left o b, x => do step; plug o (add x b)
  | .right a o, x => do
    step
    let y ← plug o a
    return add x y

def tryRoot (ps : List Nat) (r : T) : Cost Bool := do
  step
  let x ← eval ps r
  let m ← priceOption ps x.1
  return m.isSome

/-- Try every vertex as the root. -/
def search (ps : List Nat) : T → Outside → Cost Bool
  | tip, o => do
    step
    let r ← plug o tip
    tryRoot ps r
  | add a b, o => do
    step
    let x ← search ps a (.left o b)
    let y ← search ps b (.right a o)
    return x || y

def countEdges : T → Cost Nat
  | tip => do step; return 0
  | add a b => do
    step
    let x ← countEdges a
    let y ← countEdges b
    let z ← plus x y
    plus z 1

def double : List Nat → Cost (List Nat)
  | [] => do step; return [1]
  | p :: ps => do
    step
    let q ← plus p p
    return q :: p :: ps

/-- The powers of two below `2^k`, the largest first. -/
def powers : Nat → Cost (List Nat)
  | 0 => do step; return []
  | k+1 => do
    step
    let ps ← powers k
    double ps

/-- Decide whether Staller wins within `k+1` moves. Replacing `k` by its minimum with the
number of edges is one operation and belongs to reading the input. -/
def decide (t : T) (k : Nat) : Cost Bool := do
  let e ← countEdges t
  step
  let ps ← powers (min k e)
  search ps t .nothing

/-- Try `j`, `j+1`, ... in turn. -/
def firstFrom (t : T) : Nat → Nat → Cost (Option Nat)
  | 0, _ => do step; return none
  | tries+1, j => do
    step
    let won ← decide t j
    let i ← plus j 1
    if won then return some i else firstFrom t tries i

/-- The least number of moves with which Staller wins, or `none`. -/
def speed (t : T) : Cost (Option Nat) := do
  let e ← countEdges t
  let n ← plus e 1
  firstFrom t n 0

/-! ## Values -/

def twos : Nat → List Nat
  | 0 => []
  | k+1 => 2^k :: twos k

theorem largest_val (ds : List Nat) : (largest ds).val = _root_.largest ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    simp only [largest, _root_.largest, val_bind, ih, atMost_val, decide_eq_true_eq]
    split <;> rfl

theorem pay_val (p : Nat) (ds : List Nat) : (pay p ds).val = _root_.pay p ds := by
  simp only [pay, _root_.pay, val_bind, largest_val, minus_val, val_pure]

theorem allZero_val (ds : List Nat) : (allZero ds).val = ds.all (· == 0) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    simp only [allZero, val_bind, atMost_val, decide_eq_true_eq, List.all_cons]
    split
    · rename_i h
      have : x = 0 := by omega
      simp [ih, this]
    · rename_i h
      have : x ≠ 0 := by omega
      simp [this]

theorem greedy_val (k : Nat) (ds : List Nat) :
    (greedy (twos k) ds).val = _root_.greedy k ds := by
  induction k generalizing ds with
  | zero => simp only [twos, greedy, val_bind, allZero_val, _root_.greedy]
  | succ k ih => simp only [twos, greedy, val_bind, pay_val, ih, _root_.greedy]

theorem low_val (k : Nat) (ds : List Nat) : (low (twos k) ds).val = _root_.low k ds := by
  induction k generalizing ds with
  | zero => rfl
  | succ k ih =>
    simp only [twos, low, val_bind, greedy_val, _root_.low]
    split
    · exact ih _
    · simp only [val_bind, pay_val, ih, plus_val]

theorem price_val (k : Nat) (ds : List Nat) :
    (price (twos k) ds).val = _root_.price k ds := by
  simp only [price, val_bind, greedy_val, _root_.price]
  split
  · simp only [val_bind, low_val, val_pure]
  · rfl

theorem priceOption_val (k : Nat) (d : Option (List Nat)) :
    (priceOption (twos k) d).val = d.bind (_root_.price k) := by
  cases d with
  | none => rfl
  | some ds => exact price_val k ds

theorem cheaper_val (x y : Option Nat) : (cheaper x y).val = _root_.cheaper x y := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · rfl
  · rfl
  · simp only [cheaper, val_bind, atMost_val, decide_eq_true_eq, _root_.cheaper]
    split <;> simp only [val_pure, Option.some.injEq] <;> omega

theorem eval_val (k : Nat) (t : T) :
    (eval (twos k) t).val = (demands k (black t), best k (white t)) := by
  induction t with
  | tip => rfl
  | add a b ia ib =>
    simp only [eval, val_bind, ia, ib, val_pure, priceOption_val, cheaper_val, black, white,
      demands, best, Prod.mk.injEq, and_true]
    cases demands k (black a) <;> cases best k (white b) <;> rfl

def whole : Outside → T → T
  | .nothing, x => x
  | .left o b, x => whole o (add x b)
  | .right a o, x => add x (whole o a)

theorem plug_val (o : Outside) (x : T) : (plug o x).val = whole o x := by
  induction o generalizing x with
  | nothing => rfl
  | left o b ih => simp only [plug, val_bind, ih, whole]
  | right a o ih => simp only [plug, val_bind, ih, whole, val_pure]

theorem tryRoot_val (k : Nat) (r : T) :
    (tryRoot (twos k) r).val = ((demands k (black r)).bind (_root_.price k)).isSome := by
  simp only [tryRoot, val_bind, eval_val, priceOption_val, val_pure]

theorem search_val (k : Nat) (t : T) (o : Outside) : (search (twos k) t o).val =
    (orientations t (whole o)).any
      fun r => ((demands k (black r)).bind (_root_.price k)).isSome := by
  induction t generalizing o with
  | tip => simp only [search, val_bind, plug_val, tryRoot_val, orientations, List.any_cons,
      List.any_nil, Bool.or_false]
  | add a b ia ib =>
    simp only [search, val_bind, ia, ib, val_pure, orientations, List.any_append]
    rfl

theorem countEdges_val (t : T) : (countEdges t).val = edges t := by
  induction t with
  | tip => rfl
  | add a b ia ib => simp only [countEdges, val_bind, ia, ib, plus_val, edges]

theorem powers_val (k : Nat) : (powers k).val = twos k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powers, val_bind, ih]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [twos, double, val_bind, plus_val, val_pure, List.cons.injEq, and_true]
      rw [Nat.pow_succ]; omega

theorem decide_val (t : T) (k : Nat) : (decide t k).val = decision t k := by
  simp only [decide, val_bind, countEdges_val, powers_val, search_val, decision, wins,
    List.any_map]
  rfl

/-! ## Operations -/

theorem largest_ops (ds : List Nat) : (largest ds).ops ≤ 2 * ds.length + 1 := by
  induction ds with
  | nil => simp [largest]
  | cons x xs ih =>
    simp only [largest, ops_bind, step_ops, atMost_ops, List.length_cons]
    split <;> (try simp only [ops_pure]) <;> omega

/-- A bound for one round on a list. -/
def round (ds : List Nat) := 2 * slots ds + 5

theorem lengthSlots (ds : List Nat) : ds.length ≤ slots ds := Nat.le_max_right _ _

theorem pay_ops (p : Nat) (ds : List Nat) : (pay p ds).ops + 2 ≤ round ds := by
  have := largest_ops ds
  have := lengthSlots ds
  simp only [pay, ops_bind, step_ops, minus_ops, ops_pure, round]
  omega

theorem pay_round (p : Nat) (ds : List Nat) : round (_root_.pay p ds) = round ds := by
  rw [round, paySlots, round]

theorem allZero_ops (ds : List Nat) : (allZero ds).ops ≤ 2 * ds.length + 1 := by
  induction ds with
  | nil => simp [allZero]
  | cons x xs ih =>
    simp only [allZero, ops_bind, step_ops, atMost_ops, List.length_cons]
    split <;> (try simp only [ops_pure]) <;> omega

theorem greedy_ops (k : Nat) (ds : List Nat) :
    (greedy (twos k) ds).ops ≤ (k+1) * round ds := by
  induction k generalizing ds with
  | zero =>
    have := allZero_ops ds
    have := lengthSlots ds
    simp only [twos, greedy, ops_bind, step_ops, round]
    omega
  | succ k ih =>
    have a := pay_ops (2^k) ds
    have b := ih (_root_.pay (2^k) ds)
    rw [pay_round] at b
    simp only [twos, greedy, ops_bind, step_ops, pay_val]
    rw [Nat.succ_mul (k+1)]
    omega

theorem low_ops (k : Nat) (ds : List Nat) :
    (low (twos k) ds).ops ≤ (k+1) * (k+1) * round ds := by
  induction k generalizing ds with
  | zero => simp only [twos, low, ops_bind, step_ops, ops_pure, round]; omega
  | succ k ih =>
    have g := greedy_ops k ds
    have p := pay_ops (2^k) ds
    have a := ih ds
    have b := ih (_root_.pay (2^k) ds)
    rw [pay_round] at b
    have e : (k+1+1) * (k+1+1) * round ds =
        (k+1) * (k+1) * round ds + 2 * ((k+1) * round ds) + round ds := by
      rw [show (k+1+1)*(k+1+1) = (k+1)*(k+1) + 2*(k+1) + 1 by
        rw [Nat.mul_succ, Nat.succ_mul]; omega, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2,
        Nat.one_mul]
    simp only [twos, low, ops_bind, step_ops]
    rw [e]
    split
    · omega
    · simp only [ops_bind, pay_val, plus_ops]
      omega

theorem price_ops (k : Nat) (ds : List Nat) :
    (price (twos k) ds).ops ≤ 21 * (unitCost k * slots ds) := by
  have g := greedy_ops k ds
  have l := low_ops k ds
  have s : 1 ≤ slots ds := Nat.le_max_left _ _
  have r : round ds ≤ 7 * slots ds := by rw [round]; omega
  have u : 1 ≤ k+1 := by omega
  have q : (k+1) * round ds ≤ unitCost k * round ds :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ u)
  have w : unitCost k * round ds ≤ 7 * (unitCost k * slots ds) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ r
  have v : 1 ≤ unitCost k * slots ds := Nat.mul_pos (Nat.mul_pos u u) s
  change _ ≤ unitCost k * round ds at l
  simp only [price, ops_bind, step_ops]
  split <;> simp only [ops_bind, ops_pure] <;> omega

theorem unitPos (k : Nat) : 1 ≤ unitCost k := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)

theorem priceOption_ops (k : Nat) (h : Host) :
    (priceOption (twos k) (demands k h)).ops ≤ 21 * (unitCost k * (degree h + 1)) := by
  have v : 1 ≤ unitCost k * (degree h + 1) := Nat.mul_pos (unitPos k) (Nat.succ_pos _)
  cases e : demands k h with
  | none => simp only [priceOption, ops_bind, step_ops, ops_pure]; omega
  | some ds =>
    refine Nat.le_trans (price_ops k ds) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    rw [slots, demandLength k h ds e]
    omega

theorem extend_ops (x y) : (extend x y).ops ≤ 2 := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp [extend]

theorem cheaper_ops (x y) : (cheaper x y).ops ≤ 2 := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp only [cheaper, ops_bind, step_ops, ops_pure]
    <;> first | omega | (split <;> simp)

theorem eval_ops (k : Nat) (t : T) :
    (eval (twos k) t).ops + 21 * (unitCost k * (degree (black t) + 1)) ≤
      26 * (unitCost k * (2 * edges t + 1)) := by
  have u := unitPos k
  induction t with
  | tip => simp only [eval, ops_bind, step_ops, ops_pure, black, degree, edges]; omega
  | add a b ia ib =>
    have p := priceOption_ops k (black b)
    have x := extend_ops (demands k (black a)) (best k (white b))
    have y := cheaper_ops ((demands k (black b)).bind (_root_.price k)) (best k (white a))
    simp only [eval, ops_bind, step_ops, eval_val, ops_pure, priceOption_val, black, degree,
      edges]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 2] at *
    omega

def outer : Outside → Nat
  | .nothing => 0
  | .left o b => outer o + edges b + 1
  | .right a o => outer o + edges a + 1

theorem plug_ops (o : Outside) (x : T) : (plug o x).ops ≤ outer o + 1 := by
  induction o generalizing x with
  | nothing => simp [plug]
  | left o b ih =>
    have := ih (add x b)
    simp only [plug, ops_bind, step_ops, outer]; omega
  | right a o ih =>
    have := ih a
    simp only [plug, ops_bind, step_ops, ops_pure, outer]; omega

theorem whole_edges (o : Outside) (x : T) : edges (whole o x) = outer o + edges x := by
  induction o generalizing x with
  | nothing => simp [whole, outer]
  | left o b ih => rw [whole, ih, outer, edges]; omega
  | right a o ih => rw [whole, edges, ih, outer]; omega

theorem tryRoot_ops (k : Nat) (r : T) :
    (tryRoot (twos k) r).ops ≤ 26 * (unitCost k * (2 * edges r + 1)) + 1 := by
  have a := eval_ops k r
  have p := priceOption_ops k (black r)
  simp only [tryRoot, ops_bind, step_ops, eval_val, ops_pure]
  omega

theorem search_ops (k e : Nat) (t : T) (o : Outside) (h : outer o + edges t = e) :
    (search (twos k) t o).ops + 1 ≤
      (edges t + 1) * (26 * (unitCost k * (2 * e + 1)) + e + 5) := by
  induction t generalizing o with
  | tip =>
    have a := plug_ops o tip
    have b := tryRoot_ops k (whole o tip)
    rw [whole_edges, h] at b
    simp only [edges] at h
    simp only [search, ops_bind, step_ops, plug_val, edges]
    omega
  | add a b ia ib =>
    have p := ia (.left o b) (by simp only [outer, edges] at *; omega)
    have q := ib (.right a o) (by simp only [outer, edges] at *; omega)
    simp only [search, ops_bind, step_ops, ops_pure, edges]
    rw [show edges a + edges b + 1 + 1 = (edges a + 1) + (edges b + 1) by omega, Nat.add_mul]
    omega

theorem countEdges_ops (t : T) : (countEdges t).ops ≤ 4 * edges t + 1 := by
  induction t with
  | tip => simp [countEdges]
  | add a b ia ib => simp only [countEdges, ops_bind, step_ops, plus_ops, edges]; omega

theorem powers_ops (k : Nat) : (powers k).ops ≤ 3 * k + 1 := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    have : (double (powers k).val).ops ≤ 2 := by cases (powers k).val <;> simp [double]
    simp only [powers, ops_bind, step_ops]; omega

theorem decide_ops (t : T) (k : Nat) : (decide t k).ops ≤
    70 * ((edges t + 1) * (edges t + 1) * unitCost (min k (edges t))) := by
  have c := countEdges_ops t
  have p := powers_ops (min k (edges t))
  have s := search_ops (min k (edges t)) (edges t) t .nothing (by simp [outer])
  have m : min k (edges t) ≤ edges t := Nat.min_le_right _ _
  have u := unitPos (min k (edges t))
  simp only [decide, ops_bind, step_ops, countEdges_val, powers_val]
  generalize min k (edges t) = K at *
  generalize edges t = e at *
  generalize unitCost K = U at *
  have a : 26 * (U * (2 * e + 1)) + e + 5 ≤ 57 * (U * (e + 1)) := by
    have : e + 1 ≤ U * (e + 1) := Nat.le_mul_of_pos_left _ u
    rw [show 2 * e + 1 = (e + 1) + e by omega, Nat.mul_add]
    have : U * e ≤ U * (e + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have b := Nat.mul_le_mul_left (e + 1) a
  have d : e + 1 ≤ (e + 1) * (U * (e + 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos u (Nat.succ_pos _))
  rw [Nat.mul_left_comm (e + 1) 57] at b
  rw [Nat.mul_assoc (e + 1), Nat.mul_comm (e + 1) U]
  omega

/-! ## Sizes -/

theorem max_le {a b B : Nat} : max a b ≤ B ↔ a ≤ B ∧ b ≤ B := Nat.max_le

theorem largest_small {ds : List Nat} {B : Nat} (h : ∀ d ∈ ds, d ≤ B) :
    ∀ d ∈ (_root_.largest ds).1 :: (_root_.largest ds).2, d ≤ B := by
  by_cases e : ds = []
  · subst e; simp [_root_.largest]
  · exact fun d m => h d ((largestOK ds e).1.mem_iff.mpr m)

theorem largest_big {ds : List Nat} {B : Nat} (h : ∀ d ∈ ds, d ≤ B) :
    (largest ds).big ≤ B := by
  induction ds with
  | nil => simp [largest]
  | cons x xs ih =>
    have t : ∀ d ∈ xs, d ≤ B := fun d m => h d (List.mem_cons_of_mem _ m)
    have a := ih t
    have b := largest_small t (_root_.largest xs).1 (List.mem_cons_self ..)
    have c := h x (List.mem_cons_self ..)
    simp only [largest, big_bind, step_big, atMost_big, largest_val, max_le]
    refine ⟨Nat.zero_le _, a, ⟨b, c⟩, ?_⟩
    split <;> simp

theorem pay_small {ds : List Nat} {B : Nat} (p : Nat) (h : ∀ d ∈ ds, d ≤ B) :
    ∀ d ∈ _root_.pay p ds, d ≤ B := by
  have l := largest_small h
  intro d m
  simp only [_root_.pay, List.mem_cons] at m
  rcases m with e | m
  · have := l _ (List.mem_cons_self ..); omega
  · exact l d (List.mem_cons_of_mem _ m)

theorem pay_big {ds : List Nat} {p B : Nat} (hp : p ≤ B) (h : ∀ d ∈ ds, d ≤ B) :
    (pay p ds).big ≤ B := by
  have l := largest_small h _ (List.mem_cons_self ..)
  simp only [pay, big_bind, step_big, minus_big, big_pure, largest_val, max_le]
  exact ⟨Nat.zero_le _, largest_big h, ⟨l, hp⟩, Nat.zero_le _⟩

theorem allZero_big {ds : List Nat} {B : Nat} (h : ∀ d ∈ ds, d ≤ B) :
    (allZero ds).big ≤ B := by
  induction ds with
  | nil => simp [allZero]
  | cons x xs ih =>
    have a := ih fun d m => h d (List.mem_cons_of_mem _ m)
    have c := h x (List.mem_cons_self ..)
    simp only [allZero, big_bind, step_big, atMost_big, max_le]
    refine ⟨Nat.zero_le _, ⟨c, Nat.zero_le _⟩, ?_⟩
    split
    · exact a
    · simp

theorem greedy_big {k B : Nat} (hk : 2^k ≤ B) {ds : List Nat} (h : ∀ d ∈ ds, d ≤ B) :
    (greedy (twos k) ds).big ≤ B := by
  induction k generalizing ds with
  | zero => simp only [twos, greedy, big_bind, step_big, max_le]; exact ⟨Nat.zero_le _, allZero_big h⟩
  | succ k ih =>
    have q : 2^k ≤ B := by rw [Nat.pow_succ] at hk; omega
    simp only [twos, greedy, big_bind, step_big, pay_val, max_le]
    exact ⟨Nat.zero_le _, pay_big q h, ih q (pay_small _ h)⟩

theorem low_lt (k : Nat) (ds : List Nat) : _root_.low k ds < 2^k := by
  induction k generalizing ds with
  | zero => simp [_root_.low]
  | succ k ih =>
    have a := ih ds
    have b := ih (_root_.pay (2^k) ds)
    rw [_root_.low, Nat.pow_succ]
    split <;> omega

theorem low_big {k B : Nat} (hk : 2^k ≤ B) {ds : List Nat} (h : ∀ d ∈ ds, d ≤ B) :
    (low (twos k) ds).big ≤ B := by
  induction k generalizing ds with
  | zero => simp [twos, low]
  | succ k ih =>
    have q : 2^k ≤ B := by rw [Nat.pow_succ] at hk; omega
    have l := low_lt k (_root_.pay (2^k) ds)
    rw [Nat.pow_succ] at hk
    simp only [twos, low, big_bind, step_big, max_le]
    refine ⟨Nat.zero_le _, greedy_big q h, ?_⟩
    split
    · exact ih q h
    · simp only [big_bind, pay_val, low_val, plus_big, max_le]
      exact ⟨pay_big q h, ih q (pay_small _ h), by omega⟩

theorem priceOption_big {k B : Nat} (hk : 2^k ≤ B) {d : Option (List Nat)}
    (h : ∀ ds, d = some ds → ∀ x ∈ ds, x ≤ B) : (priceOption (twos k) d).big ≤ B := by
  cases d with
  | none => simp [priceOption]
  | some ds =>
    have g := greedy_big hk (h ds rfl)
    have l := low_big hk (h ds rfl)
    simp only [priceOption, price, big_bind, step_big, max_le]
    refine ⟨Nat.zero_le _, g, ?_⟩
    split <;> simp only [big_bind, big_pure, max_le]
    · exact ⟨l, Nat.zero_le _⟩
    · exact Nat.zero_le _

theorem price_lt {k m : Nat} {d : Option (List Nat)} (h : d.bind (_root_.price k) = some m) :
    m < 2^k := by
  cases d with
  | none => cases h
  | some ds =>
    simp only [Option.bind_some, _root_.price] at h
    split at h
    · cases h; exact low_lt k ds
    · cases h

theorem cheaper_lt {x y : Option Nat} {m B : Nat} (hx : ∀ m, x = some m → m < B)
    (hy : ∀ m, y = some m → m < B) (h : _root_.cheaper x y = some m) : m < B := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp only [_root_.cheaper] at h
  · cases h
  · exact hy m h
  · exact hx m h
  · cases h
    have := hx x rfl
    omega

theorem eval_small (k : Nat) (t : T) :
    (∀ ds, demands k (black t) = some ds → ∀ x ∈ ds, x ≤ 2^k) ∧
    ∀ m, best k (white t) = some m → m < 2^k := by
  induction t with
  | tip =>
    refine ⟨fun ds h => ?_, fun m h => ?_⟩
    · simp only [black, demands, Option.some.injEq] at h
      subst h; simp
    · simp [white, best] at h
  | add a b ia ib =>
    refine ⟨fun ds h => ?_, fun m h => ?_⟩
    · cases ea : demands k (black a) with
      | none => simp [black, demands, ea] at h
      | some es =>
        cases eb : best k (white b) with
        | none => simp [black, demands, ea, eb] at h
        | some m =>
          simp only [black, demands, ea, eb, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some, Option.some.injEq] at h
          subst h
          intro x q
          rcases List.mem_cons.mp q with e | q
          · have := ib.2 m eb; omega
          · exact ia.1 es ea x q
    · simp only [white, best] at h
      exact cheaper_lt (fun m => price_lt) ia.2 h

theorem cheaper_big {x y : Option Nat} {B : Nat} (hx : ∀ m, x = some m → m < B)
    (hy : ∀ m, y = some m → m < B) : (cheaper x y).big ≤ B := by
  rcases x with _ | x <;> rcases y with _ | y
  · simp [cheaper]
  · simp [cheaper]
  · simp [cheaper]
  · have := hx x rfl
    have := hy y rfl
    simp only [cheaper, big_bind, step_big, atMost_big, max_le]
    refine ⟨Nat.zero_le _, ⟨by omega, by omega⟩, ?_⟩
    split <;> simp

theorem extend_big {x : Option (List Nat)} {y : Option Nat} {B : Nat}
    (hy : ∀ m, y = some m → m < B) : (extend x y).big ≤ B := by
  rcases x with _ | x <;> rcases y with _ | y
  · simp [extend]
  · simp [extend]
  · simp [extend]
  · have := hy y rfl
    simp only [extend, big_bind, step_big, plus_big, big_pure, max_le]
    exact ⟨Nat.zero_le _, by omega, Nat.zero_le _⟩

theorem eval_big (k : Nat) (t : T) : (eval (twos k) t).big ≤ 2^k := by
  induction t with
  | tip => simp [eval]
  | add a b ia ib =>
    simp only [eval, big_bind, step_big, eval_val, priceOption_val, big_pure, max_le]
    exact ⟨Nat.zero_le _, ia, ib, extend_big (eval_small k b).2,
      priceOption_big (Nat.le_refl _) (eval_small k b).1,
      cheaper_big (fun m => price_lt) (eval_small k a).2, Nat.zero_le _⟩

theorem plug_big (o : Outside) (x : T) : (plug o x).big = 0 := by
  induction o generalizing x with
  | nothing => simp [plug]
  | left o b ih => simp [plug, ih]
  | right a o ih => simp [plug, ih]

theorem search_big (k : Nat) (t : T) (o : Outside) : (search (twos k) t o).big ≤ 2^k := by
  induction t generalizing o with
  | tip =>
    simp only [search, tryRoot, big_bind, step_big, plug_big, eval_val, big_pure, max_le]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, eval_big k _,
      priceOption_big (Nat.le_refl _) (eval_small k _).1, Nat.zero_le _⟩
  | add a b ia ib =>
    simp only [search, big_bind, step_big, big_pure, max_le]
    exact ⟨Nat.zero_le _, ia _, ib _, Nat.zero_le _⟩

theorem countEdges_big (t : T) : (countEdges t).big ≤ edges t := by
  induction t with
  | tip => simp [countEdges]
  | add a b ia ib =>
    simp only [countEdges, big_bind, step_big, countEdges_val, plus_big, plus_val, edges, max_le]
    omega

theorem powers_big (k : Nat) : (powers k).big ≤ 2^k := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    have p : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [powers, big_bind, step_big, powers_val, max_le]
    refine ⟨Nat.zero_le _, Nat.le_trans ih p, ?_⟩
    cases k with
    | zero => simp [twos, double]
    | succ k =>
      simp only [twos, double, big_bind, step_big, plus_big, big_pure, max_le]
      refine ⟨Nat.zero_le _, ?_, Nat.zero_le _⟩
      rw [Nat.pow_succ, Nat.pow_succ]; omega

theorem decide_big (t : T) (k : Nat) :
    (decide t k).big ≤ 2^(min k (edges t)) * (edges t + 1) := by
  have p : 1 ≤ 2^(min k (edges t)) := Nat.one_le_two_pow
  have a : edges t ≤ 2^(min k (edges t)) * (edges t + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ p)
  have b : 2^(min k (edges t)) ≤ 2^(min k (edges t)) * (edges t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [decide, big_bind, step_big, countEdges_val, powers_val, max_le]
  exact ⟨Nat.le_trans (countEdges_big t) a, Nat.zero_le _, Nat.le_trans (powers_big _) b,
    Nat.le_trans (search_big _ _ _) b⟩

/-! ## The value -/

theorem firstFrom_val (t : T) (tries j : Nat) (v : Nat) :
    (firstFrom t tries j).val = some v ↔ ∃ i, v = i+1 ∧ j ≤ i ∧ i < j + tries ∧
      decision t i = true ∧ ∀ l, j ≤ l → l < i → ¬decision t l = true := by
  induction tries generalizing j with
  | zero =>
    simp only [firstFrom, val_bind, val_pure]
    exact ⟨fun h => (nomatch h), fun ⟨i, _, a, b, _⟩ => by omega⟩
  | succ n ih =>
    simp only [firstFrom, val_bind, decide_val, plus_val]
    split
    · rename_i h
      simp only [val_pure, Option.some.injEq]
      constructor
      · intro e
        exact ⟨j, e.symm, Nat.le_refl _, by omega, h, fun l a b => by omega⟩
      · rintro ⟨i, e, a, b, d, m⟩
        by_cases q : i = j
        · omega
        · exact (m j (Nat.le_refl _) (by omega) h).elim
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨i, e, a, b, d, m⟩
        refine ⟨i, e, by omega, by omega, d, fun l p q => ?_⟩
        by_cases r : l = j
        · subst r; exact h
        · exact m l (by omega) q
      · rintro ⟨i, e, a, b, d, m⟩
        have : i ≠ j := by rintro rfl; exact h d
        exact ⟨i, e, by omega, by omega, d, fun l p q => m l (by omega) q⟩

theorem speed_val (bdk : BDK35) (t : T) (v : Nat) :
    (speed t).val = some v ↔ TreeGame.speedIs t v := by
  have w (k : Nat) : decision t k = true ↔ TreeGame.wins t (k+1) :=
    (treeThreshold bdk t k).trans (valueIff t k)
  simp only [speed, val_bind, countEdges_val, plus_val, firstFrom_val]
  constructor
  · rintro ⟨i, rfl, _, _, d, m⟩
    refine ⟨(w i).mp d, fun l q => ?_⟩
    cases l with
    | zero => exact TreeGame.zero t
    | succ l => exact fun h => m l (Nat.zero_le _) (by omega) ((w l).mpr h)
  · rintro ⟨h, m⟩
    cases v with
    | zero => exact (TreeGame.zero t h).elim
    | succ i =>
      refine ⟨i, rfl, Nat.zero_le _, ?_, (w i).mpr h,
        fun l _ q g => m (l+1) (by omega) ((w l).mp g)⟩
      apply Classical.byContradiction
      intro no
      have e : decision t (edges t) = decision t i := by
        simp only [decision, Nat.min_self, Nat.min_eq_right (show edges t ≤ i by omega)]
      exact m (edges t + 1) (by omega) ((w (edges t)).mp (e.trans ((w i).mpr h)))

theorem unit_le {t : T} {k : Nat} :
    unitCost (min k (edges t)) ≤ (edges t + 1) * (edges t + 1) :=
  Nat.mul_le_mul (Nat.succ_le_succ (Nat.min_le_right ..)) (Nat.succ_le_succ (Nat.min_le_right ..))

theorem firstFrom_ops (t : T) (tries j : Nat) : (firstFrom t tries j).ops ≤
    tries * (72 * ((edges t + 1) * (edges t + 1) * ((edges t + 1) * (edges t + 1)))) + 1 := by
  induction tries generalizing j with
  | zero => simp [firstFrom]
  | succ n ih =>
    have a := decide_ops t j
    have b := Nat.mul_le_mul_left ((edges t + 1) * (edges t + 1)) (unit_le (t := t) (k := j))
    have c : 1 ≤ (edges t + 1) * (edges t + 1) * ((edges t + 1) * (edges t + 1)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have d := ih (j+1)
    simp only [firstFrom, ops_bind, step_ops, plus_ops, plus_val]
    rw [Nat.succ_mul]
    split <;> (try simp only [ops_pure]) <;> omega

theorem speed_ops (t : T) : (speed t).ops ≤ 80 * (edges t + 1)^5 := by
  have a := firstFrom_ops t (edges t + 1) 0
  have c := countEdges_ops t
  have e : (edges t + 1) * (72 * ((edges t + 1) * (edges t + 1) * ((edges t + 1) *
      (edges t + 1)))) = 72 * (edges t + 1)^5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm _ 72]
  have p : edges t + 1 ≤ (edges t + 1)^5 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  rw [e] at a
  simp only [speed, ops_bind, plus_ops, countEdges_val, plus_val]
  omega

theorem firstFrom_big (t : T) (tries j : Nat) (h : j + tries ≤ edges t + 1) :
    (firstFrom t tries j).big ≤ 2^(edges t) * (edges t + 1) := by
  have p : 1 ≤ 2^(edges t) := Nat.one_le_two_pow
  have q : edges t + 1 ≤ 2^(edges t) * (edges t + 1) := Nat.le_mul_of_pos_left _ p
  induction tries generalizing j with
  | zero => simp [firstFrom]
  | succ n ih =>
    have a := Nat.le_trans (decide_big t j) (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (Nat.min_le_right j (edges t))))
    simp only [firstFrom, big_bind, step_big, plus_big, plus_val, max_le]
    refine ⟨Nat.zero_le _, a, by omega, ?_⟩
    split
    · simp
    · exact ih (j+1) (by omega)

theorem speed_big (t : T) : (speed t).big ≤ 2^(edges t) * (edges t + 1) := by
  have p : 1 ≤ 2^(edges t) := Nat.one_le_two_pow
  have q : edges t + 1 ≤ 2^(edges t) * (edges t + 1) := Nat.le_mul_of_pos_left _ p
  simp only [speed, big_bind, plus_big, countEdges_val, plus_val, max_le]
  exact ⟨by have := countEdges_big t; omega, by omega, firstFrom_big t _ 0 (by omega)⟩

end Cost
