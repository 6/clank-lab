import Lean
import PositiveArithmetic

namespace Marin.Arithmetic
open Lean Meta Elab Tactic

private def nadd (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b
private def nle (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.le) a b

private abbrev Atoms := Array Expr
private abbrev Solver := StateT Atoms MetaM

private def atomIndex (e : Expr) : Solver Nat := do
  let atoms ← get
  for i in [:atoms.size] do
    if ← isDefEq atoms[i]! e then
      return i
  set (atoms.push e)
  return atoms.size

private def sumExpr (atoms : Atoms) (ids : List Nat) : Expr :=
  ids.foldr (fun i rest => nadd atoms[i]! rest) (mkNatLit 0)

/-- Sorted sums of natural-number atoms. Atom zero is the constant one. -/
private structure Sum where
  ids : List Nat
  proof : Expr

/-- Merge the summands and prove equality using associativity and commutativity. -/
private partial def merge (atoms : Atoms) (as bs : List Nat) : MetaM Sum := do
  match as, bs with
  | [], _ => return ⟨bs, ← mkAppM ``Nat.zero_add #[sumExpr atoms bs]⟩
  | _, [] => return ⟨as, ← mkAppM ``Nat.add_zero #[sumExpr atoms as]⟩
  | a :: aRest, b :: bRest =>
    if a ≤ b then
      let rest ← merge atoms aRest bs
      let assoc ← mkAppM ``Nat.add_assoc #[atoms[a]!, sumExpr atoms aRest, sumExpr atoms bs]
      let addProof ← mkAppM ``add_congr #[← mkEqRefl atoms[a]!, rest.proof]
      return ⟨a :: rest.ids, ← mkEqTrans assoc addProof⟩
    else
      let rest ← merge atoms as bRest
      let assoc ← mkAppM ``Nat.add_left_comm #[sumExpr atoms as, atoms[b]!, sumExpr atoms bRest]
      let addProof ← mkAppM ``add_congr #[← mkEqRefl atoms[b]!, rest.proof]
      return ⟨b :: rest.ids, ← mkEqTrans assoc addProof⟩

private def sumAdd (sa sb : Sum) : Solver Sum := do
  let merged ← merge (← get) sa.ids sb.ids
  let eq ← mkAppM ``add_congr #[sa.proof, sb.proof]
  return ⟨merged.ids, ← mkEqTrans eq merged.proof⟩

private def sumMul (k : Nat) (e : Expr) (s : Sum) : Solver Sum := do
  match k with
  | 0 => return ⟨[], ← mkAppM ``Nat.zero_mul #[e]⟩
  | k+1 =>
    let recSum ← sumMul k e s
    let result ← sumAdd recSum s
    let expand ← mkAppM ``Nat.succ_mul #[mkNatLit k, e]
    return ⟨result.ids, ← mkEqTrans expand result.proof⟩

private def bin (e : Expr) (f g : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity f 6 || e.isAppOfArity g 2 then
    let args := e.getAppArgs
    some (args[args.size - 2]!, args[args.size - 1]!)
  else
    none

private partial def normNat (e : Expr) : Solver Sum := do
  if let some n ← getNatValue? e then
    return ⟨List.replicate n 0, ← mkEqRefl e⟩
  if let some (a,b) := bin e ``HAdd.hAdd ``Nat.add then
    return ← sumAdd (← normNat a) (← normNat b)
  if e.isAppOfArity ``Nat.succ 1 then
    return ← sumAdd (← normNat e.appArg!) (← normNat (mkNatLit 1))
  if let some (a,b) := bin e ``HMul.hMul ``Nat.mul then
    if let some k ← getNatValue? a then
      return ← sumMul k b (← normNat b)
  let i ← atomIndex e
  let eq ← mkAppM ``Nat.add_zero #[e]
  return ⟨[i], ← mkEqSymm eq⟩

private partial def normInt (e : Expr) : MetaM Expr := do
  if let some n ← getIntValue? e then
    if n ≥ 0 then
      return ← mkAppM ``rep_nat #[mkNatLit n.toNat]
    return ← mkAppM ``rep_neg #[← mkAppM ``rep_nat #[mkNatLit n.natAbs]]
  if let some (a,b) := bin e ``HAdd.hAdd ``Int.add then
    return ← mkAppM ``rep_add #[← normInt a, ← normInt b]
  if let some (a,b) := bin e ``HSub.hSub ``Int.sub then
    return ← mkAppM ``rep_sub #[← normInt a, ← normInt b]
  if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.neg 1 then
    return ← mkAppM ``rep_neg #[← normInt e.appArg!]
  return ← mkAppM ``rep_atom #[e]

private inductive Comparison
  | le | lt | eq
  deriving BEq

private def compareView (e : Expr) : Option (Comparison × Expr × Expr × Expr) :=
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.isAppOfArity ``LE.le 4 then some (.le, args[0]!, args[2]!, args[3]!)
  else if e.isAppOfArity ``LT.lt 4 then some (.lt, args[0]!, args[2]!, args[3]!)
  else if e.isAppOfArity ``Eq 3 then some (.eq, args[0]!, args[1]!, args[2]!)
  else if e.isAppOfArity ``Nat.le 2 then some (.le, mkConst ``Nat, args[0]!, args[1]!)
  else none

/-- Return an equivalence to a natural-number comparison. Strictness is absorbed on the left. -/
private def natComparison (e : Expr) : MetaM (Option (Comparison × Expr × Expr × Expr)) := do
  let some (op, ty, a, b) := compareView e | return none
  let ty ← whnf ty
  if ty.isConstOf ``Nat then
    return some (if op == .eq then .eq else .le,
      if op == .lt then nadd a (mkNatLit 1) else a, b, mkApp (mkConst ``Iff.rfl) e)
  if ty.isConstOf ``Int then
    let lemma := match op with | .le => ``rep_le | .lt => ``rep_lt | .eq => ``rep_eq
    let iff ← mkAppM lemma #[← normInt a, ← normInt b]
    let rhs := (← inferType iff).appArg!
    let some (_, _, lhs, rhs) := compareView rhs | throwError "expected a translated comparison"
    return some (if op == .eq then .eq else .le, lhs, rhs, iff)
  return none

private structure Clause where
  left : List Nat
  right : List Nat
  proof : Expr

private partial def cancelLists (as bs : List Nat) : List Nat × List Nat × List Nat :=
  match as, bs with
  | [], _ => ([], bs, [])
  | _, [] => (as, [], [])
  | a :: aRest, b :: bRest =>
    if a == b then
      let (l,r,c) := cancelLists aRest bRest
      (l,r,a :: c)
    else if a < b then
      let (l,r,c) := cancelLists aRest bs
      (a :: l,r,c)
    else
      let (l,r,c) := cancelLists as bRest
      (l,b :: r,c)

private def normalClause (a b h : Expr) : Solver Clause := do
  let sa ← normNat a
  let sb ← normNat b
  let atoms ← get
  let (l,r,c) := cancelLists sa.ids sb.ids
  let hab ← mkAppM ``cast_le #[sa.proof, sb.proof, h]
  let ml ← merge atoms l c
  let mr ← merge atoms r c
  return ⟨l, r, ← mkAppM ``cancel_common #[ml.proof, mr.proof, hab]⟩

private def clauseOf (h : Expr) : Solver Clause := do
  let e := (← instantiateMVars (← inferType h)).consumeMData
  let eNorm ← whnf e
  let some (op, _, a, b) := (compareView e).orElse (fun _ => compareView eNorm) |
    throwError "expected an inequality, got {e}"
  normalClause (if op == .lt then nadd a (mkNatLit 1) else a) b h

private def tautological (c : Clause) : Bool := c.left.isEmpty
private def impossible (c : Clause) : Bool :=
  !c.left.isEmpty && c.left.all (· == 0) && c.right.isEmpty

private def join (c d : Clause) (n m : Nat) : Solver Clause := do
  let cproof ← mkAppM ``Nat.mul_le_mul_left #[mkNatLit n, c.proof]
  let dproof ← mkAppM ``Nat.mul_le_mul_left #[mkNatLit m, d.proof]
  let left ← mkAppM ``Nat.add_le_add #[cproof, dproof]
  clauseOf left

/-- Fourier-Motzkin elimination. Each derived row carries a kernel proof. -/
private def eliminate (clauses : Array Clause) (i : Nat) : Solver (Array Clause) := do
  let left := clauses.filter (fun c => c.left.contains i)
  let right := clauses.filter (fun c => c.right.contains i)
  let mut next := clauses.filter (fun c => !c.left.contains i && !c.right.contains i)
  for c in left do
    for d in right do
      let a := c.left.count i
      let b := d.right.count i
      let g := a.gcd b
      let result ← join c d (b / g) (a / g)
      if impossible result then
        return #[result]
      if !tautological result &&
          !next.any (fun e => e.left == result.left && e.right == result.right) then
        next := next.push result
  return next

private def solve (hyps : Array Expr) : Solver Expr := do
  let mut clauses ← hyps.mapM clauseOf
  let atoms ← get
  for i in [1:atoms.size] do
    clauses := clauses.push ⟨[], [i], ← mkAppM ``Nat.zero_le #[sumExpr atoms [i]]⟩
  for i in [1:atoms.size] do
    if let some c := clauses.find? impossible then
      return ← mkAppM ``Nat.not_succ_le_zero #[mkNatLit (c.left.length - 1), c.proof]
    clauses ← eliminate clauses i
  if let some c := clauses.find? impossible then
    return ← mkAppM ``Nat.not_succ_le_zero #[mkNatLit (c.left.length - 1), c.proof]
  throwError "no linear contradiction"

private def proveLe (a b : Expr) (hyps : Array Expr) : Solver Expr := do
  let proof ← withLocalDeclD `reverseBound (nle (nadd b (mkNatLit 1)) a) fun h => do
    mkLambdaFVars #[h] (← solve (hyps.push h))
  mkAppM ``Nat.le_of_not_gt #[proof]

private def proveGoal (goal : Expr) (hyps : Array Expr) : Solver Expr := do
  if goal.isConstOf ``False then
    return ← solve hyps
  let some (op, a, b, iff) ← natComparison goal | return ← mkFalseElim goal (← solve hyps)
  let p ← if op == .eq then
      mkAppM ``Nat.le_antisymm #[← proveLe a b hyps, ← proveLe b a hyps]
    else
      proveLe a b hyps
  mkAppM ``Iff.mpr #[iff, p]

private def withHyps (goal : Expr) (remaining : List Expr) (leHyps : Array Expr) : Solver Expr := do
  match remaining with
  | [] => proveGoal goal leHyps
  | h :: rest =>
    let e := (← instantiateMVars (← inferType h)).consumeMData
    if let some (op, _, _, iff) ← natComparison e then
      let p ← mkAppM ``Iff.mp #[iff, h]
      if op == .eq then
        let l ← mkAppM ``Nat.le_of_eq #[p]
        let r ← mkAppM ``Nat.le_of_eq #[← mkEqSymm p]
        return ← withHyps goal rest ((leHyps.push l).push r)
      return ← withHyps goal rest (leHyps.push p)
    let e ← whnf e
    if e.isForall && e.bindingBody!.isConstOf ``False then
      if let some (op, a, b, iff) ← natComparison e.bindingDomain! then
        let domain ← if op == .eq then mkEq a b else pure (nle a b)
        let neg ← withLocalDeclD `opposite domain fun p => do
          mkLambdaFVars #[p] (mkApp h (← mkAppM ``Iff.mpr #[iff, p]))
        if op == .eq then
          let disj ← mkAppM ``Nat.lt_or_gt_of_ne #[neg]
          let l ← withLocalDeclD `strictBound (nle (nadd a (mkNatLit 1)) b) fun p => do
            mkLambdaFVars #[p] (← withHyps goal rest (leHyps.push p))
          let r ← withLocalDeclD `strictBound (nle (nadd b (mkNatLit 1)) a) fun p => do
            mkLambdaFVars #[p] (← withHyps goal rest (leHyps.push p))
          return ← mkAppM ``Or.elim #[disj, l, r]
        let p ← mkAppM ``Nat.gt_of_not_le #[neg]
        return ← withHyps goal rest (leHyps.push p)
    withHyps goal rest leHyps

/-- Discharge the linear comparisons in the orbit proof using axiom-free proof terms.
The elaborator searches for a contradiction and the kernel checks the resulting term. -/
elab "marin_arith" : tactic => do
  evalTactic (← `(tactic| repeat intro))
  withMainContext do
    let goal ← getMainGoal
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let locals := (← getLCtx).getFVarIds.map mkFVar
    let (proof, _) ← (withHyps target locals.toList #[]).run #[mkNatLit 1]
    goal.assign proof
    replaceMainGoal []

end Marin.Arithmetic
