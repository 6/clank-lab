-- Finite tables for extending a coloring across a 4-cycle.
import Lean

namespace Tiny
open Lean Meta Elab Tactic

variable (a b : Prop)

theorem andL : (a ∧ b) → ¬a → False := fun h n => n h.1
theorem andR : (a ∧ b) → ¬b → False := fun h n => n h.2
theorem andI : ¬(a ∧ b) → a → b → False := fun n x y => n ⟨x,y⟩
theorem orL : ¬(a ∨ b) → a → False := fun n x => n (.inl x)
theorem orR : ¬(a ∨ b) → b → False := fun n x => n (.inr x)
theorem orE : (a ∨ b) → ¬a → ¬b → False := fun h n m => h.elim n m
theorem notI : ¬¬a → ¬a → False := fun h n => h n
theorem notE : ¬a → a → False := fun n h => n h
theorem iffL : (a ↔ b) → a → ¬b → False := fun h x n => n (h.mp x)
theorem iffR : (a ↔ b) → b → ¬a → False := fun h x n => n (h.mpr x)
theorem iffI : ¬(a ↔ b) → a → b → False := fun h x y => h ⟨fun _ => y,fun _ => x⟩
theorem iffN : ¬(a ↔ b) → ¬a → ¬b → False :=
  fun h x y => h ⟨fun i => (x i).elim,fun i => (y i).elim⟩
theorem impL : ¬(a → b) → ¬a → False := fun n h => n (fun x => (h x).elim)
theorem impR : ¬(a → b) → b → False := fun n y => n (fun _ => y)
theorem impE : (a → b) → a → ¬b → False := fun f x n => n (f x)
theorem tru : ¬True → False := fun n => n trivial
theorem fls : False → False := id

structure Clause where
  lits : Array Int
  pf : Expr
  deriving Inhabited
structure State where
  ids : Std.HashMap Expr Int := {}
  atoms : Array Expr := #[mkConst ``False]
  db : Array Clause := #[default]

abbrev Build := StateRefT State MetaM
def add (lits : Array Int) (pf : Expr) : Build Unit :=
  modify fun s => {s with db := s.db.push ⟨lits,pf⟩}

partial def encode (p : Expr) : Build Int := do
  let p := p.consumeMData
  if let some n := (← get).ids[p]? then return n
  let n := Int.ofNat (← get).atoms.size
  modify fun s => {s with ids := s.ids.insert p n, atoms := s.atoms.push p}
  if p.isConstOf ``True then add #[n] (mkConst ``tru)
  else if p.isConstOf ``False then add #[-n] (mkConst ``fls)
  else if p.isAppOfArity ``Not 1 then
    let a := p.appArg!
    let x ← encode a
    add #[n,x] (mkApp (mkConst ``notI) a)
    add #[-n,-x] (mkApp (mkConst ``notE) a)
  else if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 || p.isAppOfArity ``Iff 2 ||
      (← if p.isArrow then isProp p.bindingDomain! else pure false) then
    let (a,b) := if p.isArrow then (p.bindingDomain!,p.bindingBody!) else (p.appFn!.appArg!,p.appArg!)
    let x ← encode a
    let y ← encode b
    let f := fun m => mkApp2 (mkConst m) a b
    if p.isAppOf ``And then
      add #[-n,x] (f ``andL)
      add #[-n,y] (f ``andR)
      add #[n,-x,-y] (f ``andI)
    else if p.isAppOf ``Or then
      add #[n,-x] (f ``orL)
      add #[n,-y] (f ``orR)
      add #[-n,x,y] (f ``orE)
    else if p.isAppOf ``Iff then
      add #[-n,-x,y] (f ``iffL)
      add #[-n,-y,x] (f ``iffR)
      add #[n,-x,-y] (f ``iffI)
      add #[n,x,y] (f ``iffN)
    else
      add #[n,x] (f ``impL)
      add #[n,-y] (f ``impR)
      add #[-n,-x,y] (f ``impE)
  return n

def solve (st : State) : MetaM String := do
  IO.FS.withTempFile fun h path => IO.FS.withTempFile fun _ out => do
    h.putStrLn s!"p cnf {st.atoms.size-1} {st.db.size-1}"
    for cl in st.db[1...*] do
      h.putStrLn (String.intercalate " " (cl.lits.toList.map toString) ++ " 0")
    h.flush
    let r ← IO.Process.output {cmd := ((← Lean.getBuildDir) / "bin" / "cadical").toString, args := #["--plain","-q","--lrat","--no-binary",path.toString,out.toString]}
    unless r.exitCode == 20 do throwError "SAT or solver failure: {r.stdout.take 120} {r.stderr.take 120}"
    IO.FS.readFile out

def lit (st : State) (i : Int) : Expr :=
  if i > 0 then st.atoms[i.natAbs]! else mkNot st.atoms[i.natAbs]!

def derive (st : State) (db : Array Clause) (ls hints : Array Int) : MetaM Expr := do
  let mut env : Std.HashMap Int Expr := {}
  let mut vars := #[]
  for l in ls do
    let x := mkFVar (← mkFreshFVarId)
    vars := vars.push x
    env := env.insert (-l) x
  for hint in hints do
    let cl := db[hint.natAbs]!
    let mut term := cl.pf
    let mut unset := 0
    let mut tmp := mkConst ``False
    for l in cl.lits do
      if let some val := env[-l]? then term := mkApp term val
      else
        if unset != 0 && unset != l then throwError "not unit {hint}"
        if unset == 0 then
          tmp := mkFVar (← mkFreshFVarId)
          unset := l
        term := mkApp term tmp
    if unset == 0 then
      term := term.abstract vars
      for l in ls.reverse do term := mkLambda `h .default (lit st (-l)) term
      return term
    term := mkLambda `h .default (lit st (-unset)) (term.abstract #[tmp])
    if unset > 0 then
      term := mkApp2 (mkConst ``Classical.byContradiction) (lit st unset) term
    env := env.insert unset term
  throwError "no conflict"

def replay (st : State) (data : String) : MetaM Expr := do
  let mut db := st.db
  let mut vars := #[]
  let mut proofs : Array (Expr × Expr) := #[]
  for line in data.splitOn "\n" do
    if line.isEmpty || line.contains "d" then continue
    let ns := ((line.splitOn " ").filterMap String.toInt?).toArray
    let id := ns[0]!.natAbs
    let i := ns.idxOf 0
    let ls := ns.extract 1 i
    let hints := ns.extract (i+1) (ns.size-1)
    let mut body := (← derive st db ls hints).abstract vars
    if ls.isEmpty then
      for (ty,pf) in proofs.reverse do body := mkLet `clause ty pf body
      return body
    let mut ty := mkConst ``False
    for l in ls.reverse do ty := mkForall `h .default (lit st (-l)) ty
    let x := mkFVar (← mkFreshFVarId)
    vars := vars.push x
    proofs := proofs.push (ty,body)
    while db.size < id do db := db.push default
    unless id == db.size do throwError "unexpected ID"
    db := db.push ⟨ls,x⟩
  throwError "no empty clause"

elab "tiny" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_,st) ← (do
    for h in ← getLCtx do
      if h.isImplementationDetail || !(← isProp h.type) then continue
      let id ← encode (← instantiateMVars h.type)
      add #[id] (mkLambda `n .default (mkNot h.type) (mkApp (mkBVar 0) h.toExpr))
    let id ← encode t
    add #[-id] (mkFVar (← mkFreshFVarId))
    : Build Unit).run {}
  let x := st.db.back!.pf
  let pf ← replay st (← solve st)
  let term := mkLambda `n .default (mkNot t) (pf.abstract #[x])
  g.assign (mkApp2 (mkConst ``Classical.byContradiction) t term)
end Tiny
