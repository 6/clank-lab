import FiniteArithmetic

open WengGenusTwo.FiniteArithmetic

private def rankTwoControl : Totals := totals 3 2 6 2

private def recover : Bool :=
  let precedingMass := atOrZero rankTwoControl.mass 1
  let currentMass := atOrZero rankTwoControl.mass 2
  let (a, b) := coefficients 3 2 rankTwoControl 2
  precedingMass == 12 && currentMass == 220 && a == 14 / 3 && b == 18 && checkValues 9 precedingMass a b

private def corruptedControl : Bool :=
  let d := atOrZero rankTwoControl.mass 1
  let b := (coefficients 3 2 rankTwoControl 2).2
  checkValues 9 d 13 b

private def runField (q : ℕ) : IO UInt32 := do
  unless fields.contains q do
    IO.eprintln s!"REJECT field outside the frozen inventory: {q}"
    return 2
  if checkField q then
    IO.println s!"OK {q} {(candidates q).length}"
    return 0
  let failed := (candidates q).find? fun (u, w) => !checkInput q u w
  IO.eprintln s!"REJECT field {q}, failing input {failed}"
  return 1

private def runAll : IO UInt32 := do
  unless recover && !corruptedControl do
    IO.eprintln "REJECT finite arithmetic controls"
    return 1
  for q in fields do
    let status ← runField q
    if status != 0 then
      return status
  return 0

def main : List String → IO UInt32
  | ["--all"] => runAll
  | ["--inventory"] => do
    for q in fields do
      IO.println s!"{q} {(candidates q).length}"
    return 0
  | ["--control"] => do
    unless recover do
      IO.eprintln "REJECT rank-two recovery"
      return 1
    IO.println "OK (q,n,u,v)=(3,2,2,6), preceding_mass=12, mass=220, a=14/3, b=18"
    return 0
  | ["--corrupt-control"] => do
    if corruptedControl then
      IO.eprintln "UNEXPECTED accepted coefficient corruption"
      return 0
    IO.eprintln "REJECT corrupted first coefficient at q=3, rank 2"
    return 1
  | [field] => do
    match field.toNat? with
    | some q => runField q
    | none =>
      IO.eprintln "REJECT expected a field order"
      return 2
  | _ => do
    IO.eprintln "Usage: Replay.lean FIELD | --all | --inventory | --control | --corrupt-control"
    return 2
