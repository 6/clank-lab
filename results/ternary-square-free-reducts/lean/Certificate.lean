import Lean

namespace TernaryReducts

def block : Fin 4 → List (Fin 3)
  | 0 => [0,1,2,1,0,2,0,1,2,0,2,1,2,0,1,0,2,1]
  | 1 => [0,1,2,1,0,2,1,2,0,1,2,1,0,1,2,0,2,1]
  | 2 => [0,1,2,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1]
  | _ => [0,1,2,1,0,2,1,2,0,1,0,2,0,1,2,0,2,1]

def letters : List (Fin 4) := [0, 1, 2, 3]

def cutsOK : Bool :=
  (List.range 17).all fun i =>
    ((letters.map (fun a => (block a).take (i+1))).eraseDups.length == 4) ||
    ((letters.map (fun a => (block a).drop (i+1))).eraseDups.length == 4)

def syncOK : Bool :=
  letters.all fun a => letters.all fun b => letters.all fun c =>
    (List.range 17).all fun i =>
      (((block a ++ block b).drop (i+1)).take 18) != block c

def noRun (p : Nat) : Nat → List (Fin 3) → List (Fin 3) → Bool
  | run, a :: as, b :: bs =>
    if a == b then (run + 1 < p) && noRun p (run+1) as bs
    else noRun p 0 as bs
  | _, _, _ => true

def windowsOK (a b : Fin 4) : Bool :=
  letters.all fun c => letters.all fun d => letters.all fun e =>
    let word := [a,b,c,d,e].flatMap block
    (List.range 35).all fun i =>
      i + 1 == 18 || noRun (i + 1) 0 word (word.drop (i + 1))

theorem cuts_cert : cutsOK = true := by decide +kernel
theorem sync_cert : syncOK = true := by decide +kernel
theorem windows_cert_00 : windowsOK 0 0 = true := by decide +kernel
theorem windows_cert_01 : windowsOK 0 1 = true := by decide +kernel
theorem windows_cert_02 : windowsOK 0 2 = true := by decide +kernel
theorem windows_cert_03 : windowsOK 0 3 = true := by decide +kernel
theorem windows_cert_10 : windowsOK 1 0 = true := by decide +kernel
theorem windows_cert_11 : windowsOK 1 1 = true := by decide +kernel
theorem windows_cert_12 : windowsOK 1 2 = true := by decide +kernel
theorem windows_cert_13 : windowsOK 1 3 = true := by decide +kernel
theorem windows_cert_20 : windowsOK 2 0 = true := by decide +kernel
theorem windows_cert_21 : windowsOK 2 1 = true := by decide +kernel
theorem windows_cert_22 : windowsOK 2 2 = true := by decide +kernel
theorem windows_cert_23 : windowsOK 2 3 = true := by decide +kernel
theorem windows_cert_30 : windowsOK 3 0 = true := by decide +kernel
theorem windows_cert_31 : windowsOK 3 1 = true := by decide +kernel
theorem windows_cert_32 : windowsOK 3 2 = true := by decide +kernel
theorem windows_cert_33 : windowsOK 3 3 = true := by decide +kernel

end TernaryReducts
