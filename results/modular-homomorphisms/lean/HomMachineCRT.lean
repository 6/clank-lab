import HomCRT
import HomCommonInput
import HomRelCode
import Mathlib.Data.Finset.Sort

/-! Actual fixed-modulus oracle machines on a common encoded input. -/
open HomHardness HomHardness.CommonInput

namespace HomCRT
noncomputable section

/-- Enumerate the distinct prime divisors in increasing order; the empty family handles modulus one. -/
def primeIndex (m : ℕ) : Fin m.primeFactors.card ≃o m.primeFactors :=
  m.primeFactors.orderIsoOfFin rfl

def factor (m : ℕ) (i : Fin m.primeFactors.card) := pp m (primeIndex m i).val

theorem factor_pos (m : ℕ) (i : Fin m.primeFactors.card) : 0 < factor m i :=
  pow_pos (Nat.prime_of_mem_primeFactors (primeIndex m i).property).pos _

theorem factor_le (m : ℕ) (hm : 0 < m) (i : Fin m.primeFactors.card) : factor m i ≤ m :=
  Nat.le_of_dvd hm (Nat.ordProj_dvd _ _)

/-- The input and its bit code stay fixed when reducing the answer. -/
def modProblem (A : CountingProblem) (m : ℕ) : CountingProblem :=
  ⟨A.Input, A.encode, fun x => A.value x % m⟩

def coordinateFamily (A : CountingProblem) (m : ℕ) (i : Fin m.primeFactors.card) : CountingProblem :=
  modProblem A (factor m i)

def coords (m : ℕ) (hm : 0 < m) (n : ℕ) : Answers m.primeFactors.card m :=
  fun i => ⟨n % factor m i, Nat.lt_succ_of_le ((Nat.mod_lt _ (factor_pos m i)).le.trans (factor_le m hm i))⟩

def table (m : ℕ) (hm : 0 < m) (v : Answers m.primeFactors.card m) : Fin (m+1) :=
  let r := fun p => if h : p ∈ m.primeFactors then (v ((primeIndex m).symm ⟨p,h⟩)).val else 0
  ⟨combine m r % m, Nat.lt_succ_of_le (Nat.mod_lt _ hm).le⟩

theorem table_coords (m : ℕ) (hm : 0 < m) (n : ℕ) : (table m hm (coords m hm n)).val = n % m := by
  dsimp only [table]
  rw [combine_correct m n hm.ne']
  · exact Nat.mod_mod n m
  · intro p hp
    simp only [dif_pos hp, coords, factor, OrderIso.apply_symm_apply]

/-- The single tagged oracle supplies every prime-power coordinate. The machine
writes and reads the unary query and answer words and applies a finite CRT lookup. -/
theorem mod_to_primePowers (A : CountingProblem) (hA : Function.Injective A.encode)
    (m : ℕ) (hm : 0 < m) :
    PolyTuringLe (modProblem A m) (taggedFamily (coordinateFamily A m)) := by
  exact polyTuringLe_lookup _ _ (fun _ => hA) (fun _ x => x) (fun x => coords m hm (A.value x))
    (fun _ _ => rfl) (fun _ _ => rfl) (table m hm) (fun x => table_coords m hm (A.value x))

/-- A coordinate uses a single untagged query and reduces its bounded answer. -/
theorem primePower_to_mod (A : CountingProblem) (hA : Function.Injective A.encode)
    (m : ℕ) (hm : 0 < m) (i : Fin m.primeFactors.card) :
    PolyTuringLe (coordinateFamily A m i) (modProblem A m) := by
  let v : A.Input → Fin (m+1) := fun x => ⟨A.value x % m, Nat.lt_succ_of_le (Nat.mod_lt _ hm).le⟩
  exact polyTuringLe_post _ _ hA (fun x => x) (fun _ => rfl) v (fun _ => rfl)
    (fun x => coords m hm x.val i)
    (fun x => project_mod m _ (A.value x) hm.ne' (primeIndex m i).property)

end
end HomCRT

namespace HomRelCode
open HomTransfer HomExplicitSAT
variable {σ : Signature.{0}} {h : ℕ}

/-- Common unrestricted homomorphism count, prior to choosing the modulus. -/
noncomputable def plainCount (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r h)) : CountingProblem :=
  ⟨Input σ, Input.encode symbols, fun g =>
    Nat.card {f : Fin g.vertices → Fin h // Preserves (source g.rows) (target bad) f}⟩

theorem plain_mod_to_primePowers (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r h)) (m : ℕ) (hm : 0 < m) :
    PolyTuringLe (plainProblem symbols bad m)
      (taggedFamily (fun i => plainProblem symbols bad (HomCRT.factor m i))) :=
  HomCRT.mod_to_primePowers (plainCount symbols bad) (prefix_injective (input_prefix symbols hs)) m hm

theorem plain_primePower_to_mod (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r h)) (m : ℕ) (hm : 0 < m) (i : Fin m.primeFactors.card) :
    PolyTuringLe (plainProblem symbols bad (HomCRT.factor m i)) (plainProblem symbols bad m) :=
  HomCRT.primePower_to_mod (plainCount symbols bad) (prefix_injective (input_prefix symbols hs)) m hm i

end HomRelCode

#print axioms HomCRT.table_coords
#print axioms HomCRT.mod_to_primePowers
#print axioms HomCRT.primePower_to_mod
#print axioms HomRelCode.plain_mod_to_primePowers
#print axioms HomRelCode.plain_primePower_to_mod
