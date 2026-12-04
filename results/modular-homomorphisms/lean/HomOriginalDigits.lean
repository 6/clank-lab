import HomPhysicalComposite
import HomTemplateDigitEndpoint

/-! A constant table recombines the physically counted base-prime digits. -/
namespace HomPhysicalTransfer
open HomHardness HomHardness.ScalarTables HomTransfer HomRelCode HomExplicitSAT
open HomDigits HomRelDigits HomDigitLabels HomDigitLabels.TemplateEndpoint
open scoped BigOperators

noncomputable section
variable {sig : Signature.{0}} {h : ℕ}

def digitProblem (symbols : List sig.Symbol) (bad : ∀ r,List (Row sig r h)) (p b : ℕ) :
    CountingProblem :=
  scalar (Input.encode symbols) (fun x =>
    (∑ g : Fin b → DifferenceGuess (Fin h) x.vertices,
      PinArray.wordCall (standardOracle (pinnedProblem symbols bad p)) symbols g x.rows
        (fun _ => none)) % p)

theorem full_of_digits [Fintype sig.Symbol] (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) {p a : ℕ} (hp : p.Prime)
    (digits : ∀ b,PolyTuringLe (digitProblem symbols bad p b) (pinnedProblem symbols bad p)) :
    PolyTuringLe (plainProblem symbols bad (p^a)) (pinnedProblem symbols bad p) := by
  let values (x : Input sig) (i : Fin a) : Fin (p+1) :=
    ⟨(digitProblem symbols bad p (p^i.val-1)).value x,
      Nat.lt_succ_of_le (Nat.mod_lt _ hp.pos).le⟩
  let combine (v : Fin a → Fin (p+1)) : Fin (p^a+1) :=
    ⟨(∑ i : Fin a,p^i.val * (v i).val) % p^a,
      Nat.lt_succ_of_le (Nat.mod_lt _ (pow_pos hp.pos _)).le⟩
  have hh := table_reduce (b' := p) (Input.encode symbols) (prefix_injective (input_prefix symbols hs))
    (pinnedProblem symbols bad p) (prefix_injective (pins_prefix symbols hs))
    (fun _ => (Nat.mod_lt _ hp.pos).le) values combine (fun i => digits (p^i.val-1))
  have he (x : Input sig) : (combine (values x)).val = (plainProblem symbols bad (p^a)).value x := by
    let term (i : ℕ) := p^i * (digitProblem symbols bad p (p^i-1)).value x
    change (∑ i : Fin a,term i.val) % p^a = _
    rw [Fin.sum_univ_eq_sum_range]
    change wordLift (h:=h) symbols p a (standardOracle (pinnedProblem symbols bad p)) x % p^a = _
    rw [wordLift_standard symbols hs bad hp x]
    exact Nat.mod_mod _ _
  rw [funext he] at hh
  exact hh

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.full_of_digits
