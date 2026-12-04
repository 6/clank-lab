import HomPhysicalDivision
import HomPhysicalForward

/-! Descending oracle reduction on the original word, with a separate fixed machine for each index. -/
namespace HomPhysicalTransfer
open HomTransfer HomHardness HomHardness.ScalarTables HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomCost HomRelDigits HomConcreteAnchor
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {m p a : ℕ}

private theorem decreases {n : ℕ} {i j : Fin n} (h : i<j) : n-j.val < n-i.val := by
  have := j.isLt
  have : i.val<j.val := h
  omega

/-- At a single index there is one original-host anchor and one anchor per strictly later target. -/
theorem oneStep (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (later : ∀ j : Later (actualSurvivors (target bad) p a) i,
      PolyTuringLe (plainProblem symbols (survivorBad (actualSurvivors (target bad) p a)[j.val]) (p^a))
        (plainProblem symbols bad (p^a))) :
    PolyTuringLe (pinnedFamily symbols (actualSurvivors (target bad) p a) p i)
      (plainProblem symbols bad (p^a)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨(pow_pos hp.pos _).ne'⟩
  let L := actualSurvivors (target bad) p a
  let H := target bad
  let C := plainProblem symbols bad (p^a)
  let enc := HomRelCode.Pins.encode (m := Nat.card L[i].Vertex) symbols
  let values := anchorVals (q := p^a) H L i
  have bound (z : C.Input) : C.value z ≤ p^a := (Nat.mod_lt _ (pow_pos hp.pos a)).le
  have term (key : Option (Later L i)) :
      PolyTuringLe (scalar enc (fun g => (values g key).val)) C := by
    cases key with
    | none =>
      exact count_reduce symbols hs L[i] H (Equiv.refl _) bad rfl
    | some j =>
      have h := count_reduce (q := p^a) symbols hs L[i] L[j.val].relations
        (vertexLabels L[j.val].Vertex) (survivorBad L[j.val]) (target_forbiddenRows _ _)
      exact h.trans_bounded _ _ _ (later j) (p^a) (p^a)
        (fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le) bound
  have hh := table_reduce enc (prefix_injective (pins_prefix symbols hs))
    C (prefix_injective (input_prefix symbols hs)) bound values (divide L i (actualDiagonals H hp i)) term
  have he := funext (divide_eq (a := a) H hp i)
  rw [he] at hh
  exact hh

/-- The proof descends through the actual normalized list. An ordinary call to a
later template uses its one-template digit lift and its previously constructed inverse machine. -/
theorem inverseOne_of_template (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    (digit : ∀ j : Fin (actualSurvivors (target bad) p a).length,
      PolyTuringLe (plainProblem symbols (survivorBad (actualSurvivors (target bad) p a)[j]) (p^a))
        (pinnedFamily symbols (actualSurvivors (target bad) p a) p j))
    (i : Fin (actualSurvivors (target bad) p a).length) :
    PolyTuringLe (pinnedFamily symbols (actualSurvivors (target bad) p a) p i)
      (plainProblem symbols bad (p^a)) := by
  apply oneStep symbols hs bad hp i
  intro j
  exact (digit j.val).trans_bounded _ _ _
    (inverseOne_of_template symbols hs bad hp digit j.val) p (p^a)
    (fun _ => (Nat.mod_lt _ hp.pos).le) (fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le)
termination_by (actualSurvivors (target bad) p a).length-i.val
decreasing_by exact decreases (later_index j)

/-- Simultaneous equivalence to the single tagged family of pinned prime problems. -/
theorem both_of_template (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    (digit : ∀ j : Fin (actualSurvivors (target bad) p a).length,
      PolyTuringLe (plainProblem symbols (survivorBad (actualSurvivors (target bad) p a)[j]) (p^a))
        (pinnedFamily symbols (actualSurvivors (target bad) p a) p j)) :
    let A := plainProblem symbols bad (p^a)
    let B := taggedFamily (pinnedFamily symbols (actualSurvivors (target bad) p a) p)
    PolyTuringLe A B ∧ PolyTuringLe B A :=
  ⟨forward_of_template symbols hs bad hp digit,
   polyTuringLe_taggedFamily_of_injective _ _ (prefix_injective (input_prefix symbols hs))
     (inverseOne_of_template symbols hs bad hp digit)⟩

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.oneStep
#print axioms HomPhysicalTransfer.inverseOne_of_template
#print axioms HomPhysicalTransfer.both_of_template
