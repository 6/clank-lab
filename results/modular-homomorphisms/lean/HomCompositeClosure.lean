import HomOracleCompose
import HomFiniteDispatch
import HomTaggedCRT
import HomSATUpperMachine
import HomOperational
import HomWordTrees
import HomGraphClassify

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT
namespace HomGraphComposite
noncomputable def emptyProblem : CountingProblem := ⟨Empty, Empty.elim, Empty.elim⟩

theorem emptyOracle : standardOracle emptyProblem = fun _ => none := by
  funext w
  simp [standardOracle, emptyProblem]

theorem emptyAnswers : GivesAnswers emptyProblem (standardOracle emptyProblem) := by
  rw [emptyOracle]
  intro w n
  simp [emptyProblem]

theorem inFP_iff_empty (A : CountingProblem) :
    InFP A ↔ PolyTuringLe A emptyProblem := by
  have he := emptyAnswers
  rw [emptyOracle] at he
  simp only [InFP, PolyTuringLe, emptyOracle, he, true_and]

/-- Compiles an actual bounded-answer reduction followed by an oracle-free solver. -/
theorem inFP_of_reduction (A B : CountingProblem)
    (hAB : PolyTuringLe A B) (hB : InFP B)
    (b : ℕ) (hb : ∀ y, B.value y ≤ b) : InFP A := by
  apply (inFP_iff_empty A).mpr
  exact PolyTuringLe.trans_bounded A B emptyProblem hAB
    ((inFP_iff_empty B).mp hB) b 0 hb (fun z => Empty.elim z)

/-- The literal finite dispatcher also compiles a finite family of FP algorithms,
including the empty family. -/
theorem inFP_tagged {k : ℕ} (B : Fin k → CountingProblem)
    (h : ∀ i, InFP (B i)) : InFP (taggedFamily B) := by
  apply (inFP_iff_empty _).mpr
  exact polyTuringLe_taggedFamily emptyProblem B emptyAnswers
    (fun i => (inFP_iff_empty (B i)).mp (h i))

theorem pinned_upper {σ : Signature.{0}} {h : ℕ} [Finite σ.Symbol]
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r h)) (p : ℕ) :
    PolyTuringLe (HomRelCode.pinnedProblem symbols bad p) (satProblem p) := by
  exact polyTuringLe_of_polyWordMap _ _ cnf_encode_injective
    (fun g => HomHardness.SATJoint.compileJoint symbols g.query.rows bad g.fixAt)
    (fun g => (HomHardness.SATJoint.pinned_toSAT_value symbols hs bad p g).symm)
    (HomHardness.SATJoint.pinned_toSAT_poly symbols bad)

theorem plain_bound {σ : Signature.{0}} {h : ℕ}
    (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r h))
    {q : ℕ} (hq : 0 < q) :
    ∀ x, (HomRelCode.plainProblem symbols bad q).value x ≤ q :=
  fun _ => (Nat.mod_lt _ hq).le

theorem pinned_bound {σ : Signature.{0}} {h : ℕ}
    (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r h))
    {p : ℕ} (hp : 0 < p) :
    ∀ x, (HomRelCode.pinnedProblem symbols bad p).value x ≤ p :=
  fun _ => (Nat.mod_lt _ hp).le

theorem sat_bound {p : ℕ} (hp : 0 < p) : ∀ x, (satProblem p).value x ≤ p :=
  fun _ => (Nat.mod_lt _ hp).le

end HomGraphComposite
