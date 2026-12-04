import HomWordTrees
import HomCommonInput

open HomTransfer HomRelDigits HomExplicitSAT HomHardness HomHardness.CommonInput HomCost

namespace HomRelCode
noncomputable section

variable {σ : Signature.{0}} {m : ℕ}

def survivorProblem (L : List (WeightedHost σ)) (symbols : List σ.Symbol) (p : ℕ)
    (i : Fin L.length) : CountingProblem := pinnedProblem symbols (survivorBad L[i]) p

/-- The entire forward tree queries a single word oracle, with the survivor index in the word. -/
theorem forward_tagged_correct [Fintype σ.Symbol] (bad : ∀ r, List (Row σ r m))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p a : ℕ} (hp : p.Prime) (g : Input σ) :
    let L := actualSurvivors (target bad) p a
    let B := survivorProblem L symbols p
    (forwardWords p a L g).eval (fun Q =>
      (standardOracle (taggedFamily B) ((taggedFamily B).encode ⟨Q.1, Q.2⟩)).getD 0) =
      (plainProblem symbols bad (p^a)).value g := by
  dsimp only
  let L := actualSurvivors (target bad) p a
  let B := survivorProblem L symbols p
  have hib : ∀ i, Function.Injective (B i).encode :=
    fun _ => prefix_injective (pins_prefix symbols hs)
  change (forwardWords p a L g).eval (fun Q =>
    (standardOracle (taggedFamily B) (query Q.1.val ((B Q.1).encode Q.2))).getD 0) = _
  simp only [standardOracle_taggedFamily B hib]
  exact forwardWords_correct bad symbols hs hp g

theorem forward_tagged_bound [Fintype σ.Symbol] (L : List (WeightedHost σ))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p : ℕ} (hp : 0 < p) (a : ℕ) :
    let B := survivorProblem L symbols p
    EncodedTreeBound (fun g : Input σ => (g.encode symbols).length)
      (fun Q => ((taggedFamily B).encode ⟨Q.1, Q.2⟩).length) (forwardWords p a L) :=
  forwardWords_bound L symbols hs hp a

end
end HomRelCode

#print axioms HomRelCode.forward_tagged_correct
#print axioms HomRelCode.forward_tagged_bound
