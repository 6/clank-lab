import GenericBound
import OrbitBound
import Corollaries

namespace Challenge.Published
open Width Questions

/-- Each field is a cited implication. See the individual source records. -/
structure Inputs : Prop where
  kbmr : PowerCentral.KBMR
  spenko : ∀ n, 2 ≤ n → Moments.Spenko.Inputs n
  amitsur : GenericModel.AmitsurInputs
  crawley : Star.Inputs

theorem generic (I : Inputs) (n : ℕ) (hn : 2 ≤ n) : Generic ℂ n :=
  GenericModel.generic I.amitsur (I.spenko n hn) hn

theorem orbit (I : Inputs) (n : ℕ) (hn : 2 ≤ n) : Orbit ℂ n :=
  Star.orbit I.crawley hn

/-- The five published hypotheses in Inputs have the same trust as axioms.
Lean checks the implication. Source comparison is a separate reader judgment.
The middle conjunct repeats a consequence of the last so the failure of a
uniform three-term bound is available directly. -/
theorem sharp (I : Inputs) :
    (∀ n, 2 ≤ n → bound n 4) ∧ ¬ (∀ n, 2 ≤ n → bound n 3) ∧ exactWidth 10 4 :=
  PowerCentral.main_of_inputs ⟨I.kbmr, generic I, orbit I⟩

theorem free (I : Inputs) :
    (∀ n, 2 ≤ n → freeBound n 4) ∧ freeExactWidth 10 4 := by
  obtain ⟨up,_,ten⟩ := sharp I
  exact ⟨fun n hn => (freeBound_iff_bound n 4).mpr (up n hn),
    (freeExactWidth_iff_exactWidth 10 4).mpr ten⟩

theorem restricted (I : Inputs) :
    (∀ n, 2 ≤ n → RestrictedBound n 4) ∧ ¬ RestrictedBound 10 3 := by
  obtain ⟨up,_,_,bad⟩ := sharp I
  exact ⟨fun n hn => (restricted_iff (I.spenko n hn) hn 4).mpr (up n hn),
    fun h => bad ((restricted_iff (I.spenko 10 (by decide)) (by decide) 3).mp h)⟩

theorem optimal46 (I : Inputs) (J : Questions.Inputs) :
    Bound46 4 ∧ ¬ Bound46 3 := by
  obtain ⟨f,T,_,cy,nc,_,bad⟩ := (counterexamples I.kbmr (generic I 10 (by decide))
    (I.spenko 10 (by decide))).2
  exact ⟨fun n hn => question46_upper J hn ((sharp I).1 n hn),
    fun h => bad (h 10 (by decide) f cy nc T)⟩

/-- info: 'Challenge.Published.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp
/-- info: 'Challenge.Published.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms free
/-- info: 'Challenge.Published.restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restricted
/-- info: 'Challenge.Published.optimal46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimal46
end Challenge.Published
