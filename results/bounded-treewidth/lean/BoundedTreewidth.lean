import BoundedTreewidth.Basic
import BoundedTreewidth.Recover
import BoundedTreewidth.Small
import BoundedTreewidth.Pieces
import BoundedTreewidth.Decode
import BoundedTreewidth.Statements
import BoundedTreewidth.Order
import BoundedTreewidth.Width
import BoundedTreewidth.Facts
import BoundedTreewidth.Bootstrap
import BoundedTreewidth.Moment
import BoundedTreewidth.Count
import BoundedTreewidth.Crit
import BoundedTreewidth.Cut
import BoundedTreewidth.CutUnl
import BoundedTreewidth.Halve
import BoundedTreewidth.Splits
import BoundedTreewidth.Many
import BoundedTreewidth.Select
import BoundedTreewidth.Step
import BoundedTreewidth.Few
import BoundedTreewidth.Beyond
import BoundedTreewidth.LabCut
import BoundedTreewidth.LabMoment
import BoundedTreewidth.Labelled
import BoundedTreewidth.Published
import BoundedTreewidth.Stable
import BoundedTreewidth.Powers
import BoundedTreewidth.MainLab
import BoundedTreewidth.Burnside
import BoundedTreewidth.Radius
import BoundedTreewidth.Centre
import BoundedTreewidth.Fixed
import BoundedTreewidth.Main
import BoundedTreewidth.Scaling
import BoundedTreewidth.Steps

/-- info: 'BTW.pieces_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.pieces_weight

/-- info: 'BTW.Describes.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.Describes.decode

/-- info: 'BTW.decode_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.decode_unique

/-- info: 'BTW.Describes.wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.Describes.wt

/-- info: 'BTW.widthClassExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.widthClassExists

/-- info: 'BTW.linearCliques' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.linearCliques

/-- info: 'BTW.balancedBag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.balancedBag

/-- info: 'BTW.bootstrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.bootstrap

/-- info: 'BTW.orbitMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.orbitMoment

/-- info: 'BTW.expCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.expCount

/-- info: 'BTW.blkCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.blkCut

/-- info: 'BTW.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.selection

/-- info: 'BTW.exists_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.exists_many

/-- info: 'BTW.fewOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.fewOrbits

/-- info: 'BTW.blocksBeyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.blocksBeyond

/-- info: 'BTW.subcriticalLabelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.subcriticalLabelled

/-- info: 'BTW.blockStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.blockStable

/-- info: 'BTW.labelledSubcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.labelledSubcritical

/-- info: 'BTW.unlabelledSubcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.unlabelledSubcritical

/-- info: 'BTW.mainLabelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.mainLabelled

/-- info: 'BTW.mainUnlabelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.mainUnlabelled

/-- info: 'BTW.connected_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.connected_of_all

/-- info: 'BTW.scalingLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.scalingLimit

/-! The numbered steps of the paper (`Steps`). -/

/-- info: 'BTW.orderedCliques' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.orderedCliques

/-- info: 'BTW.cutLabelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.cutLabelled

/-- info: 'BTW.cutDecorated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.cutDecorated

/-- info: 'BTW.pairsCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.pairsCritical

/-- info: 'BTW.orbitsCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.orbitsCritical

/-- info: 'BTW.fewOrbitsCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.fewOrbitsCritical

/-- info: 'BTW.piecesCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.piecesCritical

/-- info: 'BTW.selectComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.selectComponents

/-- info: 'BTW.splitLemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.splitLemma

/-- info: 'BTW.decodeLemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.decodeLemma

/-- info: 'BTW.manyCopied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTW.manyCopied

/-! The two counting theorems and the scaling limit have one hypothesis each, the published
theorem. -/

/-- info: BTW.mainLabelled : BTW.Published.DFKKRTheorem8 → BTW.MainLabelled -/
#guard_msgs in #check (BTW.mainLabelled : BTW.Published.DFKKRTheorem8 → BTW.MainLabelled)

/-- info: BTW.mainUnlabelled : BTW.Published.DFKKRTheorem13 → BTW.MainUnlabelled -/
#guard_msgs in #check (BTW.mainUnlabelled : BTW.Published.DFKKRTheorem13 → BTW.MainUnlabelled)

/-- info: BTW.scalingLimit : BTW.Published.PSWTheorem51 → ∀ {t : ℕ}, 1 ≤ t → BTW.Published.ScalingLimit (BTW.widthG t) -/
#guard_msgs in #check (BTW.scalingLimit :
  BTW.Published.PSWTheorem51 → ∀ {t : ℕ}, 1 ≤ t → BTW.Published.ScalingLimit (BTW.widthG t))
