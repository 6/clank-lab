import Filling
import Access

/- The remaining topological input and its consequence. -/
namespace Marin.Paths
open CategoryTheory Rigidity
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] Path.Homotopic.setoid

/-- The facts used from BMR §§3A–C. See BMR.md for their instantiation. -/
def BMR (a b : FundamentalGroup UConf fourBase) : Prop :=
  SubgroupData (induced (cubeMap cubic) sharpBase) (induced (fill cubic) sharpBase) a b xiThree

def compareFour := induced (cubeMap cubic) sharpBase

def basedFill : FundamentalGroup (Z cubic) sharpBase →* B cubic :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath access).toMonoidHom.comp
    (induced (fill cubic) sharpBase)

theorem based_positive : basedFill sharpS = generator cubic 0 := by
  let P := FundamentalGroupoid.fromPath (X := TopCat.of (Y cubic)) ⟦access⟧
  let A := FundamentalGroupoid.fromPath (X := TopCat.of (Y cubic))
    ⟦sharpPath.map (fill cubic).continuous⟧
  have sq : A ≫ P = P ≫ (generator cubic 0).hom := Quotient.sound access_slide
  apply CategoryTheory.Aut.ext
  change (asIso P).inv ≫ A ≫ P = (generator cubic 0).hom
  rw [sq,← Category.assoc,show (asIso P).inv ≫ P = 𝟙 _ from (asIso P).inv_hom_id,Category.id_comp]

variable {a b : FundamentalGroup UConf fourBase}

theorem marked_map (h : BMR a b) :
    ∃ (t u : FundamentalGroup (Z cubic) sharpBase),
      compareFour t = a*b*a⁻¹ ∧ compareFour u = b ∧
      ∃ q : Braid →* B cubic, Function.Surjective q ∧ q (generators 0) = generator cubic 0 ∧
        q (generators 1) = basedFill t ∧ q (generators 2) = basedFill u ∧
        q (generators 3) = basedFill (u*t*u⁻¹) := by
  unfold BMR at h
  rw [← trace_three] at h
  obtain ⟨t,u,ht,hu,q,sur,hs,h₁,h₂,h₃⟩ := filling h
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath access
  exact ⟨t,u,ht,hu,e.toMonoidHom.comp q,e.surjective.comp sur,
    (congrArg e hs).trans based_positive,congrArg e h₁,congrArg e h₂,congrArg e h₃⟩

theorem via_bmr (h : BMR a b) {m : ℂ} (hm : ∀ z : ℚ, m ≠ z)
    (T : Flat cubic ℂ) (loc : local23 T m) (ode : OnCircle cubic T (residues m)) :
    Function.Injective (fun b => series.mapMatrix (transport T b)) := by
  obtain ⟨_,_,_,_,q,sur,hs,_⟩ := marked_map h
  exact application hm q sur (hs.symm ▸ positive cubic) T loc ode

#print axioms based_positive
#print axioms marked_map
#print axioms via_bmr
end
end Marin.Paths
