import Avoid
import Connect
import Schreier

/- Specialize the ordinary braid theorem at the three
   explicit adjacent positive half-turns. No presentation of the sharp group. -/
namespace Marin.Paths
open Subgroup
noncomputable section

theorem ordinary :
  (∀ y : Four, y ∈ closure {xiOne,xiTwo,xiThree}) ∧
  xiOne*xiTwo*xiOne = xiTwo*xiOne*xiTwo ∧
  xiOne*xiThree = xiThree*xiOne ∧ xiThree*xiTwo*xiThree = xiTwo*xiThree*xiTwo :=
  ⟨Diagram.generated,Diagram.first_braid,Diagram.far,Diagram.last_braid⟩

lemma turn_fixes : turnA ∈ fixesZero := by
  have h := fromFormula turnAPath 0 (fun t =>
    (0,Complex.exp (((2*Real.pi*t.val : ℝ) : ℂ)*Complex.I),64,216))
    (by fun_prop) turnA_formula
  exact h

theorem sharp_subgroup (y) (hy : y ∈ compareFour.range) :
    y ∈ closure {turnA,xiTwo,xiThree} := by
  obtain ⟨gen,xb,xc,cb⟩ := ordinary
  have le : compareFour.range ≤ fixesZero := by
    rintro _ ⟨z,rfl⟩
    exact sharpFixes z
  rw [turnA_eq_xiOne_sq]
  apply fourSheets xb xc cb fixesZero (turnA_eq_xiOne_sq ▸ turn_fixes)
    (le xiTwo_mem) _ _ _ _ (le hy) (gen y)
  · exact le ⟨sharpS,trace_three⟩
  · intro e
    exact one_ne_zero (firstTrack.unique e)
  · intro e
    exact (by norm_num : (64:ℂ) ≠ 0) ((midTrack.mul firstTrack).unique e)
  · intro e
    exact (by norm_num : (216:ℂ) ≠ 0) ((lastTrack.mul (midTrack.mul firstTrack)).unique e)

theorem bmr_marked : BMR turnA xiTwo := by
  have ab : turnA*xiTwo*turnA*xiTwo = xiTwo*turnA*xiTwo*turnA := by
    rw [turnA_eq_xiOne_sq]
    exact braidFour ordinary.2.1
  have ac : turnA*xiThree = xiThree*turnA := by
    rw [turnA_eq_xiOne_sq]
    exact (show Commute xiOne xiThree from ordinary.2.2.1).pow_left 2
  obtain ⟨k,hk,kill⟩ := discKill
  obtain ⟨t,ht⟩ := conjugate_mem ab
  obtain ⟨u,hu⟩ := xiTwo_mem
  refine ⟨cube_injective,fill_surjective,k,t,u,sharpS,ab,ac,ordinary.2.2.2,hk,ht,hu,trace_three,kill,?_⟩
  intro L h₁ h₂ h₃ h₄ x
  have hx : compareFour x ∈ compareFour.range := ⟨x,rfl⟩
  have le : L.map compareFour ≤ compareFour.range := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  obtain ⟨z,hz,e⟩ := threeSheets ab ac _ _ le turn_not_mem
    ⟨k,h₁,hk⟩ ⟨t,h₂,ht⟩ ⟨u,h₃,hu⟩ ⟨sharpS,h₄,trace_three⟩ hx (sharp_subgroup _ hx)
  exact cube_injective e ▸ hz

theorem bmr_positive : BMR (xiOne^2) xiTwo := by
  rw [← turnA_eq_xiOne_sq]
  exact bmr_marked

theorem bmr_exists : ∃ a b : FundamentalGroup UConf fourBase, BMR a b :=
  ⟨xiOne^2,xiTwo,bmr_positive⟩

#print axioms bmr_marked
#print axioms bmr_positive
#print axioms bmr_exists
end
end Marin.Paths
