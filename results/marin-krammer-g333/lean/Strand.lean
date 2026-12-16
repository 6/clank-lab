import SharpInject
import DiscKill

/- Track one point, without choosing a global ordering. -/
namespace Marin.Paths
open CategoryTheory
open scoped unitInterval
noncomputable section
attribute [local instance] Path.Homotopic.setoid

abbrev Four := FundamentalGroup UConf fourBase
def fourCls (p : Path fourBase fourBase) : Four :=
  FundamentalGroup.fromPath (X := TopCat.of UConf) ⟦p⟧

def Track (x : Four) (v w : ℂ) : Prop :=
  ∃ (p : Path fourBase fourBase) (P : C(I,Conf)) (i : Fin 4),
    fourCls p = x ∧ (∀ t, unorderedMap (P t) = p t) ∧ point (P 0) i = v ∧ point (P 1) i = w

lemma reorder (g : Equiv.Perm (Fin 4)) (x : Conf) : unorderedMap (permuteFour g x) = unorderedMap x :=
  ((perm_fiber _ _).mpr ⟨g,rfl⟩).symm

namespace Track
variable {x y : Four} {u v w : ℂ}

lemma unique (h : Track x u v) (k : Track x u w) : v = w := by
  obtain ⟨p,P,i,rfl,hp,h₀,h₁⟩ := h
  obtain ⟨q,Q,j,e,hq,k₀,k₁⟩ := k
  obtain ⟨g,hg⟩ := (perm_fiber (Q 0) (P 0)).mp
    (((hq 0).trans q.source).trans ((hp 0).trans p.source).symm)
  have ij : g i = j := (point_inj _)
    (((point_perm g (Q 0) i).symm.trans (congrArg (fun z => point z i) hg)).trans
      (h₀.trans k₀.symm))
  subst j
  have a : q.Homotopic p := Quotient.exact
    (show (⟦q⟧ : Path.Homotopic.Quotient _ _) = ⟦p⟧ from congrArg (fun z : Four => z.hom) e)
  obtain ⟨H⟩ := a
  let G := unorderedCover.liftHomotopyRel (f₀' := (permuteFour g).comp Q) (f₁' := P) H
    ⟨0,.inl rfl,hg⟩ (funext fun t => (reorder _ _).trans (hq t)) (funext hp)
  have r : permuteFour g (Q 1) = P 1 := (G.eq_fst 0 (.inr rfl)).symm.trans (G.eq_snd 0 (.inr rfl))
  rw [← h₁,← k₁,← r,point_perm]

lemma inverse (h : Track x u v) : Track x⁻¹ v u := by
  obtain ⟨p,P,i,rfl,hp,h₀,h₁⟩ := h
  refine ⟨p.symm,⟨fun t => P (unitInterval.symm t),by fun_prop⟩,i,
    CategoryTheory.Aut.ext rfl,fun t => hp _,?_,?_⟩
  · simpa using h₁
  · simpa using h₀

lemma mul (h : Track x v w) (k : Track y u v) : Track (x*y) u w := by
  obtain ⟨p,P,i,rfl,hp,h₀,h₁⟩ := h
  obtain ⟨q,Q,j,rfl,hq,k₀,k₁⟩ := k
  obtain ⟨g,hg⟩ := (perm_fiber (P 0) (Q 1)).mp
    (((hp 0).trans p.source).trans ((hq 1).trans q.target).symm)
  have ij : g j = i := (point_inj _)
    (((point_perm g (P 0) j).symm.trans (congrArg (fun z => point z j) hg)).trans
      (k₁.trans h₀.symm))
  let a : Path (Q 0) (Q 1) := ⟨Q,rfl,rfl⟩
  let b : Path (Q 1) (permuteFour g (P 1)) := ⟨(permuteFour g).comp P,hg,rfl⟩
  refine ⟨q.trans p,(a.trans b).toContinuousMap,j,CategoryTheory.Aut.ext rfl,?_,?_,?_⟩
  · intro t
    change unorderedMap ((a.trans b) t) = _
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact hq _
    · exact (reorder _ _).trans (hp _)
  · change point ((a.trans b) 0) j = _
    rw [Path.source]; exact k₀
  · change point ((a.trans b) 1) j = _
    rw [Path.target,point_perm,ij,h₁]
end Track

def fixesZero : Subgroup Four where
  carrier := {x | Track x 0 0}
  one_mem' := by
    refine ⟨Path.refl _,ContinuousMap.const _ (cubesSharp (sharpAt 0)),0,
      CategoryTheory.Aut.ext rfl,fun _ => rfl,rfl,rfl⟩
  mul_mem' := fun h k => Track.mul h k
  inv_mem' := fun h => Track.inverse h

lemma sharpFixes (x : FundamentalGroup (Z cubic) sharpBase) : compareFour x ∈ fixesZero := by
  obtain ⟨p,rfl⟩ := sharpOnto x
  obtain ⟨P,_,h⟩ := liftSharp p
  refine ⟨p.map (cubeMap cubic).continuous,cubesSharp.comp P,0,rfl,?_,rfl,rfl⟩
  exact fun t => congrArg (cubeMap cubic) (DFunLike.congr_fun h t)

lemma fromFormula (p : Path fourBase fourBase) (i : Fin 4) (f : I → ℂ × V)
    (cont : Continuous f) (eq : ∀ t, ∃ z : Conf, unorderedMap z = p t ∧ z.val = f t) :
    Track (fourCls p) (![ (f 0).1, (f 0).2.1, (f 0).2.2.1, (f 0).2.2.2 ] i)
      (![ (f 1).1, (f 1).2.1, (f 1).2.2.1, (f 1).2.2.2 ] i) := by
  choose z h g using eq
  have e : Continuous z := continuous_induced_rng.mpr (by
    change Continuous (fun t => (z t).val)
    simp_rw [g]
    exact cont)
  refine ⟨p,⟨z,e⟩,i,rfl,h,?_,?_⟩
  · change point (z 0) i = _
    rw [← g]; rfl
  · change point (z 1) i = _
    rw [← g]; rfl

lemma firstTrack : Track xiOne 0 1 := by
  have h := fromFormula xiOnePath 0 (fun t =>
    ((1-halfExp t)/2,(1+halfExp t)/2,64,216)) (by unfold halfExp; fun_prop) xiOne_formula
  norm_num [halfExp,Complex.exp_pi_mul_I] at h
  exact h

lemma lastTrack : Track xiThree 64 216 := by
  have h := fromFormula artinPath 2 (fun t =>
    (0,1,140-76*halfExp t,140+76*halfExp t)) (by unfold halfExp; fun_prop) artin_formula
  norm_num [halfExp,Complex.exp_pi_mul_I] at h
  exact h

#print axioms firstTrack
#print axioms lastTrack
end
end Marin.Paths
