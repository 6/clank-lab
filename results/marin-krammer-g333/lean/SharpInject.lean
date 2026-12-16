import TwoCovers

/- Lift both paths starting on the same sheet.
   Unorder last, then recover each cube from the translated configuration. -/
namespace Marin.Paths
open CategoryTheory
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 240000
attribute [local instance] Path.Homotopic.setoid

private lemma rootSquare {u v : C(I,Punct)} {p q : C(I,Punct)}
    (H : u.HomotopyRel v {0,1}) (same : p 0 = q 0)
    (hp : third ∘ p = u) (hq : third ∘ q = v) :
    ∃ L : p.HomotopyRel q {0,1}, ∀ t, (L t).val^3 = (H t).val := by
  refine ⟨thirdCover.liftHomotopyRel H ⟨0,.inl rfl,same⟩ hp hq,fun t => ?_⟩
  have a : ∀ x, H (0,x) = third (p x) :=
    fun x => (H.apply_zero x).trans (congrFun hp x).symm
  have e := congrFun (thirdCover.liftHomotopy_lifts H p a) t
  exact congrArg (fun x : Punct => x.val) e

def dif₁ : C(Conf,Punct) :=
  ⟨fun x => ⟨x.val.1-x.val.2.1,sub_ne_zero.mpr x.property.1⟩,by fun_prop⟩
def dif₂ : C(Conf,Punct) :=
  ⟨fun x => ⟨x.val.1-x.val.2.2.1,sub_ne_zero.mpr x.property.2.1⟩,by fun_prop⟩
def dif₃ : C(Conf,Punct) :=
  ⟨fun x => ⟨x.val.1-x.val.2.2.2,sub_ne_zero.mpr x.property.2.2.1⟩,by fun_prop⟩

def col₁ : C(Sharp,Punct) := ⟨fun x => ⟨x.val.val.1,x.property.1⟩,by fun_prop⟩
def col₂ : C(Sharp,Punct) := ⟨fun x => ⟨x.val.val.2.1,x.property.2.1⟩,by fun_prop⟩
def col₃ : C(Sharp,Punct) := ⟨fun x => ⟨x.val.val.2.2,x.property.2.2⟩,by fun_prop⟩

theorem sharpHomotopic (p q : C(I,Sharp)) (h : p 0 = q 0)
    (H : (cubesSharp.comp p).HomotopyRel (cubesSharp.comp q) {0,1}) :
    p.HomotopicRel q {0,1} := by
  obtain ⟨a,ha⟩ := rootSquare (p := col₁.comp p) (q := col₁.comp q)
    (H.compContinuousMap dif₁) (congrArg col₁ h)
    (funext fun t => Subtype.ext (by simp [col₁,third,dif₁,cubesSharp,cubes]))
    (funext fun t => Subtype.ext (by simp [col₁,third,dif₁,cubesSharp,cubes]))
  obtain ⟨b,hb⟩ := rootSquare (p := col₂.comp p) (q := col₂.comp q)
    (H.compContinuousMap dif₂) (congrArg col₂ h)
    (funext fun t => Subtype.ext (by simp [col₂,third,dif₂,cubesSharp,cubes]))
    (funext fun t => Subtype.ext (by simp [col₂,third,dif₂,cubesSharp,cubes]))
  obtain ⟨c,hc⟩ := rootSquare (p := col₃.comp p) (q := col₃.comp q)
    (H.compContinuousMap dif₃) (congrArg col₃ h)
    (funext fun t => Subtype.ext (by simp [col₃,third,dif₃,cubesSharp,cubes]))
    (funext fun t => Subtype.ext (by simp [col₃,third,dif₃,cubesSharp,cubes]))
  have reg (t) : Regular ((a t).val,(b t).val,(c t).val) := by
    simp only [Regular,ha,hb,hc]
    exact ⟨mt sub_right_inj.mp (H t).property.2.2.2.1,
      mt sub_right_inj.mp (H t).property.2.2.2.2.1,mt sub_right_inj.mp (H t).property.2.2.2.2.2⟩
  let L : C(I × I,Sharp) :=
    ⟨fun t => ⟨⟨_,reg t⟩,(a t).property,(b t).property,(c t).property⟩,by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp a.continuous).prodMk
        ((continuous_subtype_val.comp b.continuous).prodMk
          (continuous_subtype_val.comp c.continuous))⟩
  refine ⟨{ toContinuousMap := L
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (a.apply_zero t))
      (Prod.ext (congrArg Subtype.val (b.apply_zero t)) (congrArg Subtype.val (c.apply_zero t)))))
  · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (a.apply_one t))
      (Prod.ext (congrArg Subtype.val (b.apply_one t)) (congrArg Subtype.val (c.apply_one t)))))
  · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (a.eq_fst s ht))
      (Prod.ext (congrArg Subtype.val (b.eq_fst s ht)) (congrArg Subtype.val (c.eq_fst s ht)))))

private lemma nz_move (r : Root) (w : DeckWord) (x : X) (h : NonzeroCoords x.val) :
    NonzeroCoords (move r w x).val := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    change NonzeroCoords (actV r i (move r w x).val)
    cases i using Fin.cases <;> simp [actV,NonzeroCoords,phase_ne,ih.1,ih.2.1,ih.2.2]

private lemma fill_inj : Function.Injective (fill cubic) := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact fun e => Quotient.sound e

theorem liftSharp (p : Path sharpBase sharpBase) :
    ∃ P : C(I,Sharp), P 0 = sharpAt 0 ∧ (project cubic).comp P = p.toContinuousMap := by
  obtain ⟨l,hl,h₀⟩ := (covering cubic).exists_path_lifts
    ((fill cubic).comp p.toContinuousMap) (sharpAt 0).val (congrArg (fill cubic) p.source)
  have nz (t : I) : NonzeroCoords (l t).val := by
    obtain ⟨x,hx⟩ := Quotient.exists_rep (show Quotient (sharpOrbit cubic) from p t)
    have e : proj cubic x.val = proj cubic (l t) :=
      (congrArg (fill cubic) hx).trans (congrFun hl t).symm
    obtain ⟨w,hw⟩ := (fiber cubic _ _).mp e
    rw [← hw]
    exact nz_move cubic w _ x.property
  exact ⟨⟨fun t => ⟨l t,nz t⟩,l.continuous.subtype_mk _⟩,Subtype.ext h₀,
    ContinuousMap.ext fun t => fill_inj (congrFun hl t)⟩

def sharpCls (p : Path sharpBase sharpBase) : FundamentalGroup (Z cubic) sharpBase :=
  FundamentalGroup.fromPath (X := TopCat.of (Z cubic)) ⟦p⟧

lemma sharpOnto (b : FundamentalGroup (Z cubic) sharpBase) : ∃ p, sharpCls p = b := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient _ _ from b.hom)
  exact ⟨p,CategoryTheory.Aut.ext hp⟩

theorem cube_injective : Function.Injective (induced (cubeMap cubic) sharpBase) := by
  intro x y e
  obtain ⟨p,rfl⟩ := sharpOnto x
  obtain ⟨q,rfl⟩ := sharpOnto y
  have h : (p.map (cubeMap cubic).continuous).Homotopic (q.map (cubeMap cubic).continuous) :=
    Quotient.exact (show (⟦p.map (cubeMap cubic).continuous⟧ : Path.Homotopic.Quotient _ _) =
      ⟦q.map (cubeMap cubic).continuous⟧ from congrArg (fun a : FundamentalGroup UConf fourBase => a.hom) e)
  obtain ⟨P,h₀,hp⟩ := liftSharp p
  obtain ⟨Q,h₁,hq⟩ := liftSharp q
  change ((cubeMap cubic).comp p.toContinuousMap).HomotopicRel
    ((cubeMap cubic).comp q.toContinuousMap) {0,1} at h
  rw [← hp,← hq] at h
  have same := h₀.trans h₁.symm
  obtain ⟨H⟩ := (unorderedCover.homotopicRel_iff_comp (f₀ := cubesSharp.comp P)
    (f₁ := cubesSharp.comp Q) (S := {0,1}) ⟨0,.inl rfl,congrArg cubesSharp same⟩).mpr h
  obtain ⟨G⟩ := sharpHomotopic P Q same H
  apply CategoryTheory.Aut.ext
  apply Quotient.sound
  change p.toContinuousMap.HomotopicRel q.toContinuousMap {0,1}
  rw [← hp,← hq]
  exact ⟨G.compContinuousMap (project cubic)⟩

#print axioms cube_injective
end
end Marin.Paths
