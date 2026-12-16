import Strand

/- One turn does not close on the cubic quotient. -/
namespace Marin.Paths
open CategoryTheory
open Complex hiding I
open scoped unitInterval
noncomputable section
attribute [local instance] Path.Homotopic.setoid

lemma sharp_start : (sharpAt 0).val.val = (-1,-4,-6) := by
  change normal before (halfExp 0) = _
  norm_num [normal,before,halfExp]

def zeta (t : I) := exp (((2*Real.pi*t.val : ℝ) : ℂ)*Complex.I/3)

lemma zeta_pow (t : I) : zeta t ^ 3 = exp (((2*Real.pi*t.val : ℝ) : ℂ)*Complex.I) := by
  rw [zeta,← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma zeta_end : zeta 1 ^ 3 = 1 := by
  rw [zeta_pow]; simp

lemma zeta_ne : zeta 1 ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp h
  have e : (1:ℂ) = (n:ℂ)*3 := by
    apply mul_left_cancel₀ (a := 2*(Real.pi:ℂ)*Complex.I) (by simp [Real.pi_ne_zero])
    simp only [show (1 : I).val = 1 from rfl,mul_one,ofReal_mul,ofReal_ofNat] at hn
    linear_combination 3 * hn
  have e' : (1:ℤ) = n*3 := by exact_mod_cast e
  omega

lemma recoverSharp {v : V} (h : fourDistinct (cubes v)) :
    Regular v ∧ NonzeroCoords v := by
  simp [fourDistinct,cubes] at h
  exact ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩

def turnLift : C(I,Sharp) := by
  have ok (t : I) : fourDistinct (cubes (-zeta t,-4,-6)) := by
    obtain ⟨p,_,h⟩ := turnA_formula t
    rw [show cubes (-zeta t,-4,-6) = p.val by rw [h]; norm_num [cubes,zeta_pow,neg_pow]]
    exact p.property
  exact ⟨fun t => ⟨⟨_,(recoverSharp (ok t)).1⟩,(recoverSharp (ok t)).2⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun t : I => (-zeta t,(-4:ℂ),(-6:ℂ)))
    unfold zeta
    fun_prop⟩

lemma turn_start : turnLift 0 = sharpAt 0 := by
  apply Subtype.ext; apply Subtype.ext
  rw [sharp_start]
  change (-zeta 0,(-4:ℂ),(-6:ℂ)) = _
  simp [zeta]

lemma turn_image (t : I) :
    cubeMap cubic (project cubic (turnLift t)) = turnAPath t := by
  obtain ⟨p,h,e⟩ := turnA_formula t
  rw [← h]
  apply congrArg unorderedMap
  apply Subtype.ext
  change cubes (-zeta t,-4,-6) = p.val
  rw [e]
  norm_num [cubes,zeta_pow,neg_pow]

def volume3 (v : V) := v.1 * v.2.1 * v.2.2

lemma volume_move (w : DeckWord) (x : X) :
    volume3 (move cubic w x).val = volume3 x.val := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine Eq.trans ?_ ih
    change volume3 (actV cubic i (move cubic w x).val) = _
    cases i using Fin.cases <;> simp only [volume3,actV,Fin.cases_zero,Fin.cases_succ] <;> (try field_simp [phase_ne]) <;> ring

lemma turn_not_mem : turnA ∉ compareFour.range := by
  rintro ⟨x,hx⟩
  obtain ⟨p,rfl⟩ := sharpOnto x
  obtain ⟨P,h₀,hp⟩ := liftSharp p
  have h : (p.map (cubeMap cubic).continuous).Homotopic turnAPath :=
    Quotient.exact (show (⟦p.map (cubeMap cubic).continuous⟧ : Path.Homotopic.Quotient _ _) =
      ⟦turnAPath⟧ from congrArg (fun a : Four => a.hom) hx)
  obtain ⟨H⟩ := h
  have same := h₀.trans turn_start.symm
  let G := unorderedCover.liftHomotopyRel (f₀' := cubesSharp.comp P)
    (f₁' := cubesSharp.comp turnLift) H ⟨0,.inl rfl,congrArg cubesSharp same⟩
    (funext fun t => congrArg (cubeMap cubic) (DFunLike.congr_fun hp t)) (funext turn_image)
  obtain ⟨F⟩ := sharpHomotopic P turnLift same G
  have e : P 1 = turnLift 1 := (F.eq_fst 0 (.inr rfl)).symm.trans (F.eq_snd 0 (.inr rfl))
  have closed : project cubic (P 1) = sharpBase := (DFunLike.congr_fun hp 1).trans p.target
  rw [e] at closed
  have eq : proj cubic (turnLift 1).val = proj cubic (sharpAt 0).val := congrArg (fill cubic) closed
  obtain ⟨w,hw⟩ := (fiber cubic _ _).mp eq
  have v := volume_move w (turnLift 1).val
  rw [hw,sharp_start] at v
  change volume3 (-1,-4,-6) = volume3 (-zeta 1,-4,-6) at v
  unfold volume3 at v
  exact zeta_ne (by linear_combination v / 24)

#print axioms turn_not_mem
end
end Marin.Paths
