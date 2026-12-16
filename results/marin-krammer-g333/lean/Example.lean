import Joint

/- A joint algebraic model on the actual
   presentation, without assuming a comparison with monodromy. -/
namespace Marin.Rigidity
open Module Slot Explicit
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {F K : Type} [Field F] [CharZero F] [Field K]
local notation "cc" => PowerSeries.constantCoeff F

def modelRep (m : F) : Rep Braid F where
  toFun := representation m
  map_one' := representation_one m
  map_mul' := representation_mul m

lemma modelRed (m : F) (i : Fin 4) (a : Slot) :
    act cc (modelRep m) (generators i) (e a) = e (Labels.permute i a) := by
  funext j
  rw [act_e]
  change (cc).mapMatrix (representation m (Braid.ofWord [(i,true)])) j (idx a) = _
  rw [← braid_eval, Columns.generator_eq, Columns.generator, entries_map]
  simp only [map_mul,map_neg,map_sub,exp0,sub_self,neg_zero,zero_mul]
  rw [reduction, show slot (idx a) = a from numbering.right_inv a, ← Labels.action]
  have eq : mirror (Labels.permute i a) = mirror (slot j) ↔ j = idx (Labels.permute i a) := by
    rw [show ∀ b c, mirror b = mirror c ↔ b = c from fun _ _ => Labels.labels.injective.eq_iff]
    exact (numbering.symm_apply_eq).symm.trans eq_comm
  simp only [eq, e, Pi.single_apply]

theorem modelData (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) : LocalData (modelRep m) generators m f := by
  let u := f (exponential (-m/3))
  let d := f (exponential 1 - exponential (-1))
  obtain ⟨_,lu,nd⟩ := phases m hm f hf
  have hu : u ≠ 0 := by
    intro he
    change f (exponential m) * u^3 = 1 at lu
    simp [he] at lu
  have hd : d ≠ 0 := by
    unfold d
    rw [← map_zero f]
    apply hf.ne
    intro h
    have := congrArg (PowerSeries.coeff F 1) h
    norm_num [exp1] at this
  let a : Vars K := ⟨fun b => (-d*u)^b, fun b => u^b, zpow_zero _, zpow_zero _,
    zpow_add₀ (mul_ne_zero (neg_ne_zero.mpr hd) hu), zpow_add₀ hu⟩
  have eq : act f (modelRep m) (generators 0) = Witness.S a := by
    change Matrix.toLin' (f.mapMatrix (atParameter m [(0,true)])) = _
    simp only [atParameter,model,orbit,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,entries_map]
    rw [funext (fun b => powers f m b hu), map_mul, map_neg, Int.cast_one,
      show -(1 : F) * m / 3 = -m / 3 by ring]
    rw [show -f (exponential 1 - exponential (-1)) * f (exponential (-m/3)) = a.q 1
      from (zpow_one _).symm]
    exact congrArg Matrix.toLin' (entries_vars a _ (pos_letters (0,true)))
  have de : -(a.q 1 * u⁻¹) = d := by simp [a,mul_assoc,hu]
  have le : f (exponential m) = (u^3)⁻¹ := eq_inv_of_mul_eq_one_left lu
  have o := Witness.modelOrbit a u (fun _ => rfl) hu (by
    rw [de, ← le, show d = _ from map_sub f (exponential 1) (exponential (-1))]
    exact nd)
  rw [de] at o
  refine ⟨modelRed m, e v, map_e cc _, ?_⟩
  rw [map_e,eq,← Witness.std_eq,le]
  refine ⟨o.Sv, fun z => ?_⟩
  obtain ⟨c,h⟩ := o.defectS z
  refine ⟨c, ?_⟩
  rw [defect_apply,h]
  unfold d
  abel

abbrev Coeff := FractionRing (Polynomial ℚ)
abbrev Frac := FractionRing (PowerSeries Coeff)

theorem exists_six :
    ∃ (m : Coeff) (f : PowerSeries Coeff →+* Frac),
      (∀ r : ℚ, m ≠ r) ∧ Function.Injective f ∧
      Six (Equiv.refl Braid) generators (modelRep m) m f := by
  let m := algebraMap (Polynomial ℚ) Coeff Polynomial.X
  have hm : ∀ r : ℚ, m ≠ r := by
    intro r h
    unfold m at h
    have q : algebraMap (Polynomial ℚ) Coeff (Polynomial.C r) = (r : Coeff) :=
      map_ratCast ((algebraMap (Polynomial ℚ) Coeff).comp Polynomial.C) r
    rw [← q] at h
    have t := congrArg (fun p : Polynomial ℚ => p.coeff 1)
      (IsFractionRing.injective _ _ h)
    simp at t
  let f := algebraMap (PowerSeries Coeff) Frac
  have hf : Function.Injective f := IsFractionRing.injective _ _
  exact ⟨m,f,hm,hf,six_of_local presented hf (modelData m (by simpa using hm 1) f hf)⟩

#print axioms exists_six
end
end Marin.Rigidity
