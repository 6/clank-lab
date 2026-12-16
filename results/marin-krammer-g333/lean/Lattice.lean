import Spectrum

/- Divide the defect column by h before changing fields. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]

local notation "cc" => PowerSeries.constantCoeff F
variable {g : Fin 4 → G} {R : Rep G F} {braid mer : G → Mirror → Prop}

theorem primitiveAt (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f)
    (rs : act cc R (g 0) (e v) = e v)
    (fst : ∀ i, PowerSeries.coeff F 1 (R (g 0 * g 0) i (idx v)) = 2*m*(e v : Vec F) i)
    (spec : Spectrum (act f R (g 0)) (f (exponential m)) (f (exponential 1))
      (f (exponential (-1)))) :
    let S := act f R (g 0)
    let L := f (exponential m)
    let d := f (exponential 1 - exponential (-1))
    LinearMap.det S = L ∧ ∃ w : Vec (PowerSeries F),
      cc ∘ w = (2*m-2) • e v ∧ S (f ∘ w) = L • (f ∘ w) ∧
      ∀ z, ∃ a : K, defect S d z = a • (f ∘ w) := by
  obtain ⟨qr, _, _⟩ := phases m hm f hf
  obtain ⟨det, b, hb, rangeB⟩ := spec.facts qr
  refine ⟨det, ?_⟩
  let s := g 0
  let d₀ := exponential (1 : F) - exponential (-1)
  let y (i : Ix) := R (s*s) i (idx v) - (e v : Vec (PowerSeries F)) i - d₀*R s i (idx v)
  change act cc R s (e v) = e v at rs
  have rss : act cc R (s*s) (e v) = e v := by rw [map_mul, End.mul_apply, rs, rs]
  have d0 : cc d₀ = 0 := by simp [d₀, exp0]
  have d1 : PowerSeries.coeff F 1 d₀ = 2 := by simp [d₀, exp1]; ring
  have col {k : Type} [CommRing k] (l : PowerSeries F →+* k) (i : Ix) :
      l ((e v : Vec (PowerSeries F)) i) = (e v : Vec k) i := by
    simp [e, Pi.single_apply, apply_ite l]
  have dvd (i : Ix) : PowerSeries.X ∣ y i := by
    apply PowerSeries.X_dvd_iff.mpr
    unfold y
    rw [map_sub, map_sub, col, map_mul cc, d0, ← act_e, rss, zero_mul, sub_self, sub_zero]
  choose w hw using dvd
  have cw : cc ∘ w = (2*m-2) • e v := by
    funext i
    have h := congrArg (PowerSeries.coeff F 1) (hw i)
    have ez : PowerSeries.coeff F 1 ((e v : Vec (PowerSeries F)) i) = 0 := by
      by_cases eq : i = idx v <;> simp [e, Pi.single_apply, eq]
    have first := fst i
    change PowerSeries.coeff F 1 (R (s*s) i (idx v)) = _ at first
    unfold y at h
    rw [map_sub, map_sub, ez, first, PowerSeries.coeff_one_mul, d1, d0, ← act_e, rs,
        PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← h]
    ring
  refine ⟨w, cw, ?_⟩
  have neq : f ∘ w ≠ (0 : Vec K) := by
    intro bad
    have zz : w (idx v) = 0 := hf (by rw [map_zero]; exact congrFun bad (idx v))
    have hc := congrFun cw (idx v)
    simp [zz, e] at hc
    apply hm
    linear_combination -hc/2
  have fx : f PowerSeries.X ≠ 0 := by
    rw [← map_zero f]
    exact hf.ne PowerSeries.X_ne_zero
  have fy : defect (act f R s) (f d₀) (e v) = f PowerSeries.X • (f ∘ w) := by
    rw [defect_apply, ← End.mul_apply, ← map_mul]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, act_e]
    rw [← map_mul f PowerSeries.X, ← hw]
    unfold y
    simp only [map_sub, col, map_mul f]
  rw [show f d₀ = f (exponential 1) - f (exponential (-1)) by rw [← map_sub]] at fy
  obtain ⟨a, ha⟩ := rangeB (e v)
  have eq : f ∘ w = ((f PowerSeries.X)⁻¹ * a) • b := by
    rw [mul_smul, ← ha, fy, inv_smul_smul₀ fx]
  have nz : (f PowerSeries.X)⁻¹ * a ≠ 0 := by
    intro bad
    rw [bad, zero_smul] at eq
    exact neq eq
  rw [eq, map_smul, hb, smul_comm, map_sub]
  refine ⟨rfl, fun z => ?_⟩
  obtain ⟨c,hc⟩ := rangeB z
  exact ⟨c / ((f PowerSeries.X)⁻¹ * a), by rw [hc, smul_smul, div_mul_cancel₀ _ nz]⟩

theorem primitive (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) (cl : CorranLeeLee221 braid g) (red : Marin22 R braid)
    (half : HalfTurn braid mer) (jet : Marin21Proof R mer m)
    (spec : Marin61iv f R braid m) :
    let S := act f R (g 0)
    let L := f (exponential m)
    let d := f (exponential 1 - exponential (-1))
    LinearMap.det S = L ∧ ∃ w : Vec (PowerSeries F),
      cc ∘ w = (2*m-2) • e v ∧ S (f ∘ w) = L • (f ∘ w) ∧
      ∀ z, ∃ a : K, defect S d z = a • (f ∘ w) := by
  exact primitiveAt m hm f hf (red _ _ (cl 0) v v rfl) (jet _ v (half _ _ (cl 0)))
    (spec _ _ (cl 0) witnessS countS hm)

#print axioms primitive
end
end Marin.Rigidity
