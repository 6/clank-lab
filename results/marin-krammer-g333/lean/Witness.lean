import Geometric

/- Non-vacuity, independently of all source predicates.
   Use the same signed letters as ModelChecks, at any Laurent specialization
   with separated distinguished eigenvalue. -/
namespace Marin.Rigidity.Witness
open Module Slot Matrix
open Explicit (Vars Ix Mat Code readM read_prod read_scale read_append pick letter
  prod scale eye check checked respects eval cons nil delta_sq)
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def s := letter (0,true)
def t (i : Fin 3) := letter (i.succ,true)
def err := prod s s ++ scale 0 0 (-1) eye ++ scale 1 (-1) 1 s

theorem controls :
    check (prod s (pick 0)) (scale 0 (-3) 1 (pick 0)) = true ∧
    (∀ i, check (prod (t i) (pick 0)) (pick (idx (X i))) = true) ∧
    (∀ i, check (prod s (pick (idx (X i)))) (pick (idx (A i))) = true) ∧
    check (prod (t 1) (pick (idx (X 0)))) (pick 7) = true ∧
    check (prod (prod (t 1) (t 0)) (pick 8)) (pick 0) = true ∧
    check err (prod (pick 0) err) = true := by decide +kernel

variable {K : Type} [Field K] (a : Vars K)
def S := Matrix.toLin' (readM a s)
def T (i) := Matrix.toLin' (readM a (t i))
def std (k : Type) [Field k] := (Pi.basisFun k Ix).reindex numbering
lemma std_eq (j) : std K j = (e j : Vec K) := by
  rw [std, Basis.reindex_apply, Pi.basisFun_apply]
  rfl

lemma first (j : Slot) : Matrix.toLin' (readM a (pick (idx j))) (e v) = std K j := by
  rw [std_eq, Matrix.toLin'_apply]
  change _ *ᵥ Pi.single (0 : Ix) (1 : K) = _
  rw [Matrix.mulVec_single, show MulOpposite.op (1 : K) = 1 from rfl, one_smul]
  funext i
  simp [pick, readM, Explicit.single, Matrix.stdBasisMatrix, a.q0, a.u0, e, Pi.single_apply, eq_comm]

lemma applies {x : Code} {i j : Slot}
    (h : check (prod x (pick (idx i))) (pick (idx j)) = true) :
    Matrix.toLin' (readM a x) (std K i) = std K j := by
  rw [← first a i, ← first a j, ← Matrix.toLin'_mul_apply, ← read_prod, checked a h]

lemma iso (i : Fin 4) : Function.Bijective (Matrix.toLin' (readM a (letter (i,true)))) := by
  have undo (b : Bool) (x : Vec K) :
      Matrix.toLin' (readM a (letter (i,b))) (Matrix.toLin' (readM a (letter (i,!b))) x) = x := by
    have h := respects a (.cancel i b)
    simp only [cons, nil, mul_one] at h
    rw [← Matrix.toLin'_mul_apply, h, Matrix.toLin'_one, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (undo false), Function.RightInverse.surjective (undo true)⟩

lemma defect_range (u : K) (hu : ∀ b : ℤ, a.u b = u^b) :
    ∀ z, ∃ c : K, defect (S a) (-(a.q 1 * u⁻¹)) z = c • std K v := by
  have mat : Matrix.toLin' (readM a err) = defect (S a) (-(a.q 1 * u⁻¹)) := by
    simp [err, read_append, read_prod, read_scale, a.q0, a.u0, hu, Matrix.toLin'_mul,
      defect, S, sub_eq_add_neg, Matrix.toLin'_one, Module.End.mul_eq_comp, neg_smul, add_assoc, show (1 : Module.End K (Vec K)) = LinearMap.id from rfl]
    apply LinearMap.ext
    intro x
    simp [LinearMap.smul_apply, _root_.neg_smul]
  have e0 := checked a controls.2.2.2.2.2
  rw [read_prod] at e0
  intro z
  rw [← mat]
  refine ⟨Matrix.toLin' (readM a err) z 0, ?_⟩
  conv_lhs => rw [e0, Matrix.toLin'_mul_apply]
  generalize Matrix.toLin' (readM a err) z = y
  rw [std_eq, Matrix.toLin'_apply]
  funext i
  by_cases hi : i = 0 <;> simp [hi, Ne.symm, pick, readM, Explicit.single, Matrix.stdBasisMatrix, Matrix.mulVec, dotProduct, a.q0,
    a.u0, e, Pi.single_apply, idx]


lemma step (i : Fin 3) : T a i * T a (i-1) = T a 1 * T a 0 := by
  have e1 := respects a .eqVU
  have e2 := respects a .eqTV
  simp only [cons, nil, mul_one] at e1 e2
  unfold T
  simp only [End.mul_eq_comp, ← Matrix.toLin'_mul]
  fin_cases i
  · exact congrArg Matrix.toLin' e2.symm
  · rfl
  · exact congrArg Matrix.toLin' e1.symm

theorem modelOrbit (u : K) (hu : ∀ b : ℤ, a.u b = u^b) (hn : u ≠ 0)
    (nd : ((u^3)⁻¹)^2 - 1 - (-(a.q 1 * u⁻¹))*(u^3)⁻¹ ≠ 0) :
    Orbit (-(a.q 1 * u⁻¹)) u (std K) (S a) (T a) := by
  have dx := defect_range a u hu
  have tv (i) : T a i (std K v) = std K (X i) := applies a (controls.2.1 i)
  refine ⟨hn, iso a 0, fun i => iso a i.succ, ?_, ?_, ?_, tv, ?_, ?_, ?_, ?_, simple nd dx, ?_⟩
  · intro i z
    have br := respects a (.braid _ (Fin.succ_ne_zero i))
    simp only [cons, nil, mul_one] at br
    have h := congrArg Matrix.toLin' br
    simp only [Matrix.toLin'_mul] at h
    exact LinearMap.congr_fun h z
  · intro i j z
    exact LinearMap.congr_fun ((step a i).trans (step a j).symm) z
  · have h := checked a controls.1
    rw [read_prod, read_scale, a.q0, hu] at h
    rw [S, ← first a v, ← Matrix.toLin'_mul_apply]
    change Matrix.toLin' (readM a s * readM a (pick 0)) (e v) = _
    rw [h, map_smul, LinearMap.smul_apply]
    simp [idx, zpow_ofNat]
  · intro i
    exact applies a (controls.2.2.1 i)
  · intro i
    rw [← End.mul_apply, step, End.mul_apply, tv]
    exact applies a controls.2.2.2.1
  · intro i
    rw [← End.mul_apply, step, End.mul_apply, T, T, ← Matrix.toLin'_mul_apply, ← read_prod]
    exact applies a controls.2.2.2.2.1
  · have eq := delta_sq a
    simp only [deltaWord, cons, nil, mul_one, hu] at eq
    have h := congrArg Matrix.toLin' eq
    simp only [Matrix.toLin'_mul, map_smul, Matrix.toLin'_one] at h
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      zpow_neg, zpow_ofNat] using LinearMap.congr_fun h (std K v)
  · intro z
    obtain ⟨c,h⟩ := dx z
    refine ⟨c, ?_⟩
    rw [defect_apply] at h
    rw [← h]
    abel

theorem exists_orbit : ∃ d u : ℚ, ∃ a : Vars ℚ, Orbit d u (std ℚ) (S a) (T a) := by
  let a : Vars ℚ := ⟨fun _ => 1, fun b => 2^b, rfl, by simp, by simp,
    fun i j => zpow_add₀ (by norm_num) i j⟩
  exact ⟨_, _, a, modelOrbit a 2 (fun _ => rfl) (by norm_num) (by norm_num [a])⟩

#print axioms modelOrbit
#print axioms exists_orbit
end
end Marin.Rigidity.Witness
