import LiftRep

/- Work directly with the coefficients J H^n/n!
   in the local conjugacy statement. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section
set_option maxHeartbeats 1500000
variable {F K : Type} [Field F] [CharZero F] [Field K]

def residueS (m : F) : Mat F := Matrix.of fun i j =>
  if slot j = v then m * e v i else e (Labels.permute 0 (slot j)) i - e v i

def localS (m : F) : Mat (PowerSeries F) := Matrix.of fun i j =>
  PowerSeries.mk fun n => (permutation F 0 * residueS m ^ n) i j / (n.factorial : F)

omit [CharZero F] in
lemma res_col (m : F) (a : Slot) :
    Matrix.toLin' (residueS m) (e a) =
      if a = v then m • e v else e (Labels.permute 0 a) - e v := by
  rw [e, Matrix.toLin'_apply, Matrix.mulVec_single, show MulOpposite.op (1 : F) = 1 from rfl,
    one_smul]
  funext i
  change residueS m i (idx a) = _
  rw [residueS, Matrix.of_apply, show slot (idx a) = a from numbering.right_inv a]
  split <;> rfl

lemma exp_pair (m a b : F) (x : Vec F) (hx : Matrix.toLin' (residueS m) x = a • x)
    (jx : Matrix.toLin' (permutation F 0) x = b • x) (f : PowerSeries F →+* K) :
    let l := f.comp (PowerSeries.C F)
    Matrix.toLin' (f.mapMatrix (localS m)) (l ∘ x) =
      (l b * f (exponential a)) • (l ∘ x) := by
  have pow (n : ℕ) : Matrix.toLin' (residueS m ^ n) x = (a^n) • x := by
    induction n with
    | zero => rw [pow_zero,pow_zero, Matrix.toLin'_one, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.toLin'_mul,LinearMap.comp_apply,hx,map_smul,ih,
        smul_smul,mul_comm a]
  have actJ (n : ℕ) : Matrix.toLin' (permutation F 0 * residueS m ^ n) x =
      (a^n*b) • x := by
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, pow, map_smul, jx, smul_smul]
  have ev (i : Ix) :
      (localS m).mulVec (PowerSeries.C F ∘ x) i =
        PowerSeries.C F b * exponential a * PowerSeries.C F (x i) := by
    ext n
    change PowerSeries.coeff F n (∑ j, localS m i j * PowerSeries.C F (x j)) = _
    simp only [localS, Matrix.of_apply,map_sum,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, exponential,
      PowerSeries.coeff_rescale,PowerSeries.coeff_exp,map_div₀,map_one,map_natCast]
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have h := congrFun (actJ n) i
    change (∑ j, (permutation F 0 * residueS m ^ n) i j * x j) = a^n*b*x i at h
    rw [h]; ring
  funext i
  change (f.mapMatrix (localS m)).mulVec (f ∘ (PowerSeries.C F ∘ x)) i =
    f (PowerSeries.C F b) * f (exponential a) * f (PowerSeries.C F (x i))
  rw [RingHom.mapMatrix_apply,← f.map_mulVec,ev,map_mul,map_mul]

def constantVec (l : F →+* K) : Vec F →+ Vec K where
  toFun x := l ∘ x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [CharZero F] in
lemma constant_e (l : F →+* K) (a : Slot) : constantVec l (e a) = e a := by
  funext i
  simp [constantVec,e,Pi.single_apply,apply_ite l]

lemma local_eigen (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K) :
    let S := Matrix.toLin' (f.mapMatrix (localS m))
    let u := (f.comp (PowerSeries.C F)) (2/(m-1))
    S (e v) = f (exponential m) • e v ∧
    ∀ a, a ≠ v →
      let b := Labels.permute 0 a
      S (e a - e b) = -f (exponential (-1)) • (e a - e b) ∧
      S (e a + e b + u • e v) = f (exponential 1) • (e a + e b + u • e v) := by
  let l := f.comp (PowerSeries.C F)
  let S := Matrix.toLin' (f.mapMatrix (localS m))
  have eig (a b : F) (x : Vec F) (h : Matrix.toLin' (residueS m) x = a • x)
      (j : Matrix.toLin' (permutation F 0) x = b • x) :
      S (constantVec l x) = (l b * f (exponential a)) • constantVec l x :=
    exp_pair m a b x h j f
  have pv : Labels.permute 0 v = v := rfl
  refine ⟨?_, fun a ha => ?_⟩
  · simpa only [constant_e,map_one,one_mul] using eig m 1 (e v)
      (by rw [res_col,if_pos rfl]) (by rw [perm_col,pv,one_smul])
  have hb : Labels.permute 0 a ≠ v := by
    intro h
    apply ha
    rw [← Labels.square 0 a, h, pv]
  constructor
  · have h := eig (-1) (-1) (e a - e (Labels.permute 0 a))
        (by rw [map_sub,res_col,res_col,if_neg ha,if_neg hb,Labels.square]; module)
        (by rw [map_sub,perm_col,perm_col,Labels.square]; module)
    rw [map_sub,constant_e,constant_e,map_neg,map_one,neg_one_mul] at h
    exact h
  · let c := 2/(m-1)
    have cm : c*m - c = 2 := by rw [← mul_sub_one,div_mul_cancel₀ _ (sub_ne_zero.mpr hm)]
    have cv : constantVec l (c • e v) = l c • e v := by
      rw [← constant_e l v]
      funext j
      exact l.map_mul _ _
    have h := eig 1 1 (e a + e (Labels.permute 0 a) + c • e v)
        (by rw [map_add,map_add,map_smul,res_col,res_col,res_col,if_neg ha,if_neg hb,
              if_pos rfl,Labels.square,one_smul]
            match_scalars <;> first | ring1 | linear_combination cm)
        (by rw [map_add,map_add,map_smul,perm_col,perm_col,perm_col,pv,Labels.square]; module)
    rw [map_add (constantVec l),map_add (constantVec l),cv,constant_e,constant_e,map_one,one_mul] at h
    exact h

lemma local_split (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) :
    Spectrum (Matrix.toLin' (f.mapMatrix (localS m)))
      (f (exponential m)) (f (exponential 1)) (f (exponential (-1))) := by
  let u := (f.comp (PowerSeries.C F)) (2/(m-1))
  let neg i := (e (left i) - e (right i) : Vec K)
  let pos i : Vec K := e (left i) + e (right i) + u • e v
  obtain ⟨ev, pair⟩ := local_eigen m hm f
  have p i := pair (left i) ((show ∀ j, left j ≠ v by decide) i)
  have eq : ∀ i, Labels.permute 0 (left i) = right i := by decide
  simp only [eq] at p
  apply paired _ _ _ _ (Witness.std K) neg pos
  · rw [Witness.std_eq]; exact ev
  · exact fun i => (p i).1
  · exact fun i => (p i).2
  intro W mv mn mp
  rw [Witness.std_eq] at mv
  have two : (2 : K) ≠ 0 := by
    rw [← map_ofNat f 2, ← map_zero f]
    apply hf.ne
    intro he
    have := congrArg (PowerSeries.constantCoeff F) he
    simp only [map_ofNat,map_zero] at this
    norm_num at this
  have mx (i) : e (left i) ∈ W := by
    have h : pos i - u • e v + neg i = (2 : K) • e (left i) := by unfold pos neg; module
    rw [← inv_smul_smul₀ two (e (left i)), ← h]
    exact W.smul_mem _ (W.add_mem (W.sub_mem (mp i) (W.smul_mem u mv)) (mn i))
  constructor
  · intro i; rw [Witness.std_eq]; exact mx i
  · intro i; rw [Witness.std_eq]
    simpa only [neg, sub_sub_cancel] using W.sub_mem (mx i) (mn i)

#print axioms local_split
end
end Marin.Rigidity
