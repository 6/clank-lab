import Projection
import CircleODE
import Arrangement
import Realization

/- One marking, one basis change, one transport. -/
namespace Marin.Paths
open Rigidity
open Explicit (Mat Ix)
noncomputable section
set_option maxHeartbeats 1700000
local notation "A₀" => PowerSeries ℂ
local notation "cc" => PowerSeries.constantCoeff ℂ
variable {r : Root} {K : Type} [Field K]

def renameBasis (k : Type) [CommRing k] (E : Equiv.Perm Rigidity.Slot) : Mat k :=
  Matrix.of fun i j => e (E (slot j)) i

lemma rename_col (k : Type) [CommRing k] (E : Equiv.Perm Rigidity.Slot) (a) :
    Matrix.toLin' (renameBasis k E) (e a) = e (E a) := by
  rw [e,Matrix.toLin'_apply,Matrix.mulVec_single,show MulOpposite.op (1 : k) = 1 from rfl,
    one_smul]
  change e (E (slot (idx a))) = (e _ : Vec k)
  rw [show slot (idx a) = a from numbering.right_inv a]

lemma by_columns {k : Type} [CommRing k] {D D' : Mat k}
    (h : ∀ a, Matrix.toLin' D (e a) = Matrix.toLin' D' (e a)) : D = D' := by
  apply Matrix.toLin'.injective
  apply (Pi.basisFun k Ix).ext
  intro j
  rw [show Pi.basisFun k Ix j = e (slot j) by
    rw [Pi.basisFun_apply,e,show idx (slot j) = j from numbering.left_inv j]]
  exact h _

def unitBasis (E : Equiv.Perm Rigidity.Slot) : (Mat A₀)ˣ where
  val := renameBasis A₀ E
  inv := renameBasis A₀ E.symm
  val_inv := by
    apply by_columns; intro a
    rw [Matrix.toLin'_mul,LinearMap.comp_apply,rename_col,rename_col,
      Equiv.apply_symm_apply,Matrix.toLin'_one]; rfl
  inv_val := by
    apply by_columns; intro a
    rw [Matrix.toLin'_mul,LinearMap.comp_apply,rename_col,rename_col,
      Equiv.symm_apply_apply,Matrix.toLin'_one]; rfl

lemma cc_rename (E : Equiv.Perm Rigidity.Slot) :
    (cc).mapMatrix (unitBasis E).val = renameBasis ℂ E := by
  ext i j
  exact congrFun (map_e cc (E (slot j))) i

lemma cc_perm (i) : (cc).mapMatrix (permutation A₀ i) = permutation ℂ i := by
  ext j l
  exact congrFun (map_e cc (Labels.permute i (slot l))) j

lemma closing_col (w) (a) :
    Matrix.toLin' ((cc).mapMatrix (closing A₀ w)) (e a) = e (relabel w a) := by
  induction w generalizing a with
  | nil => rw [closing,map_one,Matrix.toLin'_one]; rfl
  | cons i w ih =>
    rw [closing,map_mul,cc_perm,Matrix.toLin'_mul,LinearMap.comp_apply,perm_col,ih]; rfl

def Realizes (T : Flat r ℂ) (R : Rep (B r) ℂ) :=
  ∀ w p, R (close r w p) = T.value w p

lemma monodromy (T : Flat r ℂ) : ∃! R, Realizes T R := by
  obtain ⟨R,h⟩ := T.descend (covering r) (frame r A₀)
  refine ⟨R,h,fun D hd => ?_⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨w,p,rfl⟩ := represented r (covering r) x
  exact (hd w p).trans (h w p).symm

variable {T : Flat r ℂ} {R : Rep (B r) ℂ}
lemma reduction (h : Realizes T R) (x : B r) (a b)
    (ha : β r x (mirror a) = mirror b) :
    Matrix.toLin' ((cc).mapMatrix (R x)) (e a) = e b := by
  obtain ⟨w,p,rfl⟩ := represented r (covering r) x
  rw [beta_close,lab_mirror] at ha
  rw [h,Flat.value,map_mul,T.zero,mul_one,closing_col,show relabel w a = b from
    Labels.labels.injective ha]

def changeBasis (p : Braid →* B r) (R : Rep (B r) ℂ) (U : (Mat A₀)ˣ) :
    Rep Braid ℂ where
  toFun a := (U⁻¹).val * R (p a) * U.val
  map_one' := by rw [map_one,map_one,mul_one,Units.inv_mul]
  map_mul' a b := by
    simp only [map_mul,mul_assoc,Units.mul_inv_cancel_left]

lemma commute (p : Braid →* B r) (R : Rep (B r) ℂ) (U : (Mat A₀)ˣ) (x) :
    U.val * changeBasis p R U x = R (p x) * U.val := by
  change U.val * ((U⁻¹).val * R (p x) * U.val) = _
  rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

def extend (f : A₀ →+* K) (R : Rep Braid ℂ) : Braid →* Mat K :=
  f.mapMatrix.toMonoidHom.comp R

lemma aligned_path (h : Realizes T R) (p : Braid →* B r) (E : Equiv.Perm Rigidity.Slot)
    (a : ∀ i j, β r (p (generators i)) (mirror (E j)) = mirror (E (Labels.permute i j)))
    (f : A₀ →+* K) : PathData (extend f (changeBasis p R (unitBasis E))) f := by
  intro i
  let D := changeBasis p R (unitBasis E) (generators i)
  have red : (cc).mapMatrix D = permutation ℂ i := by
    apply by_columns
    intro j
    change Matrix.toLin' ((cc).mapMatrix (renameBasis A₀ E.symm * R (p (generators i)) *
      (unitBasis E).val)) _ = _
    rw [map_mul,map_mul (cc).mapMatrix,cc_rename,show (cc).mapMatrix (renameBasis A₀ E.symm) = _ from
      cc_rename E.symm,Matrix.toLin'_mul,LinearMap.comp_apply,rename_col,Matrix.toLin'_mul,
      LinearMap.comp_apply,reduction h _ _ _ (a i j),rename_col,Equiv.symm_apply_apply,perm_col]
  refine ⟨D * permutation A₀ i,by rw [map_mul,cc_perm,red,perm_square],?_⟩
  rw [mul_assoc,perm_square,mul_one]
  rfl

variable {m : ℂ} {f : A₀ →+* K} {p : Braid →* B r}

/-- The single field conjugacy for the closed positive S lift. -/
def AtS (T : Flat r ℂ) (m : ℂ) (f : A₀ →+* K) : Prop :=
  ∃ V : (Mat K)ˣ, f.mapMatrix (permutation A₀ 0 * T.τ (half r 0)) =
    V.val * f.mapMatrix (localS m) * (V⁻¹).val

lemma aligned_local (h : Realizes T R) (s : p (generators 0) = generator r 0)
    (u : AtS T m f) (U : (Mat A₀)ˣ) :
    LocalConjugacy (extend f (changeBasis p R U)) m f := by
  obtain ⟨V,v⟩ := u
  let D := Units.map (f.mapMatrix : Mat A₀ →+* Mat K).toMonoidHom U
  refine ⟨D⁻¹ * V,?_⟩
  change f.mapMatrix ((U⁻¹).val * R (p (generators 0)) * U.val) = _
  rw [s,generator,h,Flat.value,closing,closing,one_mul,map_mul,map_mul f.mapMatrix,v,
    mul_inv_rev,inv_inv,Units.val_mul,Units.val_mul]
  change (D⁻¹).val * _ * D.val = _
  simp only [mul_assoc]

lemma jet_rename (E : Equiv.Perm Rigidity.Slot) : jetOne (renameBasis A₀ E) = 0 := by
  ext i j
  change PowerSeries.coeff ℂ 1 (e (E (slot j)) i) = 0
  simp [e,Pi.single_apply,apply_ite (PowerSeries.coeff ℂ 1)]

lemma aligned_jet (h : Realizes T R) (s : p (generators 0) = generator r 0)
    {H} (var : OnCircle r T H) (res : H (gen 0) = residueS m)
    {E : Equiv.Perm Rigidity.Slot} (fix : E Slot.v = Slot.v) (f : A₀ →+* K) :
    SquareColumn (extend f (changeBasis p R (unitBasis E))) m f := by
  let D := changeBasis p R (unitBasis E) (generators 0 * generators 0)
  have jet : jetOne D = renameBasis ℂ E.symm * ((2:ℂ) • residueS m) * renameBasis ℂ E := by
    change jetOne (renameBasis A₀ E.symm * R (p (generators 0 * generators 0)) *
      renameBasis A₀ E) = _
    rw [map_mul,s,square,meridian,h,Flat.value,closing,one_mul,jet_prod,jet_prod,
      jet_rename,jet_rename,first r var,res,zero_mul,zero_add,mul_zero,add_zero,
      show (cc).mapMatrix (renameBasis A₀ E.symm) = _ from cc_rename E.symm,
      show (cc).mapMatrix (renameBasis A₀ E) = _ from cc_rename E]
  have col : Matrix.toLin' (jetOne D) (e Slot.v) = (2*m) • e Slot.v := by
    rw [jet,Matrix.toLin'_mul,LinearMap.comp_apply,rename_col,fix,Matrix.toLin'_mul,
      LinearMap.comp_apply,map_smul,LinearMap.smul_apply,res_col,if_pos rfl,map_smul,map_smul,
      rename_col,show E.symm Slot.v = Slot.v from E.symm_apply_eq.mpr fix.symm,smul_smul]
  intro i
  refine ⟨D i (idx Slot.v),rfl,?_⟩
  rw [Matrix.toLin'_apply,e,Matrix.mulVec_single,show MulOpposite.op (1 : ℂ) = 1 from rfl,
    one_smul] at col
  exact congrFun col i


/-- Only one positive conjugacy class must be marked. -/
def Marked (r : Root) : Prop :=
  ∃ q : Braid →* B r, Function.Surjective q ∧
    ∃ x : B r, x * q (generators 0) * x⁻¹ = generator r 0

theorem joint (mark : Marked r) (h : Realizes T R) (u : AtS T m f)
    {H} (var : OnCircle r T H) (res : H (gen 0) = residueS m) :
    ∃ (q : Braid →* B r) (U : (Mat A₀)ˣ), Function.Surjective q ∧
      q (generators 0) = generator r 0 ∧
      let M := extend f (changeBasis q R U)
      PathData M f ∧ LocalConjugacy M m f ∧ SquareColumn M m f := by
  obtain ⟨q,onto,x,hx⟩ := mark
  let p := (MulAut.conj x).toMonoidHom.comp q
  have sur : Function.Surjective p := (MulAut.conj x).surjective.comp onto
  have s : p (generators 0) = generator r 0 := hx
  obtain ⟨E,fix,a⟩ := align p sur s
  exact ⟨p,unitBasis E,sur,s,aligned_path h p E a f,aligned_local h s u _,
    aligned_jet h s var res fix f⟩

theorem faithful (mark : Marked r) (h : Realizes T R) (hm : ∀ z : ℚ, m ≠ z)
    (hf : Function.Injective f) (u : AtS T m f)
    {H} (var : OnCircle r T H) (res : H (gen 0) = residueS m) :
    Function.Injective (fun b => f.mapMatrix (R b)) := by
  obtain ⟨q,U,sur,_,path,loc,col⟩ := joint mark h u var res
  intro x y e
  obtain ⟨a,rfl⟩ := sur x
  obtain ⟨b,rfl⟩ := sur y
  apply congrArg q
  apply faithful_transport hm hf path loc col
  change f.mapMatrix ((U⁻¹).val * R (q a) * U.val) =
    f.mapMatrix ((U⁻¹).val * R (q b) * U.val)
  simp only [map_mul f.mapMatrix,e]

/-- Marin's residue in mirror numbering, including the conjugator count. -/
def residues (m : ℂ) (p : Mirror) : Mat ℂ := Matrix.of fun i j =>
  let a := slot j
  let b := Labels.lookup p
  let n := (Finset.univ.filter (fun y : Mirror => conj y (mirror a) = p)).card
  if mirror a = p then m * e b i else
    e (Labels.lookup (conj p (mirror a))) i - (n : ℂ) * e b i

lemma at_zero (m) : residues m (gen 0) = residueS m := by
  ext i j
  have eq : mirror (slot j) = gen 0 ↔ slot j = Slot.v :=
    ⟨fun h => Labels.labels.injective h,fun h => by rw [h]; rfl⟩
  have h := congrFun (printed_residue m (slot j)) i
  rw [Matrix.toLin'_apply,e,Matrix.mulVec_single,show MulOpposite.op (1 : ℂ) = 1 from rfl,
    one_smul,show idx (slot j) = j from numbering.left_inv j] at h
  simp only [residues,Matrix.of_apply,eq]
  split_ifs with c
  · rw [if_pos c] at h; exact h.symm
  · rw [if_neg c] at h; exact h.symm

theorem faithful_monodromy (mark : Marked r) (T : Flat r ℂ) (hm : ∀ z : ℚ, m ≠ z)
    (hf : Function.Injective f) (u : AtS T m f) (ode : OnCircle r T (residues m)) :
    ∃ R, Realizes T R ∧ Function.Injective (fun b => f.mapMatrix (R b)) := by
  obtain ⟨D,h,_⟩ := monodromy T
  exact ⟨D,h,faithful mark h hm hf u ode (at_zero m)⟩

#print axioms monodromy
#print axioms aligned_path
#print axioms aligned_local
#print axioms aligned_jet
#print axioms joint
#print axioms faithful_monodromy
end
end Marin.Paths
