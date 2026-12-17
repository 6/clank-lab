import Spenko
import Questions
namespace Challenge.Questions
open Width Width.Moments Width.Moments.Spenko Matrix

variable {n : ℕ}
def ConstantFree (f : F) := FreeAlgebra.lift ℂ (fun _ : ℕ => (0 : ℂ)) f = 0

theorem constantFree_iff (hn : 2 ≤ n) (f : F) :
    ConstantFree f ↔ freeEval (n:=n) 0 f = 0 := by
  have eq : freeEval (n:=n) 0 =
      (Algebra.ofId ℂ (MatrixN n)).comp (FreeAlgebra.lift ℂ (fun _ : ℕ => (0 : ℂ))) := by
    ext i
    simp [freeEval]
  rw [eq,AlgHom.comp_apply]
  unfold ConstantFree
  constructor
  · intro e
    rw [e,map_zero]
  · intro h
    let i : Fin n := ⟨0,by omega⟩
    have v := congrArg (fun A : MatrixN n => A i i) h
    simpa [Algebra.ofId,Matrix.algebraMap_matrix_apply] using v

/-- Preserve the image up to scalar multiples, even with constants forbidden. -/
theorem remove_constants (S : Spenko.Inputs n) (hn : 2 ≤ n) (f : F) :
    ∃ q : F, ConstantFree q ∧
      (∀ A : MatrixN n, freeInImage f A → freeInImage q A) ∧
      (∀ A : MatrixN n, freeInImage q A → ∃ b : ℂ, ∃ B : MatrixN n, freeInImage f B ∧ A = b • B) := by
  obtain ⟨p,rfl⟩ := Poly.toFree_surjective f
  obtain ⟨ms,_,hs,_⟩ := S.prop2_1 hn
  let s := multilinearPoly ms
  let d := arity n
  let q := Poly.mul s (reserve d p)
  have hd : 0 < d := by unfold d arity; positivity
  have form (x : Subst ℂ n) : ev x q = ev x s * ev x (reserve d p) := by
    unfold ev q
    rw [eval,prod_eq_mul,Equiv.apply_symm_apply]
  refine ⟨q.toFree, (constantFree_iff hn _).mpr ?_, ?_, ?_⟩
  · rw [freeEval_toFree]
    change ev (0 : Subst ℂ n) q = 0
    rw [form,ev_multilinearPoly_zero hd ms,zero_mul]
  · intro A
    simp only [freeInImage_toFree]
    rintro ⟨x,rfl⟩
    obtain ⟨front,h⟩ := ev_multilinearPoly_surj hd hs 1
    have he : ev (splice d front x) s = ev front s :=
      ev_congr (multilinearPoly_varsLt ms) (fun _ hj => splice_of_lt front x hj)
    refine ⟨splice d front x,Matrix.of.injective ?_⟩
    change ev (splice d front x) q = ev x p
    rw [form,he,ev_reserve_splice,h,one_smul,one_mul]
  · intro A
    rw [freeInImage_toFree]
    rintro ⟨x,rfl⟩
    obtain ⟨b,hb⟩ := hs.1 x
    let y := fun j => x (d+j)
    refine ⟨b,ev y p,(freeInImage_toFree _ _).mpr ⟨y,rfl⟩,?_⟩
    change ev x q = b • ev y p
    rw [form,hb,ev_reserve,Matrix.smul_mul,one_mul]

theorem preserve_length {f q : F}
    (inc : ∀ A : MatrixN n, freeInImage f A → freeInImage q A)
    (back : ∀ A : MatrixN n, freeInImage q A → ∃ b : ℂ, ∃ B : MatrixN n,
      freeInImage f B ∧ A = b • B) (T : MatrixN n) (r : ℕ) :
    freeRepresent f T r ↔ freeRepresent q T r := by
  constructor
  · rintro ⟨A,c,h,e⟩
    exact ⟨A,c,fun i => inc _ (h i),e⟩
  · rintro ⟨A,c,h,e⟩
    choose b B hb he using fun i => back _ (h i)
    refine ⟨B,fun i => c i * b i,hb,?_⟩
    intro i j
    rw [e]
    apply Finset.sum_congr rfl
    intro t _
    rw [he t,Matrix.smul_apply,smul_eq_mul,mul_assoc]

def RestrictedBound (n h : ℕ) : Prop :=
  ∀ f : F, ConstantFree f → ∀ T : MatrixN n, (∃ r, freeRepresent f T r) →
    ∃ r, r ≤ h ∧ freeRepresent f T r

theorem restricted_iff (S : Spenko.Inputs n) (hn : 2 ≤ n) (h : ℕ) :
    RestrictedBound n h ↔ bound n h := by
  rw [← freeBound_iff_bound]
  constructor
  · rintro H f T ⟨r,hr⟩
    obtain ⟨q,z,inc,back⟩ := remove_constants S hn f
    obtain ⟨t,ht,u⟩ := H q z T ⟨r,(preserve_length inc back T r).mp hr⟩
    exact ⟨t,ht,(preserve_length inc back T t).mpr u⟩
  · exact fun H f _ => H f

theorem constantFree46 (S : Spenko.Inputs n) {g : Poly ℂ} (w : PowerWitness n g)
    (hn : 8 ≤ n) (gen : Generic ℂ n) :
    ∃ (f : F) (T : MatrixN n), ConstantFree f ∧ ¬ CyclicIdentity n f ∧ ¬ Central n f ∧
      trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r := by
  obtain ⟨T,t,b⟩ := shifted_obstruction (p := shift g) hn (gc gen w.1 w.2).1 w.2
    (fun x => ⟨1,x,by rw [shift_formula,one_smul]⟩)
  obtain ⟨q,z,inc,back⟩ := remove_constants S (by omega) (shift g).toFree
  have value (x : Subst ℂ n) : freeInImage q (ev x (shift g)) :=
    inc _ ((freeInImage_toFree _ _).mpr ⟨x,rfl⟩)
  refine ⟨q,Matrix.of T,z,?_,?_,?_,?_⟩
  · rintro cy
    obtain ⟨y,hy⟩ := value 0
    have h := cy.traceless y
    have e := (w.properties (by omega) gen).2.1
    unfold ev at hy e
    rw [hy,shift_formula,e,add_zero,trace_one,Fintype.card_fin] at h
    exact Nat.cast_ne_zero.mpr (by omega) h
  · intro cen
    obtain ⟨_,⟨x,rfl⟩,bad⟩ := shift_nc w.1
    obtain ⟨y,hy⟩ := value x
    obtain ⟨c,hc⟩ := cen.1 y
    rw [hy] at hc
    apply bad
    refine ⟨c,Matrix.of.injective ?_⟩
    unfold ev at hc
    rw [hc]
    ext i j
    simp [Width.scalar,Width.diag,Matrix.one_apply]
  · rw [tr,sum_eq_finset] at t
    exact t
  · rintro ⟨r,hr,h⟩
    apply b
    have a := (preserve_length inc back _ r).mpr h
    rw [freeRepresent_toFree] at a
    simp only [Can,Lin,InImage,sum_eq_finset]
    exact ⟨r,hr,a⟩

#print axioms restricted_iff
#print axioms constantFree46
end Challenge.Questions
