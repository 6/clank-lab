import BinaryWitness
import FreeEval

namespace Challenge.Questions
open Width Width.Moments Matrix
abbrev F := FreeAlgebra ℂ ℕ
variable {n : ℕ}

def Identity (n : ℕ) (f : F) := ∀ x : ℕ → MatrixN n, freeEval x f = 0

def Central (n : ℕ) (f : F) :=
  (∀ x : ℕ → MatrixN n, ∃ c : ℂ, freeEval x f = c • (1 : MatrixN n)) ∧ ¬ Identity n f

def CyclicIdentity (n : ℕ) (f : F) :=
  ∃ (g : F) (m : ℕ) (a b : Fin m → F), Identity n g ∧
    f - g = ∑ i, (a i * b i - b i * a i)

/-- Brešar–Šemrl, The Waring problem for matrix algebras, Corollary 4.5. -/
def Cor45 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ f : F, ¬ CyclicIdentity n f → ¬ Central n f →
    ∀ T : MatrixN n, freeRepresent f T 5

structure Inputs : Prop where
  bs : Cor45

theorem CyclicIdentity.traceless {f : F} (h : CyclicIdentity n f) (x : ℕ → MatrixN n) :
    trace (freeEval x f) = 0 := by
  obtain ⟨g,m,a,b,hg,e⟩ := h
  have q := congrArg (freeEval x) e
  rw [map_sub,hg x,sub_zero,map_sum] at q
  rw [q,trace_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sub,map_mul,map_mul,trace_sub,trace_mul_comm,sub_self]

theorem question46_upper (I : Inputs) (hn : 2 ≤ n) {h : ℕ} (upper : bound n h)
    (f : F) (cy : ¬ CyclicIdentity n f) (nc : ¬ Central n f) (T : MatrixN n) :
    ∃ r, r ≤ h ∧ freeRepresent f T r :=
  (freeBound_iff_bound n h).mpr upper f T ⟨5,I.bs n hn f cy nc T⟩

theorem not_central {p : Poly ℂ} (nc : Noncentral n p) :
    ¬ Identity n p.toFree ∧ ¬ Central n p.toFree := by
  obtain ⟨A,⟨x,rfl⟩,ha⟩ := nc
  have z : ¬ ∃ c : ℂ, freeEval (n:=n) x p.toFree = c • (1 : MatrixN n) := by
    rintro ⟨c,hc⟩
    have he : Matrix.of (eval x p) = c • (1 : MatrixN n) := (freeEval_toFree (n:=n) (fun i => Matrix.of (x i)) p).symm.trans hc
    refine ha ⟨c,Matrix.of.injective ?_⟩
    rw [he]
    ext i j
    simp [Width.scalar,Width.diag,Matrix.one_apply]
  exact ⟨fun i => z ⟨0,by rw [i x,zero_smul]⟩, fun c => z (c.1 x)⟩

theorem no_three {p : Poly ℂ} {T : Mat ℂ n} (h : ¬ Can p T 3) :
    ¬ ∃ r, r ≤ 3 ∧ freeRepresent p.toFree (Matrix.of T) r := by
  simp only [freeRepresent_toFree,represent]
  simp only [Can,Lin,InImage,sum_eq_finset] at h
  exact h

theorem question44 {g : Poly ℂ} (w : PowerWitness n g) (hn : 8 ≤ n) (gen : Generic ℂ n) :
    ∃ (f : F) (T : MatrixN n), ¬ Identity n f ∧ ¬ Central n f ∧ freeEval (n:=n) 0 f = 0 ∧
      trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r := by
  obtain ⟨nc,z,T,t,b⟩ := w.question44 hn gen
  obtain ⟨i,c⟩ := not_central nc
  refine ⟨g.toFree, Matrix.of T, i, c, ?_, ?_, no_three b⟩
  · rw [freeEval_toFree]
    exact z
  · rw [tr,sum_eq_finset] at t
    exact t

theorem question46_lower {g : Poly ℂ} (w : PowerWitness n g) (hn : 8 ≤ n) (gen : Generic ℂ n) :
    ∃ (f : F) (T : MatrixN n), ¬ CyclicIdentity n f ∧ ¬ Central n f ∧
      trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r := by
  obtain ⟨T,t,b⟩ := shifted_obstruction (p := shift g) hn (gc gen w.1 w.2).1 w.2
    (fun x => ⟨1,x,by rw [shift_formula,one_smul]⟩)
  refine ⟨(shift g).toFree, Matrix.of T, ?_, (not_central (shift_nc w.1)).2, ?_, no_three b⟩
  · intro cy
    have z := cy.traceless 0
    have e := (w.properties (by omega) gen).2.1
    unfold ev at e
    rw [freeEval_toFree] at z
    change trace (Matrix.of (eval (0 : Subst ℂ n) (shift g))) = 0 at z
    rw [shift_formula,e,add_zero,trace_one,Fintype.card_fin] at z
    exact Nat.cast_ne_zero.mpr (by omega) z
  · rw [tr,sum_eq_finset] at t
    exact t

#print axioms question44
#print axioms question46_upper
#print axioms question46_lower
end Challenge.Questions
