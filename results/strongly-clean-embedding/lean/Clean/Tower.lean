import Clean.Defs
import Mathlib.Algebra.Colimit.DirectLimit

namespace Clean
noncomputable section
universe u v
variable {K : Type u} [Field K]

lemma map_sc {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    (f : R →ₐ[K] S) {x : R} (h : SC x) : SC (f x) := by
  obtain ⟨e,he,hc,hu⟩ := h
  exact ⟨f e,by rw [← map_mul,he],by rw [← map_mul,hc,map_mul],by rw [← map_sub]; exact hu.map f⟩

variable (R : ℕ → Type v) [∀ n, Ring (R n)] [∀ n, Algebra K (R n)]
    (g : ∀ n, R n →ₐ[K] R (n+1))

def chain (i j : ℕ) (h : i ≤ j) : R i →ₐ[K] R j :=
  Nat.leRec (motive := fun j _ => R i →ₐ[K] R j) (AlgHom.id K (R i))
    (fun {k} _ u => (g k).comp u) h

lemma refl_chain (i) : chain R g i i le_rfl = AlgHom.id K (R i) := by
  unfold chain; rw [Nat.leRec_self]

lemma succ_chain (i j) (h : i ≤ j) :
    chain R g i (j+1) (Nat.le_succ_of_le h) = (g j).comp (chain R g i j h) := by
  unfold chain; rw [Nat.leRec_succ _ _ h]

instance : DirectedSystem R (fun i j h => ⇑(chain R g i j h)) where
  map_self i x := by rw [refl_chain]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [refl_chain]; rfl
    | succ k h ih =>
      rw [succ_chain R g j k h,succ_chain R g i k (hij.trans h),
          AlgHom.comp_apply,AlgHom.comp_apply,ih]

theorem limitClean (hg : ∀ i, Function.Injective (g i)) (hs : ∀ i x, SC (g i x)) :
    ∃ (S : Type v) (_ : Ring S) (_ : Algebra K S) (f : R 0 →ₐ[K] S),
      Function.Injective f ∧ ∀ x : S, SC x := by
  have inj (i j) (h : i ≤ j) : Function.Injective (chain R g i j h) := by
    induction j, h using Nat.le_induction with
    | base => rw [refl_chain]; exact Function.injective_id
    | succ j h ih => rw [succ_chain R g i j h]; exact (hg j).comp ih
  let f := chain R g
  refine ⟨DirectLimit R f, inferInstance, inferInstance, DirectLimit.Algebra.of R f 0,
    DirectLimit.mk_injective f inj 0, ?_⟩
  intro z; obtain ⟨i,x,rfl⟩ := DirectLimit.exists_eq_mk f z
  change SC (DirectLimit.Algebra.of (R := K) R f i x)
  rw [← DirectLimit.Algebra.of_f (Nat.le_succ i)]
  apply map_sc
  unfold f
  rw [succ_chain R g i i le_rfl,refl_chain]
  exact hs i x

structure Stage (K : Type u) [Field K] where
  carrier : Type v
  [ring : Ring carrier]
  [alg : Algebra K carrier]

attribute [instance] Stage.ring Stage.alg

theorem iterateStep (step : Step.{u,v} K) : Extension.{u,max u v} K := by
  classical
  have key (A : Stage.{u,max u v} K) :
      ∃ (B : Stage.{u,max u v} K) (f : A.carrier →ₐ[K] B.carrier),
        Function.Injective f ∧ ∀ x, SC (f x) := by
    obtain ⟨S,r,a,f,h⟩ := step A.carrier
    exact ⟨@Stage.mk K _ S r a,f,h⟩
  choose next g hg using key
  intro A r a
  let stages : ℕ → Stage.{u,max u v} K := Nat.rec (motive := fun _ => Stage.{u,max u v} K) (@Stage.mk K _ A r a) (fun _ B => next B)
  exact @limitClean K _ (fun i => (stages i).carrier) (fun i => (stages i).ring)
    (fun i => (stages i).alg) (fun i => g (stages i))
    (fun i => (hg (stages i)).1) (fun i => (hg (stages i)).2)
end
end Clean
