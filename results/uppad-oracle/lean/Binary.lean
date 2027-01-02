import Bridge
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section

abbrev BitsAt (a : ℕ) := Fin a → Bool
def last (a : ℕ) := 2^a - 1
variable {a k : ℕ}

lemma width (a : ℕ) : last a + 1 = 2^a :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

def vector (a : ℕ) : Fin (last a+1) ≃ BitsAt a :=
  Equiv.ofBijective (fun i => digits a i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j h
      exact Fin.ext (digits_inj (i.isLt.trans_eq (width a)) (j.isLt.trans_eq (width a)) h),
      by simp [BitsAt,width]⟩)

lemma vector_zero (a : ℕ) : vector a 0 = fun _ => false := by
  funext i
  change Nat.testBit 0 i.val = false
  simp

inductive Input (a : ℕ)
  | const (b : Bool)
  | arg (i : Fin a)
  | prev (i : ℕ)

def Input.val (v : BitsAt a) (s : Word) : Input a → Bool
  | .const b => b
  | .arg i => v i
  | .prev i => s[i]?.getD false

inductive Logic (a : ℕ)
  | nand (x y : Input a)
  | oracle (xs : List (Input a))

def Logic.bit (v : BitsAt a) (s : Word) : Logic a → Bool ⊕ Word
  | .nand x y => .inl (!(x.val v s && y.val v s))
  | .oracle xs => .inr (xs.map (Input.val v s))

structure DAG (a : ℕ) where
  gates : List (Logic a)
  outputs : Fin a → Input a

def DAG.net (P : DAG a) : Net (last a) where
  gates := P.gates.map fun g i s => g.bit (vector a i) s
  out := fun i s => (vector a).symm fun j => (P.outputs j).val (vector a i) s

def evaluate (O : Language) (v : BitsAt a) : List (Logic a) → Word → Word
  | [], s => s
  | g::gs, s => evaluate O v gs (Sum.elim id O (g.bit v s) :: s)

def DAG.value (P : DAG a) (O : Language) (v : BitsAt a) : BitsAt a :=
  fun j => (P.outputs j).val v (evaluate O v P.gates [])

theorem dag_correct (P : DAG a) (O : Language) (v : Fin (last a+1)) :
    vector a (P.net.val O v) = P.value O (vector a v) := by
  have aux (gs : List (Logic a)) (s : Word) :
      eval O v (gs.map fun g i u => g.bit (vector a i) u) s =
        evaluate O (vector a v) gs s := by
    induction gs generalizing s with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons,eval,evaluate,ih]
  simp only [Net.val, DAG.net, Equiv.apply_symm_apply, aux]
  rfl

def promise (T : Table (BitsAt a)) :=
  let z : BitsAt a := fun _ => false
  (T z).1 = z ∧ (T z).2 ≠ z ∧ ∃! v, Sol z T v

def relabel (T : Table (BitsAt a)) : Table (Fin (last a+1)) :=
  fun i => ((vector a).symm (T (vector a i)).1,(vector a).symm (T (vector a i)).2)

lemma sol_relabel (T : Table (BitsAt a)) (i : Fin (last a+1)) :
    Sol 0 (relabel T) i ↔ Sol (fun _ => false) T (vector a i) := by
  simp only [Sol,relabel,Equiv.apply_symm_apply,ne_eq,Equiv.symm_apply_eq,← vector_zero,
    Equiv.apply_eq_iff_eq]

theorem promise_iff (T : Table (BitsAt a)) :
    Valid (relabel T) ↔ promise T := by
  simp only [Valid,promise,relabel,ne_eq,Equiv.symm_apply_eq,vector_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change (∃! i, Sol 0 (relabel T) i) ↔ _
  simp only [sol_relabel]
  constructor
  · rintro ⟨i,hi,hu⟩
    refine ⟨vector a i,hi,fun v hv => ?_⟩
    obtain ⟨j,rfl⟩ := (vector a).surjective v
    exact congrArg _ (hu j hv)
  · rintro ⟨v,hv,hu⟩
    obtain ⟨i,rfl⟩ := (vector a).surjective v
    exact ⟨i,hv,fun j hj => (vector a).injective (hu _ hj)⟩

def tableOf (P S : DAG a) (O : Language) : Table (BitsAt a) :=
  fun v => (P.value O v,S.value O v)

lemma net_table (P S : DAG a) (O : Language) :
    (fun v => (P.net.val O v,S.net.val O v)) = relabel (tableOf P S O) := by
  funext v
  simp only [relabel,tableOf,← dag_correct,Equiv.symm_apply_apply]

#print axioms dag_correct
#print axioms promise_iff
end
end BlackBox
