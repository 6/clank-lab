import HomCommonInput
import HomFiniteDispatch
import HomOracleCompose

/-! Finite tables of bounded functions computable by actual oracle machines on a common input. -/
namespace HomHardness.ScalarTables
open CommonInput
universe u
variable {X I : Type} {b b' M : ℕ}

def scalar (enc : X → Word) (f : X → ℕ) : CountingProblem := ⟨X,enc,f⟩

theorem table_reduce [Fintype I] (enc : X → Word) (he : Function.Injective enc)
    (A : CountingProblem) (hA : Function.Injective A.encode) (hb' : ∀ x,A.value x≤b')
    (values : X → I → Fin (b+1)) (op : (I → Fin (b+1)) → Fin (M+1))
    (terms : ∀ i, PolyTuringLe (scalar enc (fun x => (values x i).val)) A) :
    PolyTuringLe (scalar enc (fun x => (op (values x)).val)) A := by
  let e := Fintype.equivFin I
  let B (j : Fin (Fintype.card I)) := scalar enc (fun x => (values x (e.symm j)).val)
  have hs : ∀ j,Function.Injective (B j).encode := fun _ => he
  have hD : PolyTuringLe (taggedFamily B) A :=
    polyTuringLe_taggedFamily_of_injective A B hA (fun j => terms (e.symm j))
  let coords (x : X) (j : Fin (Fintype.card I)) := values x (e.symm j)
  let lookup (v : Answers (Fintype.card I) b) := op (fun i => v (e i))
  have hF : PolyTuringLe (scalar enc (fun x => (op (values x)).val)) (taggedFamily B) := by
    apply polyTuringLe_lookup _ B hs (fun _ x => x) coords (fun _ _ => rfl)
      (fun _ _ => rfl) lookup
    intro x
    change (op (fun i => values x (e.symm (e i)))).val=_
    simp [scalar]
  exact hF.trans_bounded _ _ _ hD b b' (fun x => Nat.le_of_lt_succ (values x.2 (e.symm x.1)).isLt) hb'

end HomHardness.ScalarTables
#print axioms HomHardness.ScalarTables.table_reduce
