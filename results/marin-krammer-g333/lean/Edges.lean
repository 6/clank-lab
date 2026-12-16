import Links
namespace Marin.Explicit

set_option maxRecDepth 8000
set_option maxHeartbeats 20000000
private instance (a b c : Fin 9) : Decidable (dualTriple a b c) := by
  unfold dualTriple
  infer_instance
private instance (x y : Factor) : Decidable (permitted x y) := by
  rcases x with ⟨_ | _, a⟩ <;> rcases y with ⟨_ | _, b⟩ <;>
    unfold permitted dualTransfer <;> dsimp <;> infer_instance

theorem leftInverse : ∀ x, check (prod (E x) (P x))
    (if x.1 then [⟨0,0,0,0,1⟩,⟨1,1,0,0,1⟩,⟨2,2,0,0,1⟩,⟨3,3,0,0,1⟩] else pick 0)
    = true := by decide +kernel

theorem initialOK : ∀ x, edgeCheck (false,incoming x) x (edge (false,incoming x) x) = true := by
  decide +kernel

theorem legalOK (x : Factor) :
    ∀ y, permitted x y → edgeCheck x y (edge x y) = true := by
  rcases x with ⟨_ | _, i⟩ <;> fin_cases i <;> (as_aux_lemma => decide +kernel)

end Marin.Explicit
