import Henon

/-!
The endpoint used with nothing left to assume: `main_of_inputs` applied to `inputs_can_hold`, and
again to `inputs_can_hold_block`, gives C(1) at the classical parameters, that is, both fixed points
of the Hénon map are saddles. In the first every point is in `C`, so both fixed points come from
the search's result. In the second the negative fixed point is in a B leaf and comes from the chain
lemma (the block condition), and the positive one comes from the search's result.
This file is not part of the library; `lake env lean One.lean` must end with status 0.
-/

open Henon in
example : Claim (7 / 5) (3 / 10) 1 :=
  main_of_inputs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) inputs_can_hold

open Henon in
example : Claim (7 / 5) (3 / 10) 1 :=
  main_of_inputs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) inputs_can_hold_block.1
