import SyntaxBB

namespace BlackBox
open Function
open scoped Classical
noncomputable section
variable {k : ℕ}

def pinCode : Pin k → Word
  | .inl c => false :: c :: List.replicate (b k) false
  | .inr j => true :: List.ofFn (digits (b k+1) j.val)

def recordAt (a : Schema k) (s : Bool) (j : Fin (b k+1)) :=
  (a s j).1 :: (a s j).2.flatMap pinCode

def sideBits (a : Schema k) (s : Bool) :=
  (List.ofFn (recordAt a s)).flatten

def render (a : Schema k) :=
  List.replicate (b k+1) true ++ (false :: (sideBits a false ++ sideBits a true))

lemma pins_len (x : List (Pin k)) : (x.flatMap pinCode).length = x.length * (b k+2) := by
  induction x with
  | nil => simp
  | cons g gs ih =>
    have h : (pinCode g).length = b k + 2 := by
      cases g <;> simp only [pinCode,List.length_cons,List.length_replicate,List.length_ofFn]
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,add_mul,one_mul,add_comm]

lemma flatten_len {d m : ℕ} (g : Fin d → Word) (h : ∀ j, (g j).length = m) :
    (List.ofFn g).flatten.length = d*m := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih _ (fun i => h i.succ),
      add_mul,one_mul,add_comm]

theorem rendered (i : Idx k) : (render (shape i)).length = inputSize k := by
  have h (s : Bool) : (sideBits (shape i) s).length =
      (b k+1)*(1+(19*k+21)*(b k+2)) := by
    apply flatten_len
    intro j
    rw [recordAt,List.length_cons,pins_len]
    have e : ((shape i) s j).2.length = 19*k+21 := by
      unfold shape
      dsimp only
      rw [List.length_append,List.length_append,List.length_cons,List.length_map,List.length_map,
        List.length_map,List.length_ofFn,List.length_ofFn,List.length_ofFn]
      unfold b
      omega
    rw [e,add_comm]
  rw [render,List.length_append,List.length_replicate,List.length_cons,List.length_append,h,h]
  unfold inputSize
  omega

theorem first_bit (i : Idx k) (s : Bool) (j : Fin (b k+1)) :
    (shape i s j).1 = (s && decide (j.val = 0)) := by
  cases s
  · simp [shape,zeroWire]
  · change Nat.testBit 1 j.val = _
    by_cases h : j.val = 0
    · rw [h]; rfl
    · rw [Nat.testBit_lt_two_pow (show 1 < 2^j.val by exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)]
      simp only [h,decide_false,Bool.true_and]

#print axioms rendered
#print axioms first_bit
end
end BlackBox
