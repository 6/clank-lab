import Poly
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- For each output, one start bit and a list of wires into an oracle gate. -/
abbrev Pin (k : ℕ) := Bool ⊕ Fin (b k + 1)
abbrev Schema (k : ℕ) := Bool → Fin (b k + 1) → Bool × List (Pin k)

def shape (i : Idx k) : Schema k := fun s j =>
  (wire k (if s then A 0 else none) j,
  (List.ofFn (digits (3*k+4) i.val)).map Sum.inl ++
    ((List.ofFn id).map Sum.inr ++
      (Sum.inl s :: (List.ofFn (digits (b k+1) j.val)).map Sum.inl)))

def point (a : Schema k) (O : Language) (v : Wire k) (s : Bool) : Wire k :=
  fun j => if v = (fun _ => false) then (a s j).1
    else O ((a s j).2.map (Sum.elim id v))

def readSource (a : Schema k) (O : Language) : Table (Wire k) :=
  fun v => (point a O v false, point a O v true)

theorem read_shape (O : Language) (i : Idx k) (v : Vertex k) :
    readSource (shape i) O (wire k v) =
    (wire k (circuit O i v).1,wire k (circuit O i v).2) := by
  by_cases h : v = none
  · subst v
    ext <;> simp [readSource,point,shape,circuit,zeroWire]
  · have hh : wire k v ≠ (fun _ => false) := by rw [← zeroWire]; simpa
    ext <;> simp [readSource,point,shape,circuit,h,hh,serial,Function.comp_def]

theorem decoded (O : Language) (i : Idx k) (v : Wire k) :
    Sol (fun _ => false) (readSource (shape i) O) v ↔
    Sol none (circuit O i) ((wire k).symm v) := by
  obtain ⟨u,rfl⟩ := (wire k).surjective v
  simp only [Sol,read_shape,Equiv.symm_apply_apply,← zeroWire,ne_eq,Equiv.apply_eq_iff_eq]

/-- Unary width including delimiter, then a fixed-width record per output.
Each pin has a tag and a payload of the source width. -/
def sizeBits (a : Schema k) :=
  (b k+2) + ∑ s, ∑ j, (1 + (a s j).2.length * (b k+2))

def inputSize (k : ℕ) := b k + 2 + 2 * ((b k+1)*(1+(19*k+21)*(b k+2)))

theorem same_size (i : Idx k) : sizeBits (shape i) = inputSize k := by
  have h (s : Bool) (j : Fin (b k+1)) : ((shape i) s j).2.length = 19*k+21 := by
    unfold shape
    dsimp only
    rw [List.length_append,List.length_append,List.length_cons,List.length_map,List.length_map,List.length_map,List.length_ofFn,List.length_ofFn,List.length_ofFn]
    unfold b
    omega
  simp [sizeBits,h,inputSize,Finset.sum_const,two_mul]

theorem cubic (k : ℕ) : inputSize k + 1 ≤ 4000 * (k+1)^3 := by
  unfold inputSize b
  nlinarith [Nat.zero_le (k^3)]

#print axioms decoded
#print axioms same_size
#print axioms cubic
end
end BlackBox
