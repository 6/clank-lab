import Replay
import Freeze

namespace BlackBox
open Separation Separation.Batch Function
open scoped Classical
noncomputable section

def b (k : ℕ) := 8*k+7
def m (k : ℕ) := 2^(3*k+4)
def n (k : ℕ) := size (b k)
abbrev Vertex (k : ℕ) := V (n k)
abbrev Idx (k : ℕ) := Fin (m k)
abbrev Wire (k : ℕ) := Fin (b k + 1) → Bool
abbrev Block (k : ℕ) := Space (m k) (n k)
abbrev Shelf (k : ℕ) := Family (m k) (n k)
abbrev Book := Wld Shelf
abbrev Word := List Bool
abbrev Language := Word → Bool
variable {k : ℕ}

def number : Vertex k → ℕ
  | none => 0
  | some (.inl i) => i.val + 1
  | some (.inr j) => n k + 2 + j.val

lemma numbered (v : Vertex k) : number v < 2^(b k+1) := by
  rw [pow_succ,← size_add]
  change number v < (n k + 1)*2
  rcases v with _|(_|_) <;> simp only [number] <;> omega

def digits (d x : ℕ) (i : Fin d) := x.testBit i.val

lemma digits_inj {d x y} (hx : x < 2^d) (hy : y < 2^d)
    (h : digits d x = digits d y) : x = y := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < d
  · exact congrFun h ⟨j,hj⟩
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj)
  rw [Nat.testBit_lt_two_pow (hx.trans_le l), Nat.testBit_lt_two_pow (hy.trans_le l)]

def wire (k : ℕ) : Vertex k ≃ Wire k := by
  let f := fun v : Vertex k => digits (b k+1) (number v)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · intro x y he
    have hh := digits_inj (numbered x) (numbered y) he
    rcases x with _|(a|a) <;> rcases y with _|(c|c) <;>
      simp only [number] at hh <;> simp [Fin.ext_iff] <;> omega
  · rw [show Fintype.card (Vertex k) = _ from rows (b k)]
    simp

lemma zeroWire : wire k none = fun _ => false := by
  funext j
  change Nat.testBit 0 j.val = false
  simp

structure Address where
  scale : ℕ
  idx : Idx scale
  row : Vertex scale
  side : Bool
  bit : Fin (b scale+1)

def serial (a : Address) : Word :=
  List.ofFn (digits (3*a.scale+4) a.idx.val) ++
    (List.ofFn (wire a.scale a.row) ++
    (a.side :: List.ofFn (digits (b a.scale+1) a.bit.val)))

lemma length_serial (a : Address) : (serial a).length = 19*a.scale+21 := by
  have hh : (List.ofFn (wire a.scale a.row)).length = b a.scale + 1 := List.length_ofFn
  rw [serial,List.length_append,List.length_append,hh,List.length_ofFn,List.length_cons,List.length_ofFn]
  unfold b
  omega

lemma serial_inj : Injective serial := by
  rintro ⟨k,i,v,s,j⟩ ⟨l,i',v',s',j'⟩ h
  have e := congrArg List.length h
  rw [length_serial,length_serial] at e
  change 19*k+21 = 19*l+21 at e
  obtain rfl : k = l := by omega
  simp only [serial] at h
  obtain ⟨hi,h⟩ := List.append_inj h (by simp)
  obtain ⟨hv,h⟩ := List.append_inj h (by simp)
  obtain ⟨rfl,hj⟩ := List.cons.inj h
  have hbit (u : Fin (b k+1)) : u.val < 2^(b k+1) := by
    have := size_large (b k+1)
    unfold size at this
    omega
  obtain rfl := Fin.ext (digits_inj i.isLt i'.isLt (List.ofFn_injective hi))
  obtain rfl := (wire k).injective (List.ofFn_injective hv)
  obtain rfl := Fin.ext (digits_inj (hbit j) (hbit j') (List.ofFn_injective hj))
  rfl

def readBit (r : Vertex k × Vertex k) (s : Bool) (j : Fin (b k+1)) :=
  wire k (if s then r.2 else r.1) j

def lookup (a : Address) (o : Book) :=
  readBit (o a.scale a.idx a.row) a.side a.bit

/-- Total on all binary strings. -/
def language (o : Book) (s : Word) :=
  if h : ∃ a, serial a = s then lookup h.choose o else false

lemma at_serial (o : Book) (a : Address) :
    language o (serial a) = lookup a o := by
  have h : ∃ c, serial c = serial a := ⟨a,rfl⟩
  simp only [language,h,↓reduceDIte,serial_inj h.choose_spec]

lemma locality (o : Book) (k : ℕ) :
    Local (fun y : Shelf k => language (update o k y)) := by
  intro z s
  by_cases h : ∃ a, serial a = s
  · simp only [language,h,↓reduceDIte]
    generalize h.choose = a
    obtain ⟨l,i,v,side,j⟩ := a
    by_cases e : l = k
    · subst l
      refine keepRow i v fun y he => ?_
      simp only [lookup,update_self,he]
    · exact trivialKeep fun _ => by simp only [lookup,update_of_ne e]
  · exact trivialKeep fun _ => by simp [language,h]

/-- Syntax: the start has constant outputs. Else, each output bit is one
oracle gate on constants and the input wires. -/
def circuit (O : Language) (i : Idx k) (v : Vertex k) : Vertex k × Vertex k :=
  if v = none then (none,A 0) else
    ((wire k).symm fun j => O (serial ⟨k,i,v,false,j⟩),
     (wire k).symm fun j => O (serial ⟨k,i,v,true,j⟩))

def book (w : Wld Block) : Book := fun l => full (w l)

theorem source (w : Wld Block) (i : Idx k) :
    circuit (language (book w)) i = graph (w k i) 1 := by
  funext v
  by_cases h : v = none
  · subst v; rfl
  simp [circuit,h,at_serial,lookup,readBit,book,full]
  exact Prod.ext ((wire k).symm_apply_apply _) ((wire k).symm_apply_apply _)

#print axioms serial_inj
#print axioms source
#print axioms locality
end
end BlackBox
