import Std

/-!
Truth tables with a constructive completeness proof. Bit i represents
one Boolean valuation. Every valuation on 0,...,n-1 has a row.
-/
namespace Maps
def ones (n : Nat) := 2 ^ (2 ^ n) - 1
def col : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v =>
    if v == n then ones n <<< (2^n)
    else let m := col n v &&& ones n
         m ||| (m <<< (2^n))

theorem full {n i : Nat} (h : i < 2^n) : (ones n).testBit i = true := by
  simp [ones, Nat.testBit_two_pow_sub_one, h]

theorem realize (n : Nat) (f : Nat → Bool) :
    ∃ i < 2^n, ∀ v, v < n → (col n v).testBit i = f v := by
  induction n with
  | zero => exact ⟨0, by decide, fun _ hv => by omega⟩
  | succ n ih =>
    obtain ⟨i, hi, h⟩ := ih
    rw [Nat.pow_succ]
    cases he : f n
    · refine ⟨i, by omega, ?_⟩
      intro v hv
      by_cases eq : v = n
      · subst v
        simp [col, Nat.testBit_shiftLeft, Nat.not_le.mpr hi, he]
      · simp [col, eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
          Nat.not_le.mpr hi, full hi, h v (by omega)]
    · refine ⟨i + 2^n, by omega, ?_⟩
      intro v hv
      have ge : i + 2^n ≥ 2^n := by omega
      have empty : (ones n).testBit (i+2^n) = false := by
        simp [ones, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr ge]
      by_cases eq : v = n
      · subst v
        simp [col, Nat.testBit_shiftLeft, ge, he, full hi]
      · simp [col, eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
          ge, empty, full hi, h v (by omega)]

abbrev Edge := Nat × Nat

def cross (f : Nat → Bool) (e : Edge) : Bool := f e.1 ^^ f e.2

def cut (f : Nat → Bool) (es : List Edge) := (es.filter (cross f)).length

/-- Slots for at least one, two and three edges between the color classes. -/
def tallies (n : Nat) : List Edge → Nat × Nat × Nat
  | [] => (0,0,0)
  | (u,v)::es =>
    let (a,b,c) := tallies n es
    let x := col n u ^^^ col n v
    (a ||| x, b ||| (x &&& a), c ||| (x &&& b))

theorem tally_spec {n i : Nat} {f : Nat → Bool}
    (h : ∀ v, v < n → (col n v).testBit i = f v)
    {es : List Edge} (ok : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ((tallies n es).1.testBit i = true ↔ 1 ≤ cut f es) ∧
    ((tallies n es).2.1.testBit i = true ↔ 2 ≤ cut f es) ∧
    ((tallies n es).2.2.testBit i = true ↔ 3 ≤ cut f es) := by
  induction es with
  | nil => simp [tallies, cut]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨hu,hv⟩ := ok (u,v) (by simp)
    obtain ⟨ha,hb,hc⟩ := ih (fun e he => ok e (by simp [he]))
    have eq : cut f ((u,v)::es) = cut f es + if f u ^^ f v then 1 else 0 := by
      simp [cut, List.filter_cons, cross]
      split <;> simp
    simp only [tallies, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      h u hu, h v hv, Bool.or_eq_true, Bool.and_eq_true, ha, hb, hc, eq]
    cases f u ^^ f v <;> simp <;> omega

end Maps

namespace Maps
abbrev Cases := List (List Nat)

def matchRow (n : Nat) (side : List Nat) (p : Bool) : List Nat → Nat
  | [] => ones n
  | v::vs =>
    let want := side.contains v ^^ p
    (if want then col n v else col n v ^^^ ones n) &&& matchRow n side p vs

def accepted (n : Nat) (vs : List Nat) : Cases → Nat
  | [] => 0
  | xs::rest => matchRow n xs false vs ||| matchRow n xs true vs ||| accepted n vs rest

def Admits (vs : List Nat) (allowed : Cases) (f : Nat → Bool) :=
  ∃ xs ∈ allowed, ∃ p : Bool, ∀ v ∈ vs, f v = (xs.contains v ^^ p)

theorem match_spec {n i : Nat} {f : Nat → Bool} (hi : i < 2^n)
    (h : ∀ v, v < n → (col n v).testBit i = f v)
    (xs : List Nat) (p : Bool) {vs : List Nat} (ok : ∀ v ∈ vs, v < n) :
    (matchRow n xs p vs).testBit i = true ↔ ∀ v ∈ vs, f v = (xs.contains v ^^ p) := by
  induction vs with
  | nil => simp [matchRow, full hi]
  | cons v vs ih =>
    have hv := h v (ok v (by simp))
    have tail := ih (fun w hw => ok w (by simp [hw]))
    simp only [matchRow, Nat.testBit_and, Bool.and_eq_true, tail, List.forall_mem_cons]
    cases e : xs.contains v ^^ p <;> simp [Nat.testBit_xor, full hi, hv]

theorem admit_spec {n i : Nat} {f : Nat → Bool} (hi : i < 2^n)
    (h : ∀ v, v < n → (col n v).testBit i = f v)
    {vs : List Nat} (ok : ∀ v ∈ vs, v < n) (options : Cases) :
    (accepted n vs options).testBit i = true ↔ Admits vs options f := by
  induction options with
  | nil => simp [accepted, Admits]
  | cons xs rest ih =>
    simp only [accepted, Nat.testBit_or, Bool.or_eq_true, match_spec hi h xs false ok,
      match_spec hi h xs true ok, ih]
    simp [Admits, Bool.exists_bool, or_assoc]

def passes (n : Nat) (vs : List Nat) (es : List Edge) (options : Cases) : Bool :=
  (vs.all (· < n)) && (es.all (fun e => e.1 < n && e.2 < n)) &&
  ((tallies n es).2.2 ||| accepted n vs options == ones n)

theorem from_pass {n : Nat} {vs : List Nat} {es : List Edge} {options : Cases}
    (cert : passes n vs es options = true) (f : Nat → Bool) (small : cut f es ≤ 2) :
    Admits vs options f := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at cert
  obtain ⟨⟨hv,he⟩,eq⟩ := cert
  obtain ⟨i,hi,h⟩ := realize n f
  have ht := full hi
  rw [← eq, Nat.testBit_or, Bool.or_eq_true, (tally_spec h he).2.2,
      admit_spec hi h hv options] at ht
  exact ht.resolve_left (by omega)
end Maps
