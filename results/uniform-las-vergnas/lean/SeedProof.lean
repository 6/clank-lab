import Seed
namespace LV

def Valid := ∀ s : Mask, test s.val = true

theorem data_ok (ok : Valid) (s : Mask) :
    checkSize s.val = true ∧ checkGap s.val = true ∧
    check3 s.val = true ∧ check4 s.val = true := by
  simpa only [test, Bool.and_eq_true, and_assoc] using ok s

theorem present (s : Mask) (x y : Index) :
    marked (put s x) y = (marked s y || decide (x.val = y.val)) := by
  simp only [marked, put, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem absent (s : Mask) (x y : Index) :
    marked (cut s x) y = (marked s y && !decide (x.val = y.val)) := by
  simp only [marked, cut, Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow]
  have eq : (4095 : Nat).testBit y.val = true := by
    rw [show (4095 : Nat) = 2^12-1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true y.isLt
  rw [eq, Bool.true_xor]

theorem sizes (ok : Valid) (s : Mask) :
    count s ≤ 12 ∧
    (count s = 0 ∨ (every 12 fun x => !(s.val.testBit x)) = false) ∧
    (count s = 12 ∨ (every 12 fun x => s.val.testBit x) = false) ∧
    ∀ x : Index, (marked s x = true → count (cut s x) + 1 = count s) ∧
      (¬ marked s x = true → count (put s x) = count s + 1) := by
  have h := (data_ok ok s).1
  simp only [checkSize, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro x
  have e := every_iff.mp h.2.2.2 x.val x.isLt
  constructor
  · intro hx
    change s.val.testBit x.val = true at hx
    simp [hx] at e
    exact e
  · intro hx
    change ¬ s.val.testBit x.val = true at hx
    simp [hx] at e
    exact e

theorem seedRegular (ok : Valid) : Regular seed where
  bound := fun s => (sizes ok s).1
  inward := fun s x => ((sizes ok s).2.2.2 x).1
  outward := fun s x => ((sizes ok s).2.2.2 x).2
  twice := by
    intro s x y hxy hx hy
    change decide (x.val < y.val) = true at hxy
    have ne := Nat.ne_of_lt (of_decide_eq_true hxy)
    have h : ¬marked (put s x) y = true := by
      rw [present, decide_eq_false ne, Bool.or_false]
      exact hy
    change count (put (put s x) y) = count s + 2
    rw [((sizes ok _).2.2.2 y).2 h, ((sizes ok _).2.2.2 x).2 hx]
  trans := by
    intro x y z hxy hyz
    exact decide_eq_true (Nat.lt_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))
  swap := by
    intro s x y hx hy
    have h : ¬marked (cut s x) y = true := by
      rw [absent, Bool.and_eq_true]
      exact fun t => hy t.1
    exact (((sizes ok _).2.2.2 y).2 h).trans (((sizes ok _).2.2.2 x).1 hx)
  inside := by
    intro s pos
    apply Classical.byContradiction
    intro none
    have e := (sizes ok s).2.1.resolve_left (Nat.ne_of_gt pos)
    have t : (every 12 fun x => !(s.val.testBit x)) = true := by
      apply every_iff.mpr
      intro i hi
      have f : ¬s.val.testBit i = true := fun h => none ⟨⟨i,hi⟩,h⟩
      simp [f]
    exact Bool.noConfusion (t.symm.trans e)
  outside := by
    intro s small
    apply Classical.byContradiction
    intro none
    have e := (sizes ok s).2.2.1.resolve_left (Nat.ne_of_lt small)
    have t : (every 12 fun x => s.val.testBit x) = true := by
      apply every_iff.mpr
      intro i hi
      exact Classical.byContradiction fun h => none ⟨⟨i,hi⟩,h⟩
    exact Bool.noConfusion (t.symm.trans e)

theorem fromEvery {n : Nat} {s : Mask} {f : Nat → Bool}
    (h : (every n fun k => s.val.testBit k || f k) = true)
    (x : Index) (lt : x.val < n) (hx : ¬marked s x = true) : f x.val = true :=
  (Bool.or_eq_true _ _ ▸ every_iff.mp h x.val lt : _ ∨ _).resolve_left hx

theorem fromTriple {a b c} (h : triple a b c = true) : GP a b c := by
  simpa only [triple, GP, Bool.or_eq_true, beq_iff_eq] using h

theorem goodSeed (ok : Valid) : Flag seed where
  toRegular := seedRegular ok
  gp := by
    intro s x y z t hxy hyz hzt hx hy hz ht
    have t1 := fromEvery (s := s) (data_ok ok s).2.2.2 t t.isLt ht
    have t2 := fromEvery (s := s) t1 z (of_decide_eq_true hzt) hz
    have t3 := fromEvery (s := s) t2 y (of_decide_eq_true hyz) hy
    exact fromTriple (fromEvery (s := s) t3 x (of_decide_eq_true hxy) hx)
  adj := by
    intro s x y z hxy hyz hx hy hz
    have t1 := fromEvery (s := s) (data_ok ok s).2.2.1 z z.isLt hz
    have t2 := fromEvery (s := s) t1 y (of_decide_eq_true hyz) hy
    exact fromTriple (fromEvery (s := s) t2 x (of_decide_eq_true hxy) hx)

theorem seedGap (ok : Valid) : Covers seed seedBound := by
  intro s d flat eq
  have allSame : same s.val d = true := by
    apply every_iff.mpr
    intro x hx
    rw [Bool.or_eq_true]
    by_cases i : s.val.testBit x = true
    · right
      apply every_iff.mpr
      intro y hy
      rw [Bool.or_eq_true]
      by_cases j : s.val.testBit y = true
      · exact Or.inl j
      exact Or.inr (beq_iff_eq.mpr (flat ⟨x,hx⟩ ⟨y,hy⟩ i j))
    · left
      simp [i]
  have gap := (data_ok ok s).2.1
  change bits s.val = 3 at eq
  cases d <;> simp [checkGap, eq, allSame] at gap

#print axioms goodSeed
#print axioms seedGap
end LV
