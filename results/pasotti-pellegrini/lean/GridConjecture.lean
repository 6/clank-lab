import GridNecessity

/-!
# The divisor criterion, in both directions, with any prescribed hole

The equivalence in the conclusion places both partners of every couple
and covers every other seat exactly once. All distances are computed
from the two natural representatives of the oriented differences.
-/
namespace BacherPrimePower
variable {n : ℕ}

def seat (k : Fin (2*n)) : ZMod (2*n+1) := (k.succ.val : ℕ)

@[simp] lemma seat_val (k : Fin (2*n)) : (seat k).val = k.succ.val :=
  ZMod.val_natCast_of_lt k.succ.isLt

lemma zmodDist_val (x y : ZMod (2*n+1)) :
    zmodDist (2*n+1) x y =
      let d := (x.val - y.val) + (y.val - x.val)
      min d (2*n+1-d) := by
  have key (x y : ZMod (2*n+1)) (h : x.val ≤ y.val) :
      zmodDist (2*n+1) x y = min (y.val - x.val) (2*n+1 - (y.val - x.val)) := by
    by_cases he : y = x
    · subst y
      simp [zmodDist]
    have : NeZero (y-x) := ⟨sub_ne_zero.mpr he⟩
    rw [zmodDist, min_comm, ← neg_sub y x, ZMod.val_neg_of_ne_zero, ZMod.val_sub h]
  dsimp only
  rcases le_total x.val y.val with h | h
  · rw [key x y h, Nat.sub_eq_zero_of_le h, zero_add]
  rw [zmodDist_comm, key y x h, Nat.sub_eq_zero_of_le h, add_zero]

lemma seat_dist (a b : Fin (2*n)) :
    zmodDist (2*n+1) (seat a) (seat b) =
      let i := a.succ.val
      let j := b.succ.val
      let d := if i ≤ j then j-i else i-j
      min d (2*n+1-d) := by
  dsimp only
  rw [zmodDist_val, seat_val, seat_val]
  dsimp only
  split <;> omega

noncomputable def place (hole : ZMod (2*n+1)) :
    Fin (2*n) ≃ {z : ZMod (2*n+1) // z ≠ hole} := by
  let f (k : Fin (2*n)) : {z : ZMod (2*n+1) // z ≠ hole} :=
    ⟨seat k + hole, by
      intro h
      have hz : seat k = 0 := add_right_cancel (h.trans (zero_add _).symm)
      have := congrArg ZMod.val hz
      simp at this⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · intro a b h
    have he : seat a + hole = seat b + hole := congrArg Subtype.val h
    have hh := congrArg ZMod.val (add_right_cancel he)
    apply Fin.ext
    simpa using hh
  rw [Fintype.card_fin, Fintype.card_subtype_compl (fun z => z = hole),
    Fintype.card_subtype_eq, ZMod.card]
  omega

/-- Pasotti–Pellegrini / Kovács, including the one-vertex case. -/
theorem pasotti_pellegrini_iff {v n : ℕ} (hv : v = 2*n+1)
    (L : Fin n → ℕ) (hr : ∀ i, 1 ≤ L i ∧ L i ≤ n) (hole : ZMod v) :
    (∃ e : (Fin n ⊕ Fin n) ≃ {z : ZMod v // z ≠ hole}, ∀ i,
      min ((e (.inl i)).val - (e (.inr i)).val).val
          ((e (.inr i)).val - (e (.inl i)).val).val = L i) ↔
    ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun i => d ∣ L i).card ≤ (v - d) / 2 := by
  subst v
  constructor
  · rintro ⟨e,h⟩
    refine divisor_condition (x := fun i => (e (.inl i)).val)
      (y := fun i => (e (.inr i)).val) ?_ L h
    intro a b he
    apply e.injective
    apply Subtype.ext
    cases a <;> cases b <;> exact he
  intro ha
  obtain ⟨p,hi,hp⟩ := pasotti_pellegrini rfl L hr ha
  let f : Fin n ⊕ Fin n → Fin (2*n) :=
    Sum.elim (fun i => (p i).1) (fun i => (p i).2)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by simp [two_mul]⟩
  refine ⟨(Equiv.ofBijective f hb).trans (place hole), ?_⟩
  intro i
  change zmodDist (2*n+1) (seat (p i).1 + hole) (seat (p i).2 + hole) = _
  rw [zmodDist_add_right, seat_dist]
  exact hp i

#print axioms pasotti_pellegrini_iff
end BacherPrimePower
