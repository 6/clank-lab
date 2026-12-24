import Tour.Bridge
import Tour.Geometry
import Tour.Convert

/-! From the arrangement to sign words and back. -/
namespace Alternating
set_option autoImplicit false
open SimpleGraph

/-- Sign vectors with a property `P`, adjacent when they differ in exactly one place. -/
def flips {n : ℕ} (P : (Fin n → Bool) → Prop) : SimpleGraph {x // P x} where
  Adj x y := ∃! i, x.1 i ≠ y.1 i
  symm := ⟨fun _ _ ⟨i, h, u⟩ => ⟨i, h.symm, fun j hj => u j hj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

noncomputable instance {n : ℕ} (P : (Fin n → Bool) → Prop) : Fintype {x // P x} :=
  @Subtype.fintype _ _ (Classical.decPred _) _

/-- Difference between the numbers of these vectors with an even and an odd number of minus signs. -/
noncomputable def oddEven {n : ℕ} (P : (Fin n → Bool) → Prop) : ℤ :=
  |((Finset.univ.filter fun x : {x // P x} => Even (Finset.univ.filter fun i => x.1 i).card).card : ℤ) -
    (Finset.univ.filter fun x : {x // P x} => ¬ Even (Finset.univ.filter fun i => x.1 i).card).card|

/-- A sign vector taken by some point off the hyperplanes. -/
def IsTope {n : ℕ} (α : Fin n → ℝ) (d : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ c : Fin d → ℝ, SignsOf α c x

theorem ham_congr {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ x, P x ↔ Q x) :
    (flips P).IsHamiltonian ↔ (flips Q).IsHamiltonian := by
  obtain rfl : P = Q := funext fun x => propext (h x)
  rfl

theorem oddEven_congr {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ x, P x ↔ Q x) :
    oddEven P = oddEven Q := by
  obtain rfl : P = Q := funext fun x => propext (h x)
  rfl

variable {n d : ℕ} {α : Fin n → ℝ}

theorem tope_iff (mono : StrictMono α) (hd : 1 ≤ d) (hn : 1 ≤ n) (x : Fin n → Bool) :
    (∃ c : Fin d → ℝ, SignsOf α c x) ↔ Tope (d-1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  constructor
  · rintro ⟨c, h⟩; exact few_changes mono c x h
  · intro h
    have : Changes x ≤ d-1 := h
    exact few_changes_realized mono x (by omega)

theorem adj_iff (x y : Fin n → Bool) : (∃! i, x i ≠ y i) ↔ Adj x y := by
  constructor
  · rintro ⟨j, h, u⟩
    refine ⟨j, fun i => ?_⟩
    split
    · next e => subst e; revert h; cases x i <;> cases y i <;> simp
    · next e => by_contra c; exact e (u i (Ne.symm c))
  · rintro ⟨j, h⟩
    refine ⟨j, by simp [h], fun i hi => ?_⟩
    by_contra c
    simp [h, c] at hi

theorem ham_words {k : ℕ} : Ham (fun _ : {x : Fin n → Bool // Tope k x} => True) (flips (Tope k)).Adj ↔
    Ham (@Tope n k) Adj := by
  classical
  by_cases ne : ∃ x : Fin n → Bool, Tope k x
  · obtain ⟨x0, h0⟩ := ne
    let g : Sign n → {x : Fin n → Bool // Tope k x} := fun x => if h : Tope k x then ⟨x, h⟩ else ⟨x0, h0⟩
    have gv : ∀ x, Tope k x → (g x).1 = x := fun x hx => by
      have : g x = ⟨x, hx⟩ := dite_eq_left hx
      rw [this]
    constructor
    · exact transfer (fun x => x.1) g (fun x _ => x.2) (fun _ _ => trivial)
        (fun x _ => Subtype.ext (gv _ x.2)) gv (fun x y _ _ h => (adj_iff _ _).mp h)
    · refine transfer g (fun x => x.1) (fun _ _ => trivial) (fun x _ => x.2) gv
        (fun x _ => Subtype.ext (gv _ x.2)) (fun x y hx hy h => (adj_iff _ _).mpr ?_)
      rw [gv x hx, gv y hy]; exact h
  · have no : ∀ x : Fin n → Bool, ¬ Tope k x := fun x h => ne ⟨x, h⟩
    constructor <;> rintro ⟨R, t, fit⟩
    · exact ⟨fun _ _ => False, ⟨⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
        fun x h => (no x h).elim, fun _ _ _ h => h.elim⟩, fun _ _ x _ h => (no x h).elim⟩, fun _ _ h => h.elim⟩
    · exact ⟨fun _ _ => False, ⟨⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
        fun x _ => (no _ x.2).elim, fun _ _ _ h => h.elim⟩, fun _ _ x _ _ => (no _ x.2).elim⟩, fun _ _ h => h.elim⟩

theorem sgn_card (x : Fin n → Bool) :
    sgn x = if Even (Finset.univ.filter fun i => x i).card then 1 else -1 := by
  have : sgn x = (-1)^(Finset.univ.filter fun i => x i).card := by
    unfold sgn sg
    rw [Finset.prod_ite]; simp
  rw [this]
  split
  · next h => exact h.neg_one_pow
  · next h => exact (Nat.not_even_iff_odd.mp h).neg_one_pow

theorem oddEven_eq (k : ℕ) : oddEven (@Tope n k) = |total' n k| := by
  classical
  unfold oddEven
  congr 1
  have a : total' n k = ∑ x : {x : Fin n → Bool // Tope k x}, sgn x.1 := by
    unfold total'
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : {x : Fin n → Bool // Tope k x}))
      (fun x _ => x.1) (fun _ _ => Finset.mem_univ _)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [a]
  simp only [sgn_card, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  ring

/-- Words of length `n` with at most `k` changes: the signed count. -/
theorem words_zero_iff {k : ℕ} (h : k < n) (hn : 2 ≤ n) :
    oddEven (@Tope n k) = 0 ↔ (Odd n ∨ Odd k) := by
  rw [oddEven_eq, abs_eq_zero, total_zero_iff n k h hn, Nat.odd_iff, Nat.odd_iff]

/-- Words of length `n` with at most `k` changes: the circuits. -/
theorem words_hamiltonian_iff {k : ℕ} (h1 : 1 ≤ k) (h : k < n) :
    (flips (@Tope n k)).IsHamiltonian ↔ (Odd n ∨ Odd k) := by
  classical
  rw [Nat.odd_iff, Nat.odd_iff, ← Rows.words_iff n k h1 h, ← ham_words]
  have mk : ∀ b, Tope k (fun _ : Fin n => b) := by
    intro b
    unfold Tope
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [changes_eq]; simp
  let v : Bool → {x : Fin n → Bool // Tope k x} := fun b => ⟨fun _ => b, mk b⟩
  have card : Fintype.card {x : Fin n → Bool // Tope k x} ≠ 1 := by
    intro e
    have := Fintype.card_le_one_iff.mp e.le (v false) (v true)
    have := congrFun (congrArg Subtype.val this) ⟨0, by omega⟩
    simp [v] at this
  exact ⟨fun h => by convert ham_of_isHamiltonian card (by convert h),
    fun h => by convert isHamiltonian_of_ham (v false) h⟩

/-- A word has at most `n - 1` changes. -/
theorem changes_lt (hn : 1 ≤ n) (x : Fin n → Bool) : Changes x < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [← card_breaks]
  exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))

/-- Topes are the words with at most `min n d - 1` changes. -/
theorem tope_words (mono : StrictMono α) (hd : 1 ≤ d) (hn : 1 ≤ n) (x : Fin n → Bool) :
    IsTope α d x ↔ Tope (min n d - 1) x := by
  unfold IsTope
  rw [tope_iff mono hd hn]
  have := changes_lt hn x
  unfold Tope; omega

/-- The odd-even invariant of the alternating arrangement. -/
theorem invariant_zero_iff (mono : StrictMono α) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    oddEven (IsTope α d) = 0 ↔ (n < d ∨ Odd n ∨ Even d) := by
  rw [oddEven_congr (tope_words mono (by omega) (by omega)), words_zero_iff (by omega) hn]
  simp only [Nat.odd_iff, Nat.even_iff]; omega

/-- The tope graph has a Hamilton circuit exactly when the invariant is zero. -/
theorem hamiltonian_iff (mono : StrictMono α) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (flips (IsTope α d)).IsHamiltonian ↔ oddEven (IsTope α d) = 0 := by
  have h := tope_words (d := d) mono (by omega) (by omega)
  rw [ham_congr h, oddEven_congr h, words_hamiltonian_iff (by omega) (by omega),
    words_zero_iff (by omega) hn]

end Alternating
