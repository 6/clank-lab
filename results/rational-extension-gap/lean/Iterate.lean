import Wedge

namespace FieldGap

variable {F I J : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def LiftRow (I : Type) : ℕ → Type
  | 0 => I
  | n+1 => LiftRow I n ⊕ Bool

def LiftCol (J : Type) : ℕ → Type
  | 0 => J
  | n+1 => LiftCol J n × Bool

def baseCol (J : Type) : (n : ℕ) → LiftCol J n → J
  | 0,j => j
  | n+1,(j,_) => baseCol J n j

def chooseCol (J : Type) : (n : ℕ) → J → LiftCol J n
  | 0,j => j
  | n+1,j => (chooseCol J n j,false)

theorem base_choose (n : ℕ) (j : J) : baseCol J n (chooseCol J n j) = j := by
  induction n <;> simp_all [chooseCol,baseCol]

def iterMatrix (A : I → J → F) (w : ℕ → J → F) :
    (n : ℕ) → LiftRow I n → LiftCol J n → F
  | 0 => A
  | n+1 => Wedge (iterMatrix A w n) (fun j => w n (baseCol J n j))

theorem expose_lifts (A : I → J → F) (w : ℕ → J → F) (u : J → F)
    (nonzero : ∃ j, u j ≠ 0) (expose : ∀ i, ∃ j, A i j = 0 ∧ u j ≠ 0)
    (n : ℕ) : ∀ i, ∃ j, iterMatrix A w n i j = 0 ∧ u (baseCol J n j) ≠ 0 := by
  induction n with
  | zero => exact expose
  | succ n ih =>
    rintro (i|b)
    · obtain ⟨j,hj,hu⟩ := ih i
      exact ⟨(j,false),hj,hu⟩
    · obtain ⟨j,hj⟩ := nonzero
      refine ⟨(chooseCol J n j,!b), ?_, ?_⟩
      · cases b <;> rfl
      · simpa [baseCol,base_choose] using hj

/-- The full iterated matrix uses endpoint copies, including coincident
copies where an interval has length zero. The number of columns stays symbolic. -/
theorem iterated_rank {A : I → J → F} (w : ℕ → J → F) {r : ℕ} (h : ExactRank A r)
    (n : ℕ) (nn : ∀ t < n, ∀ j, 0 ≤ w t j)
    (pos : ∀ t < n, ∃ j, w t j ≠ 0)
    (sep : ∀ t < n, ∀ i, ∃ j, A i j = 0 ∧ w t j ≠ 0) :
    ExactRank (iterMatrix A w n) (r+2*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have step := wedge_rank
      (ih (fun t ht => nn t (by omega)) (fun t ht => pos t (by omega))
          (fun t ht => sep t (by omega)))
      (fun j => nn n (by omega) (baseCol J n j))
      (by obtain ⟨j,hj⟩ := pos n (by omega)
          exact ⟨chooseCol J n j, by simpa [base_choose] using hj⟩)
      (expose_lifts A w (w n) (pos n (by omega)) (sep n (by omega)) n)
    change ExactRank (Wedge _ _) _
    convert step using 1 <;> omega

end FieldGap
