import Block
import Iterate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace FieldGap

variable {F I J : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def stabilize (M : I → J → F) : I ⊕ Unit → Unit ⊕ J → F :=
  Block (fun _ _ => 0) M (fun _ _ => 1)

theorem stabilize_rank {M : I → J → F} {r} (h : ExactRank M r) :
    ExactRank (stabilize M) (r+1) := by
  have hd (n) (hn : HasSize (fun (_ _ : Unit) => (1:F)) n) : Fintype.card Unit ≤ n := by
    obtain ⟨K,s,rfl,⟨f⟩⟩ := hn
    apply fooling_bound (fun p : Unit => p) (fun p => p) _ _ f
    · simp
    · intro p q h; exact (h (Subsingleton.elim p q)).elim
  simpa [stabilize,Nat.add_comm] using
    (block_rank (C := fun (_ : I) (_ : Unit) => (0:F)) h
      (fun _ _ => le_rfl) (fun _ _ => zero_le_one) hd)

def halfRows (M : I → J → F) (i : I × Bool) (j : J) : F := (2:F)⁻¹ * M i.1 j

theorem half_rank {M : I → J → F} {r} (h : ExactRank M r) : ExactRank (halfRows M) r := by
  constructor
  · obtain ⟨K,s,hs,⟨f⟩⟩ := h.1
    refine ⟨K,s,hs,⟨⟨fun i k => (2:F)⁻¹ * f.left i.1 k, f.right,
      fun i k => mul_nonneg (by positivity) (f.left_nn _ k), f.right_nn,?_⟩⟩⟩
    intro i j
    simp [halfRows,f.eval,Finset.mul_sum,mul_assoc]
  · rintro n ⟨K,s,hs,⟨f⟩⟩
    apply h.2 n
    refine ⟨K,s,hs,⟨⟨fun i k => (2:F) * f.left (i,false) k, f.right,
      fun i k => mul_nonneg (by positivity) (f.left_nn _ k),f.right_nn,?_⟩⟩⟩
    intro i j
    have eq := congrArg (fun v => (2:F)*v) (f.eval (i,false) j)
    simpa [halfRows, ←mul_assoc,Finset.mul_sum] using eq

abbrev PairIndex := (Fin 6 ⊕ Unit) × Bool
abbrev UpperIndex := Unit ⊕ Fin 11

def retained (M : Fin 6 → Fin 11 → F) (D : Fin 96 → PairIndex → F) :
    PairIndex ⊕ Fin 96 → PairIndex ⊕ UpperIndex → F :=
  Block (fun p q => if p=q then 1 else 0) (halfRows (stabilize M)) D

/-- The finite certificate supplies D, its nonnegative row combinations H,
the marked signs, the 833 omitted rows, and their incidence witnesses.
r is the nonnegative rank of exactly the input matrix M in the chosen field. -/
theorem instance_rank (M : Fin 6 → Fin 11 → F) {r} (mr : ExactRank M r)
    (D : Fin 96 → PairIndex → F) (dn : ∀ i p, 0 ≤ D i p)
    (H : PairIndex → Fin 96 → F) (hn : ∀ p i, 0 ≤ H p i)
    (diag : ∀ p, (∑ i, H p i * D i p) ≠ 0)
    (cross : ∀ p q, p ≠ q → (∑ i, H p i * D i q) = 0 ∨ (∑ i, H q i * D i p) = 0)
    (w : ℕ → PairIndex ⊕ UpperIndex → F)
    (nn : ∀ t < 833, ∀ j, 0 ≤ w t j) (pos : ∀ t < 833, ∃ j, w t j ≠ 0)
    (sep : ∀ t < 833, ∀ i, ∃ j, retained M D i j = 0 ∧ w t j ≠ 0) :
    ExactRank (iterMatrix (retained M D) w 833) (r+1681) := by
  have dl (n) (h : HasSize D n) : Fintype.card PairIndex ≤ n := by
    obtain ⟨K,s,rfl,⟨f⟩⟩ := h
    exact fooling_bound id id diag cross (leftMultiply H hn f)
  have h := block_rank (half_rank (stabilize_rank mr))
    (C := fun (p q : PairIndex) => if p=q then (1:F) else 0)
    (fun p q => by by_cases h : p=q <;> simp [h]) dn dl
  have sz : Fintype.card PairIndex = 14 := by simp [PairIndex]
  rw [sz] at h
  have it := iterated_rank w (show ExactRank (retained M D) (14+(r+1)) from h)
    833 nn pos sep
  convert it using 1 <;> omega

end FieldGap
