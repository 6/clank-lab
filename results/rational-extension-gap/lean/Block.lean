import Factors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FieldGap

variable {F I B P J : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Block (C : I → P → F) (Z : I → J → F) (D : B → P → F) :
    I ⊕ B → P ⊕ J → F
  | .inl i, .inl p => C i p
  | .inl i, .inr j => Z i j
  | .inr b, .inl p => D b p
  | .inr _, .inr _ => 0

variable {C : I → P → F} {Z : I → J → F} {D : B → P → F}

/-- A nonnegative left multiplier transports every factorization. -/
def leftMultiply {B' K : Type} [Fintype B] (H : B' → B → F)
    (hn : ∀ i b, 0 ≤ H i b) {s : Finset K} (f : Factor D s) :
    Factor (fun i p => ∑ b, H i b * D b p) s where
  left i k := ∑ b, H i b * f.left b k
  right := f.right
  left_nn i k := Finset.sum_nonneg (fun b _ => mul_nonneg (hn i b) (f.left_nn b k))
  right_nn := f.right_nn
  eval i p := by
    simp_rw [f.eval, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

theorem block_rank [Fintype P] {r} (rz : ExactRank Z r)
    (hc : ∀ i p, 0 ≤ C i p) (hd : ∀ b p, 0 ≤ D b p)
    (d_lower : ∀ n, HasSize D n → Fintype.card P ≤ n) :
    ExactRank (Block C Z D) (Fintype.card P + r) := by
  classical
  constructor
  · obtain ⟨K,s,hs,⟨f⟩⟩ := rz.1
    let U : I ⊕ B → P ⊕ K → F
      | .inl i, .inl p => C i p
      | .inl i, .inr k => f.left i k
      | .inr b, .inl p => D b p
      | .inr _, .inr _ => 0
    let V : P ⊕ K → P ⊕ J → F
      | .inl p, .inl q => if p=q then 1 else 0
      | .inr k, .inr j => f.right k j
      | _, _ => 0
    refine ⟨_, (Finset.univ : Finset P).disjSum s, by simp [hs], ⟨⟨U,V,?_,?_,?_⟩⟩⟩
    · rintro (i|b) (p|k) <;> simp [U,hc,hd,f.left_nn]
    · rintro (p|k) (q|j) <;> simp [V,f.right_nn]
      split <;> simp
    · rintro (i|b) (p|j) <;> simp [Finset.sum_disj_sum,U,V,Block,f.eval]
  · rintro m ⟨K,s,hs,⟨f⟩⟩
    let t := s.filter (fun k => ∃ b, f.left (.inr b) k ≠ 0)
    have sub : t ⊆ s := Finset.filter_subset _ _
    have first : Factor D t := f.restrict Sum.inr Sum.inl t sub (by
      intro b p k hk hx
      have z : f.left (.inr b) k = 0 := Classical.byContradiction
        (fun nz => hx (Finset.mem_filter.mpr ⟨hk,b,nz⟩))
      rw [z,zero_mul])
    have second : Factor Z (s \ t) := f.restrict Sum.inl Sum.inr _ Finset.sdiff_subset (by
      intro i j k hk hx
      have ht : k ∈ t := by simpa [hk] using hx
      obtain ⟨b,nz⟩ := (Finset.mem_filter.mp ht).2
      have z : Block C Z D (.inr b) (.inr j) = 0 := rfl
      rw [(mul_eq_zero.mp (f.term_zero hk z)).resolve_left nz, mul_zero])
    have a := d_lower _ first.hasSize
    have b := rz.2 _ second.hasSize
    rw [Finset.card_sdiff sub] at b
    have c := Finset.card_le_card sub
    omega

end FieldGap
