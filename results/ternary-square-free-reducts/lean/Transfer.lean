import Certificate
import Papers.arxiv_2011_12822.Quaternary

namespace TernaryReducts

def encode (w : List (Fin 4)) : List (Fin 3) := w.flatMap block

structure Inputs : Prop where
  injective : Function.Injective encode
  lift : ∀ {u v}, List.SquareStep u v → List.SquareStep (encode u) (encode v)
  project : ∀ {u v}, List.SquareStep (encode u) v →
    ∃ u', List.SquareStep u u' ∧ encode u' = v

def Claim : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ w : List (Fin 3), w.squareReductCount = k

theorem lift_reduces (h : Inputs) {u v : List (Fin 4)}
    (hr : List.SquareReduces u v) : List.SquareReduces (encode u) (encode v) := by
  induction hr with
  | refl => exact List.SquareReduces.refl _
  | tail _ hs ih => exact ih.trans (.single (h.lift hs))

theorem project_reduces (h : Inputs) {u : List (Fin 4)} {v : List (Fin 3)}
    (hr : List.SquareReduces (encode u) v) :
    ∃ u', List.SquareReduces u u' ∧ encode u' = v := by
  induction hr with
  | refl => exact ⟨u, .refl _, rfl⟩
  | tail _ hs ih =>
    obtain ⟨u', hu', rfl⟩ := ih
    obtain ⟨u'', hstep, heq⟩ := h.project hs
    exact ⟨u'', hu'.trans (.single hstep), heq⟩

theorem squareFree_encode_iff (h : Inputs) (u : List (Fin 4)) :
    (encode u).IsSquareFree ↔ u.IsSquareFree := by
  contrapose
  rw [List.not_isSquareFree_iff_exists_squareStep, List.not_isSquareFree_iff_exists_squareStep]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u', hu', _⟩ := h.project hv
    exact ⟨u', hu'⟩
  · rintro ⟨u', hu'⟩
    exact ⟨encode u', h.lift hu'⟩

theorem reducts_encode (h : Inputs) (u : List (Fin 4)) :
    (encode u).squareReducts = encode '' u.squareReducts := by
  ext v
  rw [List.mem_squareReducts_iff, Set.mem_image]
  constructor
  · rintro ⟨hr, hf⟩
    obtain ⟨u', hu', rfl⟩ := project_reduces h hr
    exact ⟨u', List.mem_squareReducts_iff.mpr ⟨hu', (squareFree_encode_iff h u').mp hf⟩, rfl⟩
  · rintro ⟨u', hu', rfl⟩
    rw [List.mem_squareReducts_iff] at hu'
    exact ⟨lift_reduces h hu'.1, (squareFree_encode_iff h u').mpr hu'.2⟩

theorem count_encode (h : Inputs) (u : List (Fin 4)) :
    (encode u).squareReductCount = u.squareReductCount := by
  rw [List.squareReductCount_def, List.squareReductCount_def, reducts_encode h]
  exact Set.InjOn.ncard_image h.injective.injOn

theorem main_of_inputs : Inputs → Claim := by
  intro h k hk
  obtain ⟨u, hu⟩ := Papers.arxiv_2011_12822.theorem_four_letters_k k hk
  exact ⟨encode u, (count_encode h u).trans hu⟩

end TernaryReducts
