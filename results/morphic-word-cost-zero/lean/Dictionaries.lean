import Challenge
import Mathlib.Data.List.Sublists

namespace MorphicWordCost

universe u

variable {A : Type u}

theorem lengthCount_mono [Finite A] {D E : Dictionary A} (h : D ⊆ E) (n : ℕ) :
    lengthCount D n ≤ lengthCount E n :=
  Nat.card_le_card_of_injective
    (fun w : {w : Fin n → A // List.ofFn w ∈ D} =>
      (⟨w.val, h w.property⟩ : {w : Fin n → A // List.ofFn w ∈ E}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {w : Fin n → A // List.ofFn w ∈ E} => z.val) h))

theorem HasGrowth.mono [Finite A] {D E : Dictionary A} {ε : ℝ}
    (hE : HasGrowth E ε) (h : D ⊆ E) : HasGrowth D ε := by
  obtain ⟨C, hC, hE⟩ := hE
  refine ⟨C, hC, fun n hn => ?_⟩
  calc
    _ ≤ (lengthCount E n : ℝ) := by exact_mod_cast lengthCount_mono h n
    _ ≤ _ := hE n hn

theorem lengthCount_union_le [Finite A] (D E : Dictionary A) (n : ℕ) :
    lengthCount (D ∪ E) n ≤ lengthCount D n + lengthCount E n := by
  classical
  let encode (w : {w : Fin n → A // List.ofFn w ∈ D ∪ E}) :
      {w : Fin n → A // List.ofFn w ∈ D} ⊕ {w : Fin n → A // List.ofFn w ∈ E} :=
    if h : List.ofFn w.val ∈ D then .inl ⟨w.val, h⟩
    else .inr ⟨w.val, w.property.resolve_left h⟩
  have hinj : Function.Injective encode := by
    intro x y h
    have hxy := congrArg (Sum.elim Subtype.val Subtype.val) h
    apply Subtype.ext
    by_cases hx : List.ofFn x.val ∈ D <;> by_cases hy : List.ofFn y.val ∈ D <;>
      simpa [encode, hx, hy] using hxy
  simpa only [lengthCount, Nat.card_sum] using Nat.card_le_card_of_injective encode hinj

theorem HasGrowth.union [Finite A] {D E : Dictionary A} {ε : ℝ}
    (hD : HasGrowth D ε) (hE : HasGrowth E ε) : HasGrowth (D ∪ E) ε := by
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨C', hC', hE⟩ := hE
  refine ⟨C + C', by positivity, fun n hn => ?_⟩
  rw [add_mul]
  calc
    _ ≤ (lengthCount D n : ℝ) + lengthCount E n := by exact_mod_cast lengthCount_union_le D E n
    _ ≤ _ := add_le_add (hD n hn) (hE n hn)

theorem HasGrowth.of_finite {D : Dictionary A} (hD : D.Finite) {ε : ℝ} (hε : 0 ≤ ε) :
    HasGrowth D ε := by
  have : Finite D := hD.to_subtype
  refine ⟨Nat.card D + 1, by positivity, fun n hn => ?_⟩
  have hc : lengthCount D n ≤ Nat.card D :=
    Nat.card_le_card_of_injective
      (fun w : {w : Fin n → A // List.ofFn w ∈ D} => (⟨_, w.property⟩ : D))
      (fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h)))
  calc
    _ ≤ (Nat.card D : ℝ) := by exact_mod_cast hc
    _ ≤ (Nat.card D : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) hε)

theorem HasGrowth.map {B : Type u} [Finite A] {D : Dictionary A} {ε : ℝ}
    (hD : HasGrowth D ε) (f : A → B) : HasGrowth (List.map f '' D) ε := by
  obtain ⟨C, hC, hD⟩ := hD
  refine ⟨C, hC, fun n hn => ?_⟩
  calc
    _ ≤ (lengthCount D n : ℝ) := by exact_mod_cast lengthCount_map_le f D n
    _ ≤ _ := hD n hn

theorem HasGrowth.reverse [Finite A] {D : Dictionary A} {ε : ℝ}
    (hD : HasGrowth D ε) : HasGrowth (List.reverse '' D) ε := by
  obtain ⟨C, hC, hD⟩ := hD
  refine ⟨C, hC, fun n hn => ?_⟩
  have he (w : Fin n → A) : List.ofFn (fun i => w i.rev) = (List.ofFn w).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_reverse, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp
      omega
  let encode (w : {w : Fin n → A // List.ofFn w ∈ List.reverse '' D}) :
      {w : Fin n → A // List.ofFn w ∈ D} :=
    ⟨fun i => w.val i.rev, by
      obtain ⟨v, hv, heq⟩ := w.property
      rw [he, ← heq, List.reverse_reverse]
      exact hv⟩
  have hi : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    funext i
    have hval := congrArg (fun z : {w : Fin n → A // List.ofFn w ∈ D} => z.val i.rev) h
    simpa [encode] using hval
  calc
    _ ≤ (lengthCount D n : ℝ) := by exact_mod_cast Nat.card_le_card_of_injective encode hi
    _ ≤ _ := hD n hn

theorem UsesPieces.nil (D : Dictionary A) (K : ℕ) : UsesPieces D K [] :=
  ⟨[], Nat.zero_le _, by simp, rfl⟩

theorem UsesPieces.mono_dict {D E : Dictionary A} {K : ℕ} {w : List A}
    (h : UsesPieces D K w) (hDE : D ⊆ E) : UsesPieces E K w := by
  obtain ⟨pieces, hlen, hmem, rfl⟩ := h
  exact ⟨pieces, hlen, fun p hp => hDE (hmem p hp), rfl⟩

theorem UsesPieces.map {B : Type u} {D : Dictionary A} {K : ℕ} {w : List A}
    (h : UsesPieces D K w) (f : A → B) : UsesPieces (List.map f '' D) K (w.map f) := by
  obtain ⟨pieces, hlen, hmem, rfl⟩ := h
  refine ⟨pieces.map (List.map f), by simpa using hlen, ?_, by simp [List.map_flatten]⟩
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact ⟨p, hmem p hp, rfl⟩

theorem UsesPieces.reverse {D : Dictionary A} {K : ℕ} {w : List A}
    (h : UsesPieces D K w) : UsesPieces (List.reverse '' D) K w.reverse := by
  obtain ⟨pieces, hlen, hmem, rfl⟩ := h
  refine ⟨(pieces.map List.reverse).reverse, by simpa using hlen, ?_, List.reverse_flatten.symm⟩
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
  exact ⟨p, hmem p hp, rfl⟩

theorem finite_infixes (v : List A) : {w | w <:+: v}.Finite := by
  classical
  apply v.sublists.toFinset.finite_toSet.subset
  intro w hw
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr (List.IsInfix.sublist hw))

end MorphicWordCost
