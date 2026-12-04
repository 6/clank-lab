import Polynomial

namespace MorphicWordCost

universe u
variable {A B : Type u}

theorem tileWord_map {σ : Substitution A} {τ : Substitution B} {f : A → B}
    (hf : ∀ a, τ (f a) = (σ a).map f) (n : ℕ) (w : List A) :
    tileWord τ n (w.map f) = (tileWord σ n w).map f := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [tileWord_add, tileWord_add]
    have h₁ (v : List A) : tileWord τ 1 (v.map f) = (tileWord σ 1 v).map f := by
      simp only [tileWord_eq_iterate, Function.iterate_one, substitute, List.flatMap_map, List.map_flatMap]
      simp only [hf]
    rw [h₁, ih]

theorem tile_map {σ : Substitution A} {τ : Substitution B} {f : A → B}
    (hf : ∀ a, τ (f a) = (σ a).map f) (n : ℕ) (a : A) :
    tile τ n (f a) = (tile σ n a).map f := by
  simpa using tileWord_map hf n [a]

theorem range_flatMap_length_bound {B : Type u} {w : ℕ → List B} {C d : ℕ}
    (h : ∀ i, (w i).length ≤ C * (i + 1) ^ d) (n : ℕ) :
    ((List.range n).flatMap w).length ≤ n * (C * (n + 1) ^ d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, Nat.succ_mul]
    have hmono : C * (n + 1) ^ d ≤ C * (n + 1 + 1) ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _)
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left n hmono)) ((h n).trans hmono)

theorem range_flatMap_length_lower {B : Type u} {w : ℕ → List B}
    (h : ∀ n, w n ≠ []) (n : ℕ) : n ≤ ((List.range n).flatMap w).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := List.length_pos_iff.mpr (h n)
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    omega

theorem successor_polynomial_bound (C n d : ℕ) :
    n * (C * (n + 1) ^ d) ≤ C * ((n + 1) ^ d * (n + 1)) := by
  rw [← Nat.mul_assoc C, Nat.mul_comm n]
  exact Nat.mul_le_mul_left _ (Nat.le_succ n)

/-- A fresh marker followed by a nonempty polynomial word makes all prefixes of
the cumulative iterates occur in a single polynomial-growth fixed point. -/
theorem cumulative_familyCover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ)
    {w : List A} (hp : PolynomialWord σ w) :
    FamilyCover (fun n => (List.range n).flatMap (fun i => tileWord σ i w)) := by
  classical
  by_cases hw : w = []
  · subst w
    have he : (fun n => (List.range n).flatMap (fun i => tileWord σ i [])) = fun _ => [] :=
      funext fun _ => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    rw [he]
    exact FamilyCover.of_constant []
  obtain ⟨b, _⟩ := List.exists_mem_of_ne_nil w hw
  let τ : Substitution (Option A) := fun
    | none => none :: w.map some
    | some a => (σ a).map some
  have hτ : Nonerasing τ := by
    intro t
    cases t with
    | none => simp [τ]
    | some a => simpa [τ] using hσ a
  have hrec (n : ℕ) :
      tile τ n none = none :: ((List.range n).flatMap (fun i => tileWord σ i w)).map some := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tile_succ_prolongable (rfl : τ none = none :: w.map some), ih,
        tileWord_map (σ := σ) (τ := τ) (f := some) (fun _ => rfl)]
      simp [List.range_succ, List.flatMap_append, List.map_append]
  have hlower (n : ℕ) := range_flatMap_length_lower (nonempty_tileWord hσ hw) n
  have hpro : Prolongable τ none := by
    refine ⟨⟨w.map some, rfl⟩, fun n => ⟨n, ?_⟩⟩
    rw [hrec]
    simp only [List.length_cons, List.length_map]
    have := hlower n
    omega
  obtain ⟨y, hy⟩ := hpro.exists_generates
  obtain ⟨C, d, hC⟩ := hp
  have hpol : PolynomiallyBounded τ none := by
    refine ⟨C + 1, d + 1, fun n => ?_⟩
    rw [hrec, List.length_cons, List.length_map, pow_succ, Nat.add_mul, Nat.one_mul]
    have hlen := range_flatMap_length_bound hC n
    have hp : 1 ≤ (n + 1) ^ d * (n + 1) := Nat.succ_le_of_lt (by positivity)
    exact Nat.add_le_add (hlen.trans (successor_polynomial_bound C n d)) hp
  let f : Option A → A := fun a => a.getD b
  obtain ⟨K, D, _, hnil, hcov, hD⟩ := (polynomialCover τ none y hτ hy hpol).coding f
  refine ⟨D, K, hnil, hD, fun n v hv => ?_⟩
  have hfactor : IsFactor (f ∘ y) v := by
    have hpref : block (f ∘ y) 0 (tile τ n none).length = (tile τ n none).map f := by
      rw [block_coding, hy.2]
    have hi : v <:+: (tile τ n none).map f := by
      rw [hrec]
      simpa [List.map_map, f, Function.comp_def] using
        (hv.trans (show _ <:+: b :: _ from ⟨[b], [], by simp⟩))
    exact factor_of_prefix (by simpa using hpref) hi
  obtain ⟨pieces, hlen, hpieces, hflat⟩ := hcov v hfactor
  exact ⟨pieces, hlen.le, hpieces, hflat⟩

theorem tileWord_familyCover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ)
    {w : List A} (hp : PolynomialWord σ w) : FamilyCover (fun n => tileWord σ n w) := by
  obtain ⟨D, K, hnil, hD, hc⟩ := cumulative_familyCover hσ hp
  refine ⟨D, K, hnil, hD, fun n v hv => hc (n + 1) v (hv.trans ?_)⟩
  simpa [List.range_succ, List.flatMap_append] using
    (List.suffix_append ((List.range n).flatMap (fun i => tileWord σ i w)) (tileWord σ n w)).isInfix

theorem FamilyCover.finite_union [Finite A] {I : Type u} [Finite I] (f : I → ℕ → List A)
    (hf : ∀ i, FamilyCover (f i)) :
    ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧
      (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
      ∀ i n v, v <:+: f i n → UsesPieces D K v := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧
      (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
      ∀ i ∈ s, ∀ n v, v <:+: f i n → UsesPieces D K v by
    obtain ⟨D, K, hnil, hD, h⟩ := this Finset.univ
    exact ⟨D, K, hnil, hD, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{[]}, 0, rfl, fun _ hε => HasGrowth.of_finite (Set.finite_singleton _) hε.le,
      by simp⟩
  | insert i s _ ih =>
    obtain ⟨D, K, hnil, hD, h⟩ := ih
    obtain ⟨E, L, _, hE, hlocal⟩ := hf i
    refine ⟨D ∪ E, max K L, Or.inl hnil, fun ε hε => (hD ε hε).union (hE ε hε), ?_⟩
    intro j hj n v hv
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ((hlocal n v hv).mono (le_max_right _ _)).mono_dict Set.subset_union_right
    · exact ((h j hj n v hv).mono (le_max_left _ _)).mono_dict Set.subset_union_left

end MorphicWordCost
