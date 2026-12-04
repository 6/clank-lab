import PolynomialFamilies

namespace MorphicWordCost

universe u
variable {A : Type u}

private abbrev Fast (σ : Substitution A) := {a : A // ¬ PolynomiallyBounded σ a}

private structure FirstChild (σ : Substitution A) (a : Fast σ) where
  before : List A
  next : Fast σ
  after : List A
  split : σ a.val = before ++ next.val :: after
  polynomial : AllPolynomial (PolynomiallyBounded σ) before

private noncomputable def firstChild (σ : Substitution A) (a : Fast σ) : FirstChild σ a := by
  classical
  have h := split_first_nonpolynomial (fun h => a.property ((polynomial_closed σ a.val).mp h))
  exact Classical.choice (by
    obtain ⟨l, b, r, he, hl, hb⟩ := h
    exact ⟨⟨l, ⟨b, hb⟩, r, he, hl⟩⟩)

private def leadingRun (σ : Substitution A) (child : ∀ a, FirstChild σ a) :
    ℕ → Fast σ → List A
  | 0, _ => []
  | n + 1, a => tileWord σ n (child a).before ++ leadingRun σ child n (child a).next

private theorem leadingRun_split (σ : Substitution A) (child : ∀ a, FirstChild σ a)
    (n : ℕ) (a : Fast σ) :
    ∃ (b : Fast σ) (tail : List A), tile σ n a.val = leadingRun σ child n a ++ b.val :: tail := by
  induction n generalizing a with
  | zero => exact ⟨a, [], rfl⟩
  | succ n ih =>
    obtain ⟨b, tail, hb⟩ := ih (child a).next
    refine ⟨b, tail ++ tileWord σ n (child a).after, ?_⟩
    rw [tile_succ, (child a).split]
    change tileWord σ n ((child a).before ++ (child a).next.val :: (child a).after) = _
    rw [tileWord_append, tileWord_cons, hb]
    simp [leadingRun, List.append_assoc]

private theorem polynomial_prefix_leadingRun (σ : Substitution A) (child : ∀ a, FirstChild σ a)
    {n : ℕ} {a : Fast σ} {run : List A}
    (h : run <+: tile σ n a.val) (hp : AllPolynomial (PolynomiallyBounded σ) run) :
    run <+: leadingRun σ child n a := by
  obtain ⟨b, tail, he⟩ := leadingRun_split σ child n a
  by_cases hlen : run.length ≤ (leadingRun σ child n a).length
  · exact List.prefix_of_prefix_length_le h (he ▸ List.prefix_append _ _) hlen
  · have hnext : leadingRun σ child n a ++ [b.val] <+: tile σ n a.val := by
      rw [he]
      exact ⟨tail, by simp [List.append_assoc]⟩
    have hr := List.prefix_of_prefix_length_le hnext h (by simp; omega)
    have hb : b.val ∈ run := hr.sublist.subset (by simp)
    exact (b.property (hp _ hb)).elim

private theorem leadingRun_length_bound [Finite A] (σ : Substitution A)
    (child : ∀ a, FirstChild σ a) :
    ∃ C d : ℕ, ∀ n a, (leadingRun σ child n a).length ≤ n * (C * (n + 1) ^ d) := by
  classical
  let := Fintype.ofFinite (Fast σ)
  choose C d h using fun a => polynomialWord_iff.mpr (child a).polynomial
  let M := Finset.univ.sup C
  let k := Finset.univ.sup d
  have hlocal (n : ℕ) (a : Fast σ) :
      (tileWord σ n (child a).before).length ≤ M * (n + 1) ^ k :=
    (h a n).trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ a))
      (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ a))))
  refine ⟨M, k, fun n => ?_⟩
  induction n with
  | zero => simp [leadingRun]
  | succ n ih =>
    intro a
    rw [leadingRun, List.length_append, Nat.succ_mul]
    have hm : M * (n + 1) ^ k ≤ M * (n + 1 + 1) ^ k :=
      Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) _)
    rw [Nat.add_comm (n * (M * (n + 1 + 1) ^ k))]
    exact Nat.add_le_add ((hlocal n a).trans hm)
      ((ih (child a).next).trans (Nat.mul_le_mul_left _ hm))

/-- Track the first nonpolynomial descendant with one extra letter. That letter
carries its current state, and its tile has the polynomial prefix followed by the state. -/
private theorem leadingRun_familyCover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ)
    (child : ∀ a, FirstChild σ a) (a : Fast σ) :
    FamilyCover (fun n => leadingRun σ child n a) := by
  let τ : Substitution (A ⊕ Fast σ) := fun
    | .inl b => (σ b).map Sum.inl
    | .inr b => (child b).before.map Sum.inl ++ [Sum.inr (child b).next]
  have hτ : Nonerasing τ := by
    intro b
    cases b with
    | inl b => simpa [τ] using hσ b
    | inr b => simp [τ]
  have htile (n : ℕ) (b : Fast σ) :
      ∃ c, tile τ n (Sum.inr b) = (leadingRun σ child n b).map Sum.inl ++ [Sum.inr c] := by
    induction n generalizing b with
    | zero => exact ⟨b, rfl⟩
    | succ n ih =>
      obtain ⟨c, he⟩ := ih (child b).next
      refine ⟨c, ?_⟩
      rw [tile_succ]
      change tileWord τ n ((child b).before.map Sum.inl ++ [Sum.inr (child b).next]) = _
      rw [tileWord_append, tileWord_map (σ := σ) (τ := τ) (f := Sum.inl) (fun _ => rfl)]
      simp only [tileWord_cons, tileWord_nil, List.append_nil, he, leadingRun, List.map_append,
        List.append_assoc]
  obtain ⟨C, d, hbound⟩ := leadingRun_length_bound σ child
  have hp : PolynomialWord τ [Sum.inr a] := by
    refine ⟨C + 1, d + 1, fun n => ?_⟩
    obtain ⟨c, hc⟩ := htile n a
    rw [tileWord_cons, tileWord_nil, List.append_nil, hc, List.length_append, List.length_map,
      List.length_singleton, pow_succ, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ((hbound n a).trans (successor_polynomial_bound C n d))
      (Nat.succ_le_of_lt (by positivity))
  let decode : A ⊕ Fast σ → A := Sum.elim id Subtype.val
  apply ((tileWord_familyCover hτ hp).map decode).of_infix
  intro n
  obtain ⟨c, hc⟩ := htile n a
  simp only [tileWord_cons, tileWord_nil, List.append_nil, hc, List.map_append, List.map_map]
  have he : decode ∘ (Sum.inl : A → A ⊕ Fast σ) = id := rfl
  rw [he, List.map_id]
  exact (List.prefix_append _ _).isInfix

private theorem polynomial_prefix_cover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ) :
    ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧ (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
      ∀ {n a run}, ¬ PolynomiallyBounded σ a → AllPolynomial (PolynomiallyBounded σ) run →
        run <+: tile σ n a → ∀ v, v <:+: run → UsesPieces D K v := by
  obtain ⟨D, K, hnil, hD, h⟩ := FamilyCover.finite_union _ (leadingRun_familyCover hσ (firstChild σ))
  exact ⟨D, K, hnil, hD, fun ha hp hr v hv =>
    h ⟨_, ha⟩ _ v (hv.trans (polynomial_prefix_leadingRun σ (firstChild σ) hr hp).isInfix)⟩

theorem polynomial_boundary_cover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ) :
    ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧ (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
      ∀ {n a run}, ¬ PolynomiallyBounded σ a → AllPolynomial (PolynomiallyBounded σ) run →
        (run <+: tile σ n a ∨ run <:+ tile σ n a) → ∀ v, v <:+: run → UsesPieces D K v := by
  let τ : Substitution A := fun b => (σ b).reverse
  have hτ : Nonerasing τ := fun b => by simpa [τ] using hσ b
  have he (a : A) : PolynomiallyBounded τ a ↔ PolynomiallyBounded σ a := by
    simp [PolynomiallyBounded, τ, tile_reverse]
  obtain ⟨D, K, hnil, hD, hpref⟩ := polynomial_prefix_cover hσ
  obtain ⟨E, L, _, hE, hsuf⟩ := polynomial_prefix_cover hτ
  refine ⟨D ∪ (List.reverse '' E), max K L, Or.inl hnil,
    fun ε hε => (hD ε hε).union (hE ε hε).reverse, ?_⟩
  intro n a run ha hp hin v hv
  rcases hin with hr | hr
  · exact ((hpref ha hp hr v hv).mono (le_max_left _ _)).mono_dict Set.subset_union_left
  · have hpoly : AllPolynomial (PolynomiallyBounded τ) run.reverse := by
      simpa [AllPolynomial, he] using hp
    have hpre : run.reverse <+: tile τ n a := by simpa [τ, tile_reverse] using hr.reverse
    have h := hsuf (fun hh => ha ((he a).mp hh)) hpoly hpre v.reverse hv.reverse
    simpa using (h.reverse.mono (le_max_right K L)).mono_dict (Set.subset_union_right (s := D))

theorem polynomial_middle_cover [Finite A] {σ : Substitution A} (hσ : Nonerasing σ) :
    ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧ (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
      ∀ {s c middle}, middle <:+: σ c → AllPolynomial (PolynomiallyBounded σ) middle →
        ∀ v, v <:+: tileWord σ s middle → UsesPieces D K v := by
  let W : Set (List A) := {w | (∃ a, w <:+: σ a) ∧ PolynomialWord σ w}
  have hW : W.Finite := (Set.finite_iUnion (fun a => finite_infixes (σ a))).subset
    (fun _ h => Set.mem_iUnion.mpr h.1)
  let := hW.to_subtype
  obtain ⟨D, K, hnil, hD, hc⟩ :=
    FamilyCover.finite_union (fun (w : W) n => tileWord σ n w.val)
      (fun w => tileWord_familyCover hσ w.property.2)
  refine ⟨D, K, hnil, hD, fun hm hp v hv => ?_⟩
  exact hc ⟨_, ⟨⟨_, hm⟩, polynomialWord_iff.mpr hp⟩⟩ _ v hv

end MorphicWordCost
