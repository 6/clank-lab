import Mathlib

/-!
# CDMP Conjecture 1: the combinatorial and Noetherian skeleton

This file checks, in the Lean kernel, the parts of `../PROOF.md` that are not
algebraic geometry:

* `runs_bounded` (Lemma C): a rational map, continuous on an open set
  containing a forward orbit whose tails are all dense in a Noetherian space,
  visits a proper closed set at most a bounded number of consecutive times.
* `bad_empty` (Step 6): Lemmas A and B, as hypotheses, force `Bad (t + L0) = ∅`.
* `simpleRatrec_of_shift` (Step 6): removing the prefix shift.
* `ff_contract` (the algebra inside Lemma A): for a flat local homomorphism of
  local rings, `a ∈ s B` forces `a ∈ s A`.
* `sumsq_ne_zero` (the arithmetic inside Step 2).
* `main_of_inputs`: the theorem from the named geometric inputs
  (Lemma A, Lemma B, Step 2 gluing), which stay hand-proved in `../PROOF.md`.
-/

open TopologicalSpace Set

namespace Ratrec

/-- Simple ratrec in CDMP's sense: one recursion `u (n+M) = N/D (window)`
with the denominator nonzero at every window, for all `n ≥ 0`. -/
def SimpleRatrec (u : ℕ → ℚ) : Prop :=
  ∃ M : ℕ, ∃ N D : MvPolynomial (Fin M) ℚ, ∀ n : ℕ,
    MvPolynomial.eval (fun i : Fin M => u (n + i)) D ≠ 0 ∧
    u (n + M) * MvPolynomial.eval (fun i : Fin M => u (n + i)) D =
      MvPolynomial.eval (fun i : Fin M => u (n + i)) N

/-- Lemma C. -/
theorem runs_bounded {Z : Type*} [TopologicalSpace Z] [NoetherianSpace Z]
    (f : Z → Z) (D : Set Z) (hD : IsOpen D) (hf : ContinuousOn f D)
    (x : ℕ → Z) (hx : ∀ n, x (n + 1) = f (x n)) (hxD : ∀ n, x n ∈ D)
    (hdense : ∀ N, closure (range fun k => x (k + N)) = univ)
    (W : Set Z) (hW : IsClosed W) (hWne : W ≠ univ) :
    ∃ L0, ∀ n, ∃ j ≤ L0, x (n + j) ∉ W := by
  by_contra hcon
  push Not at hcon
  -- S L : starts of runs of length L+1 in W
  let S : ℕ → Set ℕ := fun L => {n | ∀ j ≤ L, x (n + j) ∈ W}
  let C : ℕ → Closeds Z := fun L => ⟨closure (x '' S L), isClosed_closure⟩
  have hSanti : ∀ L, S (L + 1) ⊆ S L := fun L n hn j hj => hn j (by omega)
  have hCmono : ∀ L L', L ≤ L' → C L' ≤ C L := by
    intro L L' h
    induction h with
    | refl => exact le_rfl
    | step _ ih =>
      refine le_trans ?_ ih
      show closure (x '' S _) ⊆ closure (x '' S _)
      exact closure_mono (image_mono (hSanti _))
  obtain ⟨_, ⟨L1, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Closeds Z)).has_min (range C) ⟨C 0, 0, rfl⟩
  have hstab : ∀ L ≥ L1, C L = C L1 := by
    intro L hL
    have hle := hCmono L1 L hL
    by_contra hne
    exact hmin (C L) ⟨L, rfl⟩ (lt_of_le_of_ne hle hne)
  -- invariance of C L1 under f on D
  have hinv : ∀ y ∈ (C L1 : Set Z), y ∈ D → f y ∈ (C L1 : Set Z) := by
    intro y hy hyD
    have hy' : y ∈ closure (x '' S (L1 + 1)) := by
      have := hstab (L1 + 1) (by omega)
      have h2 : (C (L1 + 1) : Set Z) = (C L1 : Set Z) := by rw [this]
      rw [← h2] at hy; exact hy
    have hyc : y ∈ closure (D ∩ x '' S (L1 + 1)) := hD.inter_closure ⟨hyD, hy'⟩
    have hcw : ContinuousWithinAt f (D ∩ x '' S (L1 + 1)) y :=
      (hf y hyD).mono inter_subset_left
    have hm := hcw.mem_closure_image hyc
    refine closure_mono ?_ hm
    rintro _ ⟨_, ⟨_, ⟨n, hn, rfl⟩⟩, rfl⟩
    refine ⟨n + 1, ?_, hx n⟩
    intro j hj
    have := hn (j + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  obtain ⟨n, hn⟩ := hcon L1
  have hxn : x n ∈ (C L1 : Set Z) := subset_closure ⟨n, hn, rfl⟩
  have hall : ∀ k, x (k + n) ∈ (C L1 : Set Z) := by
    intro k
    induction k with
    | zero => simpa using hxn
    | succ k ih =>
      have := hinv _ ih (hxD _)
      rw [← hx] at this
      simpa [Nat.add_right_comm] using this
  have hCW : (C L1 : Set Z) ⊆ W := by
    show closure (x '' S L1) ⊆ W
    refine closure_minimal ?_ hW
    rintro _ ⟨m, hm, rfl⟩
    simpa using hm 0 (Nat.zero_le _)
  apply hWne
  have : closure (range fun k => x (k + n)) ⊆ W :=
    closure_minimal (by rintro _ ⟨k, rfl⟩; exact hCW (hall k)) hW
  rw [hdense n] at this
  exact eq_univ_of_univ_subset this

/-- Step 6: Lemmas A and B force the bad set at depth `t + L0` to be empty. -/
theorem bad_empty {Z : Type*} (x : ℕ → Z) (W : Set Z) (L0 : ℕ)
    (hrun : ∀ n, ∃ j ≤ L0, x (n + j) ∉ W)
    (Bad : ℕ → Set ℕ) (t : ℕ)
    (hA : ∀ m ≥ t, ∀ n ∈ Bad m, x n ∈ W)
    (hB : ∀ M, t + 1 ≤ M → ∀ n ∈ Bad M, n + 1 ∈ Bad (M - 1)) :
    Bad (t + L0) = ∅ := by
  ext n
  simp only [mem_empty_iff_false, iff_false]
  intro hn
  have key : ∀ j ≤ L0, n + j ∈ Bad (t + L0 - j) := by
    intro j hj
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      have h1 := hB (t + L0 - j) (by omega) (n + j) (ih (by omega))
      have e1 : t + L0 - j - 1 = t + L0 - (j + 1) := by omega
      rw [e1] at h1
      simpa [Nat.add_assoc] using h1
  obtain ⟨j, hj, hjW⟩ := hrun n
  exact hjW (hA (t + L0 - j) (by omega) (n + j) (key j hj))

/-- Step 6: a simple recursion for a tail gives one for the whole sequence. -/
theorem simpleRatrec_of_shift (u : ℕ → ℚ) (N0 : ℕ)
    (h : SimpleRatrec (fun n => u (n + N0))) : SimpleRatrec u := by
  obtain ⟨M, N, D, hND⟩ := h
  let g : Fin M → Fin (M + N0) := fun i => ⟨i + N0, by omega⟩
  refine ⟨M + N0, MvPolynomial.rename g N, MvPolynomial.rename g D, fun n => ?_⟩
  have hev : ∀ P : MvPolynomial (Fin M) ℚ,
      MvPolynomial.eval (fun i : Fin (M + N0) => u (n + i)) (MvPolynomial.rename g P) =
        MvPolynomial.eval (fun i : Fin M => u (n + i + N0)) P := by
    intro P
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun v => MvPolynomial.eval v P)
    funext i
    simp [g, Function.comp, Nat.add_assoc]
  obtain ⟨h1, h2⟩ := hND n
  refine ⟨by rw [hev]; exact h1, ?_⟩
  rw [hev, hev]
  have e : n + (M + N0) = n + M + N0 := by omega
  rw [e]
  exact h2

/-- The algebra inside Lemma A: flat local maps of local rings contract
principal ideals back to themselves. -/
theorem ff_contract {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat A B]
    [IsLocalHom (algebraMap A B)]
    (a s : A) (b : B) (h : algebraMap A B a = algebraMap A B s * b) :
    ∃ c : A, a = s * c := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmem : a ∈ (Ideal.map (algebraMap A B) (Ideal.span {s})).comap (algebraMap A B) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
    exact ⟨b, by rw [h, mul_comm]⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨c, by rw [← hc, mul_comm]⟩

/-- The arithmetic inside Step 2. -/
theorem sumsq_ne_zero {r : ℕ} (d : Fin r → ℚ) (h : ∃ i, d i ≠ 0) :
    ∑ i, d i ^ 2 ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  have hpos : 0 < ∑ j, d j ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (f := fun j => d j ^ 2) (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i))
  exact ne_of_gt hpos

/-- The named inputs of the reduction. `Z` is the tail closure with the
Zariski topology, `x` the shifted orbit, `W` the set of Lemma A. -/
structure Inputs (u : ℕ → ℚ) where
  N0 : ℕ
  Z : Type
  top : TopologicalSpace Z
  noeth : @NoetherianSpace Z top
  f : Z → Z
  D : Set Z
  hD : @IsOpen Z top D
  hf : @ContinuousOn Z Z top top f D
  x : ℕ → Z
  hx : ∀ n, x (n + 1) = f (x n)
  hxD : ∀ n, x n ∈ D
  hdense : ∀ N, @closure Z top (range fun k => x (k + N)) = univ
  W : Set Z
  hW : @IsClosed Z top W
  hWne : W ≠ univ
  t : ℕ
  Bad : ℕ → Set ℕ
  /-- Lemma A (PROOF.md Step 3). -/
  lemmaA : ∀ m ≥ t, ∀ n ∈ Bad m, x n ∈ W
  /-- Lemma B (PROOF.md Step 4). -/
  lemmaB : ∀ M, t + 1 ≤ M → ∀ n ∈ Bad M, n + 1 ∈ Bad (M - 1)
  /-- Step 2 gluing, for the shifted sequence. -/
  glue : ∀ M ≥ t, Bad M = ∅ → SimpleRatrec (fun n => u (n + N0))

theorem main_of_inputs (u : ℕ → ℚ) (I : Inputs u) : SimpleRatrec u := by
  let _ := I.top
  have := I.noeth
  obtain ⟨L0, hL0⟩ :=
    runs_bounded I.f I.D I.hD I.hf I.x I.hx I.hxD I.hdense I.W I.hW I.hWne
  have hempty := bad_empty I.x I.W L0 hL0 I.Bad I.t I.lemmaA I.lemmaB
  exact simpleRatrec_of_shift u I.N0 (I.glue (I.t + L0) (by omega) hempty)

end Ratrec

#print axioms Ratrec.main_of_inputs
#print axioms Ratrec.ff_contract
#print axioms Ratrec.sumsq_ne_zero
