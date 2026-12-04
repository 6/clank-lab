import HomAnchor

namespace HomTransfer

universe u v
variable {σ : Signature.{u}}
open scoped BigOperators

/-- An unpinned oracle on finite sources in a common universe. -/
abbrev HomOracle (σ : Signature.{u}) :=
  (Y : Type v) → [Finite Y] → Relations σ Y → ℕ

/-- Ordinary unpinned homomorphism count. -/
noncomputable def homCount {Y B : Type v} (R : Relations σ Y) (U : Relations σ B) : ℕ :=
  Nat.card {f // Preserves R U f}

/-- A weighted target can have its own finite vertex type. -/
structure WeightedHost (σ : Signature.{u}) where
  Vertex : Type v
  finite : Finite Vertex
  relations : Relations σ Vertex
  coefficient : ℕ

instance (host : WeightedHost.{u, v} σ) : Finite host.Vertex := host.finite

/-- Each leaf of the signed sum is an ordinary oracle call on an anchor quotient. -/
noncomputable def anchoredOracleSum (q : ℕ) (oracle : HomOracle.{u, v} σ)
    {A X : Type v} [Finite A] [Finite X]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) : ZMod q :=
  letI := Fintype.ofFinite A
  ∑ F ∈ (unorderedAnchorPairs A).powerset,
    (-1 : ZMod q) ^ F.card * (oracle _ (anchorQuotient S T pin F) : ZMod q)

/-- With a true host oracle, the signed query sum gives the anchor-pair count. -/
theorem anchoredOracleSum_exact (q : ℕ) {A X B : Type v} [Finite A] [Finite X] [Finite B]
    (S : Relations σ X) (T : Relations σ A) (U : Relations σ B) {P : Set X} (pin : P → A) :
    anchoredOracleSum q (fun _ _ R => homCount R U) S T pin =
      (Nat.card (AnchorPair S T U pin) : ZMod q) := by
  classical
  letI := Fintype.ofFinite A
  have h := congrArg (Int.castRingHom (ZMod q)) (anchorPair_card_eq_quotient_sum S T U pin)
  simpa [anchoredOracleSum, homCount] using h.symm

/-- Congruence for every ordinary homomorphism input propagates to the actual weighted
anchor-pair counts, when evaluated with only unpinned queries. -/
theorem anchoredOracleSum_weighted (q : ℕ) (oracle : HomOracle.{u, v} σ)
    {I : Type*} (indices : Finset I) (target : I → WeightedHost.{u, v} σ)
    (horacle : ∀ (Y : Type v) [Finite Y] (R : Relations σ Y),
      Nat.ModEq q (oracle Y R)
        (∑ j ∈ indices, (target j).coefficient * homCount R (target j).relations))
    {A X : Type v} [Finite A] [Finite X]
    (S : Relations σ X) (T : Relations σ A) {P : Set X} (pin : P → A) :
    anchoredOracleSum q oracle S T pin =
      ∑ j ∈ indices, (target j).coefficient *
        (Nat.card (AnchorPair S T (target j).relations pin) : ZMod q) := by
  classical
  letI := Fintype.ofFinite A
  simp only [anchoredOracleSum]
  calc
    _ = ∑ F ∈ (unorderedAnchorPairs A).powerset,
        ∑ j ∈ indices, (-1 : ZMod q) ^ F.card *
          ((target j).coefficient * (homCount (anchorQuotient S T pin F) (target j).relations : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro F _
      have h := (ZMod.natCast_eq_natCast_iff _ _ q).2 (horacle _ (anchorQuotient S T pin F))
      rw [h]
      simp [Finset.mul_sum]
    _ = ∑ j ∈ indices, ∑ F ∈ (unorderedAnchorPairs A).powerset,
        (target j).coefficient * ((-1 : ZMod q) ^ F.card *
          (homCount (anchorQuotient S T pin F) (target j).relations : ZMod q)) := by
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
      change (target j).coefficient * anchoredOracleSum q
        (fun _ _ R => homCount R (target j).relations) S T pin = _
      rw [anchoredOracleSum_exact]

/-- Ordering certificate for two distinct hosts. An injective homomorphism from
the later host to the earlier host is impossible. -/
def HostBefore [Fintype σ.Symbol] (left right : WeightedHost.{u, v} σ) : Prop :=
  Nat.card left.Vertex < Nat.card right.Vertex ∨
    (Nat.card left.Vertex = Nat.card right.Vertex ∧
      (totalTuples left.relations < totalTuples right.relations ∨
        (totalTuples left.relations = totalTuples right.relations ∧
          IsEmpty (Iso right.relations left.relations))))

/-- A diagonal coefficient has valuation below the oracle exponent. -/
structure SurvivorDiagonal (p a : ℕ) (host : WeightedHost.{u, v} σ) where
  valuation : ℕ
  unit : ℕ
  below : valuation < a
  factor : host.coefficient * Nat.card (Iso host.relations host.relations) =
    p ^ valuation * unit
  coprime : ¬p ∣ unit

/-- The indices of genuinely later terms for one step of descending recovery. -/
def laterIndices (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => i < j

private theorem later_of_mem {n : ℕ} {i j : Fin n} (h : j ∈ laterIndices n i) : i < j :=
  (Finset.mem_filter.mp h).2

private theorem weighted_anchor_triangle [Fintype σ.Symbol]
    (targets : List (WeightedHost.{u, v} σ)) (i : Fin targets.length)
    (ordered : ∀ j : Fin targets.length, j < i → HostBefore targets[j] targets[i])
    {X : Type v} [Finite X] (S : Relations σ X) {P : Set X} (pin : P → targets[i].Vertex) :
    (∑ j : Fin targets.length, targets[j].coefficient *
      Nat.card (AnchorPair S targets[i].relations targets[j].relations pin)) =
      targets[i].coefficient * Nat.card (AnchorPair S targets[i].relations targets[i].relations pin) +
      ∑ j ∈ laterIndices targets.length i, targets[j].coefficient *
        Nat.card (AnchorPair S targets[i].relations targets[j].relations pin) := by
  classical
  let count (j : Fin targets.length) := targets[j].coefficient *
    Nat.card (AnchorPair S targets[i].relations targets[j].relations pin)
  change (∑ j, count j) = count i + ∑ j ∈ laterIndices targets.length i, count j
  calc
    (∑ j, count j) = count i + ∑ j ∈ Finset.univ.erase i, count j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    _ = _ := by
      congr 1
      symm
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_erase.mpr ⟨(ne_of_gt (later_of_mem hj)), Finset.mem_univ j⟩
      · intro j hj hj'
        have hne := (Finset.mem_erase.mp hj).1
        have hle : j ≤ i := le_of_not_gt fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hz := anchorPair_card_eq_zero_of_earlier_host S targets[i].relations targets[j].relations pin
          (ordered j (lt_of_le_of_ne hle hne))
        dsimp only [count]
        rw [hz, Nat.mul_zero]

/-- Known-larger contributions are evaluated with the supplied unpinned host oracles,
on the same concrete anchor quotients as the observed sum. -/
noncomputable def laterOracleSum (q : ℕ) (targets : List (WeightedHost.{u, v} σ))
    (i : Fin targets.length) (known : ∀ j : Fin targets.length, i < j → HomOracle.{u, v} σ)
    {X : Type v} [Finite X] (S : Relations σ X) {P : Set X} (pin : P → targets[i].Vertex) :
    ZMod q :=
  ∑ j ∈ (laterIndices targets.length i).attach, targets[j.val].coefficient *
    anchoredOracleSum q (known j.val (later_of_mem j.prop)) S targets[i].relations pin

/-- Pointwise oracle correctness is sufficient for the explicit sum of later terms. -/
theorem laterOracleSum_exact (q : ℕ) (targets : List (WeightedHost.{u, v} σ))
    (i : Fin targets.length) (known : ∀ j : Fin targets.length, i < j → HomOracle.{u, v} σ)
    (hknown : ∀ (j : Fin targets.length) (hij : i < j) (Y : Type v) [Finite Y]
      (R : Relations σ Y), Nat.ModEq q (known j hij Y R) (homCount R targets[j].relations))
    {X : Type v} [Finite X] (S : Relations σ X) {P : Set X} (pin : P → targets[i].Vertex) :
    laterOracleSum q targets i known S pin =
      ∑ j ∈ laterIndices targets.length i, targets[j].coefficient *
        (Nat.card (AnchorPair S targets[i].relations targets[j].relations pin) : ZMod q) := by
  classical
  unfold laterOracleSum
  calc
    _ = ∑ j ∈ (laterIndices targets.length i).attach, targets[j.val].coefficient *
        (Nat.card (AnchorPair S targets[i].relations targets[j.val].relations pin) : ZMod q) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [← anchoredOracleSum_exact q S targets[i].relations targets[j.val].relations pin]
      unfold anchoredOracleSum
      apply Finset.sum_congr rfl
      intro F _
      congr 1
      exact (ZMod.natCast_eq_natCast_iff _ _ q).2 (hknown j.val (later_of_mem j.prop) _ _)
    _ = _ := Finset.sum_attach (laterIndices targets.length i) (fun j : Fin targets.length =>
      (targets[j].coefficient : ZMod q) * Nat.card (AnchorPair S targets[i].relations targets[j].relations pin))

/-- One recovery step, using only the unpinned observed and later-host leaf oracles. -/
noncomputable def recoverStep {p a : ℕ} (targets : List (WeightedHost.{u, v} σ))
    (i : Fin targets.length) (diagonal : SurvivorDiagonal p a targets[i])
    (oracle : HomOracle.{u, v} σ) (known : ∀ j : Fin targets.length, i < j → HomOracle.{u, v} σ)
    {X : Type v} [Finite X] (S : Relations σ X) {P : Set X} (pin : P → targets[i].Vertex) :
    ZMod p :=
  let observed := (anchoredOracleSum (p ^ a) oracle S targets[i].relations pin).val
  let larger := (laterOracleSum (p ^ a) targets i known S pin).val
  let residue := correctedResidue (p ^ a) observed larger
  ((residue / p ^ diagonal.valuation : ℕ) : ZMod p) * (diagonal.unit : ZMod p)⁻¹

/-- The ordinary mixture identity and modular correctness of the later host leaves
supply the premises of the diagonal division theorem. -/
theorem recoverStep_correct [Fintype σ.Symbol] {p a : ℕ} (prime : p.Prime)
    (targets : List (WeightedHost.{u, v} σ)) (i : Fin targets.length)
    (ordered : ∀ j : Fin targets.length, j < i → HostBefore targets[j] targets[i])
    (diagonal : SurvivorDiagonal p a targets[i])
    (oracle : HomOracle.{u, v} σ) (known : ∀ j : Fin targets.length, i < j → HomOracle.{u, v} σ)
    (horacle : ∀ (Y : Type v) [Finite Y] (R : Relations σ Y),
      Nat.ModEq (p ^ a) (oracle Y R) (∑ j : Fin targets.length, targets[j].coefficient *
        homCount R targets[j].relations))
    (hknown : ∀ (j : Fin targets.length) (hij : i < j) (Y : Type v) [Finite Y]
      (R : Relations σ Y), Nat.ModEq (p ^ a) (known j hij Y R) (homCount R targets[j].relations))
    {X : Type v} [Finite X] (S : Relations σ X) {P : Set X} (pin : P → targets[i].Vertex) :
    recoverStep targets i diagonal oracle known S pin =
      (Nat.card (PinnedHom S targets[i].relations pin) : ZMod p) := by
  classical
  letI : NeZero (p ^ a) := ⟨Nat.ne_of_gt (pow_pos prime.pos a)⟩
  let input : Inputs.{v, v, u, v} S targets[i].relations pin := {
    p := p
    exponent := a
    valuation := diagonal.valuation
    unit := diagonal.unit
    coefficient := targets[i].coefficient
    earlier := []
    largerContribution := ∑ j ∈ laterIndices targets.length i, targets[j].coefficient *
      Nat.card (AnchorPair S targets[i].relations targets[j].relations pin)
    knownLarger := (laterOracleSum (p ^ a) targets i known S pin).val
    observed := (anchoredOracleSum (p ^ a) oracle S targets[i].relations pin).val
    prime := prime
    belowExponent := diagonal.below
    diagonalFactor := diagonal.factor
    unitAtPrime := diagonal.coprime
    largerCongruence := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [ZMod.natCast_zmod_val, Nat.cast_sum, Nat.cast_mul] using
        laterOracleSum_exact (p ^ a) targets i known hknown S pin
    oracleCongruence := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [ZMod.natCast_zmod_val]
      simp only [earlierCount, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [← weighted_anchor_triangle targets i ordered S pin]
      simpa only [Nat.cast_sum, Nat.cast_mul] using
        anchoredOracleSum_weighted (p ^ a) oracle Finset.univ
          (fun j : Fin targets.length => targets[j]) horacle S targets[i].relations pin }
  exact (main_of_inputs input).2

/-- Prime pinned oracle for one host, on arbitrary finite source types. -/
abbrev PrimePinnedOracle (σ : Signature.{u}) (A : Type v) :=
  (Y : Type v) → [Finite Y] → Relations σ Y → {P : Set Y} → (P → A) → ℕ

/-- Correctness of a prime pinned oracle on every partially pinned input. -/
def PrimePinnedCorrect (p : ℕ) {A : Type v} (T : Relations σ A)
    (oracle : PrimePinnedOracle σ A) : Prop :=
  ∀ (Y : Type v) [Finite Y] (R : Relations σ Y) {P : Set Y} (pin : P → A),
    Nat.ModEq p (oracle Y R pin) (Nat.card (PinnedHom R T pin))

/-- An independently established higher-digit lifting reduction for one host. It converts
any correct prime pinned oracle into an unpinned oracle modulo the chosen prime power. -/
structure HigherDigitLift (p a : ℕ) (host : WeightedHost.{u, v} σ) where
  compute : PrimePinnedOracle σ host.Vertex → HomOracle.{u, v} σ
  correct : ∀ oracle, PrimePinnedCorrect p host.relations oracle →
    ∀ (Y : Type v) [Finite Y] (R : Relations σ Y),
      Nat.ModEq (p ^ a) (compute oracle Y R) (homCount R host.relations)

private theorem remaining_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    n - j.val < n - i.val := by
  have hij : i.val < j.val := h
  have hbound := j.isLt
  omega

/-- Descending recovery. Each later oracle is the higher-digit lift of the recursively
computed prime pinned oracle for its own target. -/
noncomputable def recoverSurvivors {p a : ℕ} (targets : List (WeightedHost.{u, v} σ))
    (diagonals : ∀ i : Fin targets.length, SurvivorDiagonal p a targets[i])
    (lift : ∀ i : Fin targets.length, HigherDigitLift p a targets[i])
    (oracle : HomOracle.{u, v} σ) (i : Fin targets.length) :
    PrimePinnedOracle σ targets[i].Vertex :=
  fun Y _ R _ pin =>
    (recoverStep targets i (diagonals i) oracle
      (fun j _hij => (lift j).compute (recoverSurvivors targets diagonals lift oracle j)) R pin).val
termination_by targets.length - i.val
decreasing_by exact remaining_lt _hij

/-- Simultaneous recovery on the entire ordered list. The hypotheses are an ordinary
mixture identity, the host ordering and diagonal data, and independently correct lifts.
Correctness of the recursively computed pinned answers follows by strong induction. -/
theorem recoverSurvivors_correct [Fintype σ.Symbol] {p a : ℕ} (prime : p.Prime)
    (targets : List (WeightedHost.{u, v} σ))
    (ordered : ∀ (i j : Fin targets.length), j < i → HostBefore targets[j] targets[i])
    (diagonals : ∀ i : Fin targets.length, SurvivorDiagonal p a targets[i])
    (lift : ∀ i : Fin targets.length, HigherDigitLift p a targets[i])
    (oracle : HomOracle.{u, v} σ)
    (horacle : ∀ (Y : Type v) [Finite Y] (R : Relations σ Y),
      Nat.ModEq (p ^ a) (oracle Y R) (∑ j : Fin targets.length, targets[j].coefficient *
        homCount R targets[j].relations)) (i : Fin targets.length) :
    PrimePinnedCorrect p targets[i].relations (recoverSurvivors targets diagonals lift oracle i) := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt prime.pos⟩
  have correctness (n : ℕ) : ∀ i : Fin targets.length, targets.length - i.val = n →
      PrimePinnedCorrect p targets[i].relations (recoverSurvivors targets diagonals lift oracle i) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi Y _ R P pin
      let known (j : Fin targets.length) (_ : i < j) : HomOracle.{u, v} σ :=
        (lift j).compute (recoverSurvivors targets diagonals lift oracle j)
      have valid (j : Fin targets.length) (hij : i < j) :
          ∀ (W : Type v) [Finite W] (Q : Relations σ W),
            Nat.ModEq (p ^ a) (known j hij W Q) (homCount Q targets[j].relations) :=
        (lift j).correct _ (ih _ (hi ▸ remaining_lt hij) j rfl)
      have step := recoverStep_correct prime targets i (ordered i) (diagonals i) oracle known
        horacle valid R pin
      rw [recoverSurvivors]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp ((ZMod.natCast_zmod_val _).trans step)
  exact correctness _ i rfl

end HomTransfer

#print axioms HomTransfer.anchoredOracleSum_exact
#print axioms HomTransfer.anchoredOracleSum_weighted
#print axioms HomTransfer.laterOracleSum_exact
#print axioms HomTransfer.recoverStep_correct
#print axioms HomTransfer.recoverSurvivors_correct
