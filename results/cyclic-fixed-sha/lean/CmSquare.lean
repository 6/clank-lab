import Assembly

/-! Version 2: the CM case. The local lemmas are the matrix calculations of
Section 5 of the paper. The assembly deduces the square obstruction, the
realization of every square and the minimum from stated arithmetic inputs. -/

namespace BsdCyclicFixedSha

section CMLocal

/-- Split Cartan. If `α * β ≡ 1` modulo `m`, then every divisor `d` of `m`
divides `α - 1` exactly when it divides `β - 1`. -/
theorem split_cartan_fixed_iff {m α β d : Int} (hdet : m ∣ α * β - 1) (hd : d ∣ m) :
    d ∣ α - 1 ↔ d ∣ β - 1 := by
  have hD : d ∣ α * β - 1 := Int.dvd_trans hd hdet
  constructor
  · intro h
    have e : β - 1 = (α * β - 1) - β * (α - 1) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm β α]; omega
    rw [e]
    exact Int.dvd_sub hD (Int.dvd_trans h (Int.dvd_mul_left β (α - 1)))
  · intro h
    have e : α - 1 = (α * β - 1) - α * (β - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [e]
    exact Int.dvd_sub hD (Int.dvd_trans h (Int.dvd_mul_left α (β - 1)))

/-- The number of `j` in `1, ..., k` with `p ^ j ∣ x`. This is the exponent
`min(v_p(x), k)` of the kernel of multiplication by `x` on `Z/p^k`. -/
def cappedVal (p k : Nat) (x : Int) : Nat :=
  ((List.range k).filter fun j => decide (((p : Int) ^ (j + 1)) ∣ x)).length

/-- Split Cartan with determinant `1` modulo `p ^ k`: the two diagonal fixed
factors modulo `p ^ k` have the same exponent. -/
theorem split_cartan_capped_eq {p k : Nat} {α β : Int}
    (hdet : (p : Int) ^ k ∣ α * β - 1) :
    cappedVal p k (α - 1) = cappedVal p k (β - 1) := by
  unfold cappedVal
  congr 1
  apply List.filter_congr
  intro j hj
  have hjk : j + 1 ≤ k := List.mem_range.mp hj
  have hpow : (p : Int) ^ (j + 1) ∣ (p : Int) ^ k := by
    have := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hjk)
    simpa [Int.natCast_pow] using this
  simp only [decide_eq_decide]
  exact split_cartan_fixed_iff hdet hpow

private theorem coprime_of_prime_not_dvd {p n : Nat} (hp : Prime p) (h : ¬ p ∣ n) :
    Nat.Coprime p n :=
  (hp.2 _ (Nat.gcd_dvd_left p n)).resolve_right
    (fun hg => h (hg ▸ Nat.gcd_dvd_right p n))

/-- Normalizer minus Cartan. An antidiagonal Frobenius `[[0, x], [y, 0]]`
with determinant `-x * y = q ≡ 1 (mod p)`, `p` an odd prime, has no nonzero
fixed vector modulo `p ^ k`. -/
theorem antidiagonal_no_fixed {p k : Nat} (hp : Prime p) (hodd : p ≠ 2)
    {q x y v₁ v₂ : Int} (hq : (p : Int) ∣ q - 1) (hdet : x * y = -q)
    (h₁ : (p : Int) ^ k ∣ x * v₂ - v₁) (h₂ : (p : Int) ^ k ∣ y * v₁ - v₂) :
    (p : Int) ^ k ∣ v₁ ∧ (p : Int) ^ k ∣ v₂ := by
  -- `(1 + q) v₂ = -(y v₁ - v₂) - y (x v₂ - v₁)`.
  have key : (1 + q) * v₂ = -(y * v₁ - v₂) - y * (x * v₂ - v₁) := by
    have : y * (x * v₂) = (x * y) * v₂ := by
      rw [← Int.mul_assoc, Int.mul_comm y x]
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, this, hdet, Int.neg_mul]; omega
  have hmul : (p : Int) ^ k ∣ (1 + q) * v₂ := by
    rw [key]
    exact Int.dvd_sub (Int.dvd_neg.mpr h₂) (Int.dvd_trans h₁ (Int.dvd_mul_left y _))
  -- `p` does not divide `1 + q`.
  have hnot : ¬ p ∣ (1 + q).natAbs := by
    intro hd
    have hd' : (p : Int) ∣ 1 + q := by
      have := Int.natAbs_dvd_natAbs.mp (by simpa using hd : (p : Int).natAbs ∣ (1 + q).natAbs)
      exact this
    have h2 : (p : Int) ∣ 2 := by
      have := Int.dvd_sub hd' hq
      have e : 1 + q - (q - 1) = 2 := by omega
      rwa [e] at this
    have h2n : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) h2n
    have := hp.1
    omega
  have hcop : Nat.Coprime (p ^ k) (1 + q).natAbs :=
    Nat.Coprime.pow_left k (coprime_of_prime_not_dvd hp hnot)
  have hv₂ : (p : Int) ^ k ∣ v₂ := by
    have hn : p ^ k ∣ (1 + q).natAbs * v₂.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hmul
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have := hcop.dvd_of_dvd_mul_left hn
    exact Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_pow] using this)
  refine ⟨?_, hv₂⟩
  have e : v₁ = x * v₂ - (x * v₂ - v₁) := by omega
  rw [e]
  exact Int.dvd_sub (Int.dvd_trans hv₂ (Int.dvd_mul_left x v₂)) h₁

end CMLocal

section CMPacking

/-- One prime for each cyclic factor `C_{p^b}` of `B`, supplying `C_{p^b} ⊕ C_{p^b}`. -/
def squareSlots (bs : List Nat) : List (Nat × Nat) :=
  bs.map fun b => (b, b)

theorem square_slots_pack :
    ∀ bs : List Nat, (∀ b ∈ bs, 0 < b) →
      (packedFactors (squareSlots bs)).Perm (bs ++ bs)
  | [], _ => .nil
  | b :: tail, h => by
    have hb := h b (by simp)
    have ih := square_slots_pack tail (fun c hc => h c (by simp [hc]))
    have hpack : packedFactors (squareSlots (b :: tail)) =
        b :: b :: packedFactors (squareSlots tail) := by
      simp [squareSlots, packedFactors, slotFactors, Nat.ne_of_gt hb]
    rw [hpack]
    exact ((ih.cons b).cons b).trans (List.Perm.cons b List.perm_middle.symm)

theorem square_slots_length (bs : List Nat) : (squareSlots bs).length = bs.length := by
  simp [squareSlots]

/-- A list of exponents of odd length is never a doubled list. For example the
group `C_p` (the list `[1]`) is never a square. -/
theorem odd_not_square {A : List Nat} (hodd : A.length % 2 = 1) :
    ¬ ∃ B : List Nat, A.Perm (B ++ B) := by
  rintro ⟨B, hB⟩
  have := hB.length_eq
  simp only [List.length_append] at this
  omega

end CMPacking

end BsdCyclicFixedSha

namespace CyclicFixedSha

open BsdCyclicFixedSha

/-- The inputs of `Inputs` with two changes for a CM curve. `select` supplies
only square packets (Section 5, realization), and `squareLocal` replaces
`width` (Section 5, local terms). -/
structure CMInputs {F P K : Type} [Lean.Grind.Field K] (o : Objects F P)
    (p : Nat) (S : Nat → K) (a c : K) : Prop where
  prime : Prime p
  /-- Section 5. Primes splitting completely in `Q(E[p^b])`, one for each factor. -/
  select : ∀ B, (∀ x ∈ B, 0 < x) → ∃ h, o.blocks h = squareSlots B
  fieldData : ∀ h n, o.tameOrderExponent h < n →
    o.logDegree (o.diagonal h n) = n ∧ o.cyclicReal (o.diagonal h n) ∧
    o.goodSupport (o.diagonal h n) ∧ o.totalAtP (o.diagonal h n) ∧
    o.tameSupport (o.diagonal h n) = o.primeSupport h ∧
    o.tameCount (o.diagonal h n) = (o.blocks h).length
  ordinary : a ≠ 0
  nonanomalous : a ≠ 1
  symbolUnit : c ≠ 0
  initial : S 0 = c
  first : S 1 = (a - 1) * c
  step : ∀ n, S (n + 2) = a * S (n + 1)
  pureFromSymbols : S 0 ≠ 0 → (∀ m, S (m + 2) - S (m + 1) ≠ 0) →
    ∀ h n j, j < p ^ n → p ^ o.tameOrderExponent h ∣ j → o.centralNonzero h n j
  exceptions : ∀ h, ∃ orders : List Nat, ∀ n, o.tameOrderExponent h < n →
    ∀ j, j < p ^ n → ¬ o.centralNonzero h n j →
      cyclicPowerOrder (p ^ n) j ∈ orders
  factor : ∀ h n, o.tameOrderExponent h < n →
    (∀ j, j < p ^ n → o.centralNonzero h n j) → o.rankZero (o.diagonal h n)
  kato : ∀ L, o.cyclicReal L → o.rankZero L → o.finiteMW L ∧ o.finitePrimarySha L
  descent : ∀ L, o.cyclicReal L → o.finiteMW L → (o.fixedType L).Perm (o.localType L)
  wild : ∀ h n, o.tameOrderExponent h < n → o.wildNormOnto (o.diagonal h n)
  localNormType : ∀ h n, o.tameOrderExponent h < n →
    (o.localType (o.diagonal h n)).Perm (packedFactors (o.blocks h))
  /-- Section 5. Each ramified prime other than `p` contributes
  `C_{p^s} ⊕ C_{p^s}` (split, via `split_cartan_capped_eq`) or `0` (inert,
  via `antidiagonal_no_fixed`). -/
  squareLocal : ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
    ∃ B : List Nat, (o.localType L).Perm (B ++ B) ∧ B.length ≤ o.tameCount L

/-- Every square `B ⊕ B` occurs on one tame set of `B.length` primes in all large
degrees, that number is minimal, and every fixed group in the comparison
class is a square. -/
def CMClaim {F P : Type} (o : Objects F P) : Prop :=
  (∀ B, (∀ x ∈ B, 0 < x) →
    (∃ support N, ∀ n, N ≤ n → ∃ L, o.logDegree L = n ∧ o.cyclicReal L ∧
      o.goodSupport L ∧ o.totalAtP L ∧ o.tameSupport L = support ∧
      o.wildNormOnto L ∧ o.rankZero L ∧ o.finiteMW L ∧ o.finitePrimarySha L ∧
      (o.fixedType L).Perm (B ++ B) ∧ o.tameCount L = B.length) ∧
    ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
      (o.fixedType L).Perm (B ++ B) → B.length ≤ o.tameCount L) ∧
  ∀ L A, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
    (o.fixedType L).Perm A → ∃ B : List Nat, A.Perm (B ++ B) ∧ B.length ≤ o.tameCount L

theorem cm_main_of_inputs {F P K : Type} [Lean.Grind.Field K] {o : Objects F P}
    {p : Nat} {S : Nat → K} {a c : K} (i : CMInputs o p S a c) : CMClaim o := by
  have obstruction : ∀ L A, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L →
      o.finiteMW L → (o.fixedType L).Perm A →
      ∃ B : List Nat, A.Perm (B ++ B) ∧ B.length ≤ o.tameCount L := by
    intro L A cyc good wild mw fixed
    obtain ⟨B, hB, hlen⟩ := i.squareLocal L cyc good wild mw
    exact ⟨B, (fixed.symm.trans (i.descent L cyc mw)).trans hB, hlen⟩
  refine ⟨?_, obstruction⟩
  intro B positive
  obtain ⟨h, hB⟩ := i.select B positive
  obtain ⟨orders, exceptions⟩ := i.exceptions h
  obtain ⟨levelZero, primitive⟩ := hecke_primitive_nonzero S a c
    i.ordinary i.nonanomalous i.symbolUnit i.initial i.first i.step
  have pure := i.pureFromSymbols levelZero (fun m => (primitive m).2)
  constructor
  · refine ⟨o.primeSupport h, o.tameOrderExponent h + orders.sum + 1, ?_⟩
    intro n hn
    have tame : o.tameOrderExponent h < n := by omega
    obtain ⟨deg, cyc, good, total, support, count⟩ := i.fieldData h n tame
    have rank := i.factor h n tame (by
      intro j hj
      by_cases hpure : p ^ o.tameOrderExponent h ∣ j
      · exact pure h n j hj hpure
      · apply Classical.byContradiction
        intro bad
        exact diagonal_avoids_finite_exceptions i.prime orders n hn j hpure
          (exceptions n tame j hj bad))
    obtain ⟨mw, sha⟩ := i.kato _ cyc rank
    refine ⟨o.diagonal h n, deg, cyc, good, total, support, i.wild h n tame,
      rank, mw, sha, ?_, ?_⟩
    · exact (i.descent _ cyc mw).trans ((i.localNormType h n tame).trans
        (by simpa only [hB] using square_slots_pack B positive))
    · rw [count, hB, square_slots_length]
  · intro L cyc good wild mw fixed
    obtain ⟨B', hB', hlen⟩ := obstruction L (B ++ B) cyc good wild mw fixed
    have := hB'.length_eq
    simp only [List.length_append] at this
    omega

end CyclicFixedSha

#print axioms BsdCyclicFixedSha.split_cartan_fixed_iff
#print axioms BsdCyclicFixedSha.split_cartan_capped_eq
#print axioms BsdCyclicFixedSha.antidiagonal_no_fixed
#print axioms BsdCyclicFixedSha.square_slots_pack
#print axioms BsdCyclicFixedSha.odd_not_square
#print axioms CyclicFixedSha.cm_main_of_inputs
