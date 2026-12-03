/-
Exact finite checker for the genus-two small-field and small-rank calculation.
The executable recurrence splits compositions by their first part.
-/
module

public import CompositionBounds
public import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.Ring

@[expose] public section

namespace WengGenusTwo.FiniteArithmetic

open scoped BigOperators

def sumParts (m : ℕ) (f : ℕ → ℚ) : ℚ :=
  ((List.range' 1 m).map f).sum

private theorem sumParts_eq (m : ℕ) (f : ℕ → ℚ) :
    sumParts m f = ∑ i ∈ Finset.Icc 1 m, f i := by
  rw [sumParts, ← List.toFinset_range'_1_1,
    List.sum_toFinset f (List.nodup_range' 1 (by decide))]

private theorem lowerParts_eq (m : ℕ) (hm : 0 < m) :
    Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

def artinValue (q u w : ℚ) (j : ℕ) : ℚ :=
  let t := (q ^ j)⁻¹
  numerator q u w t / (t * (1 - t) * (1 - q * t))

def weylValue (q u w : ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 1 else
    numerator q u w 1 / (q - 1) *
      ((List.range' 2 (j - 1)).map (artinValue q u w)).prod

private theorem weylValue_eq (q u w : ℚ) (j : ℕ) : weylValue q u w j = v q u w j := by
  have h : (List.range' 2 (j - 1)).toFinset = Finset.Icc 2 j := by
    rw [List.toFinset_range'_1]
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  simp only [weylValue, v, completedArtin]
  rw [← h, List.prod_toFinset _ (List.nodup_range' 1 (by decide))]
  rfl

def atOrZero (row : Array ℚ) (i : ℕ) : ℚ := row[i]?.getD 0
private theorem atOrZero_ofFn {n i : ℕ} (hi : i < n) (f : Fin n → ℚ) :
    atOrZero (Array.ofFn f) i = f ⟨i, hi⟩ := by
  simp [atOrZero, hi]

def rowAt (rows : Array (Array ℚ)) (m : ℕ) : Array ℚ := rows[m]?.getD #[]

def firstSum (row : Array ℚ) (m : ℕ) (f : ℕ → ℚ) : ℚ :=
  sumParts m fun i => f i * atOrZero row i

def edge (q : ℚ) (i j : ℕ) : ℚ := (1 - q ^ (i + j))⁻¹

/-- In row m, column i sums the compositions of m beginning at i.
Their signed weights are multiplied by g of the last part. -/
def table (q : ℚ) (value g : ℕ → ℚ) : ℕ → Array (Array ℚ)
  | 0 => #[#[]]
  | m + 1 =>
    let rows := table q value g m
    rows.push (Array.ofFn fun i : Fin (m + 2) =>
      if i.val = 0 then 0 else
      if i.val = m + 1 then g i.val * value i.val else
        value i.val * firstSum (rowAt rows (m + 1 - i.val)) (m + 1 - i.val) (edge q i.val))

private theorem table_size (q : ℚ) (value g : ℕ → ℚ) (m : ℕ) :
    (table q value g m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [table, ih]

private theorem rowAt_push_lt (rows : Array (Array ℚ)) (row : Array ℚ) {m : ℕ}
    (hm : m < rows.size) :
    rowAt (rows.push row) m = rowAt rows m := by
  simp [rowAt, Array.getElem?_push, hm, hm.ne]

private theorem rowAt_push_size (rows : Array (Array ℚ)) (row : Array ℚ) :
    rowAt (rows.push row) rows.size = row := by
  simp [rowAt]

private theorem table_prev (q : ℚ) (value g : ℕ → ℚ) {r m : ℕ} (hr : r ≤ m) :
    rowAt (table q value g m) r = rowAt (table q value g r) r := by
  induction m with
  | zero =>
    have : r = 0 := by omega
    subst r
    rfl
  | succ m ih =>
    by_cases h : r = m + 1
    · subst r
      rfl
    · have hr' : r < (table q value g m).size := by rw [table_size]; omega
      rw [table, rowAt_push_lt _ _ hr', ih (by omega)]

def decorated (q u w : ℚ) (f g : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ K : Composition m, f (K.blocks.headD 0) * (g (K.blocks.getLastD 0) * weight q u w K.blocks)

private theorem cons_weight (q u w : ℚ) (i : ℕ) {xs : List ℕ} (hxs : xs ≠ []) :
    weight q u w (i :: xs) =
      v q u w i * (edge q i (xs.headD 0) * weight q u w xs) := by
  cases xs with
  | nil => contradiction
  | cons k ks =>
    unfold weight
    simp only [List.map_cons, List.prod_cons, List.headD_cons, adjacentDenominator, edge,
      div_eq_mul_inv, mul_inv_rev]
    ring

private theorem firstPart_formula (q u w : ℚ) (f g : ℕ → ℚ) {m : ℕ} (hm : 0 < m) :
    decorated q u w f g m =
      f m * (g m * v q u w m) +
        ∑ i ∈ Finset.Ico 1 m,
          f i * (v q u w i * decorated q u w (edge q i) g (m - i)) := by
  unfold decorated
  rw [CompositionBounds.sum_firstPart hm, ← Finset.sum_attach (Finset.Ico 1 m)]
  congr 1
  · simp [Composition.single, weight, adjacentDenominator]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    have ht : tail.blocks ≠ [] :=
      fun h => (show m - i.val ≠ 0 by have := (Finset.mem_Ico.mp i.property).2; omega)
        ((Composition.blocks_eq_nil tail).mp h)
    have hlast : (i.val :: tail.blocks).getLastD 0 = tail.blocks.getLastD 0 := by
      cases h : tail.blocks <;> simp_all
    change f i.val * (g ((i.val :: tail.blocks).getLastD 0) *
          weight q u w (i.val :: tail.blocks)) = _
    rw [hlast, cons_weight q u w i.val ht]
    ring

private theorem firstSum_table (q u w : ℚ) (value g : ℕ → ℚ)
    {cap : ℕ} (hvalue : ∀ i, i ≤ cap → value i = v q u w i) {m : ℕ}
    (hm : 0 < m) (hc : m ≤ cap) (f : ℕ → ℚ) :
    firstSum (rowAt (table q value g cap) m) m f = decorated q u w f g m := by
  rw [table_prev q value g hc]
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    cases m with
    | zero => omega
    | succ r =>
      have hsize := table_size q value g r
      rw [table, ← hsize, rowAt_push_size, hsize, firstSum, sumParts_eq,
        ← Finset.sum_Ico_add_eq_sum_Icc (show 1 ≤ r + 1 by omega),
        firstPart_formula q u w f g hm, add_comm]
      congr 1
      · rw [atOrZero_ofFn (by omega)]
        simp [hvalue (r + 1) hc]
      · apply Finset.sum_congr rfl
        intro i hi
        have hb := Finset.mem_Ico.mp hi
        have hiarray : i < r + 2 := by omega
        have hir : r + 1 - i ≤ r := by omega
        rw [atOrZero_ofFn hiarray]
        simp only [ite_eq_right (show i ≠ 0 by omega), ite_eq_right hb.2.ne]
        rw [table_prev q value g hir,
          ih (r + 1 - i) (by omega) (by omega) (by omega) (edge q i), hvalue i (by omega)]

def weylValues (q u w : ℚ) (cap : ℕ) : Array ℚ :=
  Array.ofFn fun j : Fin (cap + 1) => weylValue q u w j.val

private theorem weylValues_correct (q u w : ℚ) (cap j : ℕ) (hj : j ≤ cap) :
    atOrZero (weylValues q u w cap) j = v q u w j := by
  simp [atOrZero, weylValues, show j < cap + 1 by omega, weylValue_eq]

structure Totals where
  mass : Array ℚ
  first : Array ℚ
  last : Array ℚ

def totals (q u w : ℚ) (cap : ℕ) : Totals :=
  let vs := weylValues q u w cap
  let base := table q (atOrZero vs) (fun _ => 1) cap
  let tail := table q (atOrZero vs) (fun j => (q ^ j)⁻¹) cap
  ⟨Array.ofFn fun m : Fin (cap + 1) => firstSum (rowAt base m.val) m.val (fun _ => 1),
   Array.ofFn fun m : Fin (cap + 1) => firstSum (rowAt base m.val) m.val (fun j => q ^ (1 + j)),
   Array.ofFn fun m : Fin (cap + 1) => firstSum (rowAt tail m.val) m.val (fun _ => 1)⟩

private theorem totals_correct (q u w : ℚ) {cap m : ℕ} (hm : 0 < m) (hc : m ≤ cap) :
    atOrZero (totals q u w cap).mass m = mass q u w m ∧
    atOrZero (totals q u w cap).first m = firstWeighted q u w m ∧
    atOrZero (totals q u w cap).last m = lastWeighted q u w m := by
  have hv := weylValues_correct q u w cap
  simp only [totals, atOrZero_ofFn (show m < cap + 1 by omega),
    firstSum_table q u w _ _ hv hm hc, decorated, mass, firstWeighted,
    lastWeighted, one_mul, true_and]

def coefficients (q u : ℚ) (t : Totals) (n : ℕ) : ℚ × ℚ :=
  let m := n - 1
  let Q := q ^ n
  let A := q + 1 + u +
    (atOrZero t.first m - atOrZero t.last m -
      sumParts (m - 1) (fun k => atOrZero t.last k * atOrZero t.mass (m - k))) /
      atOrZero t.mass m
  let B := atOrZero t.mass n / atOrZero t.mass m
  (A - Q - 1, (Q - 1) * B + 2 * Q - (Q + 1) * A)

private theorem coefficients_correct (q u w : ℚ) {n cap : ℕ} (hn : 2 ≤ n) (hc : n ≤ cap) :
    coefficients q u (totals q u w cap) n = rankCoefficients q u w n := by
  let m := n - 1
  have hm : 0 < m := by omega
  obtain ⟨hM, hF, hL⟩ := totals_correct q u w hm (show m ≤ cap by omega)
  obtain ⟨hM', _, _⟩ := totals_correct q u w (show 0 < n by omega) hc
  have hsum : (∑ k ∈ Finset.Ico 1 m,
      atOrZero (totals q u w cap).last k * atOrZero (totals q u w cap).mass (m - k)) =
      ∑ k ∈ Finset.Ico 1 m, lastWeighted q u w k * mass q u w (m - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_Ico.mp hk
    rw [(totals_correct q u w (show 0 < k by omega) (show k ≤ cap by omega)).2.2,
      (totals_correct q u w (show 0 < m - k by omega) (show m - k ≤ cap by omega)).1]
  unfold coefficients rankCoefficients
  simp only [ite_eq_right (show n ≠ 1 by omega)]
  change (_ - _, _) = (_ - _, _)
  rw [sumParts_eq, lowerParts_eq m hm, hsum, hM, hF, hL, hM']

def marginDecide (q u w : ℚ) : Decidable (CircleMargins q u w) := by
  unfold CircleMargins
  infer_instance

def envelopeDecide (q : ℕ) (u w : ℤ) : Decidable (WeilEnvelope q u w) := by
  letI := marginDecide (q : ℚ) (u : ℚ) (w : ℚ)
  unfold WeilEnvelope
  infer_instance

/-- The exact five tests for a single rational coefficient calculation. -/
def checkValues (Q d a b : ℚ) : Bool :=
  letI := marginDecide Q a b
  decide (0 < d ∧ CircleMargins Q a b)

theorem checkValues_spec {Q d a b : ℚ} :
    checkValues Q d a b = true ↔ 0 < d ∧ CircleMargins Q a b := by
  simp [checkValues]

/-- Every rank from 2 through 12 uses the same two composition tables. -/
def checkInput (q : ℕ) (u w : ℤ) : Bool :=
  let t := totals (q : ℚ) (u : ℚ) (w : ℚ) 12
  (List.range' 2 11).all fun n =>
    let c := coefficients (q : ℚ) (u : ℚ) t n
    checkValues ((q : ℚ) ^ n) (atOrZero t.mass (n - 1)) c.1 c.2

theorem checkInput_sound {q : ℕ} {u w : ℤ} (h : checkInput q u w = true)
    (n : ℕ) (hn : 2 ≤ n) (hcap : n ≤ 12) :
    let c := rankCoefficients (q : ℚ) (u : ℚ) (w : ℚ) n
    0 < mass (q : ℚ) (u : ℚ) (w : ℚ) (n - 1) ∧
      CircleMargins ((q : ℚ) ^ n) c.1 c.2 := by
  have hmem : n ∈ List.range' 2 11 := List.mem_range'_1.mpr ⟨hn, by omega⟩
  unfold checkInput at h
  have hrow := List.all_eq_true.mp h n hmem
  dsimp at hrow
  rw [coefficients_correct _ _ _ hn hcap,
    (totals_correct (q : ℚ) (u : ℚ) (w : ℚ)
      (show 0 < n - 1 by omega) (show n - 1 ≤ 12 by omega)).1] at hrow
  exact checkValues_spec.mp hrow

def grid (lo : ℤ) (count : ℕ) : List ℤ :=
  (List.range count).map fun i : ℕ => lo + (i : ℤ)

private theorem mem_grid {lo x : ℤ} {count : ℕ} :
    x ∈ grid lo count ↔ lo ≤ x ∧ x < lo + (count : ℤ) := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨hlo, hhi⟩
    apply List.mem_map.mpr
    exact ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

def admissible (q : ℕ) (u w : ℤ) : Bool :=
  @decide (WeilEnvelope q u w) (envelopeDecide q u w)

theorem admissible_spec {q : ℕ} {u w : ℤ} :
    admissible q u w = true ↔ WeilEnvelope q u w := by
  simp [admissible]

/-- All integer pairs in the frozen superset, including every boundary. -/
def candidates (q : ℕ) : List (ℤ × ℤ) :=
  (grid (-(q : ℤ) - 1) (2 * q + 3)).flatMap fun u =>
    ((grid (-2 * (q : ℤ)) (8 * q + 1)).filter (admissible q u)).map fun w => (u, w)

theorem mem_candidates {q : ℕ} {u w : ℤ} :
    (u, w) ∈ candidates q ↔ WeilEnvelope q u w := by
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨a, _, ha⟩
    rcases List.mem_map.mp ha with ⟨b, hb, hab⟩
    cases hab
    exact admissible_spec.mp (List.mem_filter.mp hb).2
  · intro h
    have hu := abs_le.mp h.1
    apply List.mem_flatMap.mpr
    refine ⟨u, mem_grid.mpr ⟨by omega, by omega⟩, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨mem_grid.mpr ⟨h.2.1, by have := h.2.2.1; omega⟩,
      admissible_spec.mpr h⟩

/-- Computed field list, with membership specified by prime-power status. -/
def fields : List ℕ := (List.range 64).filter fun q => decide (IsPrimePow q)

theorem mem_fields {q : ℕ} : q ∈ fields ↔ q < 64 ∧ IsPrimePow q := by
  simp [fields]

def checkField (q : ℕ) : Bool := (candidates q).all fun (u, w) => checkInput q u w

def checks : Bool := fields.all checkField

theorem field_arithmetic {q : ℕ} (accept : checkField q = true)
    (u w : ℤ) (henv : WeilEnvelope q u w) (n : ℕ) (hn : 2 ≤ n) (hcap : n ≤ 12) :
    let c := rankCoefficients (q : ℚ) (u : ℚ) (w : ℚ) n
    0 < mass (q : ℚ) (u : ℚ) (w : ℚ) (n - 1) ∧
      CircleMargins ((q : ℚ) ^ n) c.1 c.2 :=
  checkInput_sound (List.all_eq_true.mp accept (u, w) (mem_candidates.mpr henv)) n hn hcap

theorem finite_arithmetic (accept : checks = true) (F : FieldOrder) (hq : F.q < 64)
    (u w : ℤ) (henv : WeilEnvelope F.q u w) (n : ℕ) (hn : 2 ≤ n) (hcap : n ≤ 12) :
    let c := rankCoefficients (F.q : ℚ) (u : ℚ) (w : ℚ) n
    0 < mass (F.q : ℚ) (u : ℚ) (w : ℚ) (n - 1) ∧
      CircleMargins ((F.q : ℚ) ^ n) c.1 c.2 := by
  have hpow : IsPrimePow F.q :=
    (isPrimePow_nat_iff F.q).mpr ⟨F.p, F.exponent, F.prime, F.exponent_pos, rfl⟩
  exact field_arithmetic (List.all_eq_true.mp accept F.q (mem_fields.mpr ⟨hq, hpow⟩))
    u w henv n hn hcap

theorem finite_circle (accept : checks = true) (F : FieldOrder) (hq : F.q < 64)
    (u w : ℤ) (henv : WeilEnvelope F.q u w) (n : ℕ) (hn : 2 ≤ n) (hcap : n ≤ 12) :
    let c := rankCoefficients (F.q : ℚ) (u : ℚ) (w : ℚ) n
    AllRootsOnCircle (((F.q : ℚ) ^ n : ℚ) : ℝ) (c.1 : ℝ) (c.2 : ℝ) := by
  have hQ : 0 < (F.q : ℚ) ^ n := by
    have h : 0 < F.q := pow_pos F.prime.pos _
    exact pow_pos (by exact_mod_cast h) _
  exact (rationalCircleMargins_iff_allRootsOnCircle hQ).mp
    (finite_arithmetic accept F hq u w henv n hn hcap).2

end WengGenusTwo.FiniteArithmetic
