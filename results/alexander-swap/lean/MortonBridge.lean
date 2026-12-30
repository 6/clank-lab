import Burau

/-!
Morton's 3×3 reduced Burau representation for 4-strand braids at `t = -x`,
with denominator clearing for the three `σ₂⁻¹` crossings, plus algebraic
cancellation of the cyclotomic factor `(1 - t⁴)/(1 - t) = 1 - x + x² - x³`
to recover the normalized absolute Alexander coefficients of `K` and all 12
crossing-swap diagrams directly from Morton's closed-braid theorem.
-/
namespace Knot.Morton
open Knot Swaps

/-- Trim trailing zeros from a polynomial coefficient list. -/
def polyTrim (p : Poly) : Poly :=
  (p.reverse.dropWhile (· == 0)).reverse

/-- Coefficient of `x^i` in polynomial `p`. -/
def coeff (p : Poly) (i : Nat) : Int := p[i]?.getD 0

/-- Evaluate `P(t)` at `t = -x`, returning the coefficient list in `x`. -/
def evalNegX (p : Poly) : Poly :=
  p.mapIdx fun i c => if i % 2 == 0 then c else -c

/-- Absolute values of polynomial coefficients as non-negative `Int`s. -/
def absCoeffs (p : Poly) : Coeffs :=
  p.map fun c => (c.natAbs : Int)

/-- A Laurent polynomial in `Z[t, t⁻¹]` normalized to start and end at nonzero terms. -/
def Normalized (p : Poly) : Prop :=
  p ≠ [] ∧ p.head? ≠ some 0 ∧ p.getLast? ≠ some 0

/-- A 3×3 matrix over `Z[x]`, stored as three rows of three polynomials. -/
abbrev Row3 := Poly × Poly × Poly
abbrev Mat3 := Row3 × Row3 × Row3

def pZero : Poly := []
def pOne : Poly := [1]
def pNegOne : Poly := [-1]
def pX : Poly := [0, 1]
def pNegX : Poly := [0, -1]
def pX3 : Poly := [0, 0, 0, 1]

def pAdd (p q : Poly) : Poly := polyTrim (Knot.add p q)
def pSub (p q : Poly) : Poly := polyTrim (Knot.sub p q)
def pMul (p q : Poly) : Poly := polyTrim (Knot.mul p q)

def dot3 (r c : Row3) : Poly :=
  pAdd (pAdd (pMul r.1 c.1) (pMul r.2.1 c.2.1)) (pMul r.2.2 c.2.2)

def matMul (A B : Mat3) : Mat3 :=
  let c0 : Row3 := (B.1.1, B.2.1.1, B.2.2.1)
  let c1 : Row3 := (B.1.2.1, B.2.1.2.1, B.2.2.2.1)
  let c2 : Row3 := (B.1.2.2, B.2.1.2.2, B.2.2.2.2)
  ((dot3 A.1 c0, dot3 A.1 c1, dot3 A.1 c2),
   (dot3 A.2.1 c0, dot3 A.2.1 c1, dot3 A.2.1 c2),
   (dot3 A.2.2 c0, dot3 A.2.2 c1, dot3 A.2.2 c2))

def det3 (M : Mat3) : Poly :=
  let (a, b, c) := M.1
  let (d, e, f) := M.2.1
  let (g, h, i) := M.2.2
  pAdd (pAdd (pMul a (pSub (pMul e i) (pMul f h)))
             (pMul b (pSub (pMul f g) (pMul d i))))
       (pMul c (pSub (pMul d h) (pMul e g)))

/-- Reduced 3×3 Burau generators `C_i(-x)` (Morton §2.1) with `x` clearing
the denominator of `C_2(-x)⁻¹`. -/
def matI : Mat3 :=
  ((pOne, pZero, pZero), (pZero, pOne, pZero), (pZero, pZero, pOne))

def matB1 : Mat3 :=
  ((pX, pOne, pZero), (pZero, pOne, pZero), (pZero, pZero, pOne))

def matB2 : Mat3 :=
  ((pOne, pZero, pZero), (pNegX, pX, pOne), (pZero, pZero, pOne))

def matXB2Inv : Mat3 :=
  ((pX, pZero, pZero), (pX, pOne, pNegOne), (pZero, pZero, pX))

def matB3 : Mat3 :=
  ((pOne, pZero, pZero), (pZero, pOne, pZero), (pZero, pNegX, pX))

def burauGen (g : Int) : Mat3 :=
  if g == 1 then matB1 else if g == 3 then matB3 else matXB2Inv

/-- Denominator-cleared reduced Burau matrix `x³ · B_w(-x)` for a 4-strand braid word
`w` having three `σ₂⁻¹` crossings and all other crossings in `{σ₁, σ₃}`. -/
def mortonMat (w : Word) : Mat3 :=
  w.foldl (fun M g => matMul M (burauGen g)) matI

/-- Characteristic polynomial `det(x³ I₃ - x³ B_w(-x)) = x⁹ det(I₃ - B_w(-x))`. -/
def mortonDet (w : Word) : Poly :=
  let M := mortonMat w
  let N : Mat3 :=
    ((pSub pX3 M.1.1, pSub pZero M.1.2.1, pSub pZero M.1.2.2),
     (pSub pZero M.2.1.1, pSub pX3 M.2.1.2.1, pSub pZero M.2.1.2.2),
     (pSub pZero M.2.2.1, pSub pZero M.2.2.2.1, pSub pX3 M.2.2.2.2))
  det3 N

/-- Cyclotomic factor `(1 - t⁴)/(1 - t) = 1 + t + t² + t³` evaluated at `t = -x`. -/
def cycl4 : Poly := [1, -1, 1, -1]

/-! ### Kernel verification of braid relations and all 13 Morton determinants -/

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem burau_relations :
    matMul matB2 matXB2Inv = ((pX, pZero, pZero), (pZero, pX, pZero), (pZero, pZero, pX)) ∧
    matMul matXB2Inv matB2 = ((pX, pZero, pZero), (pZero, pX, pZero), (pZero, pZero, pX)) ∧
    matMul (matMul matB1 matB2) matB1 = matMul (matMul matB2 matB1) matB2 ∧
    matMul (matMul matB2 matB3) matB2 = matMul (matMul matB3 matB2) matB3 ∧
    matMul matB1 matB3 = matMul matB3 matB1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem morton_braid :
    mortonDet braid = (polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ original))).map Neg.neg := by
  decide +kernel

theorem morton_swaps : ∀ s : Choice,
    mortonDet (changed s) =
      (polyTrim (Knot.mul cycl4 (List.replicate 6 0 ++ prediction s))).map Neg.neg := by
  rintro ⟨a, b, c⟩
  revert a b c
  decide +kernel

theorem pos_original : original ≠ [] ∧ original.all (· > 0) = true := by decide +kernel

theorem pos_predictions : ∀ s : Choice, prediction s ≠ [] ∧ (prediction s).all (· > 0) = true := by
  rintro ⟨a, b, c⟩
  revert a b c
  decide +kernel

/-! ### Algebraic cancellation of `cycl4 = 1 - x + x² - x³` in `Z[x]` -/

theorem coeff_add (p q : Poly) (i : Nat) :
    coeff (Knot.add p q) i = coeff p i + coeff q i := by
  induction p generalizing q i with
  | nil => simp [Knot.add, coeff]
  | cons a p ih =>
    cases q with
    | nil => simp [Knot.add, coeff]
    | cons b q =>
      cases i with
      | zero => simp [Knot.add, coeff]
      | succ i => simp only [Knot.add, coeff, List.getElem?_cons_succ]; exact ih q i

theorem coeff_map_mul (c : Int) (p : Poly) (i : Nat) :
    coeff (p.map (c * ·)) i = c * coeff p i := by
  induction p generalizing i with
  | nil => simp [coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [coeff]
    | succ i => simp only [List.map_cons, coeff, List.getElem?_cons_succ]; exact ih i

theorem coeff_map_neg (p : Poly) (i : Nat) :
    coeff (p.map Neg.neg) i = -(coeff p i) := by
  induction p generalizing i with
  | nil => simp [coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [coeff]
    | succ i => simp only [List.map_cons, coeff, List.getElem?_cons_succ]; exact ih i

theorem coeff_cons_zero (p : Poly) (i : Nat) :
    coeff (0 :: p) i = if i = 0 then 0 else coeff p (i - 1) := by
  cases i with
  | zero => simp [coeff]
  | succ i => simp [coeff]

theorem coeff_dropWhile_zero_reverse (p : Poly) (i : Nat) :
    coeff (polyTrim p) i = coeff p i := by
  have hrev : ∀ L : Poly, ∀ j, coeff L.reverse j = if j < L.length then L[L.length - 1 - j]?.getD 0 else 0 := by
    intro L j
    unfold coeff
    by_cases hj : j < L.length
    · rw [ite_eq_left hj, List.getElem?_reverse hj]
    · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]; rfl
  have hdw : ∀ L : Poly, ∀ j, coeff (L.dropWhile (· == 0)).reverse j = coeff L.reverse j := by
    intro L
    induction L with
    | nil => intro j; rfl
    | cons a t ih =>
      intro j
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
        rw [ih j, hrev t j, hrev (0 :: t) j]
        simp only [List.length_cons]
        by_cases hj : j < t.length
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
          have hsub : t.length + 1 - 1 - j = (t.length - 1 - j) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
        · rw [ite_eq_right hj]
          by_cases hje : j = t.length
          · subst hje; rw [ite_eq_left (by omega)]
            have hsub : t.length + 1 - 1 - t.length = 0 := by omega
            rw [hsub]; rfl
          · rw [ite_eq_right (by omega)]
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne]
  unfold polyTrim
  rw [hdw p.reverse i, List.reverse_reverse]

theorem coeff_mul_cycl4 (p : Poly) (i : Nat) :
    coeff (Knot.mul cycl4 p) i =
      coeff p i
      - (if 1 ≤ i then coeff p (i - 1) else 0)
      + (if 2 ≤ i then coeff p (i - 2) else 0)
      - (if 3 ≤ i then coeff p (i - 3) else 0) := by
  simp only [cycl4, Knot.mul, coeff_add, coeff_map_mul, coeff_cons_zero]
  have hz : ∀ j, coeff [] j = 0 := fun _ => rfl
  rw [hz]
  rcases i with _ | _ | _ | k
  · simp [coeff]
  · simp [coeff]; omega
  · simp [coeff]; omega
  · have h1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    have h3 : k + 1 - 1 = k := by omega
    have h4 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
    have h5 : k + 1 + 1 + 1 - 3 = k := by omega
    simp only [show k + 1 + 1 + 1 ≠ 0 by omega, h1, show k + 2 ≠ 0 by omega, h2,
      show k + 1 ≠ 0 by omega, h3, h4, h5, ↓reduceIte,
      show 1 ≤ k + 1 + 1 + 1 by omega, show 2 ≤ k + 1 + 1 + 1 by omega, show 3 ≤ k + 1 + 1 + 1 by omega]
    split <;> omega

/-- Multiplication by `1 - x + x² - x³` is injective on coefficient sequences in `Z[x]`. -/
theorem coeff_eq_of_mul_cycl4_eq {A B : Poly}
    (h : ∀ i, coeff (Knot.mul cycl4 A) i = coeff (Knot.mul cycl4 B) i) :
    ∀ i, coeff A i = coeff B i := by
  have hall : ∀ m k, k ≤ m → coeff A k = coeff B k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 := h 0
      rw [coeff_mul_cycl4, coeff_mul_cycl4] at h0
      simp at h0; exact h0
    | succ m ih =>
      intro k hk
      by_cases hkm : k ≤ m
      · exact ih k hkm
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hn := h (m + 1)
        rw [coeff_mul_cycl4, coeff_mul_cycl4] at hn
        have h1 : (if 1 ≤ m + 1 then coeff A (m + 1 - 1) else 0) = (if 1 ≤ m + 1 then coeff B (m + 1 - 1) else 0) := by
          split
          · exact ih (m + 1 - 1) (by omega)
          · rfl
        have h2 : (if 2 ≤ m + 1 then coeff A (m + 1 - 2) else 0) = (if 2 ≤ m + 1 then coeff B (m + 1 - 2) else 0) := by
          split
          · exact ih (m + 1 - 2) (by omega)
          · rfl
        have h3 : (if 3 ≤ m + 1 then coeff A (m + 1 - 3) else 0) = (if 3 ≤ m + 1 then coeff B (m + 1 - 3) else 0) := by
          split
          · exact ih (m + 1 - 3) (by omega)
          · rfl
        rw [h1, h2, h3] at hn
        omega
  exact fun i => hall i i (Nat.le_refl i)

theorem coeff_replicate_append (k : Nat) (p : Poly) (i : Nat) :
    coeff (List.replicate k 0 ++ p) i = if i < k then 0 else coeff p (i - k) := by
  unfold coeff
  by_cases hi : i < k
  · rw [ite_eq_left hi, List.getElem?_append_left (by simp [hi]), List.getElem?_replicate]
    simp [hi]
  · rw [ite_eq_right hi, List.getElem?_append_right (by simp; omega), List.length_replicate]

theorem coeff_evalNegX (p : Poly) (i : Nat) :
    coeff (evalNegX p) i = if i % 2 == 0 then coeff p i else -(coeff p i) := by
  unfold evalNegX coeff
  by_cases hi : i < p.length
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_mapIdx,
        List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp

theorem head_ne_zero_iff {p : Poly} (hne : p ≠ []) :
    p.head? ≠ some 0 ↔ coeff p 0 ≠ 0 := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons a t => simp [coeff]

theorem getLast_ne_zero_iff {p : Poly} (hne : p ≠ []) :
    p.getLast? ≠ some 0 ↔ coeff p (p.length - 1) ≠ 0 := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons a t =>
    have hlen : 0 < (a :: t).length := by simp
    have hlast : (a :: t).getLast? = (a :: t)[(a :: t).length - 1]? := by
      rw [List.getLast?_eq_getElem?]
    rw [hlast]
    unfold coeff
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp

/-- If `P` is a normalized Laurent polynomial whose `t = -x` evaluation satisfies
Morton's formula with a strictly positive target list `Q`, then `absCoeffs P = Q`. -/
theorem absCoeffs_of_morton_eq {P Q : Poly} {k m : Nat} {sgn : Bool}
    (hP : Normalized P) (hQ_ne : Q ≠ []) (hQ_pos : Q.all (· > 0) = true)
    (heq : polyTrim (Knot.mul cycl4 (List.replicate k 0 ++ evalNegX P)) =
           if sgn then polyTrim (Knot.mul cycl4 (List.replicate m 0 ++ Q))
           else (polyTrim (Knot.mul cycl4 (List.replicate m 0 ++ Q))).map Neg.neg) :
    absCoeffs P = Q := by
  -- Step 1: Extract pointwise equality of `coeff` after `mul cycl4`
  have hmul_eq : ∀ i, coeff (Knot.mul cycl4 (List.replicate k 0 ++ evalNegX P)) i =
      coeff (Knot.mul cycl4 (if sgn then List.replicate m 0 ++ Q else (List.replicate m 0 ++ Q).map Neg.neg)) i := by
    intro i
    have h1 := congrArg (fun L => coeff L i) heq
    rw [coeff_dropWhile_zero_reverse] at h1
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [coeff_map_neg, coeff_dropWhile_zero_reverse] at h1
      rw [h1, coeff_mul_cycl4, coeff_mul_cycl4]
      simp only [coeff_map_neg]
      split <;> split <;> split <;> omega
    · simp only [↓reduceIte] at h1 ⊢
      rw [coeff_dropWhile_zero_reverse] at h1
      exact h1
  -- Step 2: Cancel `cycl4`
  have hAB := coeff_eq_of_mul_cycl4_eq hmul_eq
  -- Step 3: Nonzero first terms force `k = m`
  have hP0 : coeff (evalNegX P) 0 ≠ 0 := by
    rw [coeff_evalNegX]; simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
    exact (head_ne_zero_iff hP.1).mp hP.2.1
  have hQ0 : coeff Q 0 > 0 := by
    cases hQ : Q with
    | nil => exact (hQ_ne hQ).elim
    | cons a t =>
      rw [hQ] at hQ_pos; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hQ_pos
      simpa [coeff] using hQ_pos.1
  have hkm : k = m := by
    by_cases hlt : k < m
    · have hk := hAB k
      rw [coeff_replicate_append, ite_eq_right (by omega), Nat.sub_self] at hk
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, coeff_map_neg, coeff_replicate_append, ite_eq_left hlt] at hk
        exact (hP0 (by omega)).elim
      · simp only [↓reduceIte, coeff_replicate_append, ite_eq_left hlt] at hk
        exact (hP0 hk).elim
    · by_cases hgt : m < k
      · have hm := hAB m
        rw [coeff_replicate_append, ite_eq_left hgt] at hm
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, coeff_map_neg, coeff_replicate_append,
            Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at hm
          omega
        · simp only [↓reduceIte, coeff_replicate_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at hm
          omega
      · omega
  subst hkm
  -- Step 4: Nonzero last terms force `P.length = Q.length`
  have hcoeff_eq : ∀ j, coeff (evalNegX P) j = if sgn then coeff Q j else -(coeff Q j) := by
    intro j
    have hj := hAB (k + j)
    rw [coeff_replicate_append, ite_eq_right (by omega), show k + j - k = j by omega] at hj
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, coeff_map_neg, coeff_replicate_append,
        show ¬(k + j < k) by omega, show k + j - k = j by omega] at hj ⊢
      exact hj
    · simp only [↓reduceIte, coeff_replicate_append,
        show ¬(k + j < k) by omega, show k + j - k = j by omega] at hj ⊢
      exact hj
  have hPlast : coeff (evalNegX P) (P.length - 1) ≠ 0 := by
    have hne := (getLast_ne_zero_iff hP.1).mp hP.2.2
    rw [coeff_evalNegX]; split <;> omega
  have hQlast : coeff Q (Q.length - 1) > 0 := by
    have hlen : 0 < Q.length := List.length_pos_iff.mpr hQ_ne
    have hmem : Q[Q.length - 1] ∈ Q := List.getElem_mem (by omega)
    have hgt := List.all_eq_true.mp hQ_pos _ hmem
    simp only [decide_eq_true_eq] at hgt
    unfold coeff; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hgt
  have hlen_eq : P.length = Q.length := by
    have hPpos : 0 < P.length := List.length_pos_iff.mpr hP.1
    have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQ_ne
    by_cases hlt : P.length < Q.length
    · have h := hcoeff_eq (Q.length - 1)
      have h0 : coeff (evalNegX P) (Q.length - 1) = 0 := by
        unfold coeff evalNegX; rw [List.getElem?_eq_none (by simp; omega)]; rfl
      rw [h0] at h; cases sgn <;> simp at h <;> omega
    · by_cases hgt : Q.length < P.length
      · have h := hcoeff_eq (P.length - 1)
        have h0 : coeff Q (P.length - 1) = 0 := by
          unfold coeff; rw [List.getElem?_eq_none (by omega)]; rfl
        rw [h0] at h; cases sgn <;> simp at h <;> exact (hPlast h).elim
      · omega
  -- Step 5: Match every entry of `absCoeffs P` and `Q`!
  apply List.ext_getElem
  · simp [absCoeffs, hlen_eq]
  · intro i hi1 hi2
    have hiP : i < P.length := by simpa [absCoeffs] using hi1
    simp only [absCoeffs, List.getElem_map]
    have hc := hcoeff_eq i
    rw [coeff_evalNegX] at hc
    have hPi : coeff P i = P[i] := by unfold coeff; rw [List.getElem?_eq_getElem hiP, Option.getD_some]
    have hQi : coeff Q i = Q[i] := by unfold coeff; rw [List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hPi, hQi] at hc
    have hQi_pos : Q[i] > 0 := by
      have hgt := List.all_eq_true.mp hQ_pos Q[i] (List.getElem_mem hi2)
      simpa using hgt
    cases sgn <;> split at hc <;> simp at hc <;> omega

end Knot.Morton
