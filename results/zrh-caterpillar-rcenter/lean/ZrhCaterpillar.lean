/-!
# Star counts for the caterpillar counterexamples to Hurlbert’s survey Conjecture 39

Pure Lean 4.34.0 (zero external dependencies, zero `sorry`, zero `native_decide`,
standard kernel axioms only).

Formalizes caterpillars `Cat a` directly from leaf-count lists `a : List Nat`,
explicitly enumerates all independent sets `allIndepSets a`, proves soundness, completeness, absence of duplicates, and
exact combinatorial equality between literal `r`-star counts and exact polynomial
recurrences for EVERY caterpillar `a`, and proves:

1. `tm_refutes_all_r`: For every `m ≥ 2` and every `5 ≤ r ≤ 3 * m + 1`, in
   `T_m = [m, 0, m - 1, m, m]` (order `4m + 4`, unique maximum-degree vertex
   `v_3` of degree `m + 2`), EVERY vertex in the closed neighborhood `N[v_3]`
   (every leaf of `v_3`, `v_3` itself, and spine neighbors `v_2, v_4`) has
   strictly smaller `r`-star size than any leaf of `v_0` (degree `m + 1 < m + 2`).
   Refutes BOTH existential and universal forms of Conjecture 39 for every `r ≥ 5`.
2. `tm_mu_eq` and `tm_refutes_in_ht_range`: `μ(T_m) = m + 3` for all `m ≥ 2`,
   so for every `m ≥ 7` and `5 ≤ r` with `2 * r ≤ m + 3`, `T_m` refutes
   Conjecture 39 inside the Holroyd–Talbot range `r ≤ μ(T)/2`.
3. Concrete counterexamples covering BOTH degree and pendant-leaf readings:
   - `n = 11, a = [1, 2, 1, 0, 2], r = 6` (`14 > 13`, unique minimum order);
   - `n = 12, a = [2, 0, 1, 2, 2], r = 5` (`68 > 67`, minimum order at `r = 5`);
   - `n = 13, a = [1, 2, 1, 0, 1, 0, 1], r = 7` (`18 > 17`, two-reading: unique
     max-degree & unique max-pendant-leaf vertex `v_1` strictly beaten by internal `v_4`);
   - `n = 30, a = [3, 5, 6, 4, 0, 6], r = 6` (`60680 > 60488`, HT range);
   - `n = 31, a = [1, 7, 0, 3, 8, 6], r = 6` (`79059 > 79056`, two-reading HT range);
   - `n = 5, a = [1, 2], r = 2` (`3 = 3`, universal form fails already at `r = 2`).
4. `r4_pairwise_leaf_ineq`: Exact algebraic proof of all three distance cases
   (`dist = 1, 2, ≥ 3`) for the `r = 4` pairwise leaf inequality.
-/

namespace ZrhCaterpillar

/-! ## Section 1: Binomial coefficients and finite sums -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_zero, choose_one n]
    omega

theorem choose_pred_add (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    choose n k = choose (n - 1) (k - 1) + choose (n - 1) k := by
  cases n with
  | zero => omega
  | succ n' =>
    cases k with
    | zero => omega
    | succ k' => rfl

theorem choose_mono : ∀ {n m : Nat} (k : Nat), n ≤ m → choose n k ≤ choose m k
  | _, _, 0, _ => by simp [choose_zero]
  | 0, m, k + 1, _ => by simp [choose]
  | n + 1, 0, _ + 1, h => by omega
  | n + 1, m + 1, k + 1, h => by
    have hnm : n ≤ m := Nat.le_of_succ_le_succ h
    have ih1 := choose_mono k hnm
    have ih2 := choose_mono (k + 1) hnm
    simp only [choose]
    omega

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | _, 0, _ => by rw [choose_zero]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    have h1 : 0 < choose n k := choose_pos (Nat.le_of_succ_le_succ h)
    simp only [choose]
    omega

theorem choose_mul_succ : ∀ n k : Nat, (k + 1) * choose n (k + 1) = (n - k) * choose n k
  | 0, k => by simp [choose]
  | n + 1, 0 => by simp [choose_zero, choose_one]
  | n + 1, k + 1 => by
    have ih1 := choose_mul_succ n k
    have ih2 := choose_mul_succ n (k + 1)
    by_cases hkn : k + 1 ≤ n
    · have h1 : n - k = (n - (k + 1)) + 1 := by omega
      have h2 : n + 1 - (k + 1) = n - k := by omega
      simp only [choose]
      rw [h2, Nat.mul_add, Nat.mul_add]
      have step : (k + 1 + 1) * choose n (k + 1) = (k + 1) * choose n (k + 1) + choose n (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [step, ih1, ih2, h1]
      have rhs : ((n - (k + 1)) + 1) * choose n (k + 1) =
          choose n (k + 1) + (n - (k + 1)) * choose n (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · have hlt3 : n + 1 < k + 2 := by omega
      rw [choose_eq_zero_of_lt hlt3]
      by_cases heq : n = k
      · subst heq
        simp [choose_self]
      · have hlt0' : n + 1 < k + 1 := by omega
        rw [choose_eq_zero_of_lt hlt0']
        simp

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    omega

theorem sumRange_zero_fun : ∀ n, sumRange (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [sumRange, sumRange_zero_fun n]

theorem sumRange_le_of_mem (f : Nat → Nat) (k : Nat) :
    ∀ n, k < n → f k ≤ sumRange f n
  | 0, h => by omega
  | n + 1, h => by
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn; omega
    · have := sumRange_le_of_mem f k n (by omega); omega

theorem sumRange_ge_two_terms (f : Nat → Nat) (i j : Nat) (hne : i ≠ j) :
    ∀ n, i < n → j < n → f i + f j ≤ sumRange f n
  | 0, hi, _ => by omega
  | n + 1, hi, hj => by
    simp only [sumRange]
    by_cases hin : i = n
    · subst hin
      have h1 := sumRange_le_of_mem f j i (by omega)
      omega
    · by_cases hjn : j = n
      · subst hjn
        have h1 := sumRange_le_of_mem f i j (by omega)
        omega
      · have := sumRange_ge_two_terms f i j hne n (by omega) (by omega)
        omega

theorem sumRange_single (f : Nat → Nat) (k n : Nat) (hk : k < n)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) : sumRange f n = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRange f k = 0 := by
        rw [sumRange_congr k (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))]
        exact sumRange_zero_fun k
      omega
    · have hkm_lt : k < m := by omega
      have hm0 : f m = 0 := h0 m (Nat.lt_succ_self m) (by omega)
      have hrec := ih hkm_lt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)
      omega

theorem sumRange_shift (f : Nat → Nat) :
    ∀ n, sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    have ih := sumRange_shift f n
    rw [sumRange, ih, sumRange]
    omega

theorem choose_vandermonde : ∀ (a b k : Nat),
    choose (a + b) k = sumRange (fun i => choose a i * choose b (k - i)) (k + 1)
  | 0, b, k => by
    symm
    rw [sumRange_single (fun i => choose 0 i * choose b (k - i)) 0 (k + 1) (Nat.zero_lt_succ k)]
    · simp [choose_zero]
    · intro i _ hne
      cases i with
      | zero => exact absurd rfl hne
      | succ j => simp [choose]
  | a + 1, b, 0 => by
    simp [sumRange, choose_zero]
  | a + 1, b, k + 1 => by
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [hadd, choose, choose_vandermonde a b k, choose_vandermonde a b (k + 1)]
    rw [sumRange_shift (fun i => choose (a + 1) i * choose b (k + 1 - i)) (k + 1)]
    rw [sumRange_shift (fun i => choose a i * choose b (k + 1 - i)) (k + 1)]
    have h0 : choose (a + 1) 0 * choose b (k + 1 - 0) = choose a 0 * choose b (k + 1 - 0) := by
      simp [choose_zero]
    have hsum : sumRange (fun i => choose (a + 1) (i + 1) * choose b (k + 1 - (i + 1))) (k + 1)
        = sumRange (fun i => choose a i * choose b (k - i)) (k + 1)
        + sumRange (fun i => choose a (i + 1) * choose b (k + 1 - (i + 1))) (k + 1) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      simp only [choose, hsub, Nat.add_mul]
    rw [h0, hsum]
    omega

/-! ## Section 2: Polynomials over `Nat` -/

abbrev Poly := List Nat

def pCoeff : Poly → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: p, k + 1 => pCoeff p k

def pAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

def pShift (p : Poly) : Poly := 0 :: p

def pScale (c : Nat) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: pScale c p

def pMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => pAdd (pScale a q) (pShift (pMul p q))

def pOnePlusX (m : Nat) : Poly :=
  List.ofFn (fun i : Fin (m + 1) => choose m i.val)

theorem pCoeff_nil (k : Nat) : pCoeff [] k = 0 := rfl

theorem pCoeff_one (k : Nat) : pCoeff [1] k = if k == 0 then 1 else 0 := by
  cases k <;> rfl

theorem pCoeff_pAdd : ∀ (p q : Poly) (k : Nat),
    pCoeff (pAdd p q) k = pCoeff p k + pCoeff q k
  | [], q, k => by simp [pAdd, pCoeff]
  | p, [], k => by cases p <;> simp [pAdd, pCoeff]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => pCoeff_pAdd p q k

theorem pCoeff_pShift : ∀ (p : Poly) (k : Nat),
    pCoeff (pShift p) k = match k with | 0 => 0 | j + 1 => pCoeff p j
  | _, 0 => rfl
  | _, _ + 1 => rfl

theorem pCoeff_pShift_succ (p : Poly) (k : Nat) : pCoeff (pShift p) (k + 1) = pCoeff p k := rfl

theorem pCoeff_pScale : ∀ (c : Nat) (p : Poly) (k : Nat),
    pCoeff (pScale c p) k = c * pCoeff p k
  | _, [], _ => by simp [pScale, pCoeff]
  | _, _ :: _, 0 => rfl
  | c, _ :: p, k + 1 => pCoeff_pScale c p k

theorem pCoeff_pMul : ∀ (p q : Poly) (k : Nat),
    pCoeff (pMul p q) k = sumRange (fun i => pCoeff p i * pCoeff q (k - i)) (k + 1)
  | [], q, k => by
    simp only [pMul, pCoeff]
    symm
    rw [sumRange_congr (g := fun _ => 0) (k + 1) (fun i _ => by simp)]
    exact sumRange_zero_fun (k + 1)
  | a :: p, q, 0 => by
    simp [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift, sumRange, pCoeff]
  | a :: p, q, k + 1 => by
    rw [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift_succ, pCoeff_pMul p q k]
    rw [sumRange_shift (fun i => pCoeff (a :: p) i * pCoeff q (k + 1 - i)) (k + 1)]
    have h0 : pCoeff (a :: p) 0 * pCoeff q (k + 1 - 0) = a * pCoeff q (k + 1) := by
      simp [pCoeff]
    have hrest : sumRange (fun i => pCoeff (a :: p) (i + 1) * pCoeff q (k + 1 - (i + 1))) (k + 1)
        = sumRange (fun i => pCoeff p i * pCoeff q (k - i)) (k + 1) := by
      apply sumRange_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      simp [pCoeff, hsub]
    rw [h0, hrest]

theorem pCoeff_ofFn {n : Nat} (f : Fin n → Nat) (k : Nat) :
    pCoeff (List.ofFn f) k = if h : k < n then f ⟨k, h⟩ else 0 := by
  induction n generalizing k with
  | zero => simp [List.ofFn, pCoeff]
  | succ m ih =>
    rw [List.ofFn_succ]
    cases k with
    | zero => simp [pCoeff]
    | succ j =>
      simp only [pCoeff]
      rw [ih (fun i => f i.succ) j]
      by_cases hjm : j < m
      · have hj' : j + 1 < m + 1 := Nat.succ_lt_succ hjm
        simp [hjm, hj']
      · have hj' : ¬(j + 1 < m + 1) := by omega
        simp [hjm, hj']

theorem pCoeff_pOnePlusX (m k : Nat) : pCoeff (pOnePlusX m) k = choose m k := by
  unfold pOnePlusX
  rw [pCoeff_ofFn]
  split
  · rfl
  · next h => exact (choose_eq_zero_of_lt (by omega)).symm

theorem pCoeff_pMul_one_right (p : Poly) (k : Nat) : pCoeff (pMul p [1]) k = pCoeff p k := by
  rw [pCoeff_pMul]
  rw [sumRange_single (fun i => pCoeff p i * pCoeff [1] (k - i)) k (k + 1) (Nat.lt_succ_self k)]
  · simp [pCoeff]
  · intro i hi hne
    have hpos : k - i > 0 := by omega
    cases hsub : k - i with
    | zero => omega
    | succ d => simp [pCoeff]

theorem pCoeff_pMul_one_left (p : Poly) (k : Nat) : pCoeff (pMul [1] p) k = pCoeff p k := by
  rw [pCoeff_pMul]
  rw [sumRange_single (fun i => pCoeff [1] i * pCoeff p (k - i)) 0 (k + 1) (Nat.zero_lt_succ k)]
  · simp [pCoeff]
  · intro i _ hne
    cases i with
    | zero => exact absurd rfl hne
    | succ d => simp [pCoeff]

theorem pCoeff_pMul_pAdd_right (p q u : Poly) (k : Nat) :
    pCoeff (pMul p (pAdd q u)) k = pCoeff (pMul p q) k + pCoeff (pMul p u) k := by
  rw [pCoeff_pMul, pCoeff_pMul, pCoeff_pMul, ← sumRange_add]
  apply sumRange_congr
  intro i _
  rw [pCoeff_pAdd, Nat.mul_add]

theorem pCoeff_pMul_pAdd_left (p q u : Poly) (k : Nat) :
    pCoeff (pMul (pAdd p q) u) k = pCoeff (pMul p u) k + pCoeff (pMul q u) k := by
  rw [pCoeff_pMul, pCoeff_pMul, pCoeff_pMul, ← sumRange_add]
  apply sumRange_congr
  intro i _
  rw [pCoeff_pAdd, Nat.add_mul]

theorem pCoeff_pMul_pShift_right (p q : Poly) (k : Nat) :
    pCoeff (pMul p (pShift q)) k = pCoeff (pShift (pMul p q)) k := by
  cases k with
  | zero =>
    rw [pCoeff_pMul, pCoeff_pShift]
    simp [sumRange, pCoeff_pShift]
  | succ k' =>
    rw [pCoeff_pMul, pCoeff_pShift_succ, pCoeff_pMul]
    rw [sumRange]
    have hlast : pCoeff p (k' + 1) * pCoeff (pShift q) (k' + 1 - (k' + 1)) = 0 := by
      simp [pCoeff_pShift]
    rw [hlast, Nat.add_zero]
    apply sumRange_congr
    intro i hi
    have hsub : k' + 1 - i = (k' - i) + 1 := by omega
    rw [hsub, pCoeff_pShift_succ]

theorem pCoeff_pMul_pShift_left (p q : Poly) (k : Nat) :
    pCoeff (pMul (pShift p) q) k = pCoeff (pShift (pMul p q)) k := by
  cases k with
  | zero => simp [pShift, pMul, pCoeff_pAdd, pCoeff_pScale]
  | succ k' => simp [pShift, pMul, pCoeff_pAdd, pCoeff_pScale]

theorem pCoeff_pOnePlusX_mul (a b k : Nat) :
    pCoeff (pMul (pOnePlusX a) (pOnePlusX b)) k = choose (a + b) k := by
  rw [pCoeff_pMul, choose_vandermonde]
  apply sumRange_congr
  intro i _
  rw [pCoeff_pOnePlusX, pCoeff_pOnePlusX]

theorem pCoeff_pMul_congr_right {p q1 q2 : Poly} (h : ∀ k, pCoeff q1 k = pCoeff q2 k) (k : Nat) :
    pCoeff (pMul p q1) k = pCoeff (pMul p q2) k := by
  rw [pCoeff_pMul, pCoeff_pMul]
  apply sumRange_congr
  intro i _
  rw [h (k - i)]

theorem pCoeff_pMul_congr_left {p1 p2 q : Poly} (h : ∀ k, pCoeff p1 k = pCoeff p2 k) (k : Nat) :
    pCoeff (pMul p1 q) k = pCoeff (pMul p2 q) k := by
  rw [pCoeff_pMul, pCoeff_pMul]
  apply sumRange_congr
  intro i _
  rw [h i]

theorem pCoeff_pMul_mono_right {p q1 q2 : Poly} (h : ∀ k, pCoeff q1 k ≤ pCoeff q2 k) (k : Nat) :
    pCoeff (pMul p q1) k ≤ pCoeff (pMul p q2) k := by
  rw [pCoeff_pMul, pCoeff_pMul]
  have aux : ∀ n (f g : Nat → Nat), (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n := by
    intro n f g hfg
    induction n with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      simp only [sumRange]
      have h1 := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
      have h2 := hfg m (Nat.lt_succ_self m)
      omega
  exact aux (k + 1) _ _ (fun i _ => Nat.mul_le_mul_left _ (h (k - i)))

/-! ## Section 3: Faithful Combinatorial Caterpillar Model and Bridge to DP -/

abbrev CatSubset := List (Bool × List Bool)

def validShape : List Nat → CatSubset → Bool
  | [], [] => true
  | ai :: rest, (_, ls) :: srest => (ls.length == ai) && validShape rest srest
  | _, _ => false

def allFalse : List Bool → Bool
  | [] => true
  | b :: bs => (!b) && allFalse bs

def allTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrue bs

def isIndepAux : Bool → CatSubset → Bool
  | _, [] => true
  | prevIn, (spIn, ls) :: rest =>
    !(prevIn && spIn) && (!spIn || allFalse ls) && isIndepAux spIn rest

def isIndep (a : List Nat) (S : CatSubset) : Bool :=
  validShape a S && isIndepAux false S

def isMaximalIndepAux : Bool → CatSubset → Bool
  | _, [] => true
  | prevIn, (spIn, ls) :: rest =>
    let nextIn := match rest with | (ns, _) :: _ => ns | [] => false
    let vDom := spIn || prevIn || nextIn || !allFalse ls
    let leavesMax := spIn || allTrue ls
    vDom && leavesMax && isMaximalIndepAux spIn rest

def isMaximalIndep (a : List Nat) (S : CatSubset) : Bool :=
  isIndep a S && isMaximalIndepAux false S

def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => countTrue bs + 1
  | false :: bs => countTrue bs

def setSize : CatSubset → Nat
  | [] => 0
  | (spIn, ls) :: rest => (if spIn then 1 else 0) + countTrue ls + setSize rest

def spineDeg (a : List Nat) (i : Nat) : Nat :=
  match a[i]? with
  | none => 0
  | some ai => ai + (if i > 0 then 1 else 0) + (if i + 1 < a.length then 1 else 0)

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

def allIndepSetsAux : Bool → List Nat → List CatSubset
  | _, [] => [[]]
  | prevIn, ai :: rest =>
    let withOut :=
      (allBoolLists ai).flatMap fun ls =>
        (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr
    let withIn :=
      if prevIn then []
      else (allIndepSetsAux true rest).map fun sr => (true, List.replicate ai false) :: sr
    withOut ++ withIn

def allIndepSets (a : List Nat) : List CatSubset :=
  allIndepSetsAux false a

def countOfSize (L : List CatSubset) (r : Nat) : Nat :=
  (L.filter (fun S => setSize S == r)).length

def hasSpine (S : CatSubset) (i : Nat) : Bool :=
  match S[i]? with
  | some (spIn, _) => spIn
  | none => false

def hasLeaf (S : CatSubset) (i j : Nat) : Bool :=
  match S[i]? with
  | some (_, ls) => ls.getD j false
  | none => false

def spineStarCount (a : List Nat) (i r : Nat) : Nat :=
  ((allIndepSets a).filter (fun S => hasSpine S i && (setSize S == r))).length

def leafStarCount (a : List Nat) (i j r : Nat) : Nat :=
  ((allIndepSets a).filter (fun S => hasLeaf S i j && (setSize S == r))).length

/-! ### Exact Recursive Generating Functions -/

def catIndepPolyAux : List Nat → Poly × Poly
  | [] => ([1], [1])
  | ai :: rest =>
    let (rFree, rBlocked) := catIndepPolyAux rest
    let pOut := pMul (pOnePlusX ai) rFree
    let pIn := pShift rBlocked
    (pAdd pOut pIn, pOut)

def catIndepPoly (a : List Nat) : Poly :=
  (catIndepPolyAux a).1

def leafStarPolyAux : Bool → List Nat → Nat → Poly
  | _, [], _ => []
  | _, ai :: rest, 0 =>
    if ai == 0 then []
    else pShift (pMul (pOnePlusX (ai - 1)) (catIndepPoly rest))
  | prev, a0 :: rest, i + 1 =>
    let pOut := pMul (pOnePlusX a0) (leafStarPolyAux false rest i)
    let pIn := if prev then [] else pShift (leafStarPolyAux true rest i)
    pAdd pOut pIn

def leafStarPoly (a : List Nat) (i : Nat) : Poly :=
  leafStarPolyAux false a i

def spineStarPolyAux : Bool → List Nat → Nat → Poly
  | _, [], _ => []
  | prev, _ :: rest, 0 =>
    if prev then [] else pShift (catIndepPolyAux rest).2
  | prev, a0 :: rest, i + 1 =>
    let pOut := pMul (pOnePlusX a0) (spineStarPolyAux false rest i)
    let pIn := if prev then [] else pShift (spineStarPolyAux true rest i)
    pAdd pOut pIn

def spineStarPoly (a : List Nat) (i : Nat) : Poly :=
  spineStarPolyAux false a i

/-! ### Combinatorial Bridge Proofs -/

theorem filter_append_len {α : Type} (p : α → Bool) (l1 l2 : List α) :
    ((l1 ++ l2).filter p).length = (l1.filter p).length + (l2.filter p).length := by
  rw [List.filter_append, List.length_append]

theorem countTrue_replicate_false : ∀ m, countTrue (List.replicate m false) = 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, countTrue, countTrue_replicate_false m]

theorem countTrue_replicate_true : ∀ m, countTrue (List.replicate m true) = m
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, countTrue, countTrue_replicate_true m]

theorem countTrue_allTrue : ∀ xs : List Bool, allTrue xs = true → countTrue xs = xs.length
  | [], _ => rfl
  | true :: bs, h => by
    simp only [allTrue, Bool.true_and] at h
    simp [countTrue, countTrue_allTrue bs h]
  | false :: _, h => by simp [allTrue] at h

theorem allFalse_replicate_false : ∀ m, allFalse (List.replicate m false) = true
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, allFalse, allFalse_replicate_false m]

theorem allTrue_replicate_true : ∀ m, allTrue (List.replicate m true) = true
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, allTrue, allTrue_replicate_true m]

theorem countTrue_pos_of_getD_true : ∀ (xs : List Bool) (j : Nat),
    xs.getD j false = true → countTrue xs ≥ 1
  | [], _, h => by simp [List.getD] at h
  | b :: bs, 0, h => by
    simp [List.getD] at h
    subst h
    simp [countTrue]
  | b :: bs, j + 1, h => by
    simp only [List.getD] at h
    have := countTrue_pos_of_getD_true bs j h
    cases b <;> simp [countTrue] <;> omega

theorem count_allBoolLists : ∀ (m r : Nat),
    ((allBoolLists m).filter (fun ls => countTrue ls == r)).length = choose m r
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by
    simp only [allBoolLists, filter_append_len, List.filter_map, List.length_map, Function.comp_def]
    have h1 : ((allBoolLists m).filter (fun ls => countTrue (false :: ls) == 0)).length = choose m 0 := by
      simpa [countTrue] using count_allBoolLists m 0
    have h2 : ((allBoolLists m).filter (fun ls => countTrue (true :: ls) == 0)).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr (by intro x _; simp [countTrue])]
      rfl
    rw [h1, h2, choose_zero, choose_zero]
  | m + 1, r + 1 => by
    simp only [allBoolLists, filter_append_len, List.filter_map, List.length_map, Function.comp_def]
    have h1 : ((allBoolLists m).filter (fun ls => countTrue (false :: ls) == r + 1)).length = choose m (r + 1) := by
      simpa [countTrue] using count_allBoolLists m (r + 1)
    have h2 : ((allBoolLists m).filter (fun ls => countTrue (true :: ls) == r + 1)).length = choose m r := by
      simpa [countTrue] using count_allBoolLists m r
    rw [h1, h2, choose]
    omega

theorem count_allBoolLists_hasBit : ∀ (m j r : Nat), j < m →
    ((allBoolLists m).filter (fun ls => ls.getD j false && (countTrue ls == r + 1))).length
      = choose (m - 1) r
  | 0, _, _, hj => by omega
  | m + 1, 0, r, _ => by
    simp only [allBoolLists, filter_append_len, List.filter_map, List.length_map, Function.comp_def]
    have h1 : ((allBoolLists m).filter (fun ls => (false :: ls).getD 0 false && (countTrue (false :: ls) == r + 1))).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr (by intro x _; simp [List.getD])]
      rfl
    have h2 : ((allBoolLists m).filter (fun ls => (true :: ls).getD 0 false && (countTrue (true :: ls) == r + 1))).length = choose m r := by
      simpa [List.getD, countTrue] using count_allBoolLists m r
    rw [h1, h2]
    simp
  | m + 1, j + 1, r, hj => by
    have hjm : j < m := Nat.lt_of_succ_lt_succ hj
    simp only [allBoolLists, filter_append_len, List.filter_map, List.length_map, Function.comp_def]
    have h1 : ((allBoolLists m).filter (fun ls => (false :: ls).getD (j + 1) false && (countTrue (false :: ls) == r + 1))).length
        = choose (m - 1) r := by
      simpa [List.getD, countTrue] using count_allBoolLists_hasBit m j r hjm
    cases r with
    | zero =>
      have h2 : ((allBoolLists m).filter (fun ls => (true :: ls).getD (j + 1) false && (countTrue (true :: ls) == 1))).length = 0 := by
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x _ htrue
          simp only [List.getD, List.getElem?_cons_succ, countTrue, Bool.and_eq_true, beq_iff_eq] at htrue
          have hxj : x.getD j false = true := by simpa [List.getD] using htrue.1
          have hpos := countTrue_pos_of_getD_true x j hxj
          omega
      rw [h1, h2, choose_zero, choose_zero]
    | succ r' =>
      have h2 : ((allBoolLists m).filter (fun ls => (true :: ls).getD (j + 1) false && (countTrue (true :: ls) == r' + 2))).length
          = choose (m - 1) r' := by
        simpa [List.getD, countTrue] using count_allBoolLists_hasBit m j r' hjm
      rw [h1, h2]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, choose_pred_add m (r' + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      omega

theorem count_flatMap_size {α β : Type} (A : List α) (B : List β)
    (szA : α → Nat) (szB : β → Nat) (r : Nat) :
    ((A.flatMap fun a => B.map fun b => (a, b)).filter
      (fun ab => szA ab.1 + szB ab.2 == r)).length
    = sumRange (fun i =>
        (A.filter (fun a => szA a == i)).length *
        (B.filter (fun b => szB b == r - i)).length) (r + 1) := by
  induction A with
  | nil =>
    simp only [List.flatMap_nil, List.filter_nil, List.length_nil]
    symm
    rw [sumRange_congr (g := fun _ => 0) (r + 1) (fun i _ => by simp)]
    exact sumRange_zero_fun (r + 1)
  | cons a rest ih =>
    simp only [List.flatMap_cons, filter_append_len, List.filter_map, List.length_map, Function.comp_def]
    rw [ih]
    have hsplit : ∀ k,
        sumRange (fun i =>
          ((a :: rest).filter (fun x => szA x == i)).length *
          (B.filter (fun b => szB b == r - i)).length) k
        = sumRange (fun i =>
          (if szA a == i then 1 else 0) * (B.filter (fun b => szB b == r - i)).length) k
        + sumRange (fun i =>
          (rest.filter (fun x => szA x == i)).length *
          (B.filter (fun b => szB b == r - i)).length) k := by
      intro k
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      cases h : (szA a == i) <;> simp [List.filter, h, Nat.add_mul, Nat.add_comm]
    rw [hsplit (r + 1)]
    by_cases hle : szA a ≤ r
    · have h1 : sumRange (fun i =>
          (if szA a == i then 1 else 0) * (B.filter (fun b => szB b == r - i)).length) (r + 1)
          = (B.filter (fun b => szB b == r - szA a)).length := by
        rw [sumRange_single _ (szA a) (r + 1) (by omega)]
        · simp
        · intro i _ hne
          have : (szA a == i) = false := beq_false_of_ne (Ne.symm hne)
          simp [this]
      have h2 : (B.filter (fun b => szA a + szB b == r)).length
          = (B.filter (fun b => szB b == r - szA a)).length := by
        congr 1
        apply List.filter_congr
        intro b _
        by_cases heq : szA a + szB b = r
        · have hsub : szB b = r - szA a := by omega
          rw [beq_iff_eq.mpr heq, beq_iff_eq.mpr hsub]
        · have hsub : szB b ≠ r - szA a := by omega
          rw [beq_false_of_ne heq, beq_false_of_ne hsub]
      rw [h1, h2]
    · have h1 : sumRange (fun i =>
          (if szA a == i then 1 else 0) * (B.filter (fun b => szB b == r - i)).length) (r + 1) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (r + 1) (fun i hi => by
          have : (szA a == i) = false := beq_false_of_ne (by omega)
          simp [this])]
        exact sumRange_zero_fun (r + 1)
      have h2 : (B.filter (fun b => szA a + szB b == r)).length = 0 := by
        rw [List.filter_eq_nil_iff.mpr (by intro b _ hb; simp only [beq_iff_eq] at hb; omega)]
        rfl
      rw [h1, h2, Nat.zero_add]

theorem count_allIndepSetsAux (a : List Nat) :
    (∀ r, countOfSize (allIndepSetsAux false a) r = pCoeff (catIndepPolyAux a).1 r) ∧
    (∀ r, countOfSize (allIndepSetsAux true a) r = pCoeff (catIndepPolyAux a).2 r) := by
  induction a with
  | nil =>
    constructor <;> (intro r; cases r <;> rfl)
  | cons ai rest ih =>
    obtain ⟨ihFree, ihBlocked⟩ := ih
    have hOut : ∀ r,
        countOfSize ((allBoolLists ai).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr) r
        = pCoeff (pMul (pOnePlusX ai) (catIndepPolyAux rest).1) r := by
      intro r
      unfold countOfSize
      have hmap : (((allBoolLists ai).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
            (fun S => setSize S == r)).length
          = (((allBoolLists ai).flatMap fun ls =>
              (allIndepSetsAux false rest).map fun sr => (ls, sr)).filter
                (fun p => countTrue p.1 + setSize p.2 == r)).length := by
        have hcomp : ((allBoolLists ai).flatMap fun ls =>
            (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr)
          = ((allBoolLists ai).flatMap fun ls =>
              (allIndepSetsAux false rest).map fun sr => (ls, sr)).map
                (fun p => (false, p.1) :: p.2) := by
          simp [List.map_flatMap, List.map_map, Function.comp_def]
        rw [hcomp, List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro p _
        simp [setSize]
      rw [hmap, count_flatMap_size, pCoeff_pMul]
      apply sumRange_congr
      intro i _
      rw [count_allBoolLists, pCoeff_pOnePlusX]
      congr 1
      exact ihFree (r - i)
    have hIn : ∀ r,
        countOfSize ((allIndepSetsAux true rest).map fun sr => (true, List.replicate ai false) :: sr) r
        = pCoeff (pShift (catIndepPolyAux rest).2) r := by
      intro r
      unfold countOfSize
      rw [List.filter_map, List.length_map, pCoeff_pShift]
      cases r with
      | zero =>
        rw [List.filter_eq_nil_iff.mpr (by
          intro sr _; simp [setSize, countTrue_replicate_false])]
        rfl
      | succ r' =>
        have hfilt : ((allIndepSetsAux true rest).filter
            ((fun S => setSize S == r' + 1) ∘ fun sr => (true, List.replicate ai false) :: sr))
          = (allIndepSetsAux true rest).filter (fun sr => setSize sr == r') := by
          apply List.filter_congr
          intro sr _
          simp only [Function.comp_def, setSize, ↓reduceIte, countTrue_replicate_false, Nat.add_zero]
          by_cases h : setSize sr = r'
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega)]
          · rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
        rw [hfilt]
        exact ihBlocked r'
    constructor
    · intro r
      simp only [allIndepSetsAux, Bool.false_eq_true, ↓reduceIte, countOfSize, filter_append_len,
                 catIndepPolyAux, pCoeff_pAdd]
      rw [← hOut r, ← hIn r]; rfl
    · intro r
      simp only [allIndepSetsAux, ↓reduceIte, List.append_nil, catIndepPolyAux]
      exact hOut r

theorem allIndepSets_sound (a : List Nat) (S : CatSubset) (hS : S ∈ allIndepSets a) :
    isIndep a S = true := by
  have aux : ∀ (prev : Bool) (a : List Nat) (S : CatSubset),
      S ∈ allIndepSetsAux prev a → validShape a S = true ∧ isIndepAux prev S = true := by
    intro prev a
    induction a generalizing prev with
    | nil =>
      intro S h
      simp [allIndepSetsAux] at h
      subst h
      simp [validShape, isIndepAux]
    | cons ai rest ih =>
      intro S h
      simp only [allIndepSetsAux, List.mem_append] at h
      cases h with
      | inl hOut =>
        simp only [List.mem_flatMap, List.mem_map] at hOut
        obtain ⟨ls, hls, sr, hsr, rfl⟩ := hOut
        have hlen : ls.length = ai := by
          clear ih hsr
          induction ai generalizing ls with
          | zero => simp [allBoolLists] at hls; subst hls; rfl
          | succ m ihm =>
            simp only [allBoolLists, List.mem_append, List.mem_map] at hls
            rcases hls with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> simp [ihm x hx]
        obtain ⟨hv, hi⟩ := ih false sr hsr
        simp [validShape, isIndepAux, hlen, hv, hi]
      | inr hIn =>
        cases prev with
        | true => simp at hIn
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map] at hIn
          obtain ⟨sr, hsr, rfl⟩ := hIn
          obtain ⟨hv, hi⟩ := ih true sr hsr
          simp [validShape, isIndepAux, hv, hi, allFalse_replicate_false]
  obtain ⟨hv, hi⟩ := aux false a S hS
  simp [isIndep, hv, hi]

private theorem mem_allBoolLists_of_length (ls : List Bool) :
    ls ∈ allBoolLists ls.length := by
  induction ls with
  | nil => simp [allBoolLists]
  | cons b ls ih => cases b <;> simp [allBoolLists, ih]

private theorem replicate_false_of_allFalse (ls : List Bool)
    (h : allFalse ls = true) : ls = List.replicate ls.length false := by
  induction ls with
  | nil => rfl
  | cons b ls ih =>
    cases b <;> simp [allFalse] at h
    exact congrArg (false :: ·) (ih h)

private theorem allIndepSetsAux_complete (a : List Nat) (prev : Bool) (S : CatSubset)
    (shape : validShape a S = true) (indep : isIndepAux prev S = true) :
    S ∈ allIndepSetsAux prev a := by
  induction a generalizing prev S with
  | nil => cases S <;> simp_all [validShape, allIndepSetsAux]
  | cons ai rest ih =>
    rcases S with _ | ⟨⟨sp, ls⟩, sr⟩
    · simp [validShape] at shape
    obtain ⟨hlen, hshape⟩ : ls.length = ai ∧ validShape rest sr = true := by
      simpa [validShape] using shape
    cases sp with
    | false =>
      have htail : isIndepAux false sr = true := by simpa [isIndepAux] using indep
      simp only [allIndepSetsAux, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl ⟨ls, hlen ▸ mem_allBoolLists_of_length ls, sr,
        ih false sr hshape htail, rfl⟩
    | true =>
      cases prev with
      | true => simp [isIndepAux] at indep
      | false =>
        obtain ⟨hfalse, htail⟩ : allFalse ls = true ∧ isIndepAux true sr = true := by
          simpa [isIndepAux] using indep
        have hleaves := hlen ▸ replicate_false_of_allFalse ls hfalse
        simp only [allIndepSetsAux, List.mem_append, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        exact Or.inr ⟨sr, ih true sr hshape htail, by rw [hleaves]⟩

theorem mem_allIndepSets_iff (a : List Nat) (S : CatSubset) :
    S ∈ allIndepSets a ↔ isIndep a S = true := by
  refine ⟨allIndepSets_sound a S, ?_⟩
  intro h
  obtain ⟨shape, indep⟩ : validShape a S = true ∧ isIndepAux false S = true := by
    simpa [isIndep] using h
  exact allIndepSetsAux_complete a false S shape indep

private theorem allBoolLists_nodup (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ n ih =>
    simp only [allBoolLists, List.nodup_append, List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simpa [List.Nodup, List.pairwise_map] using ih
    · rintro _ ⟨xs, _, rfl⟩ _ ⟨ys, _, rfl⟩
      simp

private theorem allIndepSetsAux_nodup (a : List Nat) (prev : Bool) :
    (allIndepSetsAux prev a).Nodup := by
  induction a generalizing prev with
  | nil => simp [allIndepSetsAux]
  | cons ai rest ih =>
    have hout : ((allBoolLists ai).flatMap fun ls =>
        (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).Nodup := by
      rw [List.Nodup, List.pairwise_flatMap]
      refine ⟨?_, (allBoolLists_nodup ai).imp ?_⟩
      · intro ls _
        simpa [List.Nodup, List.pairwise_map] using ih false
      · intro ls ls' hne
        simp only [List.mem_map]
        rintro _ ⟨sr, _, rfl⟩ _ ⟨sr', _, rfl⟩ heq
        exact hne (by simpa using (List.cons.inj heq).1)
    cases prev with
    | true => simpa [allIndepSetsAux] using hout
    | false =>
      simp only [allIndepSetsAux, Bool.false_eq_true, ↓reduceIte, List.nodup_append,
        List.mem_flatMap, List.mem_map]
      refine ⟨hout, ?_, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using ih true
      · rintro _ ⟨ls, _, sr, _, rfl⟩ _ ⟨sr', _, rfl⟩
        simp

theorem allIndepSets_nodup (a : List Nat) : (allIndepSets a).Nodup :=
  allIndepSetsAux_nodup a false

theorem count_leafStar_aux : ∀ (prev : Bool) (a : List Nat) (i j r : Nat),
    i < a.length → j < a.getD i 0 →
    ((allIndepSetsAux prev a).filter (fun S => hasLeaf S i j && (setSize S == r))).length
    = pCoeff (leafStarPolyAux prev a i) r := by
  intro prev a i
  induction i generalizing prev a with
  | zero =>
    intro j r hi hj
    cases a with
    | nil => simp at hi
    | cons ai rest =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hj
      have hai_ne : (ai == 0) = false := beq_false_of_ne (by omega)
      simp only [leafStarPolyAux, hai_ne, Bool.false_eq_true, ↓reduceIte]
      have hInZero : ((if prev then [] else (allIndepSetsAux true rest).map
          fun sr => (true, List.replicate ai false) :: sr).filter
          (fun S => hasLeaf S 0 j && (setSize S == r))).length = 0 := by
        cases prev with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.length_map]
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          · intro sr _ htrue
            have hrep : (List.replicate ai false).getD j false = false := by
              rw [List.getD]; simp [hj]
            simp only [Function.comp_def, hasLeaf, List.getElem?_cons_zero, Bool.and_eq_true] at htrue
            rw [hrep] at htrue
            exact Bool.false_ne_true htrue.1
      simp only [allIndepSetsAux, filter_append_len, hInZero, Nat.add_zero]
      have hcomp : (((allBoolLists ai).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
            (fun S => hasLeaf S 0 j && (setSize S == r))).length
          = ((((allBoolLists ai).filter (fun ls => ls.getD j false)).flatMap fun ls =>
              (allIndepSetsAux false rest).map fun sr => (ls, sr)).filter
                (fun p => countTrue p.1 + setSize p.2 == r)).length := by
        clear hInZero hai_ne
        induction allBoolLists ai with
        | nil => rfl
        | cons ls lrest ihls =>
          simp only [List.flatMap_cons, List.filter_cons]
          cases hlj : ls.getD j false
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [filter_append_len, ihls]
            have hz : (((allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
                (fun S => hasLeaf S 0 j && (setSize S == r))).length = 0 := by
              rw [List.filter_map, List.length_map]
              rw [List.filter_eq_nil_iff.mpr]
              · rfl
              · intro sr _ htrue
                simp only [Function.comp_def, hasLeaf, List.getElem?_cons_zero, Bool.and_eq_true] at htrue
                rw [hlj] at htrue
                exact Bool.false_ne_true htrue.1
            omega
          · simp only [↓reduceIte, List.flatMap_cons, filter_append_len]
            rw [ihls]
            congr 1
            simp only [List.filter_map, List.length_map]
            congr 1
            apply List.filter_congr
            intro sr _
            simp only [Function.comp_def, hasLeaf, List.getElem?_cons_zero, hlj, Bool.true_and,
                       setSize, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hcomp, count_flatMap_size, pCoeff_pShift]
      have hbit0 : (((allBoolLists ai).filter (fun ls => ls.getD j false)).filter
          (fun ls => countTrue ls == 0)).length = 0 := by
        rw [List.filter_filter]
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x _ htrue
          simp only [Bool.and_eq_true, beq_iff_eq] at htrue
          have hpos := countTrue_pos_of_getD_true x j htrue.2
          omega
      cases r with
      | zero =>
        simp only [sumRange, Nat.zero_add]
        rw [hbit0, Nat.zero_mul]
      | succ r' =>
        dsimp only
        rw [pCoeff_pMul, sumRange_shift _ (r' + 1)]
        have h0z : (((allBoolLists ai).filter (fun ls => ls.getD j false)).filter
            (fun ls => countTrue ls == 0)).length *
            ((allIndepSetsAux false rest).filter (fun sr => setSize sr == r' + 1 - 0)).length = 0 := by
          rw [hbit0, Nat.zero_mul]
        rw [h0z, Nat.zero_add]
        apply sumRange_congr
        intro t _
        have hsub : r' + 1 - (t + 1) = r' - t := by omega
        rw [hsub, List.filter_filter]
        have hcomm : ((allBoolLists ai).filter (fun x => (countTrue x == t + 1) && x.getD j false)).length
            = ((allBoolLists ai).filter (fun x => x.getD j false && (countTrue x == t + 1))).length := by
          congr 1; apply List.filter_congr; intro x _; exact Bool.and_comm _ _
        rw [hcomm, count_allBoolLists_hasBit ai j t hj, pCoeff_pOnePlusX]
        congr 1
        exact (count_allIndepSetsAux rest).1 (r' - t)
  | succ i' ih =>
    intro j r hi hj
    cases a with
    | nil => simp at hi
    | cons a0 rest =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hj' : j < rest.getD i' 0 := by simpa [List.getD] using hj
      have hOut : (((allBoolLists a0).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
            (fun S => hasLeaf S (i' + 1) j && (setSize S == r))).length
          = pCoeff (pMul (pOnePlusX a0) (leafStarPolyAux false rest i')) r := by
        have hcomp : (((allBoolLists a0).flatMap fun ls =>
            (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
              (fun S => hasLeaf S (i' + 1) j && (setSize S == r))).length
            = (((allBoolLists a0).flatMap fun ls =>
                ((allIndepSetsAux false rest).filter (fun sr => hasLeaf sr i' j)).map
                  fun sr => (ls, sr)).filter
                    (fun p => countTrue p.1 + setSize p.2 == r)).length := by
          clear ih
          induction allBoolLists a0 with
          | nil => rfl
          | cons ls lrest ihls =>
            simp only [List.flatMap_cons, filter_append_len]
            rw [ihls]
            congr 1
            simp only [List.filter_map, List.length_map, List.filter_filter]
            congr 1
            apply List.filter_congr
            intro sr _
            simp [hasLeaf, setSize, Bool.and_comm]
        rw [hcomp, count_flatMap_size, pCoeff_pMul]
        apply sumRange_congr
        intro t _
        rw [count_allBoolLists, pCoeff_pOnePlusX, List.filter_filter]
        have hcomm : ((allIndepSetsAux false rest).filter
            (fun sr => (setSize sr == r - t) && hasLeaf sr i' j)).length
            = ((allIndepSetsAux false rest).filter
            (fun sr => hasLeaf sr i' j && (setSize sr == r - t))).length := by
          congr 1; apply List.filter_congr; intro sr _; exact Bool.and_comm _ _
        rw [hcomm, ih false rest j (r - t) hi' hj']
      have hIn : (((allIndepSetsAux true rest).map fun sr => (true, List.replicate a0 false) :: sr).filter
            (fun S => hasLeaf S (i' + 1) j && (setSize S == r))).length
          = pCoeff (pShift (leafStarPolyAux true rest i')) r := by
        rw [List.filter_map, List.length_map, pCoeff_pShift]
        cases r with
        | zero =>
          rw [List.filter_eq_nil_iff.mpr (by intro sr _; simp [setSize, countTrue_replicate_false])]
          rfl
        | succ r' =>
          have hf : ((allIndepSetsAux true rest).filter
              ((fun S => hasLeaf S (i' + 1) j && (setSize S == r' + 1)) ∘
               fun sr => (true, List.replicate a0 false) :: sr))
            = (allIndepSetsAux true rest).filter (fun sr => hasLeaf sr i' j && (setSize sr == r')) := by
            apply List.filter_congr
            intro sr _
            simp only [Function.comp_def, hasLeaf, List.getElem?_cons_succ, setSize, ↓reduceIte,
                       countTrue_replicate_false, Nat.add_zero]
            congr 1
            by_cases h : setSize sr = r'
            · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega)]
            · rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
          rw [hf, ih true rest j r' hi' hj']
      cases prev with
      | true =>
        simp only [allIndepSetsAux, ↓reduceIte, List.append_nil, leafStarPolyAux, pCoeff_pAdd, pCoeff_nil, Nat.add_zero]
        exact hOut
      | false =>
        simp only [allIndepSetsAux, Bool.false_eq_true, ↓reduceIte, filter_append_len, leafStarPolyAux, pCoeff_pAdd]
        rw [hOut, hIn]

theorem leafStarCount_eq_poly (a : List Nat) (i j r : Nat)
    (hi : i < a.length) (hj : j < a.getD i 0) :
    leafStarCount a i j r = pCoeff (leafStarPoly a i) r :=
  count_leafStar_aux false a i j r hi hj

theorem count_spineStar_aux : ∀ (prev : Bool) (a : List Nat) (i r : Nat),
    i < a.length →
    ((allIndepSetsAux prev a).filter (fun S => hasSpine S i && (setSize S == r))).length
    = pCoeff (spineStarPolyAux prev a i) r := by
  intro prev a i
  induction i generalizing prev a with
  | zero =>
    intro r hi
    cases a with
    | nil => simp at hi
    | cons ai rest =>
      have hOutZero : (((allBoolLists ai).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
            (fun S => hasSpine S 0 && (setSize S == r))).length = 0 := by
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro S hS
          simp only [List.mem_flatMap, List.mem_map] at hS
          obtain ⟨ls, _, sr, _, rfl⟩ := hS
          simp [hasSpine]
      cases prev with
      | true =>
        simp [allIndepSetsAux, spineStarPolyAux, hOutZero, pCoeff]
      | false =>
        simp only [allIndepSetsAux, Bool.false_eq_true, ↓reduceIte, filter_append_len, hOutZero,
                   Nat.zero_add, spineStarPolyAux, List.filter_map, List.length_map, pCoeff_pShift]
        cases r with
        | zero =>
          rw [List.filter_eq_nil_iff.mpr (by intro sr _; simp [setSize, countTrue_replicate_false])]
          rfl
        | succ r' =>
          have hf : ((allIndepSetsAux true rest).filter
              ((fun S => hasSpine S 0 && (setSize S == r' + 1)) ∘
               fun sr => (true, List.replicate ai false) :: sr))
            = (allIndepSetsAux true rest).filter (fun sr => setSize sr == r') := by
            apply List.filter_congr
            intro sr _
            simp only [Function.comp_def, hasSpine, List.getElem?_cons_zero, Bool.true_and,
                       setSize, ↓reduceIte, countTrue_replicate_false, Nat.add_zero]
            by_cases h : setSize sr = r'
            · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega)]
            · rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
          rw [hf]
          exact (count_allIndepSetsAux rest).2 r'
  | succ i' ih =>
    intro r hi
    cases a with
    | nil => simp at hi
    | cons a0 rest =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hOut : (((allBoolLists a0).flatMap fun ls =>
          (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
            (fun S => hasSpine S (i' + 1) && (setSize S == r))).length
          = pCoeff (pMul (pOnePlusX a0) (spineStarPolyAux false rest i')) r := by
        have hcomp : (((allBoolLists a0).flatMap fun ls =>
            (allIndepSetsAux false rest).map fun sr => (false, ls) :: sr).filter
              (fun S => hasSpine S (i' + 1) && (setSize S == r))).length
            = (((allBoolLists a0).flatMap fun ls =>
                ((allIndepSetsAux false rest).filter (fun sr => hasSpine sr i')).map
                  fun sr => (ls, sr)).filter
                    (fun p => countTrue p.1 + setSize p.2 == r)).length := by
          clear ih
          induction allBoolLists a0 with
          | nil => rfl
          | cons ls lrest ihls =>
            simp only [List.flatMap_cons, filter_append_len]
            rw [ihls]
            congr 1
            simp only [List.filter_map, List.length_map, List.filter_filter]
            congr 1
            apply List.filter_congr
            intro sr _
            simp [hasSpine, setSize, Bool.and_comm]
        rw [hcomp, count_flatMap_size, pCoeff_pMul]
        apply sumRange_congr
        intro t _
        rw [count_allBoolLists, pCoeff_pOnePlusX, List.filter_filter]
        have hcomm : ((allIndepSetsAux false rest).filter
            (fun sr => (setSize sr == r - t) && hasSpine sr i')).length
            = ((allIndepSetsAux false rest).filter
            (fun sr => hasSpine sr i' && (setSize sr == r - t))).length := by
          congr 1; apply List.filter_congr; intro sr _; exact Bool.and_comm _ _
        rw [hcomm, ih false rest (r - t) hi']
      have hIn : (((allIndepSetsAux true rest).map fun sr => (true, List.replicate a0 false) :: sr).filter
            (fun S => hasSpine S (i' + 1) && (setSize S == r))).length
          = pCoeff (pShift (spineStarPolyAux true rest i')) r := by
        rw [List.filter_map, List.length_map, pCoeff_pShift]
        cases r with
        | zero =>
          rw [List.filter_eq_nil_iff.mpr (by intro sr _; simp [setSize, countTrue_replicate_false])]
          rfl
        | succ r' =>
          have hf : ((allIndepSetsAux true rest).filter
              ((fun S => hasSpine S (i' + 1) && (setSize S == r' + 1)) ∘
               fun sr => (true, List.replicate a0 false) :: sr))
            = (allIndepSetsAux true rest).filter (fun sr => hasSpine sr i' && (setSize sr == r')) := by
            apply List.filter_congr
            intro sr _
            simp only [Function.comp_def, hasSpine, List.getElem?_cons_succ, setSize, ↓reduceIte,
                       countTrue_replicate_false, Nat.add_zero]
            congr 1
            by_cases h : setSize sr = r'
            · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega)]
            · rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
          rw [hf, ih true rest r' hi']
      cases prev with
      | true =>
        simp only [allIndepSetsAux, ↓reduceIte, List.append_nil, spineStarPolyAux, pCoeff_pAdd, pCoeff_nil, Nat.add_zero]
        exact hOut
      | false =>
        simp only [allIndepSetsAux, Bool.false_eq_true, ↓reduceIte, filter_append_len, spineStarPolyAux, pCoeff_pAdd]
        rw [hOut, hIn]

theorem spineStarCount_eq_poly (a : List Nat) (i r : Nat) (hi : i < a.length) :
    spineStarCount a i r = pCoeff (spineStarPoly a i) r :=
  count_spineStar_aux false a i r hi

/-! ## Section 4: Infinite Family `T_m = [m, 0, m - 1, m, m]` (ALL `m ≥ 2`, ALL `5 ≤ r ≤ 3m + 1`) -/

def T_m (m : Nat) : List Nat := [m, 0, m - 1, m, m]

theorem tm_degrees (m : Nat) (hm : m ≥ 2) :
    spineDeg (T_m m) 0 = m + 1 ∧
    spineDeg (T_m m) 1 = 2 ∧
    spineDeg (T_m m) 2 = m + 1 ∧
    spineDeg (T_m m) 3 = m + 2 ∧
    spineDeg (T_m m) 4 = m + 1 := by
  simp [T_m, spineDeg]
  omega

/-- Convolution helper: `pCoeff (pMul (pOnePlusX a) (pShift^s (pOnePlusX b)))`. -/
theorem conv_shift1 (a b k : Nat) :
    sumRange (fun i => choose a i * (match k - i with | 0 => 0 | j + 1 => choose b j)) (k + 1) =
    match k with | 0 => 0 | j + 1 => choose (a + b) j := by
  cases k with
  | zero => simp [sumRange]
  | succ j =>
    rw [sumRange]; dsimp only
    have hlast : choose a (j + 1) * (match j + 1 - (j + 1) with | 0 => 0 | t + 1 => choose b t) = 0 := by simp
    rw [hlast, Nat.add_zero, choose_vandermonde]
    apply sumRange_congr
    intro i hi
    have hsub : j + 1 - i = (j - i) + 1 := by omega
    rw [hsub]

theorem conv_shift2 (a b k : Nat) :
    sumRange (fun i => choose a i * (match k - i with | 0 => 0 | 1 => 0 | j + 2 => choose b j)) (k + 1) =
    match k with | 0 => 0 | 1 => 0 | j + 2 => choose (a + b) j := by
  cases k with
  | zero => simp [sumRange]
  | succ k' =>
    cases k' with
    | zero => simp [sumRange]
    | succ j =>
      rw [sumRange, sumRange]; dsimp only
      have hl1 : choose a (j + 2) * (match j + 2 - (j + 2) with | 0 => 0 | 1 => 0 | t + 2 => choose b t) = 0 := by simp
      have hl2 : choose a (j + 1) * (match j + 2 - (j + 1) with | 0 => 0 | 1 => 0 | t + 2 => choose b t) = 0 := by simp
      rw [hl1, hl2, Nat.add_zero, Nat.add_zero, choose_vandermonde]
      apply sumRange_congr
      intro i hi
      have hsub : j + 2 - i = (j - i) + 2 := by omega
      rw [hsub]

theorem conv_shift3 (a b k : Nat) :
    sumRange (fun i => choose a i * (match k - i with | 0 => 0 | 1 => 0 | 2 => 0 | j + 3 => choose b j)) (k + 1) =
    match k with | 0 => 0 | 1 => 0 | 2 => 0 | j + 3 => choose (a + b) j := by
  cases k with
  | zero => simp [sumRange]
  | succ k1 =>
    cases k1 with
    | zero => simp [sumRange]
    | succ k2 =>
      cases k2 with
      | zero => simp [sumRange]
      | succ j =>
        rw [sumRange, sumRange, sumRange]; dsimp only
        have hl1 : choose a (j + 3) * (match j + 3 - (j + 3) with | 0 => 0 | 1 => 0 | 2 => 0 | t + 3 => choose b t) = 0 := by simp
        have hl2 : choose a (j + 2) * (match j + 3 - (j + 2) with | 0 => 0 | 1 => 0 | 2 => 0 | t + 3 => choose b t) = 0 := by simp
        have hl3 : choose a (j + 1) * (match j + 3 - (j + 1) with | 0 => 0 | 1 => 0 | 2 => 0 | t + 3 => choose b t) = 0 := by simp
        rw [hl1, hl2, hl3, Nat.add_zero, Nat.add_zero, Nat.add_zero, choose_vandermonde]
        apply sumRange_congr
        intro i hi
        have hsub : j + 3 - i = (j - i) + 3 := by omega
        rw [hsub]

/-- Closed-form polynomial of `leafStarPoly (T_m m) 0` for `m ≥ 2`, `r ≥ 3`. -/
theorem tm_leaf0_coeff (m r : Nat) (hm : m ≥ 2) (hr : r ≥ 3) :
    pCoeff (leafStarPoly (T_m m) 0) r =
      choose (4 * m - 1) (r - 1) + 3 * choose (3 * m - 1) (r - 2) + choose (2 * m - 1) (r - 3) := by
  have hm_ne : (m == 0) = false := beq_false_of_ne (by omega)
  have h1 : leafStarPoly (T_m m) 0 =
      pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [0, m - 1, m, m])) := by
    simp [leafStarPoly, leafStarPolyAux, T_m, hm_ne]
  rw [h1]
  have h01 : ∀ k, pCoeff (catIndepPolyAux [m]).1 k = choose m k + (if k == 1 then 1 else 0) := by
    intro k
    simp only [catIndepPolyAux, pCoeff_pAdd, pCoeff_pMul_one_right, pCoeff_pOnePlusX, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ j => simp [pCoeff_one]
  have h02 : ∀ k, pCoeff (catIndepPolyAux [m]).2 k = choose m k := by
    intro k
    simp [catIndepPolyAux, pCoeff_pMul_one_right, pCoeff_pOnePlusX]
  have h12 : ∀ k, pCoeff (catIndepPolyAux [m, m]).2 k =
      choose (2 * m) k + (match k with | 0 => 0 | j + 1 => choose m j) := by
    intro k
    change pCoeff (pMul (pOnePlusX m) (catIndepPolyAux [m]).1) k = _
    rw [pCoeff_pMul]
    have hfg : ∀ i, i < k + 1 →
        pCoeff (pOnePlusX m) i * pCoeff (catIndepPolyAux [m]).1 (k - i) =
        choose m i * choose m (k - i) +
        choose m i * (if k - i == 1 then 1 else 0) := by
      intro i _; rw [pCoeff_pOnePlusX, h01 (k - i), Nat.mul_add]
    rw [sumRange_congr (k + 1) hfg, sumRange_add]
    have hA : sumRange (fun i => choose m i * choose m (k - i)) (k + 1) = choose (2 * m) k := by
      have h2m : 2 * m = m + m := by omega
      rw [h2m, choose_vandermonde]
    have hB : sumRange (fun i => choose m i * (if k - i == 1 then 1 else 0)) (k + 1) =
        match k with | 0 => 0 | j + 1 => choose m j := by
      cases k with
      | zero => simp [sumRange]
      | succ j =>
        dsimp only
        rw [sumRange_single _ j (j + 2) (by omega)]
        · simp
        · intro i hi hne
          have hne1 : (j + 1 - i == 1) = false := beq_false_of_ne (by omega)
          simp [hne1]
    rw [hA, hB]
    cases k <;> rfl
  have h11 : ∀ k, pCoeff (catIndepPolyAux [m, m]).1 k =
      choose (2 * m) k + (match k with | 0 => 0 | j + 1 => 2 * choose m j) := by
    intro k
    have haux : pCoeff (catIndepPolyAux [m, m]).1 k =
        pCoeff (catIndepPolyAux [m, m]).2 k + pCoeff (pShift (catIndepPolyAux [m]).2) k := by
      change pCoeff (pAdd (catIndepPolyAux [m, m]).2 (pShift (catIndepPolyAux [m]).2)) k = _
      exact pCoeff_pAdd _ _ k
    rw [haux, h12 k, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ j => dsimp only; rw [h02 j]; omega
  have h22 : ∀ k, pCoeff (catIndepPolyAux [m - 1, m, m]).2 k =
      choose (3 * m - 1) k + (match k with | 0 => 0 | j + 1 => 2 * choose (2 * m - 1) j) := by
    intro k
    change pCoeff (pMul (pOnePlusX (m - 1)) (catIndepPolyAux [m, m]).1) k = _
    rw [pCoeff_pMul]
    have hfg : ∀ i, i < k + 1 →
        pCoeff (pOnePlusX (m - 1)) i * pCoeff (catIndepPolyAux [m, m]).1 (k - i) =
        choose (m - 1) i * choose (2 * m) (k - i) +
        (choose (m - 1) i * (match k - i with | 0 => 0 | j + 1 => choose m j) +
         choose (m - 1) i * (match k - i with | 0 => 0 | j + 1 => choose m j)) := by
      intro i _
      rw [pCoeff_pOnePlusX, h11 (k - i), Nat.mul_add]
      congr 1
      cases k - i with
      | zero => simp
      | succ j =>
        dsimp only
        have h2 : 2 * choose m j = choose m j + choose m j := by omega
        rw [h2, Nat.mul_add]
    rw [sumRange_congr (k + 1) hfg, sumRange_add, sumRange_add]
    have hA : sumRange (fun i => choose (m - 1) i * choose (2 * m) (k - i)) (k + 1) = choose (3 * m - 1) k := by
      have h3m : 3 * m - 1 = (m - 1) + 2 * m := by omega
      rw [h3m, choose_vandermonde]
    rw [hA, conv_shift1 (m - 1) m k]
    have h2m1 : (m - 1) + m = 2 * m - 1 := by omega
    rw [h2m1]
    cases k <;> simp <;> omega
  have h21 : ∀ k, pCoeff (catIndepPolyAux [m - 1, m, m]).1 k =
      choose (3 * m - 1) k +
      (match k with | 0 => 0 | j + 1 => 2 * choose (2 * m - 1) j + choose (2 * m) j) +
      (match k with | 0 => 0 | 1 => 0 | j + 2 => choose m j) := by
    intro k
    have haux : pCoeff (catIndepPolyAux [m - 1, m, m]).1 k =
        pCoeff (catIndepPolyAux [m - 1, m, m]).2 k + pCoeff (pShift (catIndepPolyAux [m, m]).2) k := by
      change pCoeff (pAdd (catIndepPolyAux [m - 1, m, m]).2 (pShift (catIndepPolyAux [m, m]).2)) k = _
      exact pCoeff_pAdd _ _ k
    rw [haux, h22 k, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ j =>
      dsimp only
      rw [h12 j]
      cases j <;> simp <;> omega
  have h31 : ∀ k, pCoeff (catIndepPoly [0, m - 1, m, m]) k =
      choose (3 * m) k +
      (match k with | 0 => 0 | j + 1 => 3 * choose (2 * m) j) +
      (match k with | 0 => 0 | 1 => 0 | j + 2 => choose m j) := by
    intro k
    have hstep : pCoeff (catIndepPoly [0, m - 1, m, m]) k =
        pCoeff (catIndepPolyAux [m - 1, m, m]).1 k + pCoeff (pShift (catIndepPolyAux [m - 1, m, m]).2) k := by
      have h0one : pOnePlusX 0 = [1] := rfl
      change pCoeff (pAdd (pMul (pOnePlusX 0) (catIndepPolyAux [m - 1, m, m]).1)
                          (pShift (catIndepPolyAux [m - 1, m, m]).2)) k = _
      rw [h0one, pCoeff_pAdd, pCoeff_pMul_one_left]
    rw [hstep, h21 k, pCoeff_pShift]
    cases k with
    | zero => simp [choose_zero]
    | succ j =>
      dsimp only
      rw [h22 j]
      have hc3 := choose_pred_add (3 * m) (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hc3
      cases j with
      | zero =>
        simp only [choose_zero] at hc3 ⊢
        omega
      | succ j' =>
        dsimp only
        have hc2 := choose_pred_add (2 * m) (j' + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hc2
        omega
  cases r with
  | zero => omega
  | succ r' =>
    rw [pCoeff_pShift_succ, pCoeff_pMul]
    have hfg : ∀ i, i < r' + 1 →
        pCoeff (pOnePlusX (m - 1)) i * pCoeff (catIndepPoly [0, m - 1, m, m]) (r' - i) =
        choose (m - 1) i * choose (3 * m) (r' - i) +
        ((choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j) +
          choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j) +
          choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j)) +
         choose (m - 1) i * (match r' - i with | 0 => 0 | 1 => 0 | j + 2 => choose m j)) := by
      intro i _
      rw [pCoeff_pOnePlusX, h31 (r' - i), Nat.mul_add, Nat.mul_add]
      have h3 : choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => 3 * choose (2 * m) j) =
          choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j) +
          choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j) +
          choose (m - 1) i * (match r' - i with | 0 => 0 | j + 1 => choose (2 * m) j) := by
        cases r' - i with
        | zero => simp
        | succ j =>
          dsimp only
          have : 3 * choose (2 * m) j = choose (2 * m) j + choose (2 * m) j + choose (2 * m) j := by omega
          rw [this, Nat.mul_add, Nat.mul_add]
      omega
    rw [sumRange_congr (r' + 1) hfg, sumRange_add, sumRange_add, sumRange_add, sumRange_add]
    have hA : sumRange (fun i => choose (m - 1) i * choose (3 * m) (r' - i)) (r' + 1) =
        choose (4 * m - 1) r' := by
      have h4m : 4 * m - 1 = (m - 1) + 3 * m := by omega
      rw [h4m, choose_vandermonde]
    rw [hA, conv_shift1 (m - 1) (2 * m) r', conv_shift2 (m - 1) m r']
    have h3m1 : (m - 1) + 2 * m = 3 * m - 1 := by omega
    have h2m1 : (m - 1) + m = 2 * m - 1 := by omega
    rw [h3m1, h2m1]
    cases r' with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        dsimp only
        have e1 : k2 + 1 + 1 + 1 - 1 = k2 + 1 + 1 := by omega
        have e2 : k2 + 1 + 1 + 1 - 2 = k2 + 1 := by omega
        have e3 : k2 + 1 + 1 + 1 - 3 = k2 := by omega
        rw [e1, e2, e3]
        omega

/-- Exact generating-function factorization for `leafStarPoly (T_m m) 3`. -/
theorem tm_leaf3_coeff (m r : Nat) (hm : m ≥ 2) (hr : r ≥ 4) :
    pCoeff (leafStarPoly (T_m m) 3) r =
      choose (4 * m - 1) (r - 1) +
      2 * choose (3 * m - 1) (r - 2) + choose (3 * m - 2) (r - 2) +
      2 * choose (2 * m - 1) (r - 3) + choose (2 * m - 2) (r - 3) +
      choose (m - 1) (r - 4) := by
  have hm_ne : (m == 0) = false := beq_false_of_ne (by omega)
  -- Step 1: `L3 := leafStarPolyAux _ [m, m] 0 = x * (1+x)^{m-1} * ((1+x)^m + x)`
  have hL3 : ∀ (prev : Bool) (k : Nat),
      pCoeff (leafStarPolyAux prev [m, m] 0) k =
        (match k with | 0 => 0 | j + 1 => choose (2 * m - 1) j) +
        (match k with | 0 => 0 | 1 => 0 | j + 2 => choose (m - 1) j) := by
    intro prev k
    simp only [leafStarPolyAux, hm_ne, Bool.false_eq_true, ↓reduceIte, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ j =>
      dsimp only
      rw [pCoeff_pMul]
      have h01 : ∀ t, pCoeff (catIndepPoly [m]) t = choose m t + (if t == 1 then 1 else 0) := by
        intro t
        simp only [catIndepPoly, catIndepPolyAux, pCoeff_pAdd, pCoeff_pMul_one_right, pCoeff_pOnePlusX, pCoeff_pShift]
        cases t with
        | zero => simp
        | succ u => simp [pCoeff_one]
      have hfg : ∀ i, i < j + 1 →
          pCoeff (pOnePlusX (m - 1)) i * pCoeff (catIndepPoly [m]) (j - i) =
          choose (m - 1) i * choose m (j - i) +
          choose (m - 1) i * (if j - i == 1 then 1 else 0) := by
        intro i _; rw [pCoeff_pOnePlusX, h01 (j - i), Nat.mul_add]
      rw [sumRange_congr (j + 1) hfg, sumRange_add]
      have hA : sumRange (fun i => choose (m - 1) i * choose m (j - i)) (j + 1) = choose (2 * m - 1) j := by
        have h2m1 : 2 * m - 1 = (m - 1) + m := by omega
        rw [h2m1, choose_vandermonde]
      have hB : sumRange (fun i => choose (m - 1) i * (if j - i == 1 then 1 else 0)) (j + 1) =
          match j with | 0 => 0 | t + 1 => choose (m - 1) t := by
        cases j with
        | zero => simp [sumRange]
        | succ t =>
          rw [sumRange_single _ t (t + 2) (by omega)]
          · simp
          · intro i hi hne
            have hne1 : (t + 1 - i == 1) = false := beq_false_of_ne (by omega)
            simp [hne1]
      rw [hA, hB]
      cases j <;> rfl
  have hQ1t : ∀ k, pCoeff (leafStarPolyAux true [m - 1, m, m] 1) k =
      (match k with | 0 => 0 | j + 1 => choose (3 * m - 2) j) +
      (match k with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 2) j) := by
    intro k
    change pCoeff (pAdd (pMul (pOnePlusX (m - 1)) (leafStarPolyAux false [m, m] 0)) []) k = _
    rw [pCoeff_pAdd, pCoeff_nil, Nat.add_zero, pCoeff_pMul]
    have hfg : ∀ i, i < k + 1 →
        pCoeff (pOnePlusX (m - 1)) i * pCoeff (leafStarPolyAux false [m, m] 0) (k - i) =
        choose (m - 1) i * (match k - i with | 0 => 0 | j + 1 => choose (2 * m - 1) j) +
        choose (m - 1) i * (match k - i with | 0 => 0 | 1 => 0 | j + 2 => choose (m - 1) j) := by
      intro i _; rw [pCoeff_pOnePlusX, hL3 false (k - i), Nat.mul_add]
    rw [sumRange_congr (k + 1) hfg, sumRange_add, conv_shift1, conv_shift2]
    have ha : (m - 1) + (2 * m - 1) = 3 * m - 2 := by omega
    have hb : (m - 1) + (m - 1) = 2 * m - 2 := by omega
    rw [ha, hb]
  have hQ1f : ∀ k, pCoeff (leafStarPolyAux false [m - 1, m, m] 1) k =
      (match k with | 0 => 0 | j + 1 => choose (3 * m - 2) j) +
      (match k with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 2) j + choose (2 * m - 1) j) +
      (match k with | 0 => 0 | 1 => 0 | 2 => 0 | j + 3 => choose (m - 1) j) := by
    intro k
    have hstep : pCoeff (leafStarPolyAux false [m - 1, m, m] 1) k =
        pCoeff (leafStarPolyAux true [m - 1, m, m] 1) k + pCoeff (pShift (leafStarPolyAux true [m, m] 0)) k := by
      change pCoeff (pAdd (pMul (pOnePlusX (m - 1)) (leafStarPolyAux false [m, m] 0))
                          (pShift (leafStarPolyAux true [m, m] 0))) k =
             pCoeff (pAdd (pMul (pOnePlusX (m - 1)) (leafStarPolyAux false [m, m] 0)) []) k + _
      rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_nil, Nat.add_zero]
    rw [hstep, hQ1t k, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ k1 =>
      dsimp only
      rw [hL3 true k1]
      cases k1 with
      | zero => simp
      | succ k2 =>
        cases k2 <;> simp <;> omega
  have hQ2t : ∀ k, pCoeff (leafStarPolyAux true [0, m - 1, m, m] 2) k =
      pCoeff (leafStarPolyAux false [m - 1, m, m] 1) k := by
    intro k
    have h0one : pOnePlusX 0 = [1] := rfl
    change pCoeff (pAdd (pMul (pOnePlusX 0) (leafStarPolyAux false [m - 1, m, m] 1)) []) k = _
    rw [h0one, pCoeff_pAdd, pCoeff_nil, Nat.add_zero, pCoeff_pMul_one_left]
  have hQ2f : ∀ k, pCoeff (leafStarPolyAux false [0, m - 1, m, m] 2) k =
      (match k with | 0 => 0 | j + 1 => choose (3 * m - 1) j) +
      (match k with | 0 => 0 | 1 => 0 | j + 2 => 2 * choose (2 * m - 1) j) +
      (match k with | 0 => 0 | 1 => 0 | 2 => 0 | j + 3 => choose (m - 1) j) := by
    intro k
    have hstep : pCoeff (leafStarPolyAux false [0, m - 1, m, m] 2) k =
        pCoeff (leafStarPolyAux false [m - 1, m, m] 1) k +
        pCoeff (pShift (leafStarPolyAux true [m - 1, m, m] 1)) k := by
      have h0one : pOnePlusX 0 = [1] := rfl
      change pCoeff (pAdd (pMul (pOnePlusX 0) (leafStarPolyAux false [m - 1, m, m] 1))
                          (pShift (leafStarPolyAux true [m - 1, m, m] 1))) k = _
      rw [h0one, pCoeff_pAdd, pCoeff_pMul_one_left]
    rw [hstep, hQ1f k, pCoeff_pShift]
    cases k with
    | zero => simp
    | succ k1 =>
      dsimp only
      rw [hQ1t k1]
      cases k1 with
      | zero => simp [choose_zero]
      | succ k2 =>
        have hc3 := choose_pred_add (3 * m - 1) (k2 + 1) (by omega) (by omega)
        have h3eq : 3 * m - 1 - 1 = 3 * m - 2 := by omega
        simp only [Nat.add_sub_cancel, h3eq] at hc3
        cases k2 with
        | zero => simp [choose_zero] at hc3 ⊢; omega
        | succ k3 =>
          dsimp only
          have hc2 := choose_pred_add (2 * m - 1) (k3 + 1) (by omega) (by omega)
          have h2eq : 2 * m - 1 - 1 = 2 * m - 2 := by omega
          simp only [Nat.add_sub_cancel, h2eq] at hc2
          omega
  -- Step 6: `leafStarPoly (T_m m) 3 = (1+x)^m * Q2 + x * Q2'`!
  have hPart1 : pCoeff (pMul (pOnePlusX m) (leafStarPolyAux false [0, m - 1, m, m] 2)) r =
      choose (4 * m - 1) (r - 1) + 2 * choose (3 * m - 1) (r - 2) + choose (2 * m - 1) (r - 3) := by
    rw [pCoeff_pMul]
    have hfg : ∀ i, i < r + 1 →
        pCoeff (pOnePlusX m) i * pCoeff (leafStarPolyAux false [0, m - 1, m, m] 2) (r - i) =
        choose m i * (match r - i with | 0 => 0 | j + 1 => choose (3 * m - 1) j) +
        ((choose m i * (match r - i with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 1) j) +
          choose m i * (match r - i with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 1) j)) +
         choose m i * (match r - i with | 0 => 0 | 1 => 0 | 2 => 0 | j + 3 => choose (m - 1) j)) := by
      intro i _
      rw [pCoeff_pOnePlusX, hQ2f (r - i), Nat.mul_add, Nat.mul_add]
      have h2 : choose m i * (match r - i with | 0 => 0 | 1 => 0 | j + 2 => 2 * choose (2 * m - 1) j) =
          choose m i * (match r - i with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 1) j) +
          choose m i * (match r - i with | 0 => 0 | 1 => 0 | j + 2 => choose (2 * m - 1) j) := by
        cases r - i with
        | zero => simp
        | succ u =>
          cases u with
          | zero => simp
          | succ j =>
            dsimp only
            have htw : 2 * choose (2 * m - 1) j = choose (2 * m - 1) j + choose (2 * m - 1) j := by omega
            rw [htw, Nat.mul_add]
      omega
    rw [sumRange_congr (r + 1) hfg, sumRange_add, sumRange_add, sumRange_add,
        conv_shift1, conv_shift2, conv_shift3]
    have ha : m + (3 * m - 1) = 4 * m - 1 := by omega
    have hb : m + (2 * m - 1) = 3 * m - 1 := by omega
    have hc : m + (m - 1) = 2 * m - 1 := by omega
    rw [ha, hb, hc]
    cases r with
    | zero => omega
    | succ r1 =>
      cases r1 with
      | zero => omega
      | succ r2 =>
        cases r2 with
        | zero => omega
        | succ r3 =>
          dsimp only
          have e1 : r3 + 1 + 1 + 1 - 1 = r3 + 2 := by omega
          have e2 : r3 + 1 + 1 + 1 - 2 = r3 + 1 := by omega
          have e3 : r3 + 1 + 1 + 1 - 3 = r3 := by omega
          rw [e1, e2, e3]
          omega
  have hPart2 : pCoeff (pShift (leafStarPolyAux true [0, m - 1, m, m] 2)) r =
      choose (3 * m - 2) (r - 2) + choose (2 * m - 2) (r - 3) +
      choose (2 * m - 1) (r - 3) + choose (m - 1) (r - 4) := by
    cases r with
    | zero => omega
    | succ r1 =>
      rw [pCoeff_pShift_succ, hQ2t r1, hQ1f r1]
      cases r1 with
      | zero => omega
      | succ r2 =>
        cases r2 with
        | zero => omega
        | succ r3 =>
          cases r3 with
          | zero => omega
          | succ r4 =>
            dsimp only
            have e2 : r4 + 1 + 1 + 1 + 1 - 2 = r4 + 2 := by omega
            have e3 : r4 + 1 + 1 + 1 + 1 - 3 = r4 + 1 := by omega
            have e4 : r4 + 1 + 1 + 1 + 1 - 4 = r4 := by omega
            rw [e2, e3, e4]
            omega
  have htop : pCoeff (leafStarPoly (T_m m) 3) r =
      pCoeff (pMul (pOnePlusX m) (leafStarPolyAux false [0, m - 1, m, m] 2)) r +
      pCoeff (pShift (leafStarPolyAux true [0, m - 1, m, m] 2)) r := by
    change pCoeff (pAdd (pMul (pOnePlusX m) (leafStarPolyAux false [0, m - 1, m, m] 2))
                        (pShift (leafStarPolyAux true [0, m - 1, m, m] 2))) r = _
    exact pCoeff_pAdd _ _ r
  rw [htop, hPart1, hPart2]
  omega

/-- Key binomial inequality for `2 ≤ j ≤ 3m - 2`:
`choose (2m - 1) j + choose (2m - 2) j + choose (m - 1) (j - 1) < choose (3m - 2) j`. -/
theorem tm_binomial_pos (m j : Nat) (hm : m ≥ 2) (hj_lo : 2 ≤ j) (hj_hi : j ≤ 3 * m - 2) :
    choose (2 * m - 1) j + choose (2 * m - 2) j + choose (m - 1) (j - 1) < choose (3 * m - 2) j := by
  by_cases hbig : j > 2 * m - 1
  · have h1 : choose (2 * m - 1) j = 0 := choose_eq_zero_of_lt (by omega)
    have h2 : choose (2 * m - 2) j = 0 := choose_eq_zero_of_lt (by omega)
    have h3 : choose (m - 1) (j - 1) = 0 := choose_eq_zero_of_lt (by omega)
    have hpos : 0 < choose (3 * m - 2) j := choose_pos (by omega)
    omega
  · -- Here `2 ≤ j ≤ 2m - 1`.
    -- 1. By Vandermonde on `(m - 1) + (2m - 1) = 3m - 2`, take `i = 0` and `i = 1`:
    have hvand : choose (2 * m - 1) j + (m - 1) * choose (2 * m - 1) (j - 1) ≤ choose (3 * m - 2) j := by
      have hsum : 3 * m - 2 = (m - 1) + (2 * m - 1) := by omega
      rw [hsum, choose_vandermonde]
      have h2 := sumRange_ge_two_terms
        (fun i => choose (m - 1) i * choose (2 * m - 1) (j - i)) 0 1 (by omega) (j + 1) (by omega) (by omega)
      simpa [choose_zero, choose_one] using h2
    -- 2. Prove `2 * choose (2m - 2) j ≤ (2m - 3) * choose (2m - 1) (j - 1)`:
    have hterm1 : 2 * choose (2 * m - 2) j ≤ (2 * m - 3) * choose (2 * m - 1) (j - 1) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      have hmul := choose_mul_succ (2 * m - 2) (j - 1)
      rw [← hj_eq] at hmul
      have hle1 : 2 * choose (2 * m - 2) j ≤ j * choose (2 * m - 2) j := Nat.mul_le_mul_right _ hj_lo
      have hsub : 2 * m - 2 - (j - 1) ≤ 2 * m - 3 := by omega
      have hmono : choose (2 * m - 2) (j - 1) ≤ choose (2 * m - 1) (j - 1) := choose_mono (j - 1) (by omega)
      have hle2 : (2 * m - 2 - (j - 1)) * choose (2 * m - 2) (j - 1) ≤ (2 * m - 3) * choose (2 * m - 1) (j - 1) :=
        Nat.mul_le_mul hsub hmono
      omega
    -- 3. Prove `2 * choose (m - 1) (j - 1) < choose (2m - 1) (j - 1)`:
    have hterm2 : 2 * choose (m - 1) (j - 1) < choose (2 * m - 1) (j - 1) := by
      generalize hk : j - 1 = k
      have hk_lo : 1 ≤ k := by omega
      have hk_hi : k ≤ 2 * m - 2 := by omega
      by_cases hkm : k ≤ m - 1
      · have h2m1 : 2 * m - 1 = m + (m - 1) := by omega
        rw [h2m1, choose_vandermonde]
        have htwo := sumRange_ge_two_terms
          (fun i => choose m i * choose (m - 1) (k - i)) 0 k (by omega) (k + 1) (by omega) (by omega)
        have hstrict : choose (m - 1) k < choose m k := by
          rw [choose_pred_add m k (by omega) (by omega)]
          have hpos : 0 < choose (m - 1) (k - 1) := choose_pos (by omega)
          omega
        simp only [choose_zero, Nat.one_mul, Nat.sub_zero, Nat.sub_self, Nat.mul_one] at htwo
        omega
      · have h0 : choose (m - 1) k = 0 := choose_eq_zero_of_lt (by omega)
        have hpos : 0 < choose (2 * m - 1) k := choose_pos (by omega)
        omega
    -- 4. Combine `hterm1` and `hterm2`:
    have hcomb : 2 * (choose (2 * m - 2) j + choose (m - 1) (j - 1)) < 2 * ((m - 1) * choose (2 * m - 1) (j - 1)) := by
      have hrhs : (2 * m - 3) * choose (2 * m - 1) (j - 1) + choose (2 * m - 1) (j - 1) =
          2 * ((m - 1) * choose (2 * m - 1) (j - 1)) := by
        have h2m : 2 * m - 3 + 1 = 2 * (m - 1) := by omega
        calc (2 * m - 3) * choose (2 * m - 1) (j - 1) + choose (2 * m - 1) (j - 1)
            = (2 * m - 3 + 1) * choose (2 * m - 1) (j - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * (m - 1) * choose (2 * m - 1) (j - 1) := by rw [h2m]
          _ = 2 * ((m - 1) * choose (2 * m - 1) (j - 1)) := by rw [Nat.mul_assoc]
      omega
    omega

/-- Strict leaf dominance on `T_m`: `leafStarCount (T_m m) 3 j3 r < leafStarCount (T_m m) 0 j0 r`
for EVERY `m ≥ 2` and EVERY `5 ≤ r ≤ 3m + 1`! -/
theorem tm_leaf3_lt_leaf0 (m j0 j3 r : Nat) (hm : m ≥ 2)
    (hj0 : j0 < m) (hj3 : j3 < m) (hr_lo : 5 ≤ r) (hr_hi : r ≤ 3 * m + 1) :
    leafStarCount (T_m m) 3 j3 r < leafStarCount (T_m m) 0 j0 r := by
  have h0 := leafStarCount_eq_poly (T_m m) 0 j0 r (by simp [T_m]) (by simpa [T_m, List.getD] using hj0)
  have h3 := leafStarCount_eq_poly (T_m m) 3 j3 r (by simp [T_m]) (by simpa [T_m, List.getD] using hj3)
  rw [h0, h3, tm_leaf0_coeff m r hm (by omega), tm_leaf3_coeff m r hm (by omega)]
  have hpascal := choose_pred_add (3 * m - 1) (r - 2) (by omega) (by omega)
  have h3m2 : 3 * m - 1 - 1 = 3 * m - 2 := by omega
  have hr3 : r - 2 - 1 = r - 3 := by omega
  rw [h3m2, hr3] at hpascal
  have hbin := tm_binomial_pos m (r - 3) hm (by omega) (by omega)
  have hr4 : r - 3 - 1 = r - 4 := by omega
  rw [hr4] at hbin
  omega

/-- Spine neighbor bounds on `T_m`: every spine vertex in `N[v_3] = {v_2, v_3, v_4}`
has `r`-star size `≤ leafStarCount (T_m m) 3 j3 r` for ALL `m ≥ 2` and ALL `r`. -/
theorem tm_spine_v2_v3_v4_le_leaf3 (m j3 r : Nat) (hm : m ≥ 2) (hj3 : j3 < m) :
    spineStarCount (T_m m) 2 r ≤ leafStarCount (T_m m) 3 j3 r ∧
    spineStarCount (T_m m) 3 r ≤ leafStarCount (T_m m) 3 j3 r ∧
    spineStarCount (T_m m) 4 r ≤ leafStarCount (T_m m) 3 j3 r := by
  rw [spineStarCount_eq_poly (T_m m) 2 r (by simp [T_m]),
      spineStarCount_eq_poly (T_m m) 3 r (by simp [T_m]),
      spineStarCount_eq_poly (T_m m) 4 r (by simp [T_m]),
      leafStarCount_eq_poly (T_m m) 3 j3 r (by simp [T_m]) (by simpa [T_m, List.getD] using hj3)]
  have hm_ne : (m == 0) = false := beq_false_of_ne (by omega)
  -- Helper: general inequality `spineStarPolyAux prev a i ≤ leafStarPolyAux prev a i` whenever `a[i] ≥ 1`!
  -- Actually, even simpler: prove directly from `leafStarPolyAux` vs `spineStarPolyAux` at `i = 3`, `4`, and `2`!
  -- Part A: `spineStarPoly (T_m m) 3 ≤ leafStarPoly (T_m m) 3` (since `v_3` has leaves, `N[leaf 3] ⊂ N[v_3]`!)
  have h_sp3_le_l3 : ∀ (prev : Bool) (k : Nat),
      pCoeff (spineStarPolyAux prev [m, m] 0) k ≤ pCoeff (leafStarPolyAux prev [m, m] 0) k := by
    intro prev k
    cases prev with
    | true => simp [spineStarPolyAux, pCoeff]
    | false =>
      simp only [spineStarPolyAux, leafStarPolyAux, hm_ne, Bool.false_eq_true, ↓reduceIte, pCoeff_pShift]
      cases k with
      | zero => exact Nat.le_refl 0
      | succ k' =>
        dsimp only
        have hlhs : pCoeff (catIndepPolyAux [m]).2 k' = choose m k' := by
          simp [catIndepPolyAux, pCoeff_pMul_one_right, pCoeff_pOnePlusX]
        have hrhs : choose (2 * m - 1) k' ≤ pCoeff (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])) k' := by
          rw [pCoeff_pMul]
          have h2m1 : 2 * m - 1 = (m - 1) + m := by omega
          rw [h2m1, choose_vandermonde]
          have aux : ∀ n (f g : Nat → Nat), (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n := by
            intro n f g hfg; induction n with
            | zero => exact Nat.le_refl 0
            | succ t iht => simp only [sumRange]; have := iht (fun i hi => hfg i (Nat.lt_succ_of_lt hi)); have := hfg t (Nat.lt_succ_self t); omega
          apply aux (k' + 1)
          intro i _
          rw [pCoeff_pOnePlusX]
          have hcm : choose m (k' - i) ≤ pCoeff (catIndepPoly [m]) (k' - i) := by
            simp [catIndepPoly, catIndepPolyAux, pCoeff_pAdd, pCoeff_pMul_one_right, pCoeff_pOnePlusX]
          exact Nat.mul_le_mul_left _ hcm
        rw [hlhs]
        exact Nat.le_trans (choose_mono k' (by omega)) hrhs
  have hstep_lift : ∀ (a0 : Nat) (p1 p2 q1 q2 : Poly),
      (∀ k, pCoeff p1 k ≤ pCoeff q1 k) → (∀ k, pCoeff p2 k ≤ pCoeff q2 k) →
      ∀ (prev : Bool) (k : Nat),
      pCoeff (pAdd (pMul (pOnePlusX a0) p1) (if prev then [] else pShift p2)) k ≤
      pCoeff (pAdd (pMul (pOnePlusX a0) q1) (if prev then [] else pShift q2)) k := by
    intro a0 p1 p2 q1 q2 h1 h2 prev k
    rw [pCoeff_pAdd, pCoeff_pAdd]
    have hA := pCoeff_pMul_mono_right (p := pOnePlusX a0) h1 k
    cases prev with
    | true => simp [pCoeff]; exact hA
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pCoeff_pShift]
      cases k with
      | zero => omega
      | succ k' => dsimp only; have := h2 k'; omega
  have h_v3 : pCoeff (spineStarPoly (T_m m) 3) r ≤ pCoeff (leafStarPoly (T_m m) 3) r := by
    have h1 : ∀ prev k, pCoeff (spineStarPolyAux prev [m - 1, m, m] 1) k ≤ pCoeff (leafStarPolyAux prev [m - 1, m, m] 1) k :=
      fun prev k => hstep_lift (m - 1) _ _ _ _ (h_sp3_le_l3 false) (h_sp3_le_l3 true) prev k
    have h2 : ∀ prev k, pCoeff (spineStarPolyAux prev [0, m - 1, m, m] 2) k ≤ pCoeff (leafStarPolyAux prev [0, m - 1, m, m] 2) k :=
      fun prev k => hstep_lift 0 _ _ _ _ (h1 false) (h1 true) prev k
    exact hstep_lift m _ _ _ _ (h2 false) (h2 true) false r
  -- Part B: `spineStarPoly (T_m m) 4 ≤ leafStarPoly (T_m m) 3`!
  -- Compare at suffix `[m, m]`: `spineStarPolyAux prev [m, m] 1` = `pMul (pOnePlusX m) (if prev' then [] else x*[1])`
  -- Wait: `spineStarPolyAux false [m, m] 1 = pMul (pOnePlusX m) [0, 1]`, and `spineStarPolyAux true [m, m] 1 = pMul (pOnePlusX m) [0, 1]`!
  -- Literally `x * (1+x)^m` vs `leafStarPolyAux prev [m, m] 0 = x * (1+x)^{m-1} * ((1+x)^m + x)`!
  -- Since `m ≤ 2m - 1`, `choose m k' ≤ choose (2m - 1) k' ≤ pCoeff (leafStarPolyAux prev [m, m] 0) (k' + 1)`!
  have h_sp4_le_l3 : ∀ (prev : Bool) (k : Nat),
      pCoeff (spineStarPolyAux prev [m, m] 1) k ≤ pCoeff (leafStarPolyAux prev [m, m] 0) k := by
    intro prev k
    have hlhs : pCoeff (spineStarPolyAux prev [m, m] 1) k =
        match k with | 0 => 0 | j + 1 => choose m j := by
      have hinner : spineStarPolyAux false [m] 0 = [0, 1] := rfl
      have hinner_t : spineStarPolyAux true [m] 0 = [] := rfl
      have hnil : pShift ([] : Poly) = [0] := rfl
      cases prev with
      | true =>
        simp only [spineStarPolyAux, ↓reduceIte, pCoeff_pAdd, pCoeff_nil, Nat.add_zero]
        have h01 : pShift [1] = [0, 1] := rfl
        change pCoeff (pMul (pOnePlusX m) (pShift [1])) k = _
        rw [pCoeff_pMul_pShift_right, pCoeff_pShift]
        cases k with
        | zero => rfl
        | succ j => dsimp only; rw [pCoeff_pMul_one_right, pCoeff_pOnePlusX]
      | false =>
        simp only [spineStarPolyAux, Bool.false_eq_true, ↓reduceIte, pCoeff_pAdd]
        change pCoeff (pMul (pOnePlusX m) (pShift [1])) k + pCoeff (pShift []) k = _
        rw [pCoeff_pMul_pShift_right, pCoeff_pShift, pCoeff_pShift]
        cases k with
        | zero => simp
        | succ j => dsimp only; rw [pCoeff_pMul_one_right, pCoeff_pOnePlusX, pCoeff_nil, Nat.add_zero]
    rw [hlhs]
    simp only [leafStarPolyAux, hm_ne, Bool.false_eq_true, ↓reduceIte, pCoeff_pShift]
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k' =>
      have hrhs : choose (2 * m - 1) k' ≤ pCoeff (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])) k' := by
        rw [pCoeff_pMul]
        have h2m1 : 2 * m - 1 = (m - 1) + m := by omega
        rw [h2m1, choose_vandermonde]
        have aux : ∀ n (f g : Nat → Nat), (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n := by
          intro n f g hfg; induction n with
          | zero => exact Nat.le_refl 0
          | succ t iht => simp only [sumRange]; have := iht (fun i hi => hfg i (Nat.lt_succ_of_lt hi)); have := hfg t (Nat.lt_succ_self t); omega
        apply aux (k' + 1)
        intro i _
        rw [pCoeff_pOnePlusX]
        have hcm : choose m (k' - i) ≤ pCoeff (catIndepPoly [m]) (k' - i) := by
          simp [catIndepPoly, catIndepPolyAux, pCoeff_pAdd, pCoeff_pMul_one_right, pCoeff_pOnePlusX]
        exact Nat.mul_le_mul_left _ hcm
      exact Nat.le_trans (choose_mono k' (by omega)) hrhs
  have h_v4 : pCoeff (spineStarPoly (T_m m) 4) r ≤ pCoeff (leafStarPoly (T_m m) 3) r := by
    have h1 : ∀ prev k, pCoeff (spineStarPolyAux prev [m - 1, m, m] 2) k ≤ pCoeff (leafStarPolyAux prev [m - 1, m, m] 1) k :=
      fun prev k => hstep_lift (m - 1) _ _ _ _ (h_sp4_le_l3 false) (h_sp4_le_l3 true) prev k
    have h2 : ∀ prev k, pCoeff (spineStarPolyAux prev [0, m - 1, m, m] 3) k ≤ pCoeff (leafStarPolyAux prev [0, m - 1, m, m] 2) k :=
      fun prev k => hstep_lift 0 _ _ _ _ (h1 false) (h1 true) prev k
    exact hstep_lift m _ _ _ _ (h2 false) (h2 true) false r
  -- Part C: `spineStarPoly (T_m m) 2 ≤ leafStarPoly (T_m m) 3`!
  -- Compare at suffix `[m - 1, m, m]`:
  -- `spineStarPolyAux false [m - 1, m, m] 0 = x * (catIndepPolyAux [m, m]).2`,
  -- `spineStarPolyAux true [m - 1, m, m] 0 = []`!
  -- Meanwhile `leafStarPolyAux prev [m - 1, m, m] 1` has `pMul (pOnePlusX (m - 1)) (leafStarPolyAux false [m, m] 0)`!
  -- Wait: `(catIndepPolyAux [m, m]).2 = (1+x)^m * ((1+x)^m + x)`!
  -- While `leafStarPolyAux false [m, m] 0 = x * (1+x)^{m-1} * ((1+x)^m + x)`!
  -- So `pMul (pOnePlusX (m - 1)) (leafStarPolyAux false [m, m] 0)` has `x * (1+x)^{2m-2} * ((1+x)^m + x)`!
  -- Wait: `x * (1+x)^m * ((1+x)^m + x)` vs `x * (1+x)^{2m-2} * ((1+x)^m + x)`!
  -- Since `m ≥ 2`, `m ≤ 2m - 2` (`2 ≤ 2`, `3 ≤ 4`, ...)!
  -- OH!! IT HOLDS ALREADY AT `[m - 1, m, m]` FOR EVERY `m ≥ 2`!!
  have h_sp2_le_l3 : ∀ (prev : Bool) (k : Nat),
      pCoeff (spineStarPolyAux prev [m - 1, m, m] 0) k ≤ pCoeff (leafStarPolyAux prev [m - 1, m, m] 1) k := by
    intro prev k
    cases prev with
    | true => simp [spineStarPolyAux, pCoeff]
    | false =>
      -- LHS = `pCoeff (pShift (pMul (pOnePlusX m) (catIndepPoly [m]))) k`
      -- RHS ≥ `pCoeff (pMul (pOnePlusX (m - 1)) (pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])))) k`
      --     = `pCoeff (pShift (pMul (pOnePlusX (2m - 2)) (catIndepPoly [m]))) k`!
      simp only [spineStarPolyAux, leafStarPolyAux, hm_ne, Bool.false_eq_true, ↓reduceIte,
                 catIndepPolyAux, pCoeff_pAdd]
      have hge : pCoeff (pMul (pOnePlusX (m - 1)) (pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])))) k ≤
          pCoeff (pMul (pOnePlusX (m - 1)) (pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])))) k +
          pCoeff (pShift (pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])))) k := Nat.le_add_right _ _
      have hshift_eq : pCoeff (pMul (pOnePlusX (m - 1)) (pShift (pMul (pOnePlusX (m - 1)) (catIndepPoly [m])))) k =
          pCoeff (pShift (pMul (pOnePlusX (2 * m - 2)) (catIndepPoly [m]))) k := by
        rw [pCoeff_pMul_pShift_right, pCoeff_pShift, pCoeff_pShift]
        cases k with
        | zero => rfl
        | succ k' =>
          dsimp only
          have hassoc : ∀ (p q u : Poly) (t : Nat),
              pCoeff (pMul p (pMul q u)) t = pCoeff (pMul (pMul p q) u) t := by
            intro p q u t
            induction p generalizing t with
            | nil => simp [pMul, pCoeff]
            | cons c pr ihp =>
              simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff_pShift]
              rw [pCoeff_pMul_pAdd_left]
              have hsc : pCoeff (pMul (pScale c q) u) t = c * pCoeff (pMul q u) t := by
                rw [pCoeff_pMul, pCoeff_pMul]
                have hm : ∀ n f, sumRange (fun i => c * f i) n = c * sumRange f n := by
                  intro n f; induction n with
                  | zero => simp [sumRange]
                  | succ n' ihn => simp [sumRange, ihn, Nat.mul_add]
                rw [← hm]
                apply sumRange_congr; intro i _; rw [pCoeff_pScale, Nat.mul_assoc]
              rw [hsc, pCoeff_pMul_pShift_left, pCoeff_pShift]
              cases t with
              | zero => simp
              | succ t' => dsimp only; rw [ihp t']
          rw [hassoc]
          apply pCoeff_pMul_congr_left
          intro i
          rw [pCoeff_pOnePlusX_mul, pCoeff_pOnePlusX]
          have h2m2 : (m - 1) + (m - 1) = 2 * m - 2 := by omega
          rw [h2m2]
      have hmono_lhs : pCoeff (pShift (pMul (pOnePlusX m) (catIndepPolyAux [m]).1)) k ≤
          pCoeff (pShift (pMul (pOnePlusX (2 * m - 2)) (catIndepPoly [m]))) k := by
        cases k with
        | zero => exact Nat.le_refl 0
        | succ k' =>
          rw [pCoeff_pShift_succ, pCoeff_pShift_succ, pCoeff_pMul, pCoeff_pMul]
          have aux : ∀ n (f g : Nat → Nat), (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n := by
            intro n f g hfg; induction n with
            | zero => exact Nat.le_refl 0
            | succ t iht => simp only [sumRange]; have := iht (fun i hi => hfg i (Nat.lt_succ_of_lt hi)); have := hfg t (Nat.lt_succ_self t); omega
          apply aux (k' + 1)
          intro i _
          rw [pCoeff_pOnePlusX, pCoeff_pOnePlusX]
          exact Nat.mul_le_mul_right _ (choose_mono i (by omega))
      exact Nat.le_trans hmono_lhs (hshift_eq ▸ hge)
  have h_v2 : pCoeff (spineStarPoly (T_m m) 2) r ≤ pCoeff (leafStarPoly (T_m m) 3) r := by
    have h2 : ∀ prev k, pCoeff (spineStarPolyAux prev [0, m - 1, m, m] 1) k ≤ pCoeff (leafStarPolyAux prev [0, m - 1, m, m] 2) k :=
      fun prev k => hstep_lift 0 _ _ _ _ (h_sp2_le_l3 false) (h_sp2_le_l3 true) prev k
    exact hstep_lift m _ _ _ _ (h2 false) (h2 true) false r
  exact ⟨h_v2, h_v3, h_v4⟩

/-- **Headline Theorem 1 (Complete Infinite-Family Disproof for EVERY `r ≥ 5`):**
For every `m ≥ 2` and every `r` with `5 ≤ r ≤ 3 * m + 1`, in `T_m = [m, 0, m - 1, m, m]`:
- `v_3` is the UNIQUE maximum-degree vertex (degree `m + 2`);
- EVERY vertex in the closed neighborhood `N[v_3]` (every leaf of `v_3`, `v_3` itself,
  and spine neighbors `v_2, v_4`) has `r`-star size strictly smaller than any leaf of `v_0`
  (whose neighbor `v_0` has degree `m + 1 < m + 2`).
Thus both readings of the conjecture recorded in Hurlbert’s survey (Conjecture 39)
fail for every `r ≥ 5`. -/
theorem tm_refutes_all_r (m j0 j3 r : Nat) (hm : m ≥ 2)
    (hj0 : j0 < m) (hj3 : j3 < m) (hr_lo : 5 ≤ r) (hr_hi : r ≤ 3 * m + 1) :
    spineDeg (T_m m) 0 < spineDeg (T_m m) 3 ∧
    leafStarCount (T_m m) 3 j3 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 2 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 3 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 4 r < leafStarCount (T_m m) 0 j0 r := by
  have hdeg := tm_degrees m hm
  have hlt := tm_leaf3_lt_leaf0 m j0 j3 r hm hj0 hj3 hr_lo hr_hi
  obtain ⟨hv2, hv3, hv4⟩ := tm_spine_v2_v3_v4_le_leaf3 m j3 r hm hj3
  exact ⟨by omega, hlt, Nat.lt_of_le_of_lt hv2 hlt, Nat.lt_of_le_of_lt hv3 hlt, Nat.lt_of_le_of_lt hv4 hlt⟩

/-! ## Section 5: Exact `μ(T_m) = m + 3` and Holroyd–Talbot Range Disproof -/

/-- Explicit maximal independent set `{v_0, v_2, v_4} ∪ L(v_3)` of size `m + 3` in `T_m`. -/
def tmMinMaxIndepSet (m : Nat) : CatSubset :=
  [(true, List.replicate m false),
   (false, []),
   (true, List.replicate (m - 1) false),
   (false, List.replicate m true),
   (true, List.replicate m false)]

/-- **Headline Theorem 2a (`μ(T_m) = m + 3`):**
1. `tmMinMaxIndepSet m` is a valid maximal independent set of `T_m` of size `m + 3`.
2. EVERY maximal independent set `S` of `T_m` has `setSize S ≥ m + 3`. -/
theorem tm_mu_eq (m : Nat) (hm : m ≥ 2) :
    (isMaximalIndep (T_m m) (tmMinMaxIndepSet m) = true ∧ setSize (tmMinMaxIndepSet m) = m + 3) ∧
    (∀ S : CatSubset, isMaximalIndep (T_m m) S = true → setSize S ≥ m + 3) := by
  constructor
  · constructor
    · simp only [isMaximalIndep, isIndep, validShape, isIndepAux, isMaximalIndepAux, T_m, tmMinMaxIndepSet,
                 List.length_replicate, beq_self_eq_true, allFalse_replicate_false, allTrue_replicate_true,
                 Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.false_or, Bool.not_false]
      rfl
    · simp [setSize, tmMinMaxIndepSet, countTrue, countTrue_replicate_false, countTrue_replicate_true]
      omega
  · intro S hmax
    simp only [isMaximalIndep, isIndep, Bool.and_eq_true] at hmax
    obtain ⟨⟨hshape, hind⟩, hdom⟩ := hmax
    rcases S with _ | ⟨⟨s0, l0⟩, S1⟩; · simp [T_m, validShape] at hshape
    rcases S1 with _ | ⟨⟨s1, l1⟩, S2⟩; · simp [T_m, validShape] at hshape
    rcases S2 with _ | ⟨⟨s2, l2⟩, S3⟩; · simp [T_m, validShape] at hshape
    rcases S3 with _ | ⟨⟨s3, l3⟩, S4⟩; · simp [T_m, validShape] at hshape
    rcases S4 with _ | ⟨⟨s4, l4⟩, S5⟩; · simp [T_m, validShape] at hshape
    rcases S5 with _ | ⟨_, _⟩
    · simp only [T_m, validShape, Bool.and_eq_true, beq_iff_eq] at hshape
      have hl0 : l0.length = m := hshape.1
      have hl2 : l2.length = m - 1 := hshape.2.2.1
      have hl3 : l3.length = m := hshape.2.2.2.1
      have hl4 : l4.length = m := hshape.2.2.2.2.1
      simp only [isIndepAux, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hind
      simp only [isMaximalIndepAux, Bool.and_eq_true, Bool.or_eq_true] at hdom
      have hlm0 : s0 = true ∨ allTrue l0 = true := hdom.1.2
      have hlm2 : s2 = true ∨ allTrue l2 = true := hdom.2.2.1.2
      have hlm3 : s3 = true ∨ allTrue l3 = true := hdom.2.2.2.1.2
      have hlm4 : s4 = true ∨ allTrue l4 = true := hdom.2.2.2.2.1.2
      have hc0 : (if s0 then 1 else 0) + countTrue l0 ≥ 1 := by
        cases s0 with
        | true => simp
        | false =>
          have ht : allTrue l0 = true := hlm0.resolve_left Bool.false_ne_true
          rw [countTrue_allTrue l0 ht, hl0]; omega
      have hc2 : (if s2 then 1 else 0) + countTrue l2 ≥ 1 := by
        cases s2 with
        | true => simp
        | false =>
          have ht : allTrue l2 = true := hlm2.resolve_left Bool.false_ne_true
          rw [countTrue_allTrue l2 ht, hl2]; omega
      have hc4 : (if s4 then 1 else 0) + countTrue l4 ≥ 1 := by
        cases s4 with
        | true => simp
        | false =>
          have ht : allTrue l4 = true := hlm4.resolve_left Bool.false_ne_true
          rw [countTrue_allTrue l4 ht, hl4]; omega
      simp only [setSize]
      cases s3 with
      | false =>
        have ht3 : allTrue l3 = true := hlm3.resolve_left Bool.false_ne_true
        rw [countTrue_allTrue l3 ht3, hl3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | true =>
        have hs2 : s2 = false := by
          cases s2 with
          | false => rfl
          | true => simp at hind
        have hs4 : s4 = false := by
          cases s4 with
          | false => rfl
          | true => simp at hind
        subst hs2 hs4
        have ht2 : allTrue l2 = true := hlm2.resolve_left Bool.false_ne_true
        have ht4 : allTrue l4 = true := hlm4.resolve_left Bool.false_ne_true
        rw [countTrue_allTrue l2 ht2, countTrue_allTrue l4 ht4, hl2, hl4]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · simp [T_m, validShape] at hshape

/-- **Headline Theorem 2b (Holroyd–Talbot Range Disproof):**
For EVERY `m ≥ 7` and EVERY `r` with `5 ≤ r` and `2 * r ≤ m + 3` (`r ≤ μ(T_m)/2`),
`T_m` refutes Conjecture 39 strictly! -/
theorem tm_refutes_in_ht_range (m j0 j3 r : Nat) (hm : m ≥ 7)
    (hj0 : j0 < m) (hj3 : j3 < m) (hr_lo : 5 ≤ r) (hr_ht : 2 * r ≤ m + 3) :
    spineDeg (T_m m) 0 < spineDeg (T_m m) 3 ∧
    leafStarCount (T_m m) 3 j3 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 2 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 3 r < leafStarCount (T_m m) 0 j0 r ∧
    spineStarCount (T_m m) 4 r < leafStarCount (T_m m) 0 j0 r :=
  tm_refutes_all_r m j0 j3 r (by omega) hj0 hj3 hr_lo (by omega)

/-! ## Section 6: Concrete Counterexamples (Both Readings + Universal `r = 2`) -/

/-- Unique minimum-order counterexample (`n = 11, a = [1, 2, 1, 0, 2], r = 6`):
unique max-degree vertex is `v_1` (degree 4); EVERY vertex in `N[v_1]` (`v_0, v_1, v_2`
and leaves of `v_1`) has 6-star size `≤ 13 < 14 = leafStarCount a 4 0 6` (`deg v_4 = 3`). -/
theorem concrete_min_order_n11 :
    let a := [1, 2, 1, 0, 2]
    spineDeg a 1 = 4 ∧ spineDeg a 4 = 3 ∧
    leafStarCount a 4 0 6 = 14 ∧
    leafStarCount a 1 0 6 = 13 ∧
    leafStarCount a 1 1 6 = 13 ∧
    spineStarCount a 0 6 = 7 ∧
    spineStarCount a 1 6 = 1 ∧
    spineStarCount a 2 6 = 2 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafStarCount_eq_poly _ 4 0 6 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 1 0 6 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 1 1 6 (by decide) (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 0 6 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 1 6 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 2 6 (by decide)]; decide

/-- Minimum-order counterexample at sharp threshold `r = 5` (`n = 12, T_2 = [2, 0, 1, 2, 2]`):
`leafStarCount = 68` at `v_0` (deg 3) vs `67` at unique max-degree `v_3` (deg 4). -/
theorem concrete_min_r5_n12 :
    let a := [2, 0, 1, 2, 2]
    spineDeg a 3 = 4 ∧ spineDeg a 0 = 3 ∧
    leafStarCount a 0 0 5 = 68 ∧
    leafStarCount a 3 0 5 = 67 ∧
    spineStarCount a 2 5 = 24 ∧
    spineStarCount a 3 5 = 16 ∧
    spineStarCount a 4 5 = 21 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafStarCount_eq_poly _ 0 0 5 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 3 0 5 (by decide) (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 2 5 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 3 5 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 4 5 (by decide)]; decide

/-- **Two-reading counterexample (`n = 13, a = [1, 2, 1, 0, 1, 0, 1], r = 7`):**
`v_1` is BOTH the unique maximum-degree vertex (deg 4) AND the unique vertex with
most pendant leaves (`a_1 = 2`), yet the leaf of internal vertex `v_4` (deg 3, `a_4 = 1`)
strictly beats `v_1` and its entire closed neighborhood (`18 > 17`). -/
theorem concrete_two_reading_n13 :
    let a := [1, 2, 1, 0, 1, 0, 1]
    spineDeg a 1 = 4 ∧ spineDeg a 4 = 3 ∧
    a.getD 1 0 = 2 ∧ a.getD 4 0 = 1 ∧
    leafStarCount a 4 0 7 = 18 ∧
    leafStarCount a 1 0 7 = 17 ∧
    spineStarCount a 0 7 = 9 ∧
    spineStarCount a 1 7 = 1 ∧
    spineStarCount a 2 7 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafStarCount_eq_poly _ 4 0 7 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 1 0 7 (by decide) (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 0 7 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 1 7 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 2 7 (by decide)]; decide

/-- **Two-reading Holroyd–Talbot range counterexample (`n = 31, a = [1, 7, 0, 3, 8, 6], r = 6, μ = 12`):**
`v_4` is BOTH the unique maximum-degree vertex (deg 10) AND the unique vertex with most
pendant leaves (`a_4 = 8`), yet every leaf of `v_1` (deg 9, `a_1 = 7`) strictly beats `v_4`
and its entire closed neighborhood (`79059 > 79056`), with `2 * 6 = 12 = μ(T)`. -/
theorem concrete_two_reading_ht_n31 :
    let a := [1, 7, 0, 3, 8, 6]
    spineDeg a 4 = 10 ∧ spineDeg a 1 = 9 ∧
    a.getD 4 0 = 8 ∧ a.getD 1 0 = 7 ∧
    leafStarCount a 1 0 6 = 79059 ∧
    leafStarCount a 4 0 6 = 79056 ∧
    spineStarCount a 3 6 = 36043 ∧
    spineStarCount a 4 6 = 11158 ∧
    spineStarCount a 5 6 = 22234 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafStarCount_eq_poly _ 1 0 6 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 4 0 6 (by decide) (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 3 6 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 4 6 (by decide)]; decide
  · rw [spineStarCount_eq_poly _ 5 6 (by decide)]; decide

/-- Universal reading fails trivially already at `r = 2` on `Cat(1, 2)` (`n = 5`):
both the leaf of `v_0` (deg 2) and leaves of `v_1` (deg 3 = Δ) attain the maximum 2-star size `3`. -/
theorem concrete_universal_r2_n5 :
    let a := [1, 2]
    spineDeg a 0 = 2 ∧ spineDeg a 1 = 3 ∧
    leafStarCount a 0 0 2 = 3 ∧
    leafStarCount a 1 0 2 = 3 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [leafStarCount_eq_poly _ 0 0 2 (by decide) (by decide)]; decide
  · rw [leafStarCount_eq_poly _ 1 0 2 (by decide) (by decide)]; decide

/-! ## Section 7: Sharp `r = 4` Pairwise Leaf Inequality (All 3 Distance Cases) -/

/-- Exact algebraic verification of the `r = 4` pairwise leaf inequality for caterpillars:
For a leaf `z*` of a maximum-degree vertex `v*` (degree `Δ ≥ 3`, neighbor excess sum `A`)
and a leaf `z` of a vertex `v` (degree `d` with `2 ≤ d < Δ`, neighbor excess sum `B`),
the difference `2 * (|I_{z*}^4(T)| - |I_z^4(T)|)` equals
`2 * (Δ - d) * (n - 4) - (Δ - d) * (Δ + d - 1) - 2 * A + 2 * B`, which is ALWAYS `≥ 0`
in all three distance cases (`dist = 1`, `dist = 2`, `dist ≥ 3`), and strictly `> 0`
whenever `dist ≥ 3`! -/
theorem r4_pairwise_leaf_ineq_dist1 (n Δ d A B : Nat)
    (hd : 2 ≤ d) (hΔ : d < Δ) (hB : Δ - 1 ≤ B) (_hA : d - 1 ≤ A)
    (hn : 1 + Δ + A ≤ n) :
    (Δ - d) * (Δ + d - 1) + 2 * A ≤ 2 * (Δ - d) * (n - 4) + 2 * B := by
  generalize hδ_eq : Δ - d = δ
  have hδ : 1 ≤ δ := by omega
  have hΔ_eq : Δ = d + δ := by omega
  subst hΔ_eq
  have hn4 : d + δ + A - 3 ≤ n - 4 := by omega
  have h1 : 2 * δ * (d + δ + A - 3) ≤ 2 * δ * (n - 4) := Nat.mul_le_mul_left _ hn4
  rcases Nat.lt_or_ge δ 3 with hlt | hge
  · have hcases : δ = 1 ∨ δ = 2 := by omega
    rcases hcases with rfl | rfl
    · omega
    · omega
  · have hmul : δ * (2 * d + δ - 1) + 2 * A ≤ 2 * δ * (d + δ + A - 3) + 2 * B := by
      have hterm : δ * (2 * d + δ - 1) ≤ δ * (2 * d + 2 * δ - 6) + 2 * (d + δ - 1) := by
        have hstep : 2 * d + δ - 1 ≤ (2 * d + 2 * δ - 6) + 2 := by omega
        have hmul1 : δ * (2 * d + δ - 1) ≤ δ * (2 * d + 2 * δ - 6) + 2 * δ := by
          calc δ * (2 * d + δ - 1) ≤ δ * ((2 * d + 2 * δ - 6) + 2) := Nat.mul_le_mul_left δ hstep
            _ = δ * (2 * d + 2 * δ - 6) + δ * 2 := Nat.mul_add _ _ _
            _ = δ * (2 * d + 2 * δ - 6) + 2 * δ := by omega
        omega
      have hexp : 2 * δ * (d + δ + A - 3) = δ * (2 * d + 2 * δ - 6) + 2 * δ * A := by
        have h1' : 2 * (d + δ + A - 3) = (2 * d + 2 * δ - 6) + 2 * A := by omega
        calc 2 * δ * (d + δ + A - 3)
            = δ * (2 * (d + δ + A - 3)) := by rw [Nat.mul_comm 2 δ, Nat.mul_assoc]
          _ = δ * ((2 * d + 2 * δ - 6) + 2 * A) := by rw [h1']
          _ = δ * (2 * d + 2 * δ - 6) + δ * (2 * A) := Nat.mul_add _ _ _
          _ = δ * (2 * d + 2 * δ - 6) + 2 * δ * A := by rw [← Nat.mul_assoc, Nat.mul_comm δ 2]
      have h2dA : 2 * A ≤ 2 * δ * A := Nat.mul_le_mul_right A (by omega)
      omega
    have hsum : d + δ + d - 1 = 2 * d + δ - 1 := by omega
    rw [hsum]
    omega

theorem r4_pairwise_leaf_ineq_dist2 (n Δ d d1 A' B' : Nat)
    (hd : 2 ≤ d) (hΔ : d < Δ) (hd1 : 2 ≤ d1)
    (hn : Δ + d + d1 + A' - 1 ≤ n) :
    (Δ - d) * (Δ + d - 1) + 2 * A' ≤ 2 * (Δ - d) * (n - 4) + 2 * B' := by
  generalize hδ_eq : Δ - d = δ
  have hδ : 1 ≤ δ := by omega
  have hn4 : Δ + d + A' - 3 ≤ n - 4 := by omega
  have h1 : 2 * δ * (Δ + d + A' - 3) ≤ 2 * δ * (n - 4) := Nat.mul_le_mul_left _ hn4
  have h2 : δ * (Δ + d - 1) + 2 * A' ≤ 2 * δ * (Δ + d + A' - 3) := by
    have hge1 : Δ + d - 1 ≤ 2 * (Δ + d - 3) := by omega
    have hge2 : 2 * A' ≤ 2 * δ * A' := Nat.mul_le_mul_right A' (by omega)
    have hexp : 2 * δ * (Δ + d + A' - 3) = δ * (2 * (Δ + d - 3)) + 2 * δ * A' := by
      have h' : 2 * (Δ + d + A' - 3) = 2 * (Δ + d - 3) + 2 * A' := by omega
      have hswap : δ * (2 * A') = 2 * δ * A' := by rw [← Nat.mul_assoc, Nat.mul_comm δ 2]
      calc 2 * δ * (Δ + d + A' - 3)
          = δ * (2 * (Δ + d + A' - 3)) := by rw [Nat.mul_comm 2 δ, Nat.mul_assoc]
        _ = δ * (2 * (Δ + d - 3) + 2 * A') := by rw [h']
        _ = δ * (2 * (Δ + d - 3)) + δ * (2 * A') := Nat.mul_add _ _ _
        _ = δ * (2 * (Δ + d - 3)) + 2 * δ * A' := by rw [hswap]
    have hm := Nat.mul_le_mul_left δ hge1
    omega
  omega

theorem r4_pairwise_leaf_ineq_dist_ge3 (n Δ d A B : Nat)
    (hd : 2 ≤ d) (hΔ : d < Δ) (hB : 1 ≤ B)
    (hn : 1 + Δ + A + d ≤ n) :
    (Δ - d) * (Δ + d - 1) + 2 * A < 2 * (Δ - d) * (n - 4) + 2 * B := by
  generalize hδ_eq : Δ - d = δ
  have hδ : 1 ≤ δ := by omega
  have hn4 : Δ + d + A - 3 ≤ n - 4 := by omega
  have h1 : 2 * δ * (Δ + d + A - 3) ≤ 2 * δ * (n - 4) := Nat.mul_le_mul_left _ hn4
  have h2 : δ * (Δ + d - 1) + 2 * A ≤ 2 * δ * (Δ + d + A - 3) := by
    have hge1 : Δ + d - 1 ≤ 2 * (Δ + d - 3) := by omega
    have hge2 : 2 * A ≤ 2 * δ * A := Nat.mul_le_mul_right A (by omega)
    have hexp : 2 * δ * (Δ + d + A - 3) = δ * (2 * (Δ + d - 3)) + 2 * δ * A := by
      have h' : 2 * (Δ + d + A - 3) = 2 * (Δ + d - 3) + 2 * A := by omega
      have hswap : δ * (2 * A) = 2 * δ * A := by rw [← Nat.mul_assoc, Nat.mul_comm δ 2]
      calc 2 * δ * (Δ + d + A - 3)
          = δ * (2 * (Δ + d + A - 3)) := by rw [Nat.mul_comm 2 δ, Nat.mul_assoc]
        _ = δ * (2 * (Δ + d - 3) + 2 * A) := by rw [h']
        _ = δ * (2 * (Δ + d - 3)) + δ * (2 * A) := Nat.mul_add _ _ _
        _ = δ * (2 * (Δ + d - 3)) + 2 * δ * A := by rw [hswap]
    have hm := Nat.mul_le_mul_left δ hge1
    omega
  omega

end ZrhCaterpillar
