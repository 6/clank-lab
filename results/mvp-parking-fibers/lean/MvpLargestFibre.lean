/-
# Complete Refutation of Selig–Zhu Conjecture 6.1 (`MvpLargestFibreConjecture`)

Self-contained pure Lean 4.34.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) of:

1. **Literal MVP parking process and conjecture statement** matching Harris–Kamau–Martínez Mori–Tian
   (*Enumer. Comb. Appl.* **3**(2), 2023, `arXiv:2207.13041`), Selig–Zhu (`arXiv:2309.11788`,
   Conjecture 6.1), and `PaperLib.Combinatorics.ParkingFunction.MvpOutcome` in
   `google-deepmind/formal-papers`.
2. **Exact backward-MVP equivalence** (`fwdCount_eq_undoCount`, paralleling the last-car recursion
   of Adenbaum–Díaz Morera–Elder–Harris–Lynch–Martínez Mori, `arXiv:2608.00735`, Theorem 2),
   plus order-invariance and empty-barrier factorization (`undoCount_append_none`).
3. **Exact Motzkin closed forms** (with Motzkin numbers defined by $M_0 = M_1 = 1$,
   $M_{k+2} = M_{k+1} + \sum_{a=0}^k M_a M_{k-a}$):
   - `mvpFibreCard_decPerm`: $|\mathcal{O}^{\mathrm{MVP}-1}_n(\mathrm{dec}_n)| = M_n$ for all $n$.
   - `mvpFibreCard_splitRightTwoPerm`:
     $|\mathcal{O}^{\mathrm{MVP}-1}_n(\mathrm{split}_{2, n-2})| = 2 M_n - 2 M_{n-1} - M_{n-2}$
     for all $n \ge 2$ (additive $\mathbb{N}$-form: $+ 2 M_{n-1} + M_{n-2} = 2 M_n$).
   - `mvpFibreCard_doubleSwapPerm`: for $\sigma_n = (n-2, n-1, n-4, n-3, n-5, \dots, 0)$ ($n \ge 4$),
     $|\mathcal{O}^{\mathrm{MVP}-1}_n(\sigma_n)| = 4 M_n - 8 M_{n-1} - 2 M_{n-2} + 8 M_{n-3} - M_{n-4}$
     (additive $\mathbb{N}$-form: $+ 8 M_{n-1} + 2 M_{n-2} + M_{n-4} = 4 M_n + 8 M_{n-3}$).
4. **All-$n \ge 10$ refutation** (`doubleSwapPerm_gt_splitRightTwoPerm`, `refute_mvpLargestFibreConjecture`):
   for every $n \ge 10$,
   $|\mathcal{O}^{\mathrm{MVP}-1}_n(\sigma_n)| > |\mathcal{O}^{\mathrm{MVP}-1}_n(\mathrm{split}_{2, n-2})|$,
   refuting `MvpLargestFibreConjecture` for every $n \ge 10$.
5. **Concrete $n = 10$ evaluations** (`splitRightTwo_ten_eq`, `doubleSwap_ten_eq`, `tau_ten_eq`):
   $|\mathcal{O}^{\mathrm{MVP}-1}_{10}(\mathrm{split}_{2, 8})| = 2383$,
   $|\mathcal{O}^{\mathrm{MVP}-1}_{10}(\sigma_{10})| = 2391$, and
   $|\mathcal{O}^{\mathrm{MVP}-1}_{10}(\tau_{10})| = 2400$ for $\tau_{10} = (8,9,7,5,6,4,3,2,1,0)$.
-/

namespace MvpLargestFibre

/-! ## Section 1: Finite Permutations and Literal MVP Parking Process -/

/-- A bijection on `Fin n`, matching `Equiv.Perm (Fin n)`. -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Least index `s ≥ start` in `Fin n` with `spots s = none`, or `none` if none exists. -/
def firstFreeSpotAux {n : Nat} (spots : Fin n → Option (Fin n)) (start : Nat) :
    (i : Nat) → Option (Fin n)
  | 0 => none
  | fuel + 1 =>
    let idx := n - (fuel + 1)
    if h : idx < n then
      if start ≤ idx ∧ spots ⟨idx, h⟩ = none then some ⟨idx, h⟩
      else firstFreeSpotAux spots start fuel
    else none

/-- Canonical least unoccupied spot `≥ start`, matching `PaperLib.Combinatorics.firstFreeSpotFrom`. -/
def firstFreeSpotFrom {n : Nat} (spots : Fin n → Option (Fin n)) (start : Fin n) : Option (Fin n) :=
  firstFreeSpotAux spots start.val n

/-- Update a function on `Fin n` at a single point. -/
def updateFn {α : Type} {n : Nat} (f : Fin n → α) (s : Fin n) (v : α) : Fin n → α :=
  fun x => if x = s then v else f x

/-- One step of MVP parking: `car` parks at `pref`; if occupied by `bumped`, `bumped` moves
to the least unoccupied spot strictly beyond `pref`. Matches `PaperLib.Combinatorics.mvpParkStep`. -/
def mvpParkStep {n : Nat} (spots : Fin n → Option (Fin n)) (car pref : Fin n) :
    Option (Fin n → Option (Fin n)) :=
  match spots pref with
  | none => some (updateFn spots pref (some car))
  | some bumped =>
    let spots₁ := updateFn spots pref (some car)
    (firstFreeSpotFrom spots₁ pref).map fun s => updateFn spots₁ s (some bumped)

/-- Sequential MVP parking prefix for the first `k ≤ n` cars with preference function `p`. -/
def mvpParkPrefix {n : Nat} (p : Fin n → Fin n) : (k : Nat) → k ≤ n → Option (Fin n → Option (Fin n))
  | 0, _ => some (fun _ => none)
  | k + 1, hk =>
    (mvpParkPrefix p k (Nat.le_of_succ_le hk)).bind fun spots =>
      mvpParkStep spots ⟨k, hk⟩ (p ⟨k, hk⟩)

/-- Full `n`-car MVP parking process. -/
def mvpParkProcess {n : Nat} (p : Fin n → Fin n) : Option (Fin n → Option (Fin n)) :=
  mvpParkPrefix p n (Nat.le_refl n)

/-- List-based MVP parking execution for cars `0, 1, ..., ps.length - 1` with preferences `ps`. -/
def mvpParkListAux {n : Nat} (spots : Fin n → Option (Fin n)) (k : Nat) :
    List (Fin n) → Option (Fin n → Option (Fin n))
  | [] => some spots
  | pref :: rest =>
    if hk : k < n then
      (mvpParkStep spots ⟨k, hk⟩ pref).bind fun spots' =>
        mvpParkListAux spots' (k + 1) rest
    else none

def mvpParkList (n : Nat) (ps : List (Fin n)) : Option (Fin n → Option (Fin n)) :=
  mvpParkListAux (fun _ => none) 0 ps

/-- All `Fin n` values `[0, 1, ..., n - 1]`. -/
def allFin (n : Nat) : List (Fin n) :=
  List.finRange n

/-- All `n^k` preference lists of length `k` over `Fin n`. -/
def allPrefs (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (allPrefs n k).flatMap fun p => (allFin n).map fun pref => p ++ [pref]

/-- Decidable equality of street states `Fin n → Option (Fin n)`. -/
def streetEq {n : Nat} (a b : Fin n → Option (Fin n)) : Bool :=
  (allFin n).all fun s => decide (a s = b s)

def optStreetEq {n : Nat} : Option (Fin n → Option (Fin n)) → Option (Fin n → Option (Fin n)) → Bool
  | none, none => true
  | some a, some b => streetEq a b
  | _, _ => false

/-- Exact forward count of length-`k` preference tuples reaching street state `spots`. -/
def fwdCount (n k : Nat) (spots : Fin n → Option (Fin n)) : Nat :=
  ((allPrefs n k).filter fun ps => optStreetEq (mvpParkList n ps) (some spots)).length

/-- Exact MVP outcome fibre cardinality for a permutation `π : FinPerm n`:
the number of preference tuples `p ∈ (Fin n)^n` whose MVP parking outcome is `spots s = some (π s)`. -/
def mvpFibreCard (n : Nat) (π : FinPerm n) : Nat :=
  fwdCount n n (fun s => some (π.toFun s))

/-! ### Canonical Permutations and Conjecture Statement -/

/-- Decreasing permutation `decPerm n`: `i ↦ n - 1 - i`. -/
def decPerm (n : Nat) : FinPerm n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

/-- Split permutation `splitRightTwoPerm n` (`split_{2, n-2}`):
`0 ↦ n - 2`, `1 ↦ n - 1`, `i (≥ 2) ↦ n - 1 - i`.
Matches `PaperLib.Combinatorics.splitRightTwoPerm` verbatim. -/
def splitRightTwoPerm (n : Nat) (hn : 2 ≤ n) : FinPerm n where
  toFun i :=
    if h : i.val < 2 then ⟨n - 2 + i.val, by omega⟩
    else ⟨n - 1 - i.val, by omega⟩
  invFun v :=
    if h : v.val < n - 2 then ⟨n - 1 - v.val, by omega⟩
    else ⟨v.val - (n - 2), by omega⟩
  left_inv i := by
    ext
    by_cases hi : i.val < 2
    · have hnot : ¬ n - 2 + i.val < n - 2 := by omega
      simp [hi, hnot]
    · have hlt : n - 1 - i.val < n - 2 := by omega
      simp [hi, hlt]; omega
  right_inv v := by
    ext
    by_cases hv : v.val < n - 2
    · have hnot : ¬ n - 1 - v.val < 2 := by omega
      simp [hv, hnot]; omega
    · have hlt : v.val - (n - 2) < 2 := by omega
      simp [hv, hlt]; omega

/-- Double-swap permutation `doubleSwapPerm n` ($\sigma_n$, $n \ge 4$):
`0 ↦ n - 2`, `1 ↦ n - 1`, `2 ↦ n - 4`, `3 ↦ n - 3`, `i (≥ 4) ↦ n - 1 - i`. -/
def doubleSwapPerm (n : Nat) (hn : 4 ≤ n) : FinPerm n where
  toFun i :=
    if h0 : i.val < 2 then ⟨n - 2 + i.val, by omega⟩
    else if h1 : i.val < 4 then ⟨n - 4 + (i.val - 2), by omega⟩
    else ⟨n - 1 - i.val, by omega⟩
  invFun v :=
    if h0 : v.val < n - 4 then ⟨n - 1 - v.val, by omega⟩
    else if h1 : v.val < n - 2 then ⟨2 + (v.val - (n - 4)), by omega⟩
    else ⟨v.val - (n - 2), by omega⟩
  left_inv i := by
    ext
    by_cases h0 : i.val < 2
    · have ha : ¬ n - 2 + i.val < n - 4 := by omega
      have hb : ¬ n - 2 + i.val < n - 2 := by omega
      simp [h0, ha, hb]
    · by_cases h1 : i.val < 4
      · have ha : ¬ n - 4 + (i.val - 2) < n - 4 := by omega
        have hb : n - 4 + (i.val - 2) < n - 2 := by omega
        simp [h0, h1, ha, hb]; omega
      · have ha : n - 1 - i.val < n - 4 := by omega
        simp [h0, h1, ha]; omega
  right_inv v := by
    ext
    by_cases h0 : v.val < n - 4
    · have ha : ¬ n - 1 - v.val < 2 := by omega
      have hb : ¬ n - 1 - v.val < 4 := by omega
      simp [h0, ha, hb]; omega
    · by_cases h1 : v.val < n - 2
      · have ha : ¬ 2 + (v.val - (n - 4)) < 2 := by omega
        have hb : 2 + (v.val - (n - 4)) < 4 := by omega
        simp [h0, h1, ha, hb]; omega
      · have ha : v.val - (n - 2) < 2 := by omega
        simp [h0, h1, ha]; omega

/-- The unique global maximizer at `n = 10`, $\tau_{10} = (8, 9, 7, 5, 6, 4, 3, 2, 1, 0)$
(1-indexed: `9 10 8 6 7 5 4 3 2 1`), with fibre size `2400`. -/
def tauPerm10 : FinPerm 10 where
  toFun i :=
    match i.val with
    | 0 => ⟨8, by omega⟩
    | 1 => ⟨9, by omega⟩
    | 2 => ⟨7, by omega⟩
    | 3 => ⟨5, by omega⟩
    | 4 => ⟨6, by omega⟩
    | 5 => ⟨4, by omega⟩
    | 6 => ⟨3, by omega⟩
    | 7 => ⟨2, by omega⟩
    | 8 => ⟨1, by omega⟩
    | _ => ⟨0, by omega⟩
  invFun v :=
    match v.val with
    | 0 => ⟨9, by omega⟩
    | 1 => ⟨8, by omega⟩
    | 2 => ⟨7, by omega⟩
    | 3 => ⟨6, by omega⟩
    | 4 => ⟨5, by omega⟩
    | 5 => ⟨3, by omega⟩
    | 6 => ⟨4, by omega⟩
    | 7 => ⟨2, by omega⟩
    | 8 => ⟨0, by omega⟩
    | _ => ⟨1, by omega⟩
  left_inv i := by
    rcases i with ⟨v, hv⟩
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | rfl | omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | rfl | omega

/-- **Selig–Zhu Conjecture 6.1** (`arXiv:2309.11788`, Conjecture 6.1;
`PaperLib.Combinatorics.MvpLargestFibreConjecture`): for every `n ≥ 6` and every
permutation `π` on `Fin n`, `mvpFibreCard n π ≤ mvpFibreCard n (splitRightTwoPerm n _)`. -/
def MvpLargestFibreConjecture : Prop :=
  ∀ (n : Nat) (hn : 6 ≤ n) (π : FinPerm n),
    mvpFibreCard n π ≤ mvpFibreCard n (splitRightTwoPerm n (by omega))

/-! ## Section 2: Basic Specification of `firstFreeSpotFrom`, `mvpParkList`, and `mvpParkProcess` -/

theorem firstFreeSpotAux_spec {n : Nat} (spots : Fin n → Option (Fin n)) (start : Nat) :
    ∀ (fuel : Nat), fuel ≤ n →
      (∀ s : Fin n, firstFreeSpotAux spots start fuel = some s ↔
        n - fuel ≤ s.val ∧ start ≤ s.val ∧ spots s = none ∧
        ∀ t : Fin n, n - fuel ≤ t.val → start ≤ t.val → t.val < s.val → spots t ≠ none) ∧
      (firstFreeSpotAux spots start fuel = none ↔
        ∀ t : Fin n, n - fuel ≤ t.val → start ≤ t.val → spots t ≠ none)
  | 0, _ => by
    constructor
    · intro s; simp [firstFreeSpotAux]; omega
    · simp [firstFreeSpotAux]; intro t ht; omega
  | fuel + 1, hf => by
    have hidx_lt : n - (fuel + 1) < n := by omega
    have hsucc : n - fuel = n - (fuel + 1) + 1 := by omega
    have ih := firstFreeSpotAux_spec spots start fuel (by omega)
    unfold firstFreeSpotAux
    rw [dite_eq_left hidx_lt]
    by_cases hcond : start ≤ n - (fuel + 1) ∧ spots ⟨n - (fuel + 1), hidx_lt⟩ = none
    · rw [ite_eq_left hcond]
      constructor
      · intro s
        constructor
        · intro hs
          injection hs with hs
          subst hs
          refine ⟨Nat.le_refl _, hcond.1, hcond.2, ?_⟩
          intro t ht _ hlt; dsimp only at hlt; omega
        · rintro ⟨hle, hst, hsp, hmin⟩
          by_cases heq : s.val = n - (fuel + 1)
          · exact congrArg some (Fin.ext heq.symm)
          · exfalso
            exact hmin ⟨n - (fuel + 1), hidx_lt⟩ (Nat.le_refl _) hcond.1 (by dsimp only; omega) hcond.2
      · constructor
        · intro h; cases h
        · intro hall
          exfalso
          exact hall ⟨n - (fuel + 1), hidx_lt⟩ (Nat.le_refl _) hcond.1 hcond.2
    · rw [ite_eq_right hcond]
      constructor
      · intro s
        rw [ih.1 s]
        constructor
        · rintro ⟨hle, hst, hsp, hmin⟩
          refine ⟨by omega, hst, hsp, ?_⟩
          intro t ht1 ht2 hlt
          by_cases heq : t.val = n - (fuel + 1)
          · intro htsp
            apply hcond
            refine ⟨by omega, ?_⟩
            have : (⟨n - (fuel + 1), hidx_lt⟩ : Fin n) = t := Fin.ext heq.symm
            rw [this]; exact htsp
          · exact hmin t (by omega) ht2 hlt
        · rintro ⟨hle, hst, hsp, hmin⟩
          have hne : s.val ≠ n - (fuel + 1) := by
            intro heq
            apply hcond
            refine ⟨by omega, ?_⟩
            have : (⟨n - (fuel + 1), hidx_lt⟩ : Fin n) = s := Fin.ext heq.symm
            rw [this]; exact hsp
          refine ⟨by omega, hst, hsp, fun t ht1 ht2 hlt => hmin t (by omega) ht2 hlt⟩
      · rw [ih.2]
        constructor
        · intro hall t ht1 ht2
          by_cases heq : t.val = n - (fuel + 1)
          · intro htsp
            apply hcond
            refine ⟨by omega, ?_⟩
            have : (⟨n - (fuel + 1), hidx_lt⟩ : Fin n) = t := Fin.ext heq.symm
            rw [this]; exact htsp
          · exact hall t (by omega) ht2
        · intro hall t ht1 ht2
          exact hall t (by omega) ht2

theorem firstFreeSpotFrom_eq_some_iff {n : Nat} {spots : Fin n → Option (Fin n)} {start s : Fin n} :
    firstFreeSpotFrom spots start = some s ↔
      start.val ≤ s.val ∧ spots s = none ∧
      ∀ t : Fin n, start.val ≤ t.val → t.val < s.val → spots t ≠ none := by
  unfold firstFreeSpotFrom
  have h := (firstFreeSpotAux_spec spots start.val n (Nat.le_refl n)).1 s
  simp only [Nat.sub_self, Nat.zero_le, true_and] at h
  exact ⟨fun h1 => let ⟨a, b, c⟩ := h.mp h1; ⟨a, b, fun t ht1 ht2 => c t trivial ht1 ht2⟩,
         fun ⟨a, b, c⟩ => h.mpr ⟨a, b, fun t _ ht1 ht2 => c t ht1 ht2⟩⟩

theorem streetEq_true_iff {n : Nat} (a b : Fin n → Option (Fin n)) :
    streetEq a b = true ↔ a = b := by
  unfold streetEq allFin
  rw [List.all_eq_true]
  constructor
  · intro h
    funext s
    have hs := h s (List.mem_finRange s)
    exact of_decide_eq_true hs
  · intro h s _
    subst h; simp

theorem optStreetEq_true_iff {n : Nat} (a b : Option (Fin n → Option (Fin n))) :
    optStreetEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [optStreetEq, streetEq_true_iff]

theorem mvpParkListAux_append {n : Nat} (spots : Fin n → Option (Fin n)) (k : Nat)
    (p q : List (Fin n)) :
    mvpParkListAux spots k (p ++ q) =
      (mvpParkListAux spots k p).bind fun spots' => mvpParkListAux spots' (k + p.length) q := by
  induction p generalizing spots k with
  | nil => simp [mvpParkListAux]
  | cons pref rest ih =>
    simp only [List.cons_append, mvpParkListAux, List.length_cons]
    by_cases hk : k < n
    · simp only [dite_eq_left hk]
      cases hstep : mvpParkStep spots ⟨k, hk⟩ pref with
      | none => simp
      | some spots' =>
        simp only [Option.bind_some]
        rw [ih spots' (k + 1)]
        have : k + 1 + rest.length = k + (rest.length + 1) := by omega
        rw [this]
    · simp only [dite_eq_right hk, Option.bind_none]

theorem mvpParkList_snoc {n : Nat} (p : List (Fin n)) (pref : Fin n) (hp : p.length < n) :
    mvpParkList n (p ++ [pref]) =
      (mvpParkList n p).bind fun spots => mvpParkStep spots ⟨p.length, hp⟩ pref := by
  unfold mvpParkList
  rw [mvpParkListAux_append]
  cases h : mvpParkListAux (fun _ => none) 0 p with
  | none => simp
  | some spots =>
    simp only [Option.bind_some, Nat.zero_add, mvpParkListAux, dite_eq_left hp]
    cases mvpParkStep spots ⟨p.length, hp⟩ pref <;> rfl

/-- Exact bridge between `mvpParkList` and `mvpParkPrefix`: for any preference function `p : Fin n → Fin n`
and any `k ≤ n`, `mvpParkList n ((List.finRange k).map (fun i => p ⟨i.val, ...⟩)) = mvpParkPrefix p k hk`. -/
theorem mvpParkList_eq_mvpParkPrefix {n : Nat} (p : Fin n → Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      mvpParkList n ((List.finRange k).map fun i => p ⟨i.val, by omega⟩) = mvpParkPrefix p k hk
  | 0, _ => by simp [mvpParkList, mvpParkListAux, mvpParkPrefix]
  | k + 1, hk => by
    have hfr : List.finRange (k + 1) =
        (List.finRange k).map (fun i => ⟨i.val, by omega⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
      rw [List.finRange_succ_last]
      rfl
    have hmap : ((List.finRange (k + 1)).map fun i => p ⟨i.val, by omega⟩) =
        ((List.finRange k).map fun i => p ⟨i.val, by omega⟩) ++ [p ⟨k, hk⟩] := by
      rw [hfr, List.map_append, List.map_map]
      rfl
    rw [hmap]
    have hlen : ((List.finRange k).map fun i => p ⟨i.val, by omega⟩).length = k := by
      simp [List.length_finRange]
    rw [mvpParkList_snoc _ _ (by omega)]
    rw [mvpParkList_eq_mvpParkPrefix p k (Nat.le_of_succ_le hk)]
    simp only [mvpParkPrefix]
    cases mvpParkPrefix p k (Nat.le_of_succ_le hk) with
    | none => rfl
    | some spots =>
      simp only [Option.bind_some]
      congr 1
      exact Fin.ext hlen

/-- `mvpParkList` on `List.ofFn p` equals `mvpParkProcess p`. -/
theorem mvpParkList_ofFn_eq_mvpParkProcess {n : Nat} (p : Fin n → Fin n) :
    mvpParkList n (List.ofFn p) = mvpParkProcess p := by
  have hof : List.ofFn p = (List.finRange n).map fun i => p ⟨i.val, i.isLt⟩ := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · simp [hi]
    · simp [hi]
  rw [hof]
  exact mvpParkList_eq_mvpParkPrefix p n (Nat.le_refl n)

/-! ## Section 3: Street State Invariants and Backward-MVP Step Bijection -/

/-- A street state `spots : Fin n → Option (Fin n)` is a `k`-car state (`HasCars k spots`) if it
contains cars `0, 1, ..., k - 1` bijectively across some `k` spots and `none` elsewhere. -/
def HasCars {n : Nat} (k : Nat) (spots : Fin n → Option (Fin n)) : Prop :=
  (∀ s c, spots s = some c → c.val < k) ∧
  (∀ c : Fin n, c.val < k → ∃ s : Fin n, spots s = some c) ∧
  (∀ s₁ s₂ c, spots s₁ = some c → spots s₂ = some c → s₁ = s₂)

theorem hasCars_empty {n : Nat} : HasCars (n := n) 0 (fun _ => none) :=
  ⟨(fun _ _ h => by cases h), (fun _ h => by omega), (fun _ _ _ h => by cases h)⟩

theorem mvpParkStep_hasCars {n k : Nat} (hk : k < n) {spots spots' : Fin n → Option (Fin n)}
    {pref : Fin n} (h : HasCars k spots) (hstep : mvpParkStep spots ⟨k, hk⟩ pref = some spots') :
    HasCars (k + 1) spots' := by
  obtain ⟨hlt, hex, hinj⟩ := h
  unfold mvpParkStep at hstep
  cases hsp : spots pref with
  | none =>
    rw [hsp] at hstep
    injection hstep with hs'; subst hs'
    refine ⟨?_, ?_, ?_⟩
    · intro s c hs
      unfold updateFn at hs
      by_cases hEq : s = pref
      · rw [ite_eq_left hEq] at hs; injection hs with hc; subst hc; dsimp only; omega
      · rw [ite_eq_right hEq] at hs; have := hlt s c hs; omega
    · intro c hc
      by_cases hck : c.val = k
      · exact ⟨pref, by unfold updateFn; simp; exact Fin.ext hck.symm⟩
      · obtain ⟨s, hs⟩ := hex c (by omega)
        have hne : s ≠ pref := fun heq => by rw [heq, hsp] at hs; cases hs
        exact ⟨s, by unfold updateFn; rw [ite_eq_right hne]; exact hs⟩
    · intro s₁ s₂ c h₁ h₂
      unfold updateFn at h₁ h₂
      by_cases e1 : s₁ = pref <;> by_cases e2 : s₂ = pref
      · exact e1.trans e2.symm
      · rw [ite_eq_left e1] at h₁; rw [ite_eq_right e2] at h₂
        injection h₁ with hc; subst hc; have := hlt s₂ _ h₂; dsimp only at this; omega
      · rw [ite_eq_right e1] at h₁; rw [ite_eq_left e2] at h₂
        injection h₂ with hc; subst hc; have := hlt s₁ _ h₁; dsimp only at this; omega
      · rw [ite_eq_right e1] at h₁; rw [ite_eq_right e2] at h₂
        exact hinj s₁ s₂ c h₁ h₂
  | some bumped =>
    rw [hsp] at hstep; dsimp only at hstep
    cases hff : firstFreeSpotFrom (updateFn spots pref (some ⟨k, hk⟩)) pref with
    | none => rw [hff] at hstep; cases hstep
    | some s₀ =>
      rw [hff] at hstep; simp only [Option.map_some] at hstep
      injection hstep with hs'; subst hs'
      have hspec := firstFreeSpotFrom_eq_some_iff.mp hff
      have hs₀_ne : s₀ ≠ pref := by
        intro heq; subst heq; have h2 := hspec.2.1; unfold updateFn at h2; simp at h2
      have hs₀_none : spots s₀ = none := by
        have h2 := hspec.2.1; unfold updateFn at h2; rw [ite_eq_right hs₀_ne] at h2; exact h2
      have hbumped_lt : bumped.val < k := hlt pref bumped hsp
      refine ⟨?_, ?_, ?_⟩
      · intro s c hs
        unfold updateFn at hs
        by_cases e1 : s = s₀
        · rw [ite_eq_left e1] at hs; injection hs with hc; subst hc; omega
        · rw [ite_eq_right e1] at hs
          by_cases e2 : s = pref
          · rw [ite_eq_left e2] at hs; injection hs with hc; subst hc; dsimp only; omega
          · rw [ite_eq_right e2] at hs; have := hlt s c hs; omega
      · intro c hc
        by_cases hck : c.val = k
        · refine ⟨pref, ?_⟩
          unfold updateFn
          rw [ite_eq_right hs₀_ne.symm, ite_eq_left rfl]
          exact congrArg some (Fin.ext hck.symm)
        · by_cases hcb : c = bumped
          · subst hcb; exact ⟨s₀, by unfold updateFn; simp⟩
          · obtain ⟨s, hs⟩ := hex c (by omega)
            have e1 : s ≠ s₀ := fun h => by rw [h, hs₀_none] at hs; cases hs
            have e2 : s ≠ pref := fun h => by
              rw [h, hsp] at hs; injection hs with h'; exact hcb h'.symm
            exact ⟨s, by unfold updateFn; rw [ite_eq_right e1, ite_eq_right e2]; exact hs⟩
      · intro s₁ s₂ c h₁ h₂
        unfold updateFn at h₁ h₂
        by_cases a1 : s₁ = s₀ <;> by_cases a2 : s₂ = s₀
        · exact a1.trans a2.symm
        · rw [ite_eq_left a1] at h₁; rw [ite_eq_right a2] at h₂
          injection h₁ with hc; subst hc
          by_cases b2 : s₂ = pref
          · rw [ite_eq_left b2] at h₂; injection h₂ with h'; have : k = bumped.val := congrArg Fin.val h'; omega
          · rw [ite_eq_right b2] at h₂
            have := hinj pref s₂ bumped hsp h₂; exact absurd this.symm b2
        · rw [ite_eq_right a1] at h₁; rw [ite_eq_left a2] at h₂
          injection h₂ with hc; subst hc
          by_cases b1 : s₁ = pref
          · rw [ite_eq_left b1] at h₁; injection h₁ with h'; have : k = bumped.val := congrArg Fin.val h'; omega
          · rw [ite_eq_right b1] at h₁
            have := hinj pref s₁ bumped hsp h₁; exact absurd this.symm b1
        · rw [ite_eq_right a1] at h₁; rw [ite_eq_right a2] at h₂
          by_cases b1 : s₁ = pref <;> by_cases b2 : s₂ = pref
          · exact b1.trans b2.symm
          · rw [ite_eq_left b1] at h₁; rw [ite_eq_right b2] at h₂
            injection h₁ with hc; subst hc; have := hlt s₂ _ h₂; dsimp only at this; omega
          · rw [ite_eq_right b1] at h₁; rw [ite_eq_left b2] at h₂
            injection h₂ with hc; subst hc; have := hlt s₁ _ h₁; dsimp only at this; omega
          · rw [ite_eq_right b1] at h₁; rw [ite_eq_right b2] at h₂
            exact hinj s₁ s₂ c h₁ h₂

theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (nil : P []) (append_singleton : ∀ (l : List α) (a : α), P l → P (l ++ [a])) :
    ∀ l : List α, P l := by
  intro l
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a t ih => simpa [List.reverse_cons] using append_singleton t.reverse a ih
  simpa [List.reverse_reverse] using hrev l.reverse

theorem mvpParkList_hasCars {n : Nat} :
    ∀ (k : Nat) (p : List (Fin n)) (spots : Fin n → Option (Fin n)),
      p.length = k → mvpParkList n p = some spots → HasCars k spots := by
  intro k p
  induction p using list_reverse_ind generalizing k with
  | nil =>
    intro spots hk h
    subst hk
    simp [mvpParkList, mvpParkListAux] at h
    subst h
    exact hasCars_empty
  | append_singleton p pref ih =>
    intro spots hk h
    have hlen : p.length + 1 = k := by simpa using hk
    subst hlen
    by_cases hlt : p.length < n
    · rw [mvpParkList_snoc p pref hlt] at h
      cases hp : mvpParkList n p with
      | none => rw [hp] at h; cases h
      | some prev =>
        rw [hp] at h; simp only [Option.bind_some] at h
        exact mvpParkStep_hasCars hlt (ih p.length prev rfl hp) h
    · unfold mvpParkList at h
      rw [mvpParkListAux_append] at h
      cases hp : mvpParkListAux (fun _ => none) 0 p with
      | none => rw [hp] at h; cases h
      | some prev =>
        rw [hp] at h; simp only [Option.bind_some, Nat.zero_add, mvpParkListAux, dite_eq_right hlt] at h
        cases h

theorem mvpParkList_length_le {n : Nat} (p : List (Fin n)) (spots : Fin n → Option (Fin n))
    (h : mvpParkList n p = some spots) : p.length ≤ n := by
  induction p using list_reverse_ind generalizing spots with
  | nil => simp
  | append_singleton p pref ih =>
    unfold mvpParkList at h
    rw [mvpParkListAux_append] at h
    cases hp : mvpParkListAux (fun _ => none) 0 p with
    | none => rw [hp] at h; cases h
    | some prev =>
      rw [hp] at h; simp only [Option.bind_some, Nat.zero_add, mvpParkListAux] at h
      by_cases hlt : p.length < n
      · simp; omega
      · rw [dite_eq_right hlt] at h; cases h

/-- Exact characterization of which `(prev, pref)` satisfy `mvpParkStep prev k pref = some spots`
when `prev` has cars `0..k-1` and `spots` has car `k` at `s`. -/
theorem mvpParkStep_eq_some_iff {n k : Nat} (hk : k < n)
    {prev spots : Fin n → Option (Fin n)} {pref s : Fin n}
    (hprev : HasCars k prev) (hs : spots s = some ⟨k, hk⟩) :
    mvpParkStep prev ⟨k, hk⟩ pref = some spots ↔
      pref = s ∧
      (prev = updateFn spots s none ∨
        ∃ (t : Fin n) (c : Fin n),
          s.val < t.val ∧ spots t = some c ∧
          (∀ u : Fin n, s.val < u.val → u.val < t.val → spots u ≠ none) ∧
          prev = updateFn (updateFn spots s (some c)) t none) := by
  constructor
  · intro hstep
    have hsp_cars := mvpParkStep_hasCars hk hprev hstep
    unfold mvpParkStep at hstep
    cases hpp : prev pref with
    | none =>
      rw [hpp] at hstep; injection hstep with hEq
      have hpref_eq_s : pref = s := by
        have h1 : spots pref = some ⟨k, hk⟩ := by rw [← hEq]; unfold updateFn; simp
        exact hsp_cars.2.2 pref s ⟨k, hk⟩ h1 hs
      subst hpref_eq_s
      refine ⟨rfl, Or.inl ?_⟩
      funext x
      unfold updateFn
      by_cases hx : x = pref
      · rw [ite_eq_left hx, hx, hpp]
      · rw [ite_eq_right hx, ← hEq]; unfold updateFn; rw [ite_eq_right hx]
    | some bumped =>
      rw [hpp] at hstep; dsimp only at hstep
      cases hff : firstFreeSpotFrom (updateFn prev pref (some ⟨k, hk⟩)) pref with
      | none => rw [hff] at hstep; cases hstep
      | some t =>
        rw [hff] at hstep; simp only [Option.map_some] at hstep
        injection hstep with hEq
        have hspec := firstFreeSpotFrom_eq_some_iff.mp hff
        have ht_ne : t ≠ pref := by
          intro h; subst h; have := hspec.2.1; unfold updateFn at this; simp at this
        have ht_gt : pref.val < t.val := by
          have := hspec.1; have hne : t.val ≠ pref.val := fun h => ht_ne (Fin.ext h); omega
        have hpref_eq_s : pref = s := by
          have h1 : spots pref = some ⟨k, hk⟩ := by
            rw [← hEq]; unfold updateFn; rw [ite_eq_right ht_ne.symm, ite_eq_left rfl]
          exact hsp_cars.2.2 pref s ⟨k, hk⟩ h1 hs
        subst hpref_eq_s
        have hst : spots t = some bumped := by
          rw [← hEq]; unfold updateFn; simp
        have ht_none : prev t = none := by
          have := hspec.2.1; unfold updateFn at this; rw [ite_eq_right ht_ne] at this; exact this
        refine ⟨rfl, Or.inr ⟨t, bumped, ht_gt, hst, ?_, ?_⟩⟩
        · intro u hu1 hu2
          have hne1 : u ≠ t := fun h => by subst h; omega
          have hne2 : u ≠ pref := fun h => by subst h; omega
          have h3 := hspec.2.2 u (by omega) hu2
          rw [← hEq]; unfold updateFn; rw [ite_eq_right hne1, ite_eq_right hne2]
          unfold updateFn at h3; rw [ite_eq_right hne2] at h3; exact h3
        · funext x
          unfold updateFn
          by_cases hx1 : x = t
          · rw [ite_eq_left hx1, hx1, ht_none]
          · rw [ite_eq_right hx1]
            by_cases hx2 : x = pref
            · rw [ite_eq_left hx2, hx2, hpp]
            · rw [ite_eq_right hx2, ← hEq]; unfold updateFn; rw [ite_eq_right hx1, ite_eq_right hx2]
  · rintro ⟨rfl, hcases⟩
    rcases hcases with rfl | ⟨t, c, ht_gt, hst, hmid, rfl⟩
    · unfold mvpParkStep
      have hnone : updateFn spots pref none pref = none := by unfold updateFn; simp
      rw [hnone]; dsimp only; congr 1
      funext x; unfold updateFn
      by_cases hx : x = pref
      · rw [ite_eq_left hx, hx, hs]
      · rw [ite_eq_right hx, ite_eq_right hx]
    · have ht_ne : t ≠ pref := fun h => by subst h; omega
      unfold mvpParkStep
      have hocc : updateFn (updateFn spots pref (some c)) t none pref = some c := by
        unfold updateFn; rw [ite_eq_right ht_ne.symm, ite_eq_left rfl]
      rw [hocc]; dsimp only
      have hff : firstFreeSpotFrom
          (updateFn (updateFn (updateFn spots pref (some c)) t none) pref (some ⟨k, hk⟩)) pref = some t := by
        rw [firstFreeSpotFrom_eq_some_iff]
        refine ⟨by omega, ?_, ?_⟩
        · unfold updateFn; rw [ite_eq_right ht_ne, ite_eq_left rfl]
        · intro u hu1 hu2
          unfold updateFn
          by_cases hup : u = pref
          · rw [ite_eq_left hup]; simp
          · rw [ite_eq_right hup]
            have hut : u ≠ t := fun h => by subst h; omega
            rw [ite_eq_right hut, ite_eq_right hup]
            exact hmid u (by omega) hu2
      rw [hff]; simp only [Option.map_some]; congr 1
      funext x; unfold updateFn
      by_cases hx1 : x = t
      · rw [ite_eq_left hx1, hx1, hst]
      · rw [ite_eq_right hx1]
        by_cases hx2 : x = pref
        · rw [ite_eq_left hx2, hx2, hs]
        · rw [ite_eq_right hx2, ite_eq_right hx1, ite_eq_right hx2]

/-! ## Section 4: `List (Option Nat)` Backward-MVP Counter and Exact Equivalence -/

/-- Extract all present car IDs from a `List (Option Nat)` street state. -/
def carsOf (st : List (Option Nat)) : List Nat :=
  st.filterMap id

/-- Maximum element of a nonempty `List Nat` (0 if empty). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Index of the first occurrence of `target` in a list (returns `l.length` if absent). -/
def indexOfOpt {α : Type} [DecidableEq α] (target : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = target then 0 else 1 + indexOfOpt target xs

/-- Collect all bump-target pairs `(t, c)` with `t > s` up to the first `none` after index `s`. -/
def bumpTargetsFrom (st : List (Option Nat)) (s : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    let t := st.length - (fuel + 1)
    if t ≤ s then bumpTargetsFrom st s fuel
    else
      match st[t]? with
      | some (some c) => (t, c) :: bumpTargetsFrom st s fuel
      | _ => []

/-- All backward-MVP predecessor states of `st` obtained by undoing the maximum car `m` at spot `s`. -/
def undoSteps (st : List (Option Nat)) : List (List (Option Nat)) :=
  match carsOf st with
  | [] => []
  | cs =>
    let m := listMax cs
    let s := indexOfOpt (some m) st
    let noBump := st.set s none
    let bumps := (bumpTargetsFrom st s st.length).map fun (t, c) =>
      (st.set s (some c)).set t none
    noBump :: bumps

/-- Recursive backward-MVP counter fueled by `fuel` (use `fuel = (carsOf st).length`). -/
def undoCount : Nat → List (Option Nat) → Nat
  | 0, _ => 1
  | fuel + 1, st =>
    if (carsOf st).isEmpty then 1
    else ((undoSteps st).map (undoCount fuel)).sum

/-- Convert a `Fin n → Option (Fin n)` street state to `List (Option Nat)`. -/
def toListState {n : Nat} (spots : Fin n → Option (Fin n)) : List (Option Nat) :=
  (allFin n).map fun s => (spots s).map Fin.val

/-! ### Helper Lemmas on `List` Operations and `toListState` -/

theorem toListState_length {n : Nat} (spots : Fin n → Option (Fin n)) :
    (toListState spots).length = n := by
  simp [toListState, allFin, List.length_finRange]

theorem toListState_getElem? {n : Nat} (spots : Fin n → Option (Fin n)) (i : Nat) :
    (toListState spots)[i]? =
      if h : i < n then some ((spots ⟨i, h⟩).map Fin.val) else none := by
  unfold toListState allFin
  by_cases h : i < n
  · rw [dite_eq_left h, List.getElem?_map, List.getElem?_eq_getElem (by simp [List.length_finRange]; omega)]; simp
  · rw [dite_eq_right h, List.getElem?_eq_none]; simp [List.length_finRange]; omega

theorem toListState_updateFn {n : Nat} (spots : Fin n → Option (Fin n)) (s : Fin n)
    (v : Option (Fin n)) :
    toListState (updateFn spots s v) = (toListState spots).set s.val (v.map Fin.val) := by
  apply List.ext_getElem?
  intro i
  rw [toListState_getElem?, List.getElem?_set]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    by_cases heq : s.val = i
    · have hs : (⟨i, hi⟩ : Fin n) = s := Fin.ext heq.symm
      rw [ite_eq_left heq, ite_eq_left (by rw [toListState_length]; omega)]
      simp [updateFn, hs]
    · rw [ite_eq_right heq, toListState_getElem?, dite_eq_left hi]
      have hne : (⟨i, hi⟩ : Fin n) ≠ s := fun h => heq (congrArg Fin.val h).symm
      simp [updateFn, hne]
  · rw [dite_eq_right hi]
    by_cases heq : s.val = i
    · omega
    · rw [ite_eq_right heq, toListState_getElem?, dite_eq_right hi]

theorem mem_carsOf_iff (st : List (Option Nat)) (x : Nat) :
    x ∈ carsOf st ↔ some x ∈ st := by
  unfold carsOf
  simp [List.mem_filterMap]

theorem listMax_mem {l : List Nat} (hne : l ≠ []) : listMax l ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp [listMax]
    | cons b r =>
      unfold listMax
      have hmem := ih (by simp)
      by_cases h : a ≤ listMax (b :: r)
      · rw [Nat.max_eq_right h]; exact List.mem_cons_of_mem a hmem
      · rw [Nat.max_eq_left (by omega)]; exact List.mem_cons_self

theorem le_listMax {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    unfold listMax
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hxt) (Nat.le_max_right _ _)

theorem listMax_eq_of_mem_of_le {l : List Nat} {m : Nat} (hm : m ∈ l)
    (hle : ∀ x ∈ l, x ≤ m) : listMax l = m := by
  have h1 : m ≤ listMax l := le_listMax hm
  have hne : l ≠ [] := fun h => by subst h; cases hm
  have h2 : listMax l ≤ m := hle (listMax l) (listMax_mem hne)
  omega

theorem indexOfOpt_spec {α : Type} [DecidableEq α] (target : α) :
    ∀ (l : List α) (i : Nat),
      l[i]? = some target → (∀ j < i, l[j]? ≠ some target) → indexOfOpt target l = i
  | [], _, h, _ => by simp at h
  | x :: xs, 0, h, _ => by
    simp at h; subst h; simp [indexOfOpt]
  | x :: xs, i + 1, h, hmin => by
    have hne : x ≠ target := by
      intro heq; subst heq; exact hmin 0 (Nat.zero_lt_succ i) rfl
    simp only [indexOfOpt, ite_eq_right hne]
    rw [Nat.add_comm 1]
    congr 1
    apply indexOfOpt_spec target xs i (by simpa using h)
    intro j hj
    exact hmin (j + 1) (Nat.succ_lt_succ hj)

theorem indexOfOpt_lt_length {α : Type} [DecidableEq α] {target : α} {l : List α}
    (h : target ∈ l) : indexOfOpt target l < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold indexOfOpt
    by_cases hx : x = target
    · rw [ite_eq_left hx]; simp
    · rw [ite_eq_right hx]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · have := ih hxs; simp; omega

theorem getElem?_indexOfOpt {α : Type} [DecidableEq α] {target : α} {l : List α}
    (h : target ∈ l) : l[indexOfOpt target l]? = some target := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold indexOfOpt
    by_cases hx : x = target
    · rw [ite_eq_left hx]; subst hx; rfl
    · rw [ite_eq_right hx]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · rw [Nat.add_comm 1]; simpa using ih hxs

theorem bumpTargetsFrom_spec (st : List (Option Nat)) (s : Nat) :
    ∀ (fuel : Nat), fuel ≤ st.length →
      (∀ t c, (t, c) ∈ bumpTargetsFrom st s fuel ↔
        st.length - fuel ≤ t ∧ s < t ∧ t < st.length ∧
        st[t]? = some (some c) ∧
        ∀ u, st.length - fuel ≤ u → s < u → u < t → st[u]? ≠ some none) ∧
      (bumpTargetsFrom st s fuel).Nodup
  | 0, _ => by
    constructor
    · intro t c; simp [bumpTargetsFrom]; omega
    · simp [bumpTargetsFrom]
  | fuel + 1, hf => by
    have ih := bumpTargetsFrom_spec st s fuel (by omega)
    have hstep : st.length - fuel = st.length - (fuel + 1) + 1 := by omega
    unfold bumpTargetsFrom
    by_cases hle : st.length - (fuel + 1) ≤ s
    · rw [ite_eq_left hle]
      refine ⟨fun t c => ?_, ih.2⟩
      rw [ih.1 t c]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by omega, h2, h3, h4, fun u _ hu2 hu3 => h5 u (by omega) hu2 hu3⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by omega, h2, h3, h4, fun u hu1 hu2 hu3 => h5 u (by omega) hu2 hu3⟩
    · rw [ite_eq_right hle]
      have hidx_lt : st.length - (fuel + 1) < st.length := by omega
      cases hget : st[st.length - (fuel + 1)]? with
      | none =>
        have : st.length - (fuel + 1) ≥ st.length := List.getElem?_eq_none_iff.mp hget
        omega
      | some ov =>
        cases ov with
        | none =>
          simp only
          refine ⟨fun t c => ?_, List.nodup_nil⟩
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨h1, h2, h3, h4, h5⟩
          by_cases heq : t = st.length - (fuel + 1)
          · rw [heq, hget] at h4; cases h4
          · exact h5 (st.length - (fuel + 1)) (Nat.le_refl _) (by omega) (by omega) hget
        | some c₀ =>
          simp only
          refine ⟨fun t c => ?_, ?_⟩
          · rw [List.mem_cons, ih.1 t c]
            constructor
            · rintro (heq | ⟨h1, h2, h3, h4, h5⟩)
              · injection heq with ht hc; subst ht; subst hc
                refine ⟨Nat.le_refl _, by omega, hidx_lt, hget, fun u hu1 _ hu3 => by omega⟩
              · refine ⟨by omega, h2, h3, h4, ?_⟩
                intro u hu1 hu2 hu3
                by_cases hue : u = st.length - (fuel + 1)
                · rw [hue, hget]; intro hc; cases hc
                · exact h5 u (by omega) hu2 hu3
            · rintro ⟨h1, h2, h3, h4, h5⟩
              by_cases heq : t = st.length - (fuel + 1)
              · left; subst heq; rw [hget] at h4; injection h4 with h4; injection h4 with hc; subst hc; rfl
              · right; refine ⟨by omega, h2, h3, h4, fun u hu1 hu2 hu3 => h5 u (by omega) hu2 hu3⟩
          · rw [List.nodup_cons]
            refine ⟨?_, ih.2⟩
            intro hmem
            have h1 := ((ih.1 (st.length - (fuel + 1)) c₀).mp hmem).1
            omega

theorem mem_bumpTargetsFrom_iff (st : List (Option Nat)) (s t c : Nat) :
    (t, c) ∈ bumpTargetsFrom st s st.length ↔
      s < t ∧ t < st.length ∧ st[t]? = some (some c) ∧
      ∀ u, s < u → u < t → st[u]? ≠ some none := by
  have h := (bumpTargetsFrom_spec st s st.length (Nat.le_refl _)).1 t c
  simp only [Nat.sub_self, Nat.zero_le, true_and] at h
  exact ⟨fun h1 => let ⟨a, b, c, d⟩ := h.mp h1; ⟨a, b, c, fun u hu1 hu2 => d u trivial hu1 hu2⟩,
         fun ⟨a, b, c, d⟩ => h.mpr ⟨a, b, c, fun u _ hu1 hu2 => d u hu1 hu2⟩⟩

/-! ### Exact Bijection Theorem: `fwdCount n k spots = undoCount k (toListState spots)` -/

theorem list_filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

theorem list_filter_map_length {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter fun x => p (f x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

theorem filter_length_eq_sum_of_partition {α β : Type}
    (xs : List α) (ys : List β) (hy : ys.Nodup)
    (P : α → Bool) (Q : β → α → Bool)
    (hpart : ∀ x ∈ xs, P x = true ↔ ∃ y ∈ ys, Q y x = true)
    (hdisj : ∀ x ∈ xs, ∀ y₁ ∈ ys, ∀ y₂ ∈ ys, Q y₁ x = true → Q y₂ x = true → y₁ = y₂) :
    (xs.filter P).length = (ys.map fun y => (xs.filter (Q y)).length).sum := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    clear hpart hdisj hy
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons x rest ih =>
    have ih' := ih (fun a ha => hpart a (List.mem_cons_of_mem x ha))
                   (fun a ha => hdisj a (List.mem_cons_of_mem x ha))
    simp only [List.filter_cons]
    by_cases hPx : P x = true
    · rw [ite_eq_left hPx, List.length_cons, ih']
      obtain ⟨y₀, hy₀, hQy₀⟩ := (hpart x List.mem_cons_self).mp hPx
      have huniq : ∀ y ∈ ys, Q y x = true ↔ y = y₀ := fun y hy =>
        ⟨fun h => hdisj x List.mem_cons_self y hy y₀ hy₀ h hQy₀, fun h => h ▸ hQy₀⟩
      clear hpart hdisj ih' ih hPx
      induction ys with
      | nil => cases hy₀
      | cons y ys' ihy =>
        rw [List.nodup_cons] at hy
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hy₀ with rfl | hy₀'
        · rw [ite_eq_left hQy₀, List.length_cons]
          have hrest : (ys'.map fun z => (if Q z x = true then x :: rest.filter (Q z) else rest.filter (Q z)).length) =
              (ys'.map fun z => (rest.filter (Q z)).length) := by
            apply List.map_congr_left
            intro z hz
            have hne : z ≠ y₀ := fun h => hy.1 (h ▸ hz)
            have hzf : Q z x ≠ true := fun h => hne ((huniq z (List.mem_cons_of_mem y₀ hz)).mp h)
            rw [ite_eq_right hzf]
          rw [hrest]; omega
        · have hne : y ≠ y₀ := fun h => hy.1 (h ▸ hy₀')
          have hyf : Q y x ≠ true := fun h => hne ((huniq y List.mem_cons_self).mp h)
          rw [ite_eq_right hyf]
          have hih := ihy hy.2 hy₀' (fun z hz => huniq z (List.mem_cons_of_mem y hz))
          omega
    · rw [ite_eq_right hPx, ih']
      have hnone : ∀ y ∈ ys, Q y x ≠ true := fun y hy hQ =>
        hPx ((hpart x List.mem_cons_self).mpr ⟨y, hy, hQ⟩)
      congr 1
      apply List.map_congr_left
      intro y hy
      rw [ite_eq_right (hnone y hy)]

theorem length_of_mem_allPrefs {n : Nat} :
    ∀ {k : Nat} {p : List (Fin n)}, p ∈ allPrefs n k → p.length = k
  | 0, p, h => by simp [allPrefs] at h; subst h; rfl
  | k + 1, p, h => by
    simp only [allPrefs, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨q, hq, _, _, rfl⟩
    simp [length_of_mem_allPrefs hq]

theorem hasCars_carsOf_nonempty {n k : Nat} (hk : k < n) {spots : Fin n → Option (Fin n)}
    (hc : HasCars (k + 1) spots) :
    carsOf (toListState spots) ≠ [] ∧
    listMax (carsOf (toListState spots)) = k := by
  obtain ⟨s, hs⟩ := hc.2.1 ⟨k, hk⟩ (Nat.lt_succ_self k)
  have hmem : k ∈ carsOf (toListState spots) := by
    rw [mem_carsOf_iff]
    unfold toListState allFin
    rw [List.mem_map]
    exact ⟨s, List.mem_finRange s, by rw [hs]; rfl⟩
  have hne : carsOf (toListState spots) ≠ [] := fun h => by rw [h] at hmem; cases hmem
  refine ⟨hne, listMax_eq_of_mem_of_le hmem ?_⟩
  intro x hx
  rw [mem_carsOf_iff] at hx
  unfold toListState allFin at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨s', _, hs'⟩
  cases hsp : spots s' with
  | none => rw [hsp] at hs'; cases hs'
  | some c =>
    rw [hsp] at hs'; simp at hs'; subst hs'
    have := hc.1 s' c hsp; omega

theorem hasCars_indexOf_max {n k : Nat} (hk : k < n) {spots : Fin n → Option (Fin n)} {s : Fin n}
    (hc : HasCars (k + 1) spots) (hs : spots s = some ⟨k, hk⟩) :
    indexOfOpt (some k) (toListState spots) = s.val := by
  apply indexOfOpt_spec
  · rw [toListState_getElem?, dite_eq_left s.isLt, hs]; rfl
  · intro j hj hget
    rw [toListState_getElem?, dite_eq_left (by omega)] at hget
    cases hsp : spots ⟨j, by omega⟩ with
    | none => rw [hsp] at hget; cases hget
    | some c =>
      rw [hsp] at hget; simp at hget
      have hceq : c = ⟨k, hk⟩ := Fin.ext hget
      subst hceq
      have hse := hc.2.2 ⟨j, by omega⟩ s ⟨k, hk⟩ hsp hs
      have : j = s.val := congrArg Fin.val hse
      omega

/-- Exact equivalence between forward MVP parking count and backward `undoCount`! -/
theorem fwdCount_eq_undoCount {n : Nat} :
    ∀ (k : Nat), k ≤ n → ∀ (spots : Fin n → Option (Fin n)),
      HasCars k spots →
      fwdCount n k spots = undoCount k (toListState spots)
  | 0, _, spots, hc => by
    have hnone : spots = fun _ => none := by
      funext s
      cases h : spots s with
      | none => rfl
      | some c => have := hc.1 s c h; omega
    subst hnone
    unfold fwdCount allPrefs mvpParkList mvpParkListAux optStreetEq undoCount
    simp [streetEq_true_iff]
  | k + 1, hk, spots, hc => by
    have hk_lt : k < n := by omega
    obtain ⟨s, hs⟩ := hc.2.1 ⟨k, hk_lt⟩ (Nat.lt_succ_self k)
    obtain ⟨hne, hmax⟩ := hasCars_carsOf_nonempty hk_lt hc
    have hidx : indexOfOpt (some k) (toListState spots) = s.val :=
      hasCars_indexOf_max hk_lt hc hs
    -- Unfold LHS `fwdCount n (k + 1) spots`
    unfold fwdCount
    simp only [allPrefs]
    rw [list_filter_flatMap_length]
    -- Inner filter over `pref ∈ allFin n` picks out `pref = s` only
    have hinner : ∀ p ∈ allPrefs n k,
        (((allFin n).map fun pref => p ++ [pref]).filter fun ps =>
          optStreetEq (mvpParkList n ps) (some spots)).length =
        if optStreetEq (mvpParkList n (p ++ [s])) (some spots) then 1 else 0 := by
      intro p hp
      have hplen : p.length = k := length_of_mem_allPrefs hp
      rw [list_filter_map_length]
      have honly : ∀ pref ∈ allFin n,
          optStreetEq (mvpParkList n (p ++ [pref])) (some spots) = true → pref = s := by
        intro pref _ hopt
        rw [optStreetEq_true_iff, mvpParkList_snoc p pref (by omega)] at hopt
        cases hprev : mvpParkList n p with
        | none => rw [hprev] at hopt; cases hopt
        | some prev =>
          rw [hprev] at hopt; simp only [Option.bind_some] at hopt
          have hpc : HasCars k prev := mvpParkList_hasCars k p prev hplen hprev
          have hstep : mvpParkStep prev ⟨k, hk_lt⟩ pref = some spots := by
            have heq : (⟨p.length, by omega⟩ : Fin n) = ⟨k, hk_lt⟩ := Fin.ext hplen
            rw [← heq]; exact hopt
          exact ((mvpParkStep_eq_some_iff hk_lt hpc hs).mp hstep).1
      -- Since `allFin n` is Nodup and `s ∈ allFin n`, filtering a singleton predicate gives 1 or 0
      have hnodup : (allFin n).Nodup := List.nodup_finRange n
      have hsmem : s ∈ allFin n := List.mem_finRange s
      generalize hL : allFin n = L at hnodup hsmem honly
      clear hL
      induction L with
      | nil => cases hsmem
      | cons x xs ih =>
        rw [List.nodup_cons] at hnodup
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hsmem with rfl | hxs
        · have hrest : xs.filter (fun pref => optStreetEq (mvpParkList n (p ++ [pref])) (some spots)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy htrue
            exact hnodup.1 ((honly y (List.mem_cons_of_mem s hy) htrue) ▸ hy)
          rw [hrest]
          cases optStreetEq (mvpParkList n (p ++ [s])) (some spots) <;> simp
        · have hxne : x ≠ s := fun h => hnodup.1 (h ▸ hxs)
          have hxf : optStreetEq (mvpParkList n (p ++ [x])) (some spots) = false := by
            cases h : optStreetEq (mvpParkList n (p ++ [x])) (some spots) with
            | false => rfl
            | true => exact absurd (honly x List.mem_cons_self h) hxne
          rw [hxf]
          exact ih hnodup.2 hxs (fun y hy => honly y (List.mem_cons_of_mem x hy))
    have hsum_eq : ((allPrefs n k).map fun p =>
        (((allFin n).map fun pref => p ++ [pref]).filter fun ps =>
          optStreetEq (mvpParkList n ps) (some spots)).length).sum =
        ((allPrefs n k).filter fun p => optStreetEq (mvpParkList n (p ++ [s])) (some spots)).length := by
      have h1 : ((allPrefs n k).map fun p =>
          (((allFin n).map fun pref => p ++ [pref]).filter fun ps =>
            optStreetEq (mvpParkList n ps) (some spots)).length) =
          ((allPrefs n k).map fun p =>
            if optStreetEq (mvpParkList n (p ++ [s])) (some spots) then 1 else 0) :=
        List.map_congr_left hinner
      rw [h1]
      clear h1 hinner
      induction (allPrefs n k) with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases optStreetEq (mvpParkList n (a ++ [s])) (some spots) <;> simp [ih]; omega
    rw [hsum_eq]
    -- Build the finite list of Fin-state predecessors corresponding to `undoSteps (toListState spots)`
    let bt := bumpTargetsFrom (toListState spots) s.val (toListState spots).length
    let prevNoBump : Fin n → Option (Fin n) := updateFn spots s none
    let prevBumps : List (Fin n → Option (Fin n)) :=
      bt.filterMap fun (t, c) =>
        if ht : t < n then
          if hc' : c < n then
            some (updateFn (updateFn spots s (some ⟨c, hc'⟩)) ⟨t, ht⟩ none)
          else none
        else none
    let preds : List (Fin n → Option (Fin n)) := prevNoBump :: prevBumps
    -- Show every `(t, c) ∈ bt` satisfies `t < n` and `c < n` and gives a valid bump predecessor
    have hbt_bounds : ∀ tc (hmem : tc ∈ bt),
        tc.1 < n ∧ tc.2 < n ∧ s.val < tc.1 ∧
        spots ⟨tc.1, by
          have := (mem_bumpTargetsFrom_iff (toListState spots) s.val tc.1 tc.2).mp hmem
          rw [toListState_length] at this; exact this.2.1⟩ =
          some ⟨tc.2, by
          have hmem' := (mem_bumpTargetsFrom_iff (toListState spots) s.val tc.1 tc.2).mp hmem
          rw [toListState_length] at hmem'
          have hget := hmem'.2.2.1
          rw [toListState_getElem?, dite_eq_left hmem'.2.1] at hget
          cases hst : spots ⟨tc.1, hmem'.2.1⟩ with
          | none => rw [hst] at hget; cases hget
          | some cv => rw [hst] at hget; simp at hget; omega⟩ := by
      intro ⟨t, c⟩ hmem
      have hm := (mem_bumpTargetsFrom_iff (toListState spots) s.val t c).mp hmem
      rw [toListState_length] at hm
      have hget := hm.2.2.1
      rw [toListState_getElem?, dite_eq_left hm.2.1] at hget
      cases hst : spots ⟨t, hm.2.1⟩ with
      | none => rw [hst] at hget; cases hget
      | some cv =>
        rw [hst] at hget; simp at hget
        refine ⟨hm.2.1, by omega, hm.1, ?_⟩
        exact congrArg some (Fin.ext hget)
    -- Show `preds.map toListState = undoSteps (toListState spots)`
    have hpreds_map : preds.map toListState = undoSteps (toListState spots) := by
      unfold undoSteps
      cases hcs : carsOf (toListState spots) with
      | nil => exact absurd hcs hne
      | cons c0 cs0 =>
        have hmax' : listMax (c0 :: cs0) = k := by rw [← hcs]; exact hmax
        simp only [hmax', hidx, preds, List.map_cons]
        congr 1
        · exact toListState_updateFn spots s none
        · -- match `prevBumps.map toListState` with `bt.map ...`
          have hlen_st : (toListState spots).length = n := toListState_length spots
          have hbt_eq : prevBumps.map toListState =
              bt.map fun (t, c) => ((toListState spots).set s.val (some c)).set t none := by
            have hgen : ∀ l : List (Nat × Nat), (∀ tc ∈ l, tc.1 < n ∧ tc.2 < n) →
                (l.filterMap fun (t, c) =>
                  if ht : t < n then if hc' : c < n then
                    some (updateFn (updateFn spots s (some ⟨c, hc'⟩)) ⟨t, ht⟩ none)
                  else none else none).map toListState =
                l.map fun (t, c) => ((toListState spots).set s.val (some c)).set t none := by
              intro l hl
              induction l with
              | nil => rfl
              | cons tc rest ihl =>
                rcases tc with ⟨t, c⟩
                have ⟨ht, hc'⟩ := hl (t, c) List.mem_cons_self
                simp only [List.filterMap_cons, dite_eq_left ht, dite_eq_left hc', List.map_cons]
                congr 1
                · rw [toListState_updateFn, toListState_updateFn]; rfl
                · exact ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            exact hgen bt (fun tc htc => ⟨(hbt_bounds tc htc).1, (hbt_bounds tc htc).2.1⟩)
          exact hbt_eq
    -- Prove `preds.Nodup`
    have hpreds_nodup : preds.Nodup := by
      -- Since `toListState` is injective on `Fin n → Option (Fin n)`? Even simpler: check directly!
      have hbt_nd : bt.Nodup := (bumpTargetsFrom_spec (toListState spots) s.val (toListState spots).length (Nat.le_refl _)).2
      rw [List.nodup_cons]
      constructor
      · intro hmem
        simp only [prevBumps, List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨t, c⟩, htc, hsome⟩
        have ⟨ht, hc', hst_gt, hst_eq⟩ := hbt_bounds (t, c) htc
        simp only [dite_eq_left ht, dite_eq_left hc', Option.some.injEq] at hsome
        have hval := congrFun hsome s
        have hne_ts : s ≠ ⟨t, ht⟩ := fun h => by have : s.val = t := congrArg Fin.val h; omega
        unfold prevNoBump updateFn at hval
        rw [ite_eq_right hne_ts, ite_eq_left rfl, ite_eq_left rfl] at hval
        cases hval
      · -- `prevBumps.Nodup` because different `t` give `none` at different spots `t` (where `spots t ≠ none`)
        -- Clean direct proof of `prevBumps.Nodup` via `bt.Nodup`
        have huniq_t : ∀ t₁ c₁ t₂ c₂, (t₁, c₁) ∈ bt → (t₂, c₂) ∈ bt → t₁ = t₂ → c₁ = c₂ := by
          intro t₁ c₁ t₂ c₂ h1 h2 hteq
          subst hteq
          have firstCar := ((mem_bumpTargetsFrom_iff (toListState spots) s.val t₁ c₁).mp h1).2.2.1
          have secondCar := ((mem_bumpTargetsFrom_iff (toListState spots) s.val t₁ c₂).mp h2).2.2.1
          rw [firstCar] at secondCar
          injection secondCar with equalCars
          injection equalCars
        have hnd_fn : ∀ l : List (Nat × Nat), l.Nodup →
            (∀ tc ∈ l, tc ∈ bt) →
            (l.filterMap fun (t, c) =>
              if ht : t < n then if hc' : c < n then
                some (updateFn (updateFn spots s (some ⟨c, hc'⟩)) ⟨t, ht⟩ none)
              else none else none).Nodup := by
          intro l hnd hsub
          induction l with
          | nil => simp
          | cons tc rest ihl =>
            rcases tc with ⟨t, c⟩
            rw [List.nodup_cons] at hnd
            have htc := hsub (t, c) List.mem_cons_self
            have ⟨ht, hc', hst_gt, hst_eq⟩ := hbt_bounds (t, c) htc
            simp only [List.filterMap_cons, dite_eq_left ht, dite_eq_left hc', List.nodup_cons]
            refine ⟨?_, ihl hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
            intro hmem
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨⟨t', c'⟩, hrest, hEq⟩
            have htc' := hsub (t', c') (List.mem_cons_of_mem _ hrest)
            have ⟨ht', hc'', hst'_gt, hst'_eq⟩ := hbt_bounds (t', c') htc'
            simp only [dite_eq_left ht', dite_eq_left hc'', Option.some.injEq] at hEq
            by_cases hteq : t' = t
            · have hceq := huniq_t t' c' t c htc' htc hteq
              subst hteq; subst hceq; exact hnd.1 hrest
            · have hval := congrFun hEq ⟨t, ht⟩
              have hne1 : (⟨t, ht⟩ : Fin n) ≠ ⟨t', ht'⟩ := fun h => hteq (congrArg Fin.val h).symm
              have hne2 : (⟨t, ht⟩ : Fin n) ≠ s := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              unfold updateFn at hval
              rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl] at hval
              rw [hst_eq] at hval; cases hval
        exact hnd_fn bt hbt_nd (fun _ h => h)
    -- Every `pred ∈ preds` satisfies `HasCars k pred`
    have hpreds_cars : ∀ pred ∈ preds, HasCars k pred := by
      intro pred hpred
      rcases List.mem_cons.mp hpred with rfl | hpb
      · -- `prevNoBump = updateFn spots s none`
        refine ⟨?_, ?_, ?_⟩
        · intro x c hx
          unfold prevNoBump updateFn at hx
          by_cases e : x = s
          · rw [ite_eq_left e] at hx; cases hx
          · rw [ite_eq_right e] at hx
            have hlt := hc.1 x c hx
            have hne : c ≠ ⟨k, hk_lt⟩ := fun h => e (hc.2.2 x s ⟨k, hk_lt⟩ (h ▸ hx) hs)
            have : c.val ≠ k := fun h => hne (Fin.ext h)
            omega
        · intro c hck
          obtain ⟨x, hx⟩ := hc.2.1 c (by omega)
          have hne : x ≠ s := fun h => by
            rw [h, hs] at hx; injection hx with h'; have : k = c.val := congrArg Fin.val h'; omega
          exact ⟨x, by unfold prevNoBump updateFn; rw [ite_eq_right hne]; exact hx⟩
        · intro x₁ x₂ c h₁ h₂
          unfold prevNoBump updateFn at h₁ h₂
          by_cases e1 : x₁ = s <;> by_cases e2 : x₂ = s
          · exact e1.trans e2.symm
          · rw [ite_eq_left e1] at h₁; cases h₁
          · rw [ite_eq_left e2] at h₂; cases h₂
          · rw [ite_eq_right e1] at h₁; rw [ite_eq_right e2] at h₂; exact hc.2.2 x₁ x₂ c h₁ h₂
      · rw [List.mem_filterMap] at hpb
        rcases hpb with ⟨⟨t, c⟩, htc, hEq⟩
        have ⟨ht, hc', hst_gt, hst_eq⟩ := hbt_bounds (t, c) htc
        simp only [dite_eq_left ht, dite_eq_left hc', Option.some.injEq] at hEq
        subst hEq
        have hne_ts : (⟨t, ht⟩ : Fin n) ≠ s := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hc_lt : c < k := by
          have h1 := hc.1 ⟨t, ht⟩ ⟨c, hc'⟩ hst_eq
          dsimp only at h1
          have hne : (⟨c, hc'⟩ : Fin n) ≠ ⟨k, hk_lt⟩ := fun h =>
            hne_ts (hc.2.2 ⟨t, ht⟩ s ⟨k, hk_lt⟩ (h ▸ hst_eq) hs)
          have : c ≠ k := fun h => hne (Fin.ext h)
          omega
        refine ⟨?_, ?_, ?_⟩
        · intro x d hx
          unfold updateFn at hx
          by_cases e1 : x = ⟨t, ht⟩
          · rw [ite_eq_left e1] at hx; cases hx
          · rw [ite_eq_right e1] at hx
            by_cases e2 : x = s
            · rw [ite_eq_left e2] at hx; injection hx with hd; subst hd; exact hc_lt
            · rw [ite_eq_right e2] at hx
              have hlt := hc.1 x d hx
              have hne : d ≠ ⟨k, hk_lt⟩ := fun h => e2 (hc.2.2 x s ⟨k, hk_lt⟩ (h ▸ hx) hs)
              have : d.val ≠ k := fun h => hne (Fin.ext h)
              omega
        · intro d hdk
          by_cases hdc : d = ⟨c, hc'⟩
          · subst hdc; exact ⟨s, by unfold updateFn; rw [ite_eq_right hne_ts.symm, ite_eq_left rfl]⟩
          · obtain ⟨x, hx⟩ := hc.2.1 d (by omega)
            have e1 : x ≠ ⟨t, ht⟩ := fun h => by
              rw [h, hst_eq] at hx; injection hx with h'; exact hdc h'.symm
            have e2 : x ≠ s := fun h => by
              rw [h, hs] at hx; injection hx with h'; have : k = d.val := congrArg Fin.val h'; omega
            exact ⟨x, by unfold updateFn; rw [ite_eq_right e1, ite_eq_right e2]; exact hx⟩
        · intro x₁ x₂ d h₁ h₂
          unfold updateFn at h₁ h₂
          by_cases e1 : x₁ = ⟨t, ht⟩ <;> by_cases e2 : x₂ = ⟨t, ht⟩
          · exact e1.trans e2.symm
          · rw [ite_eq_left e1] at h₁; cases h₁
          · rw [ite_eq_left e2] at h₂; cases h₂
          · rw [ite_eq_right e1] at h₁; rw [ite_eq_right e2] at h₂
            by_cases f1 : x₁ = s <;> by_cases f2 : x₂ = s
            · exact f1.trans f2.symm
            · rw [ite_eq_left f1] at h₁; rw [ite_eq_right f2] at h₂
              injection h₁ with hd; subst hd
              exact absurd (hc.2.2 ⟨t, ht⟩ x₂ ⟨c, hc'⟩ hst_eq h₂).symm e2
            · rw [ite_eq_right f1] at h₁; rw [ite_eq_left f2] at h₂
              injection h₂ with hd; subst hd
              exact absurd (hc.2.2 ⟨t, ht⟩ x₁ ⟨c, hc'⟩ hst_eq h₁).symm e1
            · rw [ite_eq_right f1] at h₁; rw [ite_eq_right f2] at h₂
              exact hc.2.2 x₁ x₂ d h₁ h₂
    -- Apply `filter_length_eq_sum_of_partition` to partition `allPrefs n k` by `pred ∈ preds`
    have hpart : ∀ p ∈ allPrefs n k,
        optStreetEq (mvpParkList n (p ++ [s])) (some spots) = true ↔
        ∃ pred ∈ preds, optStreetEq (mvpParkList n p) (some pred) = true := by
      intro p hp
      have hplen : p.length = k := length_of_mem_allPrefs hp
      rw [optStreetEq_true_iff, mvpParkList_snoc p s (by omega)]
      constructor
      · intro h
        cases hprev : mvpParkList n p with
        | none => rw [hprev] at h; cases h
        | some prev =>
          rw [hprev] at h; simp only [Option.bind_some] at h
          have hpc := mvpParkList_hasCars k p prev hplen hprev
          have hstep : mvpParkStep prev ⟨k, hk_lt⟩ s = some spots := by
            have heq : (⟨p.length, by omega⟩ : Fin n) = ⟨k, hk_lt⟩ := Fin.ext hplen
            rw [← heq]; exact h
          rcases ((mvpParkStep_eq_some_iff hk_lt hpc hs).mp hstep).2 with rfl | ⟨t, c, ht_gt, hst, hmid, rfl⟩
          · exact ⟨prevNoBump, List.mem_cons_self, by rw [optStreetEq_true_iff]⟩
          · have htc : (t.val, c.val) ∈ bt := by
              rw [mem_bumpTargetsFrom_iff, toListState_length]
              refine ⟨ht_gt, t.isLt, ?_, ?_⟩
              · rw [toListState_getElem?, dite_eq_left t.isLt, hst]; rfl
              · intro u hu1 hu2
                rw [toListState_getElem?, dite_eq_left (by omega)]
                intro hnone
                cases hsu : spots ⟨u, by omega⟩ with
                | none => exact hmid ⟨u, by omega⟩ hu1 hu2 hsu
                | some _ => rw [hsu] at hnone; cases hnone
            refine ⟨updateFn (updateFn spots s (some c)) t none, List.mem_cons_of_mem _ ?_, ?_⟩
            · rw [List.mem_filterMap]
              exact ⟨(t.val, c.val), htc, by simp [t.isLt, c.isLt]⟩
            · rw [optStreetEq_true_iff]
      · rintro ⟨pred, hpred, hopt⟩
        rw [optStreetEq_true_iff] at hopt
        rw [hopt]; simp only [Option.bind_some]
        have hpc := hpreds_cars pred hpred
        have heq : (⟨p.length, by omega⟩ : Fin n) = ⟨k, hk_lt⟩ := Fin.ext hplen
        rw [heq]
        rw [mvpParkStep_eq_some_iff hk_lt hpc hs]
        refine ⟨rfl, ?_⟩
        rcases List.mem_cons.mp hpred with rfl | hpb
        · exact Or.inl rfl
        · rw [List.mem_filterMap] at hpb
          rcases hpb with ⟨⟨t, c⟩, htc, hEq⟩
          have ⟨ht, hc', hst_gt, hst_eq⟩ := hbt_bounds (t, c) htc
          simp only [dite_eq_left ht, dite_eq_left hc', Option.some.injEq] at hEq
          subst hEq
          have hm := (mem_bumpTargetsFrom_iff (toListState spots) s.val t c).mp htc
          refine Or.inr ⟨⟨t, ht⟩, ⟨c, hc'⟩, hst_gt, hst_eq, ?_, rfl⟩
          intro u hu1 hu2 hsu
          have := hm.2.2.2 u.val hu1 hu2
          rw [toListState_getElem?, dite_eq_left u.isLt, hsu] at this
          exact this rfl
    have hdisj : ∀ p ∈ allPrefs n k, ∀ pred₁ ∈ preds, ∀ pred₂ ∈ preds,
        optStreetEq (mvpParkList n p) (some pred₁) = true →
        optStreetEq (mvpParkList n p) (some pred₂) = true → pred₁ = pred₂ := by
      intro p _ pred₁ _ pred₂ _ h1 h2
      rw [optStreetEq_true_iff] at h1 h2
      rw [h1] at h2; injection h2
    rw [filter_length_eq_sum_of_partition _ preds hpreds_nodup _ _ hpart hdisj]
    -- Apply IH to each `pred ∈ preds`
    have hmap_ih : (preds.map fun pred =>
        ((allPrefs n k).filter fun p => optStreetEq (mvpParkList n p) (some pred)).length) =
        (preds.map fun pred => undoCount k (toListState pred)) := by
      apply List.map_congr_left
      intro pred hpred
      exact fwdCount_eq_undoCount k (Nat.le_of_succ_le hk) pred (hpreds_cars pred hpred)
    have hcomp : (preds.map fun pred => undoCount k (toListState pred)) =
        (preds.map toListState).map (undoCount k) := by
      rw [List.map_map]; rfl
    rw [hmap_ih, hcomp, hpreds_map]
    -- Match with `undoCount (k + 1) (toListState spots)`
    unfold undoCount
    have hnot_empty : (carsOf (toListState spots)).isEmpty = false := by
      cases h : carsOf (toListState spots) with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hnot_empty]; rfl

/-- Exact bridge for `mvpFibreCard`: `mvpFibreCard n π = undoCount n (permList n π)`. -/
def permList (n : Nat) (π : FinPerm n) : List (Option Nat) :=
  toListState (fun s => some (π.toFun s))

theorem mvpFibreCard_eq_undoCount (n : Nat) (π : FinPerm n) :
    mvpFibreCard n π = undoCount n (permList n π) := by
  apply fwdCount_eq_undoCount n (Nat.le_refl n) (fun s => some (π.toFun s))
  refine ⟨fun s c h => by injection h with h; subst h; exact (π.toFun s).isLt, ?_, ?_⟩
  · intro c _
    exact ⟨π.invFun c, by dsimp only; rw [π.right_inv]⟩
  · intro s₁ s₂ c h₁ h₂
    injection h₁ with h₁; injection h₂ with h₂
    have hEq : π.toFun s₁ = π.toFun s₂ := h₁.trans h₂.symm
    have := congrArg π.invFun hEq
    simpa [π.left_inv] using this

/-! ## Section 5: Structural Lemmas for `undoCount` (Fuel Independence, Order Invariance, Barrier Factorization) -/

/-- Number of cars in a `List (Option Nat)` decreases by 1 under `set s none`. -/
theorem carsOf_set_none_length (st : List (Option Nat)) {s c : Nat}
    (hs : st[s]? = some (some c)) :
    (carsOf (st.set s none)).length + 1 = (carsOf st).length := by
  induction st generalizing s with
  | nil => simp at hs
  | cons x xs ih =>
    cases s with
    | zero =>
      simp at hs; subst hs; simp [carsOf]
    | succ s' =>
      simp only [List.set_cons_succ, carsOf, List.filterMap_cons]
      have hs' : xs[s']? = some (some c) := by simpa using hs
      have hih := ih hs'
      cases x <;> simp [carsOf] at hih ⊢ <;> omega

theorem carsOf_set_some_set_none_length (st : List (Option Nat)) {s t c₁ c₂ : Nat}
    (hne : s ≠ t) (hs : st[s]? = some (some c₁)) (ht : st[t]? = some (some c₂)) :
    (carsOf ((st.set s (some c₂)).set t none)).length + 1 = (carsOf st).length := by
  have h1 : (carsOf (st.set s (some c₂))).length = (carsOf st).length := by
    clear hne ht
    induction st generalizing s with
    | nil => simp at hs
    | cons x xs ih =>
      cases s with
      | zero => simp at hs; subst hs; simp [carsOf]
      | succ s' =>
        simp only [List.set_cons_succ, carsOf, List.filterMap_cons]
        have hih := ih (by simpa using hs)
        cases x <;> simp [carsOf] at hih ⊢ <;> omega
  have ht' : (st.set s (some c₂))[t]? = some (some c₂) := by
    rw [List.getElem?_set, ite_eq_right hne]; exact ht
  have h2 := carsOf_set_none_length (st.set s (some c₂)) ht'
  omega

/-- Every predecessor in `undoSteps st` has strictly fewer cars (by 1) when `carsOf st` is nonempty. -/
theorem undoSteps_cars_length (st : List (Option Nat)) (hne : carsOf st ≠ []) :
    ∀ st' ∈ undoSteps st, (carsOf st').length + 1 = (carsOf st).length := by
  unfold undoSteps
  cases hcs : carsOf st with
  | nil => exact absurd hcs hne
  | cons c0 cs0 =>
    simp only
    let m := listMax (c0 :: cs0)
    have hm_mem : some m ∈ st := (mem_carsOf_iff st m).mp (hcs ▸ listMax_mem (by simp))
    let s := indexOfOpt (some m) st
    have hs_get : st[s]? = some (some m) := getElem?_indexOfOpt hm_mem
    intro st' hmem
    rcases List.mem_cons.mp hmem with rfl | hb
    · have hlen := carsOf_set_none_length st hs_get
      rw [hcs] at hlen; exact hlen
    · rw [List.mem_map] at hb
      rcases hb with ⟨⟨t, c⟩, htc, rfl⟩
      have hm' := (mem_bumpTargetsFrom_iff st s t c).mp htc
      have hlen := carsOf_set_some_set_none_length st (by omega) hs_get hm'.2.2.1
      rw [hcs] at hlen; exact hlen

/-- `undoCount fuel st` is independent of `fuel` as long as `(carsOf st).length ≤ fuel`. -/
theorem undoCount_fuel_eq :
    ∀ (f₁ f₂ : Nat) (st : List (Option Nat)),
      (carsOf st).length ≤ f₁ → (carsOf st).length ≤ f₂ →
      undoCount f₁ st = undoCount f₂ st
  | 0, f₂, st, h1, _ => by
    have hempty : (carsOf st).isEmpty = true := by
      cases h : carsOf st with
      | nil => rfl
      | cons _ _ => rw [h] at h1; simp at h1
    cases f₂ with
    | zero => rfl
    | succ f₂' => simp [undoCount, hempty]
  | f₁ + 1, 0, st, _, h2 => by
    have hempty : (carsOf st).isEmpty = true := by
      cases h : carsOf st with
      | nil => rfl
      | cons _ _ => rw [h] at h2; simp at h2
    simp [undoCount, hempty]
  | f₁ + 1, f₂ + 1, st, h1, h2 => by
    unfold undoCount
    cases he : (carsOf st).isEmpty with
    | true => rfl
    | false =>
      have hne : carsOf st ≠ [] := by intro h; rw [h] at he; cases he
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply List.map_congr_left
      intro st' hst'
      have hlen := undoSteps_cars_length st hne st' hst'
      exact undoCount_fuel_eq f₁ f₂ st' (by omega) (by omega)

/-- Fuel-free canonical backward-MVP counter `uc st := undoCount (carsOf st).length st`. -/
def uc (st : List (Option Nat)) : Nat :=
  undoCount (carsOf st).length st

theorem undoCount_eq_uc {fuel : Nat} {st : List (Option Nat)} (h : (carsOf st).length ≤ fuel) :
    undoCount fuel st = uc st :=
  undoCount_fuel_eq fuel (carsOf st).length st h (Nat.le_refl _)

theorem uc_of_carsOf_nil {st : List (Option Nat)} (h : carsOf st = []) : uc st = 1 := by
  unfold uc; rw [h]; rfl

theorem uc_unfold (st : List (Option Nat)) (hne : carsOf st ≠ []) :
    uc st = ((undoSteps st).map uc).sum := by
  change undoCount (carsOf st).length st = ((undoSteps st).map uc).sum
  cases hlen : (carsOf st).length with
  | zero => exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | succ k =>
    rw [undoCount]
    have hempty : (carsOf st).isEmpty = false := by
      cases h : carsOf st with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hempty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro st' hst'
    have h' := undoSteps_cars_length st hne st' hst'
    exact undoCount_eq_uc (fuel := k) (st := st') (by omega)

/-! ### Order-Invariance of `uc` -/

theorem carsOf_map_opt (f : Nat → Nat) (st : List (Option Nat)) :
    carsOf (st.map (Option.map f)) = (carsOf st).map f := by
  induction st with
  | nil => rfl
  | cons x xs ih =>
    unfold carsOf at ih ⊢
    cases x <;> simp [ih]

theorem listMax_map_mono (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) :
    ∀ (l : List Nat), l ≠ [] → listMax (l.map f) = f (listMax l)
  | [], h => absurd rfl h
  | [a], _ => by simp [listMax]
  | a :: b :: r, _ => by
    change max (f a) (listMax ((b :: r).map f)) = f (max a (listMax (b :: r)))
    rw [listMax_map_mono f hf (b :: r) (by simp)]
    by_cases h : a ≤ listMax (b :: r)
    · rw [Nat.max_eq_right h, Nat.max_eq_right (hf a _ h)]
    · rw [Nat.max_eq_left (hf _ a (by omega)), Nat.max_eq_left (by omega)]

theorem indexOfOpt_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : ∀ a b, g a = g b → a = b) (target : α) (l : List α) :
    indexOfOpt (g target) (l.map g) = indexOfOpt target l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, indexOfOpt]
    by_cases h : x = target
    · subst h; simp
    · have h' : g x ≠ g target := fun heq => h (hg x target heq)
      rw [ite_eq_right h', ite_eq_right h, ih]

theorem bumpTargetsFrom_map_opt (f : Nat → Nat) (st : List (Option Nat)) (s : Nat) :
    ∀ (fuel : Nat),
      bumpTargetsFrom (st.map (Option.map f)) s fuel =
        (bumpTargetsFrom st s fuel).map fun (t, c) => (t, f c)
  | 0 => rfl
  | fuel + 1 => by
    unfold bumpTargetsFrom
    simp only [List.length_map]
    by_cases hle : st.length - (fuel + 1) ≤ s
    · rw [ite_eq_left hle, ite_eq_left hle]; exact bumpTargetsFrom_map_opt f st s fuel
    · rw [ite_eq_right hle, ite_eq_right hle, List.getElem?_map]
      cases h : st[st.length - (fuel + 1)]? with
      | none => simp
      | some ov =>
        cases ov with
        | none => simp
        | some c => simp [bumpTargetsFrom_map_opt f st s fuel]

theorem list_set_map {α β : Type} (g : α → β) (l : List α) (i : Nat) (v : α) :
    (l.map g).set i (g v) = (l.set i v).map g := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [List.map_cons, List.set_cons_succ]; rw [ih]

/-- **Order-Invariance Theorem**: strictly monotone relabeling of car IDs preserves `uc`. -/
theorem uc_map_strictMono (f : Nat → Nat) (hf : ∀ a b, a < b → f a < f b) :
    ∀ (k : Nat) (st : List (Option Nat)), (carsOf st).length = k →
      uc (st.map (Option.map f)) = uc st := by
  intro k
  induction k with
  | zero =>
    intro st hlen
    have hnil : carsOf st = [] := List.eq_nil_of_length_eq_zero hlen
    rw [uc_of_carsOf_nil (by rw [carsOf_map_opt, hnil]; rfl), uc_of_carsOf_nil hnil]
  | succ k ih =>
    intro st hlen
    have hne : carsOf st ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    have hne_map : carsOf (st.map (Option.map f)) ≠ [] := by
      rw [carsOf_map_opt]; intro h; exact hne (List.map_eq_nil_iff.mp h)
    rw [uc_unfold _ hne_map, uc_unfold _ hne]
    have hmono : ∀ a b, a ≤ b → f a ≤ f b := fun a b h => by
      by_cases heq : a = b
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_of_lt (hf a b (by omega))
    have hinj : ∀ a b, f a = f b → a = b := fun a b h => by
      by_cases h1 : a < b
      · have := hf a b h1; omega
      · by_cases h2 : b < a
        · have := hf b a h2; omega
        · omega
    have hinj_opt : ∀ a b : Option Nat, Option.map f a = Option.map f b → a = b := by
      intro a b h
      cases a <;> cases b <;> simp at h
      · rfl
      · exact congrArg some (hinj _ _ h)
    -- Show `undoSteps (st.map (Option.map f)) = (undoSteps st).map (List.map (Option.map f))`
    have hsteps : undoSteps (st.map (Option.map f)) =
        (undoSteps st).map (List.map (Option.map f)) := by
      unfold undoSteps
      rw [carsOf_map_opt]
      cases hcs : carsOf st with
      | nil => exact absurd hcs hne
      | cons c0 cs0 =>
        simp only [List.map_cons]
        have hmax : listMax (f c0 :: cs0.map f) = f (listMax (c0 :: cs0)) :=
          listMax_map_mono f hmono (c0 :: cs0) (by simp)
        rw [hmax]
        have hidx : indexOfOpt (some (f (listMax (c0 :: cs0)))) (st.map (Option.map f)) =
            indexOfOpt (some (listMax (c0 :: cs0))) st :=
          indexOfOpt_map_inj (Option.map f) hinj_opt (some (listMax (c0 :: cs0))) st
        rw [hidx]
        congr 1
        · exact list_set_map (Option.map f) st _ none
        · rw [List.length_map, bumpTargetsFrom_map_opt f st _ st.length, List.map_map, List.map_map]
          apply List.map_congr_left
          intro ⟨t, c⟩ _
          simp only [Function.comp_apply]
          have h1 := list_set_map (Option.map f) st (indexOfOpt (some (listMax (c0 :: cs0))) st) (some c)
          have h2 := list_set_map (Option.map f) (st.set (indexOfOpt (some (listMax (c0 :: cs0))) st) (some c)) t none
          exact (congrArg (fun l => l.set t none) h1).trans h2
    rw [hsteps, List.map_map]
    congr 1
    apply List.map_congr_left
    intro st' hst'
    have hlen' := undoSteps_cars_length st hne st' hst'
    exact ih st' (by omega)

/-! ### Empty-Barrier Factorization Theorem (`uc (L ++ [none] ++ R) = uc L * uc R`) -/

theorem carsOf_append (A B : List (Option Nat)) : carsOf (A ++ B) = carsOf A ++ carsOf B := by
  simp [carsOf, List.filterMap_append]

theorem listMax_append (A B : List Nat) : listMax (A ++ B) = max (listMax A) (listMax B) := by
  induction A with
  | nil => simp [listMax]
  | cons a t ih =>
    simp only [List.cons_append, listMax, ih, Nat.max_assoc]

theorem indexOfOpt_append_left {α : Type} [DecidableEq α] (target : α) (A B : List α)
    (h : target ∈ A) : indexOfOpt target (A ++ B) = indexOfOpt target A := by
  induction A with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, indexOfOpt]
    by_cases hx : x = target
    · simp only [ite_eq_left hx]
    · simp only [ite_eq_right hx]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · rw [ih hxs]

theorem indexOfOpt_append_right {α : Type} [DecidableEq α] (target : α) (A B : List α)
    (h : target ∉ A) : indexOfOpt target (A ++ B) = A.length + indexOfOpt target B := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ target := fun heq => h (heq ▸ List.mem_cons_self)
    have hnot : target ∉ xs := fun hx => h (List.mem_cons_of_mem x hx)
    simp only [List.cons_append, indexOfOpt, ite_eq_right hne, List.length_cons, ih hnot]
    omega

theorem list_set_append_left {α : Type} (A B : List α) {i : Nat} (hi : i < A.length) (v : α) :
    (A ++ B).set i v = A.set i v ++ B := by
  induction A generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.cons_append, List.set_cons_succ]
      rw [ih (by simp at hi; omega)]

theorem list_set_append_right {α : Type} (A B : List α) (i : Nat) (v : α) :
    (A ++ B).set (A.length + i) v = A ++ B.set i v := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    have : xs.length + 1 + i = (xs.length + i) + 1 := by omega
    rw [this, List.set_cons_succ, ih]

theorem bumpTargetsFrom_append_none_left (L R : List (Option Nat)) (s : Nat) (hs : s < L.length) :
    bumpTargetsFrom (L ++ none :: R) s (L ++ none :: R).length =
      bumpTargetsFrom L s L.length := by
  -- Helper: from index `k ≤ L.length`, scanning in `L ++ none :: R` stops at `L.length` (`none`)
  have hgen : ∀ (fuel : Nat) (hf : fuel ≤ L.length),
      bumpTargetsFrom (L ++ none :: R) s (fuel + (R.length + 1)) = bumpTargetsFrom L s fuel := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      simp only [Nat.zero_add]
      unfold bumpTargetsFrom; dsimp only
      have hlen : (L ++ none :: R).length - (R.length + 1) = L.length := by simp
      have hnotle : ¬ (L ++ none :: R).length - (R.length + 1) ≤ s := by omega
      rw [ite_eq_right hnotle, hlen]
      have hget : (L ++ none :: R)[L.length]? = some none := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [hget]
    | succ fuel ih =>
      intro hf
      have hsucc : fuel + 1 + (R.length + 1) = (fuel + (R.length + 1)) + 1 := by omega
      rw [hsucc]
      unfold bumpTargetsFrom; dsimp only
      have hidx : (L ++ none :: R).length - (fuel + (R.length + 1) + 1) = L.length - (fuel + 1) := by
        simp; omega
      rw [hidx]
      by_cases hle : L.length - (fuel + 1) ≤ s
      · rw [ite_eq_left hle, ite_eq_left hle]
        exact ih (by omega)
      · rw [ite_eq_right hle, ite_eq_right hle]
        have hlt : L.length - (fuel + 1) < L.length := by omega
        rw [List.getElem?_append_left hlt]
        cases L[L.length - (fuel + 1)]? with
        | none => rfl
        | some ov =>
          cases ov with
          | none => rfl
          | some c =>
            simp only
            congr 1
            exact ih (by omega)
  have hlen : (L ++ none :: R).length = L.length + (R.length + 1) := by simp
  rw [hlen]
  exact hgen L.length (Nat.le_refl _)

theorem bumpTargetsFrom_append_right (A B : List (Option Nat)) (s : Nat) :
    bumpTargetsFrom (A ++ B) (A.length + s) (A ++ B).length =
      (bumpTargetsFrom B s B.length).map fun (t, c) => (A.length + t, c) := by
  -- First skip `A` (all indices `< A.length ≤ A.length + s`)
  have hskip : ∀ (fuel : Nat) (hf : fuel ≤ A.length),
      bumpTargetsFrom (A ++ B) (A.length + s) (fuel + B.length) =
      bumpTargetsFrom (A ++ B) (A.length + s) B.length := by
    intro fuel
    induction fuel with
    | zero => intro _; simp
    | succ fuel ih =>
      intro hf
      have hsucc : fuel + 1 + B.length = (fuel + B.length) + 1 := by omega
      rw [hsucc]
      have hle : (A ++ B).length - (fuel + B.length + 1) ≤ A.length + s := by simp; omega
      have hstep : bumpTargetsFrom (A ++ B) (A.length + s) ((fuel + B.length) + 1) =
          bumpTargetsFrom (A ++ B) (A.length + s) (fuel + B.length) := by
        rw [bumpTargetsFrom]; rw [ite_eq_left hle]
      rw [hstep]
      exact ih (by omega)
  have hscan : ∀ (fuel : Nat) (hf : fuel ≤ B.length),
      bumpTargetsFrom (A ++ B) (A.length + s) fuel =
      (bumpTargetsFrom B s fuel).map fun (t, c) => (A.length + t, c) := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro hf
      unfold bumpTargetsFrom
      have hidx : (A ++ B).length - (fuel + 1) = A.length + (B.length - (fuel + 1)) := by
        simp; omega
      rw [hidx]
      by_cases hle : B.length - (fuel + 1) ≤ s
      · have hle' : A.length + (B.length - (fuel + 1)) ≤ A.length + s := by omega
        rw [ite_eq_left hle', ite_eq_left hle]; exact ih (by omega)
      · have hle' : ¬ A.length + (B.length - (fuel + 1)) ≤ A.length + s := by omega
        rw [ite_eq_right hle', ite_eq_right hle]
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        cases B[B.length - (fuel + 1)]? with
        | none => rfl
        | some ov =>
          cases ov with
          | none => rfl
          | some c =>
            simp only [List.map_cons]
            congr 1
            exact ih (by omega)
  rw [List.length_append, hskip A.length (Nat.le_refl _), hscan B.length (Nat.le_refl _)]

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem sum_map_mul_left {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem carsOf_set_none_subset (st : List (Option Nat)) (s : Nat) :
    ∀ x ∈ carsOf (st.set s none), x ∈ carsOf st := by
  induction st generalizing s with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    cases s with
    | zero => intro x hx; simp [carsOf] at hx ⊢; cases a <;> simp_all
    | succ s' =>
      intro x hx
      cases a <;> simp only [List.set_cons_succ, carsOf, List.filterMap_cons, id, List.mem_cons] at hx ⊢
      · exact ih s' x hx
      · rcases hx with rfl | hx'; exact Or.inl rfl; exact Or.inr (ih s' x hx')

theorem carsOf_set_some_subset (st : List (Option Nat)) (s c : Nat) (hc : c ∈ carsOf st) :
    ∀ x ∈ carsOf (st.set s (some c)), x ∈ carsOf st := by
  intro x hx
  rw [mem_carsOf_iff] at hx
  rcases List.mem_iff_getElem?.mp hx with ⟨i, hi⟩
  rw [List.getElem?_set] at hi
  by_cases heq : s = i
  · split at hi
    · split at hi
      · injection hi with hi; injection hi with hi; subst hi; exact hc
      · cases hi
    · contradiction
  · rw [ite_eq_right heq] at hi
    exact (mem_carsOf_iff st x).mpr (List.mem_iff_getElem?.mpr ⟨i, hi⟩)

theorem undoSteps_cars_subset (st : List (Option Nat)) (hne : carsOf st ≠ []) :
    ∀ st' ∈ undoSteps st, ∀ x ∈ carsOf st', x ∈ carsOf st := by
  unfold undoSteps
  cases hcs : carsOf st with
  | nil => exact absurd hcs hne
  | cons c0 cs0 =>
    simp only
    intro st' hmem x hx
    rcases List.mem_cons.mp hmem with rfl | hb
    · rw [← hcs]; exact carsOf_set_none_subset st _ x hx
    · rw [List.mem_map] at hb
      rcases hb with ⟨⟨t, c⟩, htc, rfl⟩
      have hm := (mem_bumpTargetsFrom_iff st _ t c).mp htc
      have hc_in : c ∈ carsOf st := (mem_carsOf_iff st c).mpr (List.mem_iff_getElem?.mpr ⟨t, hm.2.2.1⟩)
      rw [← hcs]; exact carsOf_set_some_subset st _ c hc_in x (carsOf_set_none_subset _ t x hx)

/-- **Empty-Barrier Factorization Theorem**: whenever `L` and `R` have disjoint car sets,
`uc (L ++ none :: R) = uc L * uc R`. -/
theorem uc_append_none :
    ∀ (k : Nat) (L R : List (Option Nat)),
      (carsOf L).length + (carsOf R).length = k →
      (∀ a ∈ carsOf L, ∀ b ∈ carsOf R, a ≠ b) →
      uc (L ++ none :: R) = uc L * uc R := by
  intro k
  induction k with
  | zero =>
    intro L R hlen _
    have hL : carsOf L = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hR : carsOf R = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hLR : carsOf (L ++ none :: R) = [] := by
      rw [carsOf_append, hL]; simp only [carsOf, List.filterMap_cons, id, List.nil_append]; exact hR
    rw [uc_of_carsOf_nil hLR, uc_of_carsOf_nil hL, uc_of_carsOf_nil hR]
  | succ k ih =>
    intro L R hlen hdisj
    have hLR_cars : carsOf (L ++ none :: R) = carsOf L ++ carsOf R := by
      rw [carsOf_append]; rfl
    have hne_LR : carsOf (L ++ none :: R) ≠ [] := by
      intro h; rw [hLR_cars] at h
      have := congrArg List.length h; rw [List.length_append, List.length_nil] at this; omega
    -- Compare maxima of L and R
    by_cases hL_empty : carsOf L = []
    · -- All cars are in R!
      have hne_R : carsOf R ≠ [] := by
        intro h; rw [hL_empty, h] at hlen; simp at hlen
      rw [uc_unfold _ hne_LR, uc_of_carsOf_nil hL_empty, Nat.one_mul, uc_unfold R hne_R]
      have hsteps : undoSteps (L ++ none :: R) = (undoSteps R).map fun R' => L ++ none :: R' := by
        unfold undoSteps
        rw [hLR_cars, hL_empty, List.nil_append]
        cases hcs : carsOf R with
        | nil => exact absurd hcs hne_R
        | cons c0 cs0 =>
          simp only
          let m := listMax (c0 :: cs0)
          have hnotL : some m ∉ L ++ [none] := by
            intro hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · have := (mem_carsOf_iff L m).mpr h1; rw [hL_empty] at this; cases this
            · simp at h2
          have hsplit : L ++ none :: R = (L ++ [none]) ++ R := by simp
          rw [hsplit, indexOfOpt_append_right (some m) (L ++ [none]) R hnotL]
          simp only [List.map_cons]
          congr 1
          · rw [list_set_append_right]; simp [List.append_assoc]; rfl
          · rw [bumpTargetsFrom_append_right (L ++ [none]) R (indexOfOpt (some m) R), List.map_map, List.map_map]
            apply List.map_congr_left
            intro ⟨t, c⟩ _
            simp only [Function.comp_apply]
            rw [list_set_append_right, list_set_append_right]; simp [List.append_assoc]; rfl
      rw [hsteps, List.map_map]
      congr 1
      apply List.map_congr_left
      intro R' hR'
      have hlen' := undoSteps_cars_length R hne_R R' hR'
      have hdisj' : ∀ a ∈ carsOf L, ∀ b ∈ carsOf R', a ≠ b := fun a ha => by rw [hL_empty] at ha; cases ha
      have hih := ih L R' (by omega) hdisj'
      rw [Function.comp_apply, hih, uc_of_carsOf_nil hL_empty, Nat.one_mul]
    · by_cases hR_empty : carsOf R = []
      · -- All cars are in L!
        rw [uc_unfold _ hne_LR, uc_of_carsOf_nil hR_empty, Nat.mul_one, uc_unfold L hL_empty]
        have hsteps : undoSteps (L ++ none :: R) = (undoSteps L).map fun L' => L' ++ none :: R := by
          unfold undoSteps
          rw [hLR_cars, hR_empty, List.append_nil]
          cases hcs : carsOf L with
          | nil => exact absurd hcs hL_empty
          | cons c0 cs0 =>
            simp only
            let m := listMax (c0 :: cs0)
            have hmL : some m ∈ L := (mem_carsOf_iff L m).mp (hcs ▸ listMax_mem (by simp))
            have hs_lt : indexOfOpt (some m) L < L.length := indexOfOpt_lt_length hmL
            rw [indexOfOpt_append_left (some m) L (none :: R) hmL]
            simp only [List.map_cons]
            congr 1
            · exact list_set_append_left L (none :: R) hs_lt none
            · rw [bumpTargetsFrom_append_none_left L R _ hs_lt, List.map_map]
              apply List.map_congr_left
              intro ⟨t, c⟩ htc
              have hm' := (mem_bumpTargetsFrom_iff L _ t c).mp htc
              simp only [Function.comp_apply]
              rw [list_set_append_left L (none :: R) hs_lt (some c),
                  list_set_append_left (L.set _ (some c)) (none :: R) (by simp; exact hm'.2.1) none]
        rw [hsteps, List.map_map]
        congr 1
        apply List.map_congr_left
        intro L' hL'
        have hlen' := undoSteps_cars_length L hL_empty L' hL'
        have hdisj' : ∀ a ∈ carsOf L', ∀ b ∈ carsOf R, a ≠ b := fun _ _ b hb => by rw [hR_empty] at hb; cases hb
        have hih := ih L' R (by omega) hdisj'
        rw [Function.comp_apply, hih, uc_of_carsOf_nil hR_empty, Nat.mul_one]
      · -- Both `L` and `R` are nonempty; since disjoint, `listMax (carsOf L) ≠ listMax (carsOf R)`.
        have hmL_mem : listMax (carsOf L) ∈ carsOf L := listMax_mem hL_empty
        have hmR_mem : listMax (carsOf R) ∈ carsOf R := listMax_mem hR_empty
        have hne_max : listMax (carsOf L) ≠ listMax (carsOf R) := hdisj _ hmL_mem _ hmR_mem
        by_cases hgt : listMax (carsOf R) < listMax (carsOf L)
        · -- Max is in L!
          have hmax_eq : listMax (carsOf L ++ carsOf R) = listMax (carsOf L) := by
            rw [listMax_append]; exact Nat.max_eq_left (Nat.le_of_lt hgt)
          rw [uc_unfold _ hne_LR, uc_unfold L hL_empty]
          have hsteps : undoSteps (L ++ none :: R) = (undoSteps L).map fun L' => L' ++ none :: R := by
            unfold undoSteps
            rw [hLR_cars]
            cases hcs : carsOf L ++ carsOf R with
            | nil => rw [← hLR_cars] at hcs; exact absurd hcs hne_LR
            | cons c0 cs0 =>
              cases hcsL : carsOf L with
              | nil => exact absurd hcsL hL_empty
              | cons l0 ls0 =>
                simp only
                have hm_eq : listMax (c0 :: cs0) = listMax (l0 :: ls0) := by
                  rw [← hcs, ← hcsL]; exact hmax_eq
                rw [hm_eq]
                have hne_l0 : l0 :: ls0 ≠ [] := by simp
                have hmL' : some (listMax (l0 :: ls0)) ∈ L :=
                  (mem_carsOf_iff L _).mp (hcsL.symm ▸ listMax_mem hne_l0)
                have hs_lt : indexOfOpt (some (listMax (l0 :: ls0))) L < L.length :=
                  indexOfOpt_lt_length hmL'
                rw [indexOfOpt_append_left _ L (none :: R) hmL']
                simp only [List.map_cons]
                congr 1
                · exact list_set_append_left L (none :: R) hs_lt none
                · rw [bumpTargetsFrom_append_none_left L R _ hs_lt, List.map_map]
                  apply List.map_congr_left
                  intro ⟨t, c⟩ htc
                  have hm' := (mem_bumpTargetsFrom_iff L _ t c).mp htc
                  simp only [Function.comp_apply]
                  rw [list_set_append_left L (none :: R) hs_lt (some c),
                      list_set_append_left (L.set _ (some c)) (none :: R) (by simp; exact hm'.2.1) none]
          rw [hsteps, List.map_map]
          have hmap : ((undoSteps L).map (uc ∘ fun L' => L' ++ none :: R)) =
              ((undoSteps L).map fun L' => uc L' * uc R) := by
            apply List.map_congr_left
            intro L' hL'
            have hlen' := undoSteps_cars_length L hL_empty L' hL'
            have hsub := undoSteps_cars_subset L hL_empty L' hL'
            exact ih L' R (by omega) (fun a ha b hb => hdisj a (hsub a ha) b hb)
          rw [hmap, sum_map_mul_right]
        · -- Max is in R!
          have hlt : listMax (carsOf L) < listMax (carsOf R) := by omega
          have hmax_eq : listMax (carsOf L ++ carsOf R) = listMax (carsOf R) := by
            rw [listMax_append]; exact Nat.max_eq_right (Nat.le_of_lt hlt)
          rw [uc_unfold _ hne_LR, uc_unfold R hR_empty]
          have hsteps : undoSteps (L ++ none :: R) = (undoSteps R).map fun R' => L ++ none :: R' := by
            unfold undoSteps
            rw [hLR_cars]
            cases hcs : carsOf L ++ carsOf R with
            | nil => rw [← hLR_cars] at hcs; exact absurd hcs hne_LR
            | cons c0 cs0 =>
              cases hcsR : carsOf R with
              | nil => exact absurd hcsR hR_empty
              | cons r0 rs0 =>
                simp only
                have hm_eq : listMax (c0 :: cs0) = listMax (r0 :: rs0) := by
                  rw [← hcs, ← hcsR]; exact hmax_eq
                rw [hm_eq]
                have hnotL : some (listMax (r0 :: rs0)) ∉ L ++ [none] := by
                  intro hmem
                  rcases List.mem_append.mp hmem with h1 | h2
                  · have hinL := (mem_carsOf_iff L _).mpr h1
                    have hle := le_listMax hinL
                    rw [← hcsR] at hle; omega
                  · simp at h2
                have hsplit : L ++ none :: R = (L ++ [none]) ++ R := by simp
                rw [hsplit, indexOfOpt_append_right _ (L ++ [none]) R hnotL]
                simp only [List.map_cons]
                congr 1
                · rw [list_set_append_right]; simp [List.append_assoc]
                · rw [bumpTargetsFrom_append_right (L ++ [none]) R _, List.map_map, List.map_map]
                  apply List.map_congr_left
                  intro ⟨t, c⟩ _
                  simp only [Function.comp_apply]
                  rw [list_set_append_right, list_set_append_right]; simp [List.append_assoc]
          rw [hsteps, List.map_map]
          have hmap : ((undoSteps R).map (uc ∘ fun R' => L ++ none :: R')) =
              ((undoSteps R).map fun R' => uc L * uc R') := by
            apply List.map_congr_left
            intro R' hR'
            have hlen' := undoSteps_cars_length R hR_empty R' hR'
            have hsub := undoSteps_cars_subset R hR_empty R' hR'
            exact ih L R' (by omega) (fun a ha b hb => hdisj a ha b (hsub b hb))
          rw [hmap, sum_map_mul_left]

theorem uc_cons_none (R : List (Option Nat)) : uc (none :: R) = uc R := by
  have h := uc_append_none (carsOf R).length [] R (by simp [carsOf]) (fun _ ha => by cases ha)
  simpa [uc_of_carsOf_nil (st := []) rfl] using h

theorem uc_append_none_singleton (L : List (Option Nat)) : uc (L ++ [none]) = uc L := by
  have h := uc_append_none (carsOf L).length L [] (by simp [carsOf]) (fun _ _ _ hb => by cases hb)
  simpa [uc_of_carsOf_nil (st := []) rfl] using h

theorem uc_singleton (c : Nat) : uc [some c] = 1 := rfl

theorem uc_pair_gt {b c : Nat} (h : c < b) : uc [some b, some c] = 2 := by
  have hne : carsOf [some b, some c] ≠ [] := by simp [carsOf]
  rw [uc_unfold _ hne]
  have hmax : listMax [b, c] = b := by simp [listMax]; omega
  have hcn : uc [some c, none] = 1 := by
    have := uc_append_none_singleton [some c]
    simpa [uc_singleton] using this
  simp [undoSteps, carsOf, hmax, indexOfOpt, bumpTargetsFrom, uc_cons_none, uc_singleton, hcn]

theorem uc_triple_201 {b c d : Nat} (h1 : c < d) (h2 : d < b) :
    uc [some b, some c, some d] = 4 := by
  have hne : carsOf [some b, some c, some d] ≠ [] := by simp [carsOf]
  rw [uc_unfold _ hne]
  have hmax : listMax [b, c, d] = b := by simp [listMax]; omega
  simp [undoSteps, carsOf, hmax, indexOfOpt, bumpTargetsFrom, uc_cons_none]
  have hcd : uc [some c, some d] = 1 := by
    have hne2 : carsOf [some c, some d] ≠ [] := by simp [carsOf]
    rw [uc_unfold _ hne2]
    have hm2 : listMax [c, d] = d := by simp [listMax]; omega
    have hne_cd : (some c : Option Nat) ≠ some d := fun heq => by injection heq with heq; omega
    have hcn : uc [some c, none] = 1 := by
      have := uc_append_none_singleton [some c]
      simpa [uc_singleton] using this
    simp [undoSteps, carsOf, hm2, indexOfOpt, hne_cd, bumpTargetsFrom, hcn]
  have hdc : uc [some d, some c, none] = 2 := by
    have := uc_append_none_singleton [some d, some c]
    simpa [uc_pair_gt h1] using this
  have hmid : uc [some c, none, some d] = 1 := by
    have h := uc_append_none 2 [some c] [some d] (by simp [carsOf]) (fun a ha b hb => by
      simp [carsOf] at ha hb; omega)
    simpa [uc_singleton] using h
  rw [hcd, hmid, hdc]

/-! ### Prefix-Minimum Lemmas (`uc (some c :: L) = uc L` and `uc (some b :: some c :: L) = 2 * uc L`) -/

/-- If `c` is strictly smaller than every car in `L`, then prepending `some c` does not change `uc`. -/
theorem uc_cons_min :
    ∀ (k : Nat) (c : Nat) (L : List (Option Nat)),
      (carsOf L).length = k → (∀ x ∈ carsOf L, c < x) →
      uc (some c :: L) = uc L := by
  intro k
  induction k with
  | zero =>
    intro c L hlen _
    have hL : carsOf L = [] := List.eq_nil_of_length_eq_zero hlen
    have hne : carsOf (some c :: L) ≠ [] := by simp [carsOf]
    rw [uc_unfold _ hne, uc_of_carsOf_nil hL]
    -- In `some c :: L`, all entries of `L` are `none`, so `bumpTargetsFrom` is empty!
    have hbt : bumpTargetsFrom (some c :: L) 0 (some c :: L).length = [] := by
      have hLnone : ∀ i, i < L.length → L[i]? = some none := by
        intro i hi
        cases h : L[i]? with
        | none => have := List.getElem?_eq_none_iff.mp h; omega
        | some ov =>
          cases ov with
          | none => rfl
          | some x =>
            have hx : x ∈ carsOf L := (mem_carsOf_iff L x).mpr (List.mem_iff_getElem?.mpr ⟨i, h⟩)
            rw [hL] at hx; cases hx
      cases L with
      | nil => rfl
      | cons a t =>
        have ha : a = none := by
          have := hLnone 0 (by simp); simp at this; exact this
        subst ha
        have hstep : bumpTargetsFrom (some c :: none :: t) 0 (t.length + 2) =
            bumpTargetsFrom (some c :: none :: t) 0 (t.length + 1) := by
          rw [bumpTargetsFrom]; simp
        rw [List.length_cons, List.length_cons, hstep]
        have h1 : (some c :: none :: t).length - (t.length + 1) = 1 := by simp
        unfold bumpTargetsFrom; dsimp only; rw [h1]; simp
    have hcs : carsOf (some c :: L) = [c] := by
      unfold carsOf; simp only [List.filterMap_cons, id]; exact congrArg (c :: ·) hL
    have hidx0 : indexOfOpt (some c) (some c :: L) = 0 := by simp [indexOfOpt]
    simp only [undoSteps, hcs, listMax, Nat.max_zero, hidx0, hbt, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero, List.set_cons_zero]
    rw [uc_cons_none, uc_of_carsOf_nil hL]
  | succ k ih =>
    intro c L hlen hlt
    have hneL : carsOf L ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    have hneCL : carsOf (some c :: L) ≠ [] := by simp [carsOf]
    rw [uc_unfold _ hneCL, uc_unfold L hneL]
    have hsteps : undoSteps (some c :: L) = (undoSteps L).map (some c :: ·) := by
      unfold undoSteps
      simp only [carsOf, List.filterMap_cons]
      cases hcsL : carsOf L with
      | nil => exact absurd hcsL hneL
      | cons l0 ls0 =>
        have hne_l0 : l0 :: ls0 ≠ [] := by simp
        have hcl : c < listMax (l0 :: ls0) :=
          hlt _ (hcsL.symm ▸ listMax_mem hne_l0)
        have hmax : listMax (c :: l0 :: ls0) = listMax (l0 :: ls0) := by
          simp only [listMax]; exact Nat.max_eq_right (Nat.le_of_lt hcl)
        have hne_opt : (some c : Option Nat) ≠ some (listMax (l0 :: ls0)) := by
          intro h; injection h with h; omega
        have hidx : indexOfOpt (some (listMax (l0 :: ls0))) (some c :: L) =
            1 + indexOfOpt (some (listMax (l0 :: ls0))) L := by
          simp [indexOfOpt, hne_opt]
        have hbt : bumpTargetsFrom (some c :: L) (1 + indexOfOpt (some (listMax (l0 :: ls0))) L)
            (some c :: L).length =
            (bumpTargetsFrom L (indexOfOpt (some (listMax (l0 :: ls0))) L) L.length).map
              fun (t, v) => (1 + t, v) := by
          simpa using bumpTargetsFrom_append_right [some c] L (indexOfOpt (some (listMax (l0 :: ls0))) L)
        simp only [carsOf] at hcsL
        rw [hcsL]; simp only [id, hmax, hidx, hbt, List.map_cons, List.map_map]
        congr 1
        · rw [Nat.add_comm 1]; rfl
        · apply List.map_congr_left
          intro ⟨t, v⟩ _
          simp only [Function.comp_apply, Nat.add_comm 1]
          rfl
    rw [hsteps, List.map_map]
    congr 1
    apply List.map_congr_left
    intro L' hL'
    have hlen' := undoSteps_cars_length L hneL L' hL'
    have hsub := undoSteps_cars_subset L hneL L' hL'
    exact ih c L' (by omega) (fun x hx => hlt x (hsub x hx))

/-- If `c < b` and every car in `L` is `> b`, then `uc (some b :: some c :: L) = 2 * uc L`. -/
theorem uc_cons_cons_lt :
    ∀ (k : Nat) (b c : Nat) (L : List (Option Nat)),
      (carsOf L).length = k → c < b → (∀ x ∈ carsOf L, b < x) →
      uc (some b :: some c :: L) = 2 * uc L := by
  intro k
  induction k with
  | zero =>
    intro b c L hlen hcb _
    have hL : carsOf L = [] := List.eq_nil_of_length_eq_zero hlen
    have hLnone : ∀ x ∈ L, x = none := by
      intro x hx
      cases x with
      | none => rfl
      | some v => have : v ∈ carsOf L := (mem_carsOf_iff L v).mpr hx; rw [hL] at this; cases this
    rw [uc_of_carsOf_nil hL, Nat.mul_one]
    cases L with
    | nil => exact uc_pair_gt hcb
    | cons a t =>
      have ha : a = none := hLnone a List.mem_cons_self
      subst ha
      have ht_empty : carsOf t = [] := by simpa [carsOf] using hL
      have hlen2 : (carsOf [some b, some c]).length + (carsOf t).length = 2 := by
        rw [ht_empty]; rfl
      have hfac := uc_append_none 2 [some b, some c] t hlen2
        (fun _ _ _ hb => by rw [ht_empty] at hb; cases hb)
      simpa [uc_pair_gt hcb, uc_of_carsOf_nil ht_empty] using hfac
  | succ k ih =>
    intro b c L hlen hcb hlt
    have hneL : carsOf L ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    have hneBCL : carsOf (some b :: some c :: L) ≠ [] := by simp [carsOf]
    rw [uc_unfold _ hneBCL, uc_unfold L hneL]
    have hsteps : undoSteps (some b :: some c :: L) =
        (undoSteps L).map (fun L' => some b :: some c :: L') := by
      unfold undoSteps
      simp only [carsOf, List.filterMap_cons]
      cases hcsL : carsOf L with
      | nil => exact absurd hcsL hneL
      | cons l0 ls0 =>
        have hne_l0 : l0 :: ls0 ≠ [] := by simp
        have hbl : b < listMax (l0 :: ls0) := hlt _ (hcsL.symm ▸ listMax_mem hne_l0)
        have hcl : c < listMax (l0 :: ls0) := Nat.lt_trans hcb hbl
        have hmax : listMax (b :: c :: l0 :: ls0) = listMax (l0 :: ls0) := by
          change max b (max c (listMax (l0 :: ls0))) = listMax (l0 :: ls0)
          rw [Nat.max_eq_right (Nat.le_of_lt hcl), Nat.max_eq_right (Nat.le_of_lt hbl)]
        have hne_b : (some b : Option Nat) ≠ some (listMax (l0 :: ls0)) := by
          intro h; injection h with h; omega
        have hne_c : (some c : Option Nat) ≠ some (listMax (l0 :: ls0)) := by
          intro h; injection h with h; omega
        have hidx : indexOfOpt (some (listMax (l0 :: ls0))) (some b :: some c :: L) =
            2 + indexOfOpt (some (listMax (l0 :: ls0))) L := by
          simp [indexOfOpt, hne_b, hne_c]; omega
        have hbt : bumpTargetsFrom (some b :: some c :: L) (2 + indexOfOpt (some (listMax (l0 :: ls0))) L)
            (some b :: some c :: L).length =
            (bumpTargetsFrom L (indexOfOpt (some (listMax (l0 :: ls0))) L) L.length).map
              fun (t, v) => (2 + t, v) := by
          simpa using bumpTargetsFrom_append_right [some b, some c] L (indexOfOpt (some (listMax (l0 :: ls0))) L)
        simp only [carsOf] at hcsL
        rw [hcsL]; simp only [id, hmax, hidx, hbt, List.map_cons, List.map_map]
        congr 1
        · rw [Nat.add_comm 2]; rfl
        · apply List.map_congr_left
          intro ⟨t, v⟩ _
          simp only [Function.comp_apply, Nat.add_comm 2]
          rfl
    rw [hsteps, List.map_map]
    have hmap : ((undoSteps L).map (uc ∘ fun L' => some b :: some c :: L')) =
        ((undoSteps L).map fun L' => 2 * uc L') := by
      apply List.map_congr_left
      intro L' hL'
      have hlen' := undoSteps_cars_length L hneL L' hL'
      have hsub := undoSteps_cars_subset L hneL L' hL'
      exact ih b c L' (by omega) hcb (fun x hx => hlt x (hsub x hx))
    rw [hmap, sum_map_mul_left]

/-! ## Section 6: Motzkin Numbers and Exact Closed Forms (Theorems 1 and 2) -/

/-- Sum `∑_{a = 0}^{k} f a` as a clean pure-`Nat` recursive helper. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} :
    ∀ (n : Nat), (∀ i < n, f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (f g : Nat → Nat) :
    ∀ (n : Nat), sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_add f g n]; omega

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ (n : Nat), sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_mul_left c f n, Nat.mul_add]

theorem sumRange_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ (n : Nat), sumRange (fun i => f i * c) n = sumRange f n * c
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_mul_right c f n, Nat.add_mul]

theorem sumRange_succ_start (f : Nat → Nat) :
    ∀ (n : Nat), sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1))
    rw [sumRange_succ_start f n]; omega

theorem sumRange_eq_list_range_sum (f : Nat → Nat) :
    ∀ (n : Nat), sumRange f n = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp [sumRange, sumRange_eq_list_range_sum f n]

/-- Motzkin numbers defined directly by the convolution recurrence:
`M 0 = 1`, `M 1 = 1`, `M (k + 2) = M (k + 1) + ∑_{a=0}^{k} M a * M (k - a)`. -/
def motzkin : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    motzkin (k + 1) +
      ((List.finRange (k + 1)).map fun i => motzkin i.val * motzkin (k - i.val)).sum
termination_by n => n

theorem motzkin_zero : motzkin 0 = 1 := by unfold motzkin; rfl
theorem motzkin_one : motzkin 1 = 1 := by unfold motzkin; rfl

theorem motzkin_succ_succ (k : Nat) :
    motzkin (k + 2) = motzkin (k + 1) + sumRange (fun a => motzkin a * motzkin (k - a)) (k + 1) := by
  rw [motzkin]
  congr 1
  rw [sumRange_eq_list_range_sum]
  have hfr : (List.finRange (k + 1)).map Fin.val = List.range (k + 1) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k + 1
    · simp [hi]
    · simp [hi]
  rw [← hfr, List.map_map]
  rfl

theorem motzkin_2 : motzkin 2 = 2 := by
  rw [motzkin_succ_succ 0]; simp [sumRange, motzkin_zero, motzkin_one]
theorem motzkin_3 : motzkin 3 = 4 := by
  rw [motzkin_succ_succ 1]; simp [sumRange, motzkin_zero, motzkin_one, motzkin_2]
theorem motzkin_4 : motzkin 4 = 9 := by
  rw [motzkin_succ_succ 2]; simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3]
theorem motzkin_5 : motzkin 5 = 21 := by
  rw [motzkin_succ_succ 3]; simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4]
theorem motzkin_6 : motzkin 6 = 51 := by
  rw [motzkin_succ_succ 4]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5]
theorem motzkin_7 : motzkin 7 = 127 := by
  rw [motzkin_succ_succ 5]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6]
theorem motzkin_8 : motzkin 8 = 323 := by
  rw [motzkin_succ_succ 6]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7]
theorem motzkin_9 : motzkin 9 = 835 := by
  rw [motzkin_succ_succ 7]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8]
theorem motzkin_10 : motzkin 10 = 2188 := by
  rw [motzkin_succ_succ 8]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8, motzkin_9]
theorem motzkin_11 : motzkin 11 = 5798 := by
  rw [motzkin_succ_succ 9]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8, motzkin_9, motzkin_10]
theorem motzkin_12 : motzkin 12 = 15511 := by
  rw [motzkin_succ_succ 10]
  simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8, motzkin_9, motzkin_10, motzkin_11]

theorem motzkin_conv (k : Nat) :
    sumRange (fun a => motzkin a * motzkin (k - a)) (k + 1) + motzkin (k + 1) = motzkin (k + 2) := by
  rw [motzkin_succ_succ]; omega

theorem motzkin_conv_rev (k : Nat) :
    sumRange (fun t => motzkin t * motzkin (k - t)) (k + 1) =
      sumRange (fun t => motzkin (k - t) * motzkin t) (k + 1) := by
  have h : ∀ n, sumRange (fun a => motzkin a * motzkin (n - a)) (n + 1) =
      sumRange (fun a => motzkin (n - a) * motzkin a) (n + 1) := by
    intro n
    have hrev : ∀ (m : Nat) (g : Nat → Nat),
        sumRange g m = sumRange (fun i => g (m - 1 - i)) m := by
      intro m g
      rw [sumRange_eq_list_range_sum, sumRange_eq_list_range_sum]
      have h1 : (List.range m).reverse = (List.range m).map (fun i => m - 1 - i) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < m
        · rw [List.getElem?_reverse (by simp; omega), List.getElem?_map,
              List.getElem?_range hi, List.getElem?_range (by simp; omega)]
          simp
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      rw [← List.sum_reverse, ← List.map_reverse, h1, List.map_map]
      rfl
    rw [hrev (n + 1)]
    apply sumRange_congr
    intro i hi
    simp only [Nat.add_sub_cancel]
    have hsub : n - (n - i) = i := by omega
    rw [hsub]
  exact h k

/-- Triple Motzkin convolution identity:
`∑_{c=0}^{k} M_c * ∑_{a=0}^{k-c} M_a * M_{k-c-a} + 2 * M_{k+3} = M_{k+4}`
(i.e. `∑_{a+b+c = k} M_a M_b M_c = M_{k+4} - 2 M_{k+3}`). -/
theorem motzkin_triple_conv (k : Nat) :
    sumRange (fun t => sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) * motzkin (k - t)) (k + 1) +
      2 * motzkin (k + 3) = motzkin (k + 4) := by
  -- Use `∑_{j=0}^t M_j M_{t-j} + M_{t+1} = M_{t+2}`!
  have h1 : sumRange (fun t =>
      (sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) + motzkin (t + 1)) * motzkin (k - t)) (k + 1) =
      sumRange (fun t => motzkin (t + 2) * motzkin (k - t)) (k + 1) := by
    apply sumRange_congr
    intro t _
    rw [motzkin_conv]
  have hsplit : sumRange (fun t =>
      (sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) + motzkin (t + 1)) * motzkin (k - t)) (k + 1) =
      sumRange (fun t => sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) * motzkin (k - t)) (k + 1) +
      sumRange (fun t => motzkin (t + 1) * motzkin (k - t)) (k + 1) := by
    rw [← sumRange_add]
    apply sumRange_congr; intro t _; exact Nat.add_mul _ _ _
  -- Relate `∑_{t=0}^k M_{t+2} M_{k-t}` to `M_{k+4} - M_{k+3} - M_0 M_{k+2} - M_1 M_{k+1}`
  have hA : sumRange (fun a => motzkin a * motzkin (k + 2 - a)) (k + 3) =
      motzkin 0 * motzkin (k + 2) + motzkin 1 * motzkin (k + 1) +
      sumRange (fun t => motzkin (t + 2) * motzkin (k - t)) (k + 1) := by
    rw [sumRange_succ_start, sumRange_succ_start]
    have hc : sumRange (fun t => motzkin (t + 1 + 1) * motzkin (k + 2 - (t + 1 + 1))) (k + 1) =
        sumRange (fun t => motzkin (t + 2) * motzkin (k - t)) (k + 1) := by
      apply sumRange_congr; intro t _
      have hsub : k + 2 - (t + 1 + 1) = k - t := by omega
      rw [hsub]
    rw [hc]; simp [Nat.add_assoc]
  -- Relate `∑_{t=0}^k M_{t+1} M_{k-t}` to `M_{k+3} - M_{k+2} - M_0 M_{k+1}`
  have hB : sumRange (fun a => motzkin a * motzkin (k + 1 - a)) (k + 2) =
      motzkin 0 * motzkin (k + 1) +
      sumRange (fun t => motzkin (t + 1) * motzkin (k - t)) (k + 1) := by
    rw [sumRange_succ_start]
    have hc : sumRange (fun t => motzkin (t + 1) * motzkin (k + 1 - (t + 1))) (k + 1) =
        sumRange (fun t => motzkin (t + 1) * motzkin (k - t)) (k + 1) := by
      apply sumRange_congr; intro t _
      have hsub : k + 1 - (t + 1) = k - t := by omega
      rw [hsub]
    rw [hc]; simp
  have hm4 : sumRange (fun a => motzkin a * motzkin (k + 2 - a)) (k + 3) + motzkin (k + 3) = motzkin (k + 4) :=
    motzkin_conv (k + 2)
  have hm3 : sumRange (fun a => motzkin a * motzkin (k + 1 - a)) (k + 2) + motzkin (k + 2) = motzkin (k + 3) :=
    motzkin_conv (k + 1)
  rw [motzkin_zero, motzkin_one, Nat.one_mul, Nat.one_mul] at hA
  rw [motzkin_zero, Nat.one_mul] at hB
  omega

/-! ### Helper Constructors for Decreasing and Split `List (Option Nat)` States -/

/-- Decreasing list of `k` cars `[some (k - 1), some (k - 2), ..., some 0]`. -/
def decList : Nat → List (Option Nat)
  | 0 => []
  | k + 1 => some k :: decList k

/-- Shifted decreasing list `[some (base + k - 1), ..., some base]`. -/
def decListShift (base k : Nat) : List (Option Nat) :=
  (decList k).map (Option.map (· + base))

theorem uc_decListShift (base k : Nat) : uc (decListShift base k) = uc (decList k) :=
  uc_map_strictMono (· + base) (fun _ _ h => by omega) (carsOf (decList k)).length (decList k) rfl

theorem decList_length (k : Nat) : (decList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decList, ih]

theorem carsOf_decList (k : Nat) : carsOf (decList k) = (List.range k).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold carsOf at ih ⊢
    simp [decList, ih, List.range_succ]

theorem mem_carsOf_decList (k x : Nat) : x ∈ carsOf (decList k) ↔ x < k := by
  rw [carsOf_decList, List.mem_reverse, List.mem_range]

theorem decList_getElem? (k i : Nat) :
    (decList k)[i]? = if i < k then some (some (k - 1 - i)) else none := by
  induction k generalizing i with
  | zero => simp [decList]
  | succ k ih =>
    cases i with
    | zero => simp [decList]
    | succ i' =>
      simp only [decList, List.getElem?_cons_succ, ih]
      by_cases h : i' < k
      · rw [ite_eq_left h, ite_eq_left (by omega)]; congr 2; omega
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem decList_split (k t : Nat) (ht : t < k) :
    decList k = decListShift (k - t) t ++ [some (k - 1 - t)] ++ decList (k - 1 - t) := by
  apply List.ext_getElem?
  intro i
  rw [decList_getElem?]
  have hlen1 : (decListShift (k - t) t).length = t := by simp [decListShift, decList_length]
  by_cases hi1 : i < t
  · rw [ite_eq_left (by omega), List.append_assoc, List.getElem?_append_left (by omega)]
    simp only [decListShift, List.getElem?_map, decList_getElem?, ite_eq_left hi1, Option.map_some]
    congr 2; omega
  · by_cases hi2 : i = t
    · subst hi2
      rw [ite_eq_left ht, List.append_assoc, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
      rfl
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen1]
      have hpos : i - t = (i - t - 1) + 1 := by omega
      rw [hpos, List.cons_append, List.nil_append, List.getElem?_cons_succ, decList_getElem?]
      by_cases hi3 : i < k
      · rw [ite_eq_left hi3, ite_eq_left (by omega)]; congr 2; omega
      · rw [ite_eq_right hi3, ite_eq_right (by omega)]

theorem decList_set_none (k t : Nat) (ht : t < k) :
    (decList k).set t none = decListShift (k - t) t ++ none :: decList (k - 1 - t) := by
  have h := decList_split k t ht
  have hlen : (decListShift (k - t) t).length = t := by simp [decListShift, decList_length]
  rw [h, List.append_assoc]
  have heq : (decListShift (k - t) t ++ (some (k - 1 - t) :: decList (k - 1 - t))).set t none =
      decListShift (k - t) t ++ (none :: decList (k - 1 - t)) := by
    have h1 := list_set_append_right (decListShift (k - t) t) (some (k - 1 - t) :: decList (k - 1 - t)) 0 none
    rw [hlen, Nat.add_zero] at h1; exact h1
  exact heq

theorem bumpTargetsFrom_full_list (st : List (Option Nat)) (s : Nat)
    (hall : ∀ t, s < t → t < st.length → ∃ c, st[t]? = some (some c)) :
    ∀ (fuel : Nat), fuel ≤ st.length →
      (bumpTargetsFrom st s fuel).map Prod.fst =
        ((List.range fuel).filterMap fun i =>
          let t := st.length - fuel + i
          if s < t then some t else none) := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro hf
    unfold bumpTargetsFrom
    have hidx_lt : st.length - (fuel + 1) < st.length := by omega
    by_cases hle : st.length - (fuel + 1) ≤ s
    · rw [ite_eq_left hle, ih (by omega)]
      rw [List.range_succ_eq_map, List.filterMap_cons]
      have h0 : ¬ s < st.length - (fuel + 1) + 0 := by omega
      rw [ite_eq_right h0, List.filterMap_map]
      congr 1; funext i; dsimp only [Function.comp_apply]
      have : st.length - (fuel + 1) + (i + 1) = st.length - fuel + i := by omega
      rw [this]
    · rw [ite_eq_right hle]
      obtain ⟨c, hc⟩ := hall (st.length - (fuel + 1)) (by omega) hidx_lt
      rw [hc]
      simp only [List.map_cons]
      rw [ih (by omega), List.range_succ_eq_map, List.filterMap_cons]
      have h0 : s < st.length - (fuel + 1) + 0 := by omega
      rw [ite_eq_left h0, List.filterMap_map]
      simp only [Nat.add_zero]
      congr 1
      congr 1; funext i; dsimp only [Function.comp_apply]
      have : st.length - (fuel + 1) + (i + 1) = st.length - fuel + i := by omega
      rw [this]

theorem bumpTargetsFrom_decList (k : Nat) :
    bumpTargetsFrom (decList (k + 1)) 0 (k + 1) =
      (List.range k).map fun i => (i + 1, k - 1 - i) := by
  have hgen : ∀ (fuel : Nat) (hf : fuel ≤ k),
      bumpTargetsFrom (decList (k + 1)) 0 fuel =
      (List.range fuel).map fun i => (k + 1 - fuel + i, fuel - 1 - i) := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro hf
      unfold bumpTargetsFrom
      rw [decList_length]
      have hnotle : ¬ k + 1 - (fuel + 1) ≤ 0 := by omega
      rw [ite_eq_right hnotle, decList_getElem?, ite_eq_left (by omega)]
      have hval : k + 1 - 1 - (k + 1 - (fuel + 1)) = fuel := by omega
      rw [hval]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, ih (by omega)]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]
      apply Prod.ext <;> dsimp only <;> omega
  -- peel off step `fuel = k + 1` (index 0 ≤ 0)
  unfold bumpTargetsFrom
  rw [decList_length]
  simp only [Nat.sub_self, Nat.le_refl, ite_eq_left]
  rw [hgen k (Nat.le_refl k)]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply Prod.ext <;> dsimp only <;> omega

/-- **Theorem 1a**: `uc (decList n) = motzkin n` for every `n : Nat`. -/
theorem uc_decList : ∀ n : Nat, uc (decList n) = motzkin n
  | 0 => by rw [motzkin_zero]; rfl
  | 1 => by rw [motzkin_one]; rfl
  | k + 2 => by
    have hne : carsOf (decList (k + 2)) ≠ [] := by simp [decList, carsOf]
    rw [uc_unfold _ hne]
    have hmax : listMax (carsOf (decList (k + 2))) = k + 1 := by
      apply listMax_eq_of_mem_of_le
      · exact (mem_carsOf_decList (k + 2) (k + 1)).mpr (by omega)
      · intro x hx; have := (mem_carsOf_decList (k + 2) x).mp hx; omega
    have hidx : indexOfOpt (some (k + 1)) (decList (k + 2)) = 0 := by simp [decList, indexOfOpt]
    unfold undoSteps
    cases hcs : carsOf (decList (k + 2)) with
    | nil => exact absurd hcs hne
    | cons c0 cs0 =>
      have hmax' : listMax (c0 :: cs0) = k + 1 := by rw [← hcs]; exact hmax
      simp only [hmax', hidx, decList_length, bumpTargetsFrom_decList (k + 1),
        List.map_cons, List.sum_cons, List.map_map]
      -- First term: `noBump = none :: decList (k + 1)` -> `motzkin (k + 1)`
      have hnoBump : uc ((decList (k + 2)).set 0 none) = motzkin (k + 1) := by
        simp only [decList, List.set_cons_zero, uc_cons_none]
        exact uc_decList (k + 1)
      rw [hnoBump]
      -- Bump terms: for `i ∈ range (k + 1)`, `t = i + 1`, `c = k - i`:
      have hmap_eq : ((List.range (k + 1)).map
          (uc ∘ (fun x : Nat × Nat => ((decList (k + 2)).set 0 (some x.2)).set x.1 none) ∘
            fun i => (i + 1, k + 1 - 1 - i))) =
          (List.range (k + 1)).map (fun i => motzkin i * motzkin (k - i)) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        change uc (some (k + 1 - 1 - i) :: (decList (k + 1)).set i none) = motzkin i * motzkin (k - i)
        rw [decList_set_none (k + 1) i hi]
        have hsub1 : k + 1 - 1 - i = k - i := by omega
        rw [hsub1]
        have hcons_app : some (k - i) :: (decListShift (k + 1 - i) i ++ none :: decList (k - i)) =
            (some (k - i) :: decListShift (k + 1 - i) i) ++ none :: decList (k - i) := rfl
        rw [hcons_app]
        have hdisj : ∀ a ∈ carsOf (some (k - i) :: decListShift (k + 1 - i) i),
            ∀ b ∈ carsOf (decList (k - i)), a ≠ b := by
          intro a ha b hb
          have hb_lt := (mem_carsOf_decList (k - i) b).mp hb
          simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at ha
          rcases ha with rfl | ha'
          · omega
          · change a ∈ carsOf (decListShift (k + 1 - i) i) at ha'
            rw [decListShift, carsOf_map_opt, List.mem_map] at ha'
            rcases ha' with ⟨x, _, rfl⟩; omega
        rw [uc_append_none _ _ _ rfl hdisj]
        have hlt_c : ∀ x ∈ carsOf (decListShift (k + 1 - i) i), k - i < x := by
          intro x hx
          rw [decListShift, carsOf_map_opt, List.mem_map] at hx
          rcases hx with ⟨y, _, rfl⟩; omega
        have hi1 : i < k + 2 := by omega
        have hi2 : k - i < k + 2 := by omega
        rw [uc_cons_min _ (k - i) _ rfl hlt_c, uc_decListShift, uc_decList i, uc_decList (k - i)]
      rw [hmap_eq, ← sumRange_eq_list_range_sum, motzkin_succ_succ]
termination_by n => n

/-- `permList n (decPerm n) = decList n`. -/
theorem permList_decPerm (n : Nat) : permList n (decPerm n) = decList n := by
  apply List.ext_getElem?
  intro i
  rw [permList, toListState_getElem?, decList_getElem?]
  by_cases h : i < n
  · rw [dite_eq_left h, ite_eq_left h]; simp [decPerm]
  · rw [dite_eq_right h, ite_eq_right h]

/-- **Theorem 1a (for `mvpFibreCard`)**: `mvpFibreCard n (decPerm n) = motzkin n` for all `n`. -/
theorem mvpFibreCard_decPerm (n : Nat) : mvpFibreCard n (decPerm n) = motzkin n := by
  rw [mvpFibreCard_eq_undoCount, permList_decPerm, undoCount_eq_uc]
  · exact uc_decList n
  · rw [carsOf_decList, List.length_reverse, List.length_range]; exact Nat.le_refl n

/-! ### Exact Closed Form for `splitRightTwoPerm n` (Theorem 1b) -/

/-- `split2List n` (`n ≥ 2`): `[some (n - 2), some (n - 1)] ++ decList (n - 2)`. -/
def split2List (n : Nat) : List (Option Nat) :=
  if n < 2 then decList n
  else some (n - 2) :: some (n - 1) :: decList (n - 2)

def split2Shift (base n : Nat) : List (Option Nat) :=
  (split2List n).map (Option.map (· + base))

theorem uc_split2Shift (base n : Nat) : uc (split2Shift base n) = uc (split2List n) :=
  uc_map_strictMono (· + base) (fun _ _ h => by omega) (carsOf (split2List n)).length (split2List n) rfl

theorem split2List_length (n : Nat) : (split2List n).length = n := by
  unfold split2List
  by_cases h : n < 2
  · rw [ite_eq_left h, decList_length]
  · rw [ite_eq_right h]; simp [decList_length]; omega

theorem mem_carsOf_split2List (n x : Nat) : x ∈ carsOf (split2List n) ↔ x < n := by
  unfold split2List
  by_cases h : n < 2
  · rw [ite_eq_left h, mem_carsOf_decList]
  · rw [ite_eq_right h]
    simp only [carsOf, List.filterMap_cons, id, List.mem_cons]
    have hdec : x ∈ (decList (n - 2)).filterMap id ↔ x < n - 2 := mem_carsOf_decList (n - 2) x
    rw [hdec]
    omega

theorem carsOf_split2List_length (n : Nat) : (carsOf (split2List n)).length = n := by
  unfold split2List
  by_cases h : n < 2
  · rw [ite_eq_left h, carsOf_decList, List.length_reverse, List.length_range]
  · rw [ite_eq_right h]
    simp only [carsOf, List.filterMap_cons, id, List.length_cons]
    have hdec : ((decList (n - 2)).filterMap id).length = n - 2 := by
      change (carsOf (decList (n - 2))).length = n - 2
      rw [carsOf_decList, List.length_reverse, List.length_range]
    omega

/-- General two-step backward formula for `[some (k + 1), some (k + 2)] ++ decList (k + 1)` (any `n = k + 2 ≥ 2`)! -/
theorem bumpTargetsFrom_cons_cons_dec (a b k : Nat) :
    bumpTargetsFrom (some a :: some b :: decList k) 1 (k + 2) =
      (List.range k).map fun i => (i + 2, k - 1 - i) := by
  have h1 := bumpTargetsFrom_append_right [some a] (some b :: decList k) 0
  have hlen : ([some a] ++ some b :: decList k).length = k + 2 := by simp [decList_length]
  rw [hlen] at h1
  have h2 : bumpTargetsFrom (some b :: decList k) 0 (k + 1) =
      (List.range k).map fun i => (i + 1, k - 1 - i) := by
    have h3 : ∀ (fuel : Nat), fuel ≤ k →
        bumpTargetsFrom (some b :: decList k) 0 fuel =
        (List.range fuel).map fun i => (k + 1 - fuel + i, fuel - 1 - i) := by
      intro fuel
      induction fuel with
      | zero => intro _; rfl
      | succ fuel ih =>
        intro hf
        unfold bumpTargetsFrom
        have hlen' : (some b :: decList k).length = k + 1 := by simp [decList_length]
        rw [hlen']
        have hnotle : ¬ k + 1 - (fuel + 1) ≤ 0 := by omega
        rw [ite_eq_right hnotle]
        have hpos : k + 1 - (fuel + 1) = (k - (fuel + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ, decList_getElem?, ite_eq_left (by omega)]
        have hval : k - 1 - (k - (fuel + 1)) = fuel := by omega
        rw [hval]
        simp only [List.range_succ_eq_map, List.map_cons, List.map_map, ih (by omega)]
        congr 1
        apply List.map_congr_left
        intro i hi; rw [List.mem_range] at hi; simp only [Function.comp_apply]
        apply Prod.ext <;> dsimp only <;> omega
    unfold bumpTargetsFrom
    have hlen' : (some b :: decList k).length = k + 1 := by simp [decList_length]
    rw [hlen', Nat.sub_self, ite_eq_left (Nat.le_refl 0), h3 k (Nat.le_refl k)]
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi; apply Prod.ext <;> dsimp only <;> omega
  have hlen2 : (some b :: decList k).length = k + 1 := by simp [decList_length]
  rw [hlen2, h2, List.map_map] at h1
  simp only [List.length_singleton, List.singleton_append, Nat.add_zero] at h1
  rw [h1]
  apply List.map_congr_left
  intro i _; simp only [Function.comp_apply]; apply Prod.ext <;> dsimp only <;> omega

theorem bumpTargetsFrom_prefix_barrier (a c : Nat) (L R : List (Option Nat))
    (hL : ∀ i < L.length, ∃ v, L[i]? = some (some v)) :
    bumpTargetsFrom (some a :: some c :: (L ++ none :: R)) 0
      (some a :: some c :: (L ++ none :: R)).length =
      (1, c) :: (List.range L.length).map fun i => (i + 2, (L[i]?.getD none).getD 0) := by
  have hsplit : some a :: some c :: (L ++ none :: R) =
      (some a :: some c :: L) ++ none :: R := rfl
  rw [hsplit, bumpTargetsFrom_append_none_left (some a :: some c :: L) R 0 (by simp)]
  -- Scan `some a :: some c :: L` from index 0
  have hgen : ∀ (fuel : Nat) (hf : fuel ≤ L.length),
      bumpTargetsFrom (some a :: some c :: L) 0 fuel =
      (List.range fuel).map fun i =>
        (L.length + 2 - fuel + i, (L[L.length - fuel + i]?.getD none).getD 0) := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro hf
      unfold bumpTargetsFrom
      have hlen : (some a :: some c :: L).length = L.length + 2 := by simp
      rw [hlen]
      have hnotle : ¬ L.length + 2 - (fuel + 1) ≤ 0 := by omega
      rw [ite_eq_right hnotle]
      have hidx : L.length + 2 - (fuel + 1) = (L.length - (fuel + 1)) + 2 := by omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ]
      obtain ⟨v, hv⟩ := hL (L.length - (fuel + 1)) (by omega)
      rw [hv]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, ih (by omega)]
      congr 1
      · simp only [Nat.add_zero, hv, Option.getD_some]
      · apply List.map_congr_left
        intro i hi; rw [List.mem_range] at hi; simp only [Function.comp_apply]
        apply Prod.ext <;> dsimp only
        · omega
        · have h2 : L.length - (fuel + 1) + (i + 1) = L.length - fuel + i := by omega
          rw [h2]
  have hlen : (some a :: some c :: L).length = L.length + 2 := by simp
  rw [hlen]
  -- step 0 (index 0 ≤ 0)
  rw [bumpTargetsFrom, hlen, Nat.sub_self, ite_eq_left (Nat.le_refl 0)]
  -- step 1 (index 1: `some c`)
  rw [bumpTargetsFrom, hlen]
  have h1 : L.length + 2 - (L.length + 1) = 1 := by omega
  rw [h1, ite_eq_right (by omega)]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  congr 1
  rw [hgen L.length (Nat.le_refl _)]
  apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  simp only [Nat.sub_self, Nat.zero_add]
  apply Prod.ext <;> dsimp only <;> omega

/-- Value of a state `[some a, some c] ++ decListShift (c + 1) m ++ none :: decList c`
where `a > c + m` (used directly in `split2List`!). -/
theorem uc_split2_step2 (c m : Nat) :
    uc (some (c + m + 1) :: some c :: (decListShift (c + 1) m ++ none :: decList c)) =
      (2 * motzkin m + 2 * sumRange (fun j => motzkin j * motzkin (m - 1 - j)) m) * motzkin c := by
  let st := some (c + m + 1) :: some c :: (decListShift (c + 1) m ++ none :: decList c)
  have hsplit : st = (some (c + m + 1) :: some c :: decListShift (c + 1) m) ++ none :: decList c := rfl
  have hdisj : ∀ x ∈ carsOf (some (c + m + 1) :: some c :: decListShift (c + 1) m),
      ∀ y ∈ carsOf (decList c), x ≠ y := by
    intro x hx y hy
    have hy_lt := (mem_carsOf_decList c y).mp hy
    simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · omega
    · omega
    · change x ∈ carsOf (decListShift (c + 1) m) at hx'
      rw [decListShift, carsOf_map_opt, List.mem_map] at hx'
      rcases hx' with ⟨v, _, rfl⟩; omega
  change uc st = _
  rw [hsplit, uc_append_none _ _ _ rfl hdisj, uc_decList c]
  congr 1
  -- Compute `uc (some (c + m + 1) :: some c :: decListShift (c + 1) m)`
  let L := decListShift (c + 1) m
  let S := some (c + m + 1) :: some c :: L
  have hne : carsOf S ≠ [] := by simp [S, carsOf]
  rw [uc_unfold S hne]
  have hmax : listMax (carsOf S) = c + m + 1 := by
    apply listMax_eq_of_mem_of_le (by simp [S, carsOf])
    intro x hx
    simp only [S, carsOf, List.filterMap_cons, id, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · omega
    · omega
    · change x ∈ carsOf L at hx'
      dsimp only [L] at hx'
      rw [decListShift, carsOf_map_opt, List.mem_map] at hx'
      rcases hx' with ⟨v, hv, rfl⟩
      have := (mem_carsOf_decList m v).mp hv; omega
  have hidx : indexOfOpt (some (c + m + 1)) S = 0 := by simp [S, indexOfOpt]
  have hL_full : ∀ i < L.length, ∃ v, L[i]? = some (some v) := by
    intro i hi
    simp only [L, decListShift, List.length_map, decList_length] at hi
    simp only [L, decListShift, List.getElem?_map, decList_getElem?, ite_eq_left hi]
    exact ⟨m - 1 - i + (c + 1), rfl⟩
  have hbt : bumpTargetsFrom S 0 S.length =
      (1, c) :: (List.range m).map fun j => (j + 2, c + m - j) := by
    have h1 := bumpTargetsFrom_prefix_barrier (c + m + 1) c L [] hL_full
    -- Wait: `S` has no trailing `none`, use `bumpTargetsFrom_append_none_left` on `S ++ [none]`
    have hS_eq : bumpTargetsFrom S 0 S.length = bumpTargetsFrom (S ++ [none]) 0 (S ++ [none]).length :=
      (bumpTargetsFrom_append_none_left S [] 0 (by simp [S])).symm
    rw [hS_eq]
    have h2 : S ++ [none] = some (c + m + 1) :: some c :: (L ++ none :: []) := by simp [S]
    rw [h2, bumpTargetsFrom_prefix_barrier (c + m + 1) c L [] hL_full]
    have hLlen : L.length = m := by simp [L, decListShift, decList_length]
    rw [hLlen]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [L, decListShift, List.getElem?_map, decList_getElem?, ite_eq_left hj, Option.map_some,
      Option.getD_some]
    apply Prod.ext <;> dsimp only <;> omega
  unfold undoSteps
  cases hcs : carsOf S with
  | nil => exact absurd hcs hne
  | cons c0 cs0 =>
    have hmax' : listMax (c0 :: cs0) = c + m + 1 := by rw [← hcs]; exact hmax
    simp only [hmax', hidx, hbt, List.map_cons, List.sum_cons, List.map_map]
    -- Term 0 (noBump): `none :: some c :: L` -> `uc L = motzkin m`
    have h0 : uc (S.set 0 none) = motzkin m := by
      simp only [S, List.set_cons_zero, uc_cons_none]
      have hlt : ∀ x ∈ carsOf L, c < x := by
        intro x hx; dsimp only [L] at hx; rw [decListShift, carsOf_map_opt, List.mem_map] at hx
        rcases hx with ⟨v, _, rfl⟩; omega
      rw [uc_cons_min _ c L rfl hlt, uc_decListShift, uc_decList]
    -- Term 1 (bump spot 1, car `c`): `some c :: none :: L` -> `uc L = motzkin m`
    have h1 : uc ((S.set 0 (some c)).set 1 none) = motzkin m := by
      simp only [S, List.set_cons_zero, List.set_cons_succ]
      have hdisj1 : ∀ x ∈ carsOf [some c], ∀ y ∈ carsOf L, x ≠ y := by
        intro x hx y hy; simp [carsOf] at hx; subst hx
        dsimp only [L] at hy; rw [decListShift, carsOf_map_opt, List.mem_map] at hy
        rcases hy with ⟨v, _, rfl⟩; omega
      have hfac := uc_append_none _ [some c] L rfl hdisj1
      rw [List.singleton_append, uc_singleton, Nat.one_mul] at hfac
      rw [hfac]; exact (uc_decListShift (c + 1) m).trans (uc_decList m)
    -- Terms `j ∈ range m` (bump spot `j + 2`, car `b = c + m - j`):
    -- `some b :: some c :: L.set j none = (some b :: some c :: L₁) ++ none :: L₂`
    -- where `L₁` has length `j` (all `> b > c`), `L₂` has length `m - 1 - j` (all `< b` and `> c`)!
    have hrest : ((List.range m).map
        (uc ∘ (fun x : Nat × Nat => (S.set 0 (some x.2)).set x.1 none) ∘
          fun j => (j + 2, c + m - j))) =
        (List.range m).map (fun j => 2 * (motzkin j * motzkin (m - 1 - j))) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, S, List.set_cons_zero, List.set_cons_succ]
      have hLset : L.set j none =
          decListShift (c + 1 + (m - j)) j ++ none :: decListShift (c + 1) (m - 1 - j) := by
        have h := decList_set_none m j hj
        unfold L decListShift
        have hnone : (none : Option Nat) = Option.map (· + (c + 1)) none := rfl
        rw [hnone, list_set_map (Option.map (· + (c + 1))) (decList m) j none, h, List.map_append]
        simp only [List.map_cons, Option.map_none]
        congr 1
        unfold decListShift; rw [List.map_map]
        apply List.map_congr_left
        intro x _; cases x <;> simp; omega
      rw [hLset]
      have hcons2 : some (c + m - j) :: some c ::
          (decListShift (c + 1 + (m - j)) j ++ none :: decListShift (c + 1) (m - 1 - j)) =
          (some (c + m - j) :: some c :: decListShift (c + 1 + (m - j)) j) ++
            none :: decListShift (c + 1) (m - 1 - j) := rfl
      rw [hcons2]
      have hdisj2 : ∀ x ∈ carsOf (some (c + m - j) :: some c :: decListShift (c + 1 + (m - j)) j),
          ∀ y ∈ carsOf (decListShift (c + 1) (m - 1 - j)), x ≠ y := by
        intro x hx y hy
        rw [decListShift, carsOf_map_opt, List.mem_map] at hy
        rcases hy with ⟨vy, hvy, rfl⟩
        have hvy_lt := (mem_carsOf_decList (m - 1 - j) vy).mp hvy
        simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · omega
        · omega
        · change x ∈ carsOf (decListShift (c + 1 + (m - j)) j) at hx'
          rw [decListShift, carsOf_map_opt, List.mem_map] at hx'
          rcases hx' with ⟨vx, _, rfl⟩; omega
      rw [uc_append_none _ _ _ rfl hdisj2]
      have hlt_b : ∀ x ∈ carsOf (decListShift (c + 1 + (m - j)) j), c + m - j < x := by
        intro x hx
        rw [decListShift, carsOf_map_opt, List.mem_map] at hx
        rcases hx with ⟨vx, _, rfl⟩; omega
      rw [uc_cons_cons_lt _ (c + m - j) c _ rfl (by omega) hlt_b,
          uc_decListShift, uc_decList j, uc_decListShift, uc_decList (m - 1 - j), Nat.mul_assoc]
    rw [h0, h1, hrest, ← sumRange_eq_list_range_sum, sumRange_mul_left]
    omega

/-- **Theorem 1b (Barrier sum for `split2List`)**:
For every `n ≥ 2`, `uc (split2List n) + 2 * motzkin (n - 1) + motzkin (n - 2) = 2 * motzkin n`. -/
theorem uc_split2List (n : Nat) (hn : 2 ≤ n) :
    uc (split2List n) + 2 * motzkin (n - 1) + motzkin (n - 2) = 2 * motzkin n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Handle `k = 0` (`n = 2`: `[some 0, some 1]`, uc = 1, 1 + 2*1 + 1 = 4 = 2*2) and `k = 1` (`n = 3`) directly or uniformly!
  cases k with
  | zero =>
    have huc2 : uc (split2List 2) = 1 := rfl
    have hm2 : motzkin 2 = 2 := by rw [motzkin_succ_succ 0]; simp [sumRange, motzkin_zero, motzkin_one]
    rw [huc2, motzkin_zero, motzkin_one, hm2]
  | succ k =>
    -- `n = k + 3 ≥ 3`, `split2List (k + 3) = some (k + 1) :: some (k + 2) :: decList (k + 1)`
    have hnotlt : ¬ k + 3 < 2 := by omega
    have hst : split2List (k + 3) = some (k + 1) :: some (k + 2) :: decList (k + 1) := by
      unfold split2List; rw [ite_eq_right hnotlt]; rfl
    have hne : carsOf (split2List (k + 3)) ≠ [] := by rw [hst]; simp [carsOf]
    rw [uc_unfold _ hne, hst]
    have hmax : listMax (carsOf (some (k + 1) :: some (k + 2) :: decList (k + 1))) = k + 2 := by
      apply listMax_eq_of_mem_of_le (by simp [carsOf])
      intro x hx
      simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · omega
      · omega
      · change x ∈ carsOf (decList (k + 1)) at hx'
        have := (mem_carsOf_decList (k + 1) x).mp hx'; omega
    have hidx : indexOfOpt (some (k + 2)) (some (k + 1) :: some (k + 2) :: decList (k + 1)) = 1 := by
      have hne1 : (some (k + 1) : Option Nat) ≠ some (k + 2) := by intro h; injection h with h; omega
      simp [indexOfOpt, hne1]
    unfold undoSteps
    cases hcs : carsOf (some (k + 1) :: some (k + 2) :: decList (k + 1)) with
    | nil => rw [← hst] at hcs; exact absurd hcs hne
    | cons c0 cs0 =>
      have hmax' : listMax (c0 :: cs0) = k + 2 := by rw [← hcs]; exact hmax
      have hlen_st : (some (k + 1) :: some (k + 2) :: decList (k + 1)).length = k + 3 := by
        simp [decList_length]
      simp only [hmax', hidx, hlen_st, bumpTargetsFrom_cons_cons_dec (k + 1) (k + 2) (k + 1),
        List.map_cons, List.sum_cons, List.map_map]
      -- Case A: `noBump = some (k + 1) :: none :: decList (k + 1)` -> `motzkin (k + 1)`
      have hA : uc ((some (k + 1) :: some (k + 2) :: decList (k + 1)).set 1 none) = motzkin (k + 1) := by
        simp only [List.set_cons_succ, List.set_cons_zero]
        have hdisjA : ∀ x ∈ carsOf [some (k + 1)], ∀ y ∈ carsOf (decList (k + 1)), x ≠ y := by
          intro x hx y hy; simp [carsOf] at hx; subst hx
          have := (mem_carsOf_decList (k + 1) y).mp hy; omega
        have hfac := uc_append_none _ [some (k + 1)] (decList (k + 1)) rfl hdisjA
        simpa [uc_singleton, uc_decList] using hfac
      -- Case B: bump spot `i + 2` (`i ∈ range (k + 1)`), car `c = k - i`:
      have hB : ((List.range (k + 1)).map
          (uc ∘ (fun x : Nat × Nat =>
            ((some (k + 1) :: some (k + 2) :: decList (k + 1)).set 1 (some x.2)).set x.1 none) ∘
            fun i => (i + 2, k + 1 - 1 - i))) =
          (List.range (k + 1)).map (fun i =>
            (2 * motzkin i + 2 * sumRange (fun j => motzkin j * motzkin (i - 1 - j)) i) * motzkin (k - i)) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp_apply, List.set_cons_succ, List.set_cons_zero]
        rw [decList_set_none (k + 1) i hi]
        have heq1 : k + 1 - i = (k - i) + 1 := by omega
        have heq2 : k + 1 - 1 - i = k - i := by omega
        have heq3 : k + 1 = (k - i) + i + 1 := by omega
        rw [heq1, heq2, heq3]
        exact uc_split2_step2 (k - i) i
      rw [hA, hB, ← sumRange_eq_list_range_sum]
      -- Simplify the Motzkin sums using `motzkin_conv` and `motzkin_triple_conv`!
      have hsum_split : sumRange (fun i =>
          (2 * motzkin i + 2 * sumRange (fun j => motzkin j * motzkin (i - 1 - j)) i) * motzkin (k - i)) (k + 1) =
          2 * sumRange (fun i => motzkin i * motzkin (k - i)) (k + 1) +
          2 * sumRange (fun i => sumRange (fun j => motzkin j * motzkin (i - 1 - j)) i * motzkin (k - i)) (k + 1) := by
        rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
        apply sumRange_congr; intro i _; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [hsum_split]
      have hc1 := motzkin_conv k
      cases k with
      | zero =>
        have hm2 : motzkin 2 = 2 := by rw [motzkin_succ_succ 0]; simp [sumRange, motzkin_zero, motzkin_one]
        have hm3 : motzkin 3 = 4 := by rw [motzkin_succ_succ 1]; simp [sumRange, motzkin_zero, motzkin_one, hm2]
        simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, hm2, hm3]
      | succ m =>
        -- Shift the triple sum from `i = 0..m+1` (note `i = 0` contributes `0`) to `t = 0..m`
        have htrip_shift : sumRange (fun i =>
            sumRange (fun j => motzkin j * motzkin (i - 1 - j)) i * motzkin (m + 1 - i)) (m + 2) =
            sumRange (fun t =>
              sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) * motzkin (m - t)) (m + 1) := by
          rw [sumRange_succ_start, sumRange, Nat.zero_mul, Nat.zero_add]
          apply sumRange_congr
          intro t _
          simp only [Nat.add_sub_cancel]
          have hsub : m + 1 - (t + 1) = m - t := by omega
          rw [hsub]
        rw [htrip_shift]
        have hc2 : sumRange (fun t => sumRange (fun j => motzkin j * motzkin (t - j)) (t + 1) * motzkin (m - t)) (m + 1) +
            2 * motzkin (m + 3) = motzkin (m + 4) := motzkin_triple_conv m
        have hconv : sumRange (fun a => motzkin a * motzkin (m + 1 - a)) (m + 2) + motzkin (m + 2) = motzkin (m + 3) :=
          motzkin_conv (m + 1)
        have e1 : m + 1 + 1 + 2 = m + 4 := by omega
        have e2 : m + 1 + 1 + 2 - 1 = m + 3 := by omega
        have e3 : m + 1 + 1 = m + 2 := by omega
        have e4 : m + 1 + 2 = m + 3 := by omega
        rw [e1, e2, e3]
        omega

/-- `permList n (splitRightTwoPerm n hn) = split2List n`. -/
theorem permList_splitRightTwoPerm (n : Nat) (hn : 2 ≤ n) :
    permList n (splitRightTwoPerm n hn) = split2List n := by
  apply List.ext_getElem?
  intro i
  rw [permList, toListState_getElem?]
  unfold split2List; rw [ite_eq_right (by omega : ¬ n < 2)]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    cases i with
    | zero => simp [splitRightTwoPerm]
    | succ i' =>
      cases i' with
      | zero => simp [splitRightTwoPerm]; omega
      | succ i'' =>
        simp only [List.getElem?_cons_succ, decList_getElem?, ite_eq_left (by omega : i'' < n - 2),
          splitRightTwoPerm, Option.map_some]
        rw [dite_eq_right (by omega : ¬ i'' + 1 + 1 < 2)]
        congr 2; dsimp only; omega
  · rw [dite_eq_right hi]
    cases i with
    | zero => omega
    | succ i' =>
      cases i' with
      | zero => omega
      | succ i'' =>
        simp only [List.getElem?_cons_succ, decList_getElem?, ite_eq_right (by omega : ¬ i'' < n - 2)]

/-- **Theorem 1b (for `mvpFibreCard`)**:
`mvpFibreCard n (splitRightTwoPerm n hn) + 2 * motzkin (n - 1) + motzkin (n - 2) = 2 * motzkin n`. -/
theorem mvpFibreCard_splitRightTwoPerm (n : Nat) (hn : 2 ≤ n) :
    mvpFibreCard n (splitRightTwoPerm n hn) + 2 * motzkin (n - 1) + motzkin (n - 2) = 2 * motzkin n := by
  rw [mvpFibreCard_eq_undoCount, permList_splitRightTwoPerm n hn, undoCount_eq_uc]
  · exact uc_split2List n hn
  · rw [carsOf_split2List_length]; exact Nat.le_refl n

/-! ### Exact Closed Form for `doubleSwapPerm n` ($\sigma_n$, Theorem 2) -/

/-- `doubleSwapList n` ($n \ge 4$): `[some (n - 2), some (n - 1)] ++ split2List (n - 2)`. -/
def doubleSwapList (n : Nat) : List (Option Nat) :=
  some (n - 2) :: some (n - 1) :: split2List (n - 2)

theorem permList_doubleSwapPerm (n : Nat) (hn : 4 ≤ n) :
    permList n (doubleSwapPerm n hn) = doubleSwapList n := by
  apply List.ext_getElem?
  intro i
  rw [permList, toListState_getElem?]
  unfold doubleSwapList split2List
  rw [ite_eq_right (by omega : ¬ n - 2 < 2)]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    rcases i with _ | _ | _ | _ | i4
    · simp [doubleSwapPerm]
    · simp [doubleSwapPerm]; omega
    · simp [doubleSwapPerm]; omega
    · simp [doubleSwapPerm]; omega
    · simp only [List.getElem?_cons_succ, decList_getElem?, ite_eq_left (by omega : i4 < n - 2 - 2),
        doubleSwapPerm, Option.map_some]
      rw [dite_eq_right (by omega : ¬ i4 + 1 + 1 + 1 + 1 < 2), dite_eq_right (by omega : ¬ i4 + 1 + 1 + 1 + 1 < 4)]
      congr 2; dsimp only; omega
  · rw [dite_eq_right hi]
    rcases i with _ | _ | _ | _ | i4
    · omega
    · omega
    · omega
    · omega
    · simp only [List.getElem?_cons_succ, decList_getElem?, ite_eq_right (by omega : ¬ i4 < n - 2 - 2)]

/-- `split2List` splitting at index `i ≥ 2` (`i < m`, `m ≥ 2`). -/
theorem split2List_set_none_ge2 (m i : Nat) (hm : 2 ≤ m) (hi2 : 2 ≤ i) (hi : i < m) :
    (split2List m).set i none =
      split2Shift (m - i) i ++ none :: decList (m - 1 - i) := by
  have hnotlt : ¬ m < 2 := by omega
  have hnotlti : ¬ i < 2 := by omega
  unfold split2List; rw [ite_eq_right hnotlt]
  have hi_eq : i = (i - 2) + 2 := by omega
  have hset2 : (some (m - 2) :: some (m - 1) :: decList (m - 2)).set i none =
      some (m - 2) :: some (m - 1) :: (decList (m - 2)).set (i - 2) none := by
    rw [hi_eq]; rfl
  rw [hset2, decList_set_none (m - 2) (i - 2) (by omega)]
  unfold split2Shift split2List; rw [ite_eq_right hnotlti]
  simp only [List.map_cons, Option.map_some, List.cons_append]
  congr 1
  · congr 1; omega
  · congr 1
    · congr 1; omega
    · congr 1
      · unfold decListShift
        apply List.map_congr_left
        intro x _; cases x <;> simp; omega
      · congr 1; congr 1; omega

/-- Helper for `t ≥ 4` in `doubleSwapList`:
`uc (some (c + m + 1) :: some c :: (split2Shift (c + 1) m ++ none :: decList c))` for `m ≥ 2`. -/
theorem uc_sw0123_step2 (c m : Nat) (hm : 2 ≤ m) :
    uc (some (c + m + 1) :: some c :: (split2Shift (c + 1) m ++ none :: decList c)) =
      (2 * uc (split2List m) + 2 * motzkin (m - 1) + 4 * motzkin (m - 2) +
        2 * sumRange (fun r => uc (split2List (r + 2)) * motzkin (m - 3 - r)) (m - 2)) * motzkin c := by
  let L := split2Shift (c + 1) m
  let S := some (c + m + 1) :: some c :: L
  have hsplit : some (c + m + 1) :: some c :: (L ++ none :: decList c) = S ++ none :: decList c := rfl
  have hdisj : ∀ x ∈ carsOf S, ∀ y ∈ carsOf (decList c), x ≠ y := by
    intro x hx y hy
    have hy_lt := (mem_carsOf_decList c y).mp hy
    simp only [S, carsOf, List.filterMap_cons, id, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · omega
    · omega
    · change x ∈ carsOf L at hx'
      dsimp only [L] at hx'
      rw [split2Shift, carsOf_map_opt, List.mem_map] at hx'
      rcases hx' with ⟨v, _, rfl⟩; omega
  rw [hsplit, uc_append_none _ _ _ rfl hdisj, uc_decList c]
  congr 1
  -- Expand `uc S` by undoing car `c + m + 1` at spot 0!
  have hne : carsOf S ≠ [] := by simp [S, carsOf]
  rw [uc_unfold S hne]
  have hmax : listMax (carsOf S) = c + m + 1 := by
    apply listMax_eq_of_mem_of_le (by simp [S, carsOf])
    intro x hx
    simp only [S, carsOf, List.filterMap_cons, id, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · omega
    · omega
    · change x ∈ carsOf L at hx'
      dsimp only [L] at hx'
      rw [split2Shift, carsOf_map_opt, List.mem_map] at hx'
      rcases hx' with ⟨v, hv, rfl⟩
      have := (mem_carsOf_split2List m v).mp hv; omega
  have hidx : indexOfOpt (some (c + m + 1)) S = 0 := by simp [S, indexOfOpt]
  have hL_eq : L = some (c + m - 1) :: some (c + m) :: decListShift (c + 1) (m - 2) := by
    unfold L split2Shift split2List
    rw [ite_eq_right (by omega : ¬ m < 2)]
    simp only [List.map_cons, Option.map_some]
    congr 1; · congr 1; omega
    congr 1; · congr 1; omega
  have hL_full : ∀ i < L.length, ∃ v, L[i]? = some (some v) := by
    intro i hi
    rw [hL_eq] at hi ⊢
    rcases i with _ | _ | i2
    · exact ⟨c + m - 1, rfl⟩
    · exact ⟨c + m, rfl⟩
    · simp only [List.length_cons, decListShift, List.length_map, decList_length] at hi
      simp only [List.getElem?_cons_succ, decListShift, List.getElem?_map, decList_getElem?, ite_eq_left (by omega : i2 < m - 2)]
      exact ⟨m - 2 - 1 - i2 + (c + 1), rfl⟩
  have hbt : bumpTargetsFrom S 0 S.length =
      (1, c) :: (2, c + m - 1) :: (3, c + m) ::
        (List.range (m - 2)).map fun r => (r + 4, c + m - 2 - r) := by
    have hS_eq : bumpTargetsFrom S 0 S.length = bumpTargetsFrom (S ++ [none]) 0 (S ++ [none]).length :=
      (bumpTargetsFrom_append_none_left S [] 0 (by simp [S])).symm
    rw [hS_eq]
    have h2 : S ++ [none] = some (c + m + 1) :: some c :: (L ++ none :: []) := by simp [S]
    rw [h2, bumpTargetsFrom_prefix_barrier (c + m + 1) c L [] hL_full]
    have hLlen : L.length = m := by simp [L, split2Shift, split2List_length]
    rw [hLlen]
    have hm_eq : m = (m - 2) + 2 := by omega
    have hrange : List.range m = 0 :: 1 :: (List.range (m - 2)).map (· + 2) := by
      rw [hm_eq, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [hrange, List.map_cons, List.map_cons, List.map_map]
    congr 1; congr 1
    · rw [hL_eq]; rfl
    · congr 1
      · rw [hL_eq]; rfl
      · apply List.map_congr_left
        intro r hr; rw [List.mem_range] at hr
        simp only [Function.comp_apply]
        rw [hL_eq]
        simp only [List.getElem?_cons_succ, decListShift, List.getElem?_map, decList_getElem?,
          ite_eq_left hr, Option.map_some, Option.getD_some]
        apply Prod.ext <;> dsimp only <;> omega
  unfold undoSteps
  cases hcs : carsOf S with
  | nil => exact absurd hcs hne
  | cons c0 cs0 =>
    have hmax' : listMax (c0 :: cs0) = c + m + 1 := by rw [← hcs]; exact hmax
    simp only [hmax', hidx, hbt, List.map_cons, List.sum_cons, List.map_map]
    -- Term B0 (noBump): `none :: some c :: L` -> `uc (split2List m)`
    have h0 : uc (S.set 0 none) = uc (split2List m) := by
      simp only [S, List.set_cons_zero, uc_cons_none]
      have hlt : ∀ x ∈ carsOf L, c < x := by
        intro x hx; dsimp only [L] at hx; rw [split2Shift, carsOf_map_opt, List.mem_map] at hx
        rcases hx with ⟨v, _, rfl⟩; omega
      rw [uc_cons_min _ c L rfl hlt, uc_split2Shift]
    -- Term B1 (bump spot 1, car `c`): `some c :: none :: L` -> `uc (split2List m)`
    have h1 : uc ((S.set 0 (some c)).set 1 none) = uc (split2List m) := by
      simp only [S, List.set_cons_zero, List.set_cons_succ]
      have hdisj1 : ∀ x ∈ carsOf [some c], ∀ y ∈ carsOf L, x ≠ y := by
        intro x hx y hy; simp [carsOf] at hx; subst hx
        dsimp only [L] at hy; rw [split2Shift, carsOf_map_opt, List.mem_map] at hy
        rcases hy with ⟨v, _, rfl⟩; omega
      have hfac := uc_append_none _ [some c] L rfl hdisj1
      rw [List.singleton_append, uc_singleton, Nat.one_mul] at hfac
      rw [hfac]; exact uc_split2Shift (c + 1) m
    -- Term B2, j = 2 (bump spot 2, car `c + m - 1`):
    -- `[some (c + m - 1), some c] ++ none :: (some (c + m) :: decListShift (c + 1) (m - 2))`
    -- By barrier at spot 2: `2 * uc (some (c + m) :: decListShift (c + 1) (m - 2)) = 2 * motzkin (m - 1)`!
    have h2 : uc ((S.set 0 (some (c + m - 1))).set 2 none) = 2 * motzkin (m - 1) := by
      simp only [S, hL_eq, List.set_cons_zero, List.set_cons_succ]
      let R2 := some (c + m) :: decListShift (c + 1) (m - 2)
      have hsp2 : some (c + m - 1) :: some c :: none :: R2 = [some (c + m - 1), some c] ++ none :: R2 := rfl
      have hdisj2 : ∀ x ∈ carsOf [some (c + m - 1), some c], ∀ y ∈ carsOf R2, x ≠ y := by
        intro x hx y hy
        simp only [carsOf, List.filterMap_cons, List.filterMap_nil, id, List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [R2, carsOf, List.filterMap_cons, id, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · rcases hx with rfl | rfl <;> omega
        · change y ∈ carsOf (decListShift (c + 1) (m - 2)) at hy'
          rw [decListShift, carsOf_map_opt, List.mem_map] at hy'
          rcases hy' with ⟨v, hv, rfl⟩
          have := (mem_carsOf_decList (m - 2) v).mp hv
          rcases hx with rfl | rfl <;> omega
      rw [hsp2, uc_append_none _ _ _ rfl hdisj2, uc_pair_gt (by omega : c < c + m - 1)]
      congr 1
      -- `R2` is order-isomorphic to `decList (m - 1)` via `f(v) = if v = m - 2 then c + m else v + (c + 1)`!
      let f : Nat → Nat := fun v => if v < m - 2 then v + (c + 1) else v + (c + 2)
      have hf : ∀ a b, a < b → f a < f b := by
        intro a b hab; dsimp only [f]
        by_cases ha : a < m - 2 <;> by_cases hb : b < m - 2 <;> simp [ha, hb] <;> omega
      have hR2_map : (decList (m - 1)).map (Option.map f) = R2 := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        rw [hm1]; simp only [decList, List.map_cons, Option.map_some, R2, decListShift]
        congr 1
        · dsimp only [f]; simp; omega
        · apply List.map_congr_left
          intro x hx
          cases x with
          | none => rfl
          | some v =>
            have hv := (mem_carsOf_decList (m - 2) v).mp ((mem_carsOf_iff _ v).mpr hx)
            simp [f, hv]
      rw [← hR2_map, uc_map_strictMono f hf _ _ rfl, uc_decList]
    -- Term B2, j = 3 (bump spot 3, car `c + m`):
    -- `[some (c + m), some c, some (c + m - 1)] ++ none :: decListShift (c + 1) (m - 2)` -> `4 * motzkin (m - 2)`!
    have h3 : uc ((S.set 0 (some (c + m))).set 3 none) = 4 * motzkin (m - 2) := by
      simp only [S, hL_eq, List.set_cons_zero, List.set_cons_succ]
      let R3 := decListShift (c + 1) (m - 2)
      have hsp3 : some (c + m) :: some c :: some (c + m - 1) :: none :: R3 =
          [some (c + m), some c, some (c + m - 1)] ++ none :: R3 := rfl
      have hdisj3 : ∀ x ∈ carsOf [some (c + m), some c, some (c + m - 1)], ∀ y ∈ carsOf R3, x ≠ y := by
        intro x hx y hy
        simp only [carsOf, List.filterMap_cons, List.filterMap_nil, id, List.mem_cons, List.not_mem_nil, or_false] at hx
        dsimp only [R3] at hy; rw [decListShift, carsOf_map_opt, List.mem_map] at hy
        rcases hy with ⟨v, hv, rfl⟩
        have := (mem_carsOf_decList (m - 2) v).mp hv
        rcases hx with rfl | rfl | rfl <;> omega
      rw [hsp3, uc_append_none _ _ _ rfl hdisj3,
          uc_triple_201 (by omega : c < c + m - 1) (by omega : c + m - 1 < c + m),
          uc_decListShift, uc_decList]
    -- Terms `r ∈ range (m - 2)` (bump spot `r + 4`, car `b = c + m - 2 - r`):
    -- `some b :: some c :: L.set (r + 2) none = (some b :: some c :: split2Shift (c + m - 1 - r) (r + 2)) ++ none :: decListShift (c + 1) (m - 3 - r)`
    have hrest : ((List.range (m - 2)).map
        (uc ∘ (fun x : Nat × Nat => (S.set 0 (some x.2)).set x.1 none) ∘
          fun r => (r + 4, c + m - 2 - r))) =
        (List.range (m - 2)).map (fun r => 2 * (uc (split2List (r + 2)) * motzkin (m - 3 - r))) := by
      apply List.map_congr_left
      intro r hr
      rw [List.mem_range] at hr
      simp only [Function.comp_apply, S, List.set_cons_zero, List.set_cons_succ]
      have hLset : L.set (r + 2) none =
          split2Shift (c + 1 + (m - (r + 2))) (r + 2) ++ none :: decListShift (c + 1) (m - 3 - r) := by
        unfold L split2Shift
        have hnone : (none : Option Nat) = Option.map (· + (c + 1)) none := rfl
        rw [hnone, list_set_map (Option.map (· + (c + 1))) (split2List m) (r + 2) none,
            split2List_set_none_ge2 m (r + 2) hm (by omega) (by omega), List.map_append]
        simp only [List.map_cons, Option.map_none]
        congr 1
        · unfold split2Shift; rw [List.map_map]
          apply List.map_congr_left
          intro x _; cases x <;> simp; omega
        · congr 1; unfold decListShift
          have heq : m - 1 - (r + 2) = m - 3 - r := by omega
          rw [heq]
      rw [hLset]
      have hsp4 : some (c + m - 2 - r) :: some c ::
          (split2Shift (c + 1 + (m - (r + 2))) (r + 2) ++ none :: decListShift (c + 1) (m - 3 - r)) =
          (some (c + m - 2 - r) :: some c :: split2Shift (c + 1 + (m - (r + 2))) (r + 2)) ++
            none :: decListShift (c + 1) (m - 3 - r) := rfl
      rw [hsp4]
      have hdisj4 : ∀ x ∈ carsOf (some (c + m - 2 - r) :: some c :: split2Shift (c + 1 + (m - (r + 2))) (r + 2)),
          ∀ y ∈ carsOf (decListShift (c + 1) (m - 3 - r)), x ≠ y := by
        intro x hx y hy
        rw [decListShift, carsOf_map_opt, List.mem_map] at hy
        rcases hy with ⟨vy, hvy, rfl⟩
        have hvy_lt := (mem_carsOf_decList (m - 3 - r) vy).mp hvy
        simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · omega
        · omega
        · change x ∈ carsOf (split2Shift (c + 1 + (m - (r + 2))) (r + 2)) at hx'
          rw [split2Shift, carsOf_map_opt, List.mem_map] at hx'
          rcases hx' with ⟨vx, _, rfl⟩; omega
      rw [uc_append_none _ _ _ rfl hdisj4]
      have hlt4 : ∀ x ∈ carsOf (split2Shift (c + 1 + (m - (r + 2))) (r + 2)), c + m - 2 - r < x := by
        intro x hx
        rw [split2Shift, carsOf_map_opt, List.mem_map] at hx
        rcases hx with ⟨vx, _, rfl⟩; omega
      rw [uc_cons_cons_lt _ (c + m - 2 - r) c _ rfl (by omega) hlt4,
          uc_split2Shift, uc_decListShift, uc_decList, Nat.mul_assoc]
    rw [h0, h1, h2, h3, hrest, ← sumRange_eq_list_range_sum, sumRange_mul_left]
    omega

/-- Helper for `t = 2` and `t = 3` in `doubleSwapList`: -/
theorem uc_sw0123_t2 (k : Nat) :
    uc (some (k + 2) :: some k :: none :: some (k + 1) :: decList k) = 2 * motzkin (k + 1) := by
  have hsp : some (k + 2) :: some k :: none :: some (k + 1) :: decList k =
      [some (k + 2), some k] ++ none :: (some (k + 1) :: decList k) := rfl
  have hdisj : ∀ x ∈ carsOf [some (k + 2), some k], ∀ y ∈ carsOf (some (k + 1) :: decList k), x ≠ y := by
    intro x hx y hy
    simp only [carsOf, List.filterMap_cons, List.filterMap_nil, id, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · rcases hx with rfl | rfl <;> omega
    · change y ∈ carsOf (decList k) at hy'
      have := (mem_carsOf_decList k y).mp hy'; rcases hx with rfl | rfl <;> omega
  rw [hsp, uc_append_none _ _ _ rfl hdisj, uc_pair_gt (by omega : k < k + 2)]
  congr 1
  let f : Nat → Nat := fun v => if v < k then v else v + 1
  have hf : ∀ a b, a < b → f a < f b := fun a b hab => by
    dsimp only [f]; by_cases ha : a < k <;> by_cases hb : b < k <;> simp [ha, hb] <;> omega
  have hmap : (decList (k + 1)).map (Option.map f) = some (k + 1) :: decList k := by
    simp only [decList, List.map_cons, Option.map_some]
    congr 1
    · dsimp only [f]; simp
    · have htail : (decList k).map (Option.map f) = (decList k).map id := by
        apply List.map_congr_left
        intro x hx
        cases x with
        | none => rfl
        | some v =>
          have hv := (mem_carsOf_decList k v).mp ((mem_carsOf_iff _ v).mpr hx)
          simp [f, hv]
      rw [htail, List.map_id]
  rw [← hmap, uc_map_strictMono f hf _ _ rfl, uc_decList]

theorem uc_sw0123_t3 (k : Nat) :
    uc (some (k + 2) :: some (k + 1) :: some k :: none :: decList k) = 4 * motzkin k := by
  have hsp : some (k + 2) :: some (k + 1) :: some k :: none :: decList k =
      [some (k + 2), some (k + 1), some k] ++ none :: decList k := rfl
  have hdisj : ∀ x ∈ carsOf [some (k + 2), some (k + 1), some k], ∀ y ∈ carsOf (decList k), x ≠ y := by
    intro x hx y hy
    simp only [carsOf, List.filterMap_cons, List.filterMap_nil, id, List.mem_cons, List.not_mem_nil, or_false] at hx
    have := (mem_carsOf_decList k y).mp hy
    rcases hx with rfl | rfl | rfl <;> omega
  rw [hsp, uc_append_none _ _ _ rfl hdisj, uc_decList k]
  congr 1
  -- `[some (k + 2), some (k + 1), some k]` is `decListShift k 3`, so `uc = motzkin 3 = 4`!
  have hdec3 : [some (k + 2), some (k + 1), some k] = decListShift k 3 := by
    simp only [decListShift, decList, List.map_cons, List.map_nil, Option.map_some]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 1; congr 1; omega
  have hm2 : motzkin 2 = 2 := by rw [motzkin_succ_succ 0]; simp [sumRange, motzkin_zero, motzkin_one]
  have hm3 : motzkin 3 = 4 := by rw [motzkin_succ_succ 1]; simp [sumRange, motzkin_zero, motzkin_one, hm2]
  rw [hdec3, uc_decListShift, uc_decList 3, hm3]

/-- **Theorem 2 (Exact barrier-difference identity between `doubleSwapList n` and `split2List n`)**:
For every `n ≥ 4`,
`uc (doubleSwapList n) + 8 * motzkin (n - 1) + 2 * motzkin (n - 2) + motzkin (n - 4) = 4 * motzkin n + 8 * motzkin (n - 3)`. -/
theorem uc_doubleSwapList (n : Nat) (hn : 4 ≤ n) :
    uc (doubleSwapList n) + 8 * motzkin (n - 1) + 2 * motzkin (n - 2) + motzkin (n - 4) =
      4 * motzkin n + 8 * motzkin (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- `doubleSwapList (k + 4) = some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k`
  have hst : doubleSwapList (k + 4) =
      some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k := by
    unfold doubleSwapList split2List
    have hnotlt : ¬ k + 4 - 2 < 2 := by omega
    rw [ite_eq_right hnotlt]
    simp
  have hne : carsOf (doubleSwapList (k + 4)) ≠ [] := by rw [hst]; simp [carsOf]
  rw [uc_unfold _ hne, hst]
  have hmax : listMax (carsOf (some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k)) = k + 3 := by
    apply listMax_eq_of_mem_of_le (by simp [carsOf])
    intro x hx
    simp only [carsOf, List.filterMap_cons, id, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx'
    · omega
    · omega
    · omega
    · omega
    · change x ∈ carsOf (decList k) at hx'
      have := (mem_carsOf_decList k x).mp hx'; omega
  have hidx : indexOfOpt (some (k + 3))
      (some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k) = 1 := by
    have hne1 : (some (k + 2) : Option Nat) ≠ some (k + 3) := by intro h; injection h with h; omega
    simp [indexOfOpt, hne1]
  have hbt : bumpTargetsFrom
      (some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k) 1 (k + 4) =
      (2, k) :: (3, k + 1) :: (List.range k).map fun r => (r + 4, k - 1 - r) := by
    have h1 := bumpTargetsFrom_append_right [some (k + 2)]
      (some (k + 3) :: some k :: some (k + 1) :: decList k) 0
    have hlen1 : ([some (k + 2)] ++ some (k + 3) :: some k :: some (k + 1) :: decList k).length = k + 4 := by
      simp [decList_length]
    rw [hlen1] at h1
    have h2 : bumpTargetsFrom (some (k + 3) :: some k :: some (k + 1) :: decList k) 0 (k + 3) =
        (1, k) :: (2, k + 1) :: (List.range k).map fun r => (r + 3, k - 1 - r) := by
      have h3 : ∀ (fuel : Nat), fuel ≤ k →
          bumpTargetsFrom (some (k + 3) :: some k :: some (k + 1) :: decList k) 0 fuel =
          (List.range fuel).map fun r => (k + 3 - fuel + r, fuel - 1 - r) := by
        intro fuel
        induction fuel with
        | zero => intro _; rfl
        | succ fuel ih =>
          intro hf
          unfold bumpTargetsFrom
          have hlen' : (some (k + 3) :: some k :: some (k + 1) :: decList k).length = k + 3 := by
            simp [decList_length]
          rw [hlen', ite_eq_right (by omega : ¬ k + 3 - (fuel + 1) ≤ 0)]
          have hidx' : k + 3 - (fuel + 1) = (k - (fuel + 1)) + 3 := by omega
          rw [hidx', List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
              decList_getElem?, ite_eq_left (by omega)]
          have hval : k - 1 - (k - (fuel + 1)) = fuel := by omega
          rw [hval]
          simp only [List.range_succ_eq_map, List.map_cons, List.map_map, ih (by omega)]
          congr 1
          apply List.map_congr_left
          intro i hi; rw [List.mem_range] at hi; simp only [Function.comp_apply]
          apply Prod.ext <;> dsimp only <;> omega
      have hlen' : (some (k + 3) :: some k :: some (k + 1) :: decList k).length = k + 3 := by
        simp [decList_length]
      rw [bumpTargetsFrom, hlen', Nat.sub_self, ite_eq_left (Nat.le_refl 0)]
      rw [bumpTargetsFrom, hlen']
      have h1' : k + 3 - (k + 2) = 1 := by omega
      rw [h1', ite_eq_right (by omega)]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      congr 1
      rw [bumpTargetsFrom, hlen']
      have h2' : k + 3 - (k + 1) = 2 := by omega
      rw [h2', ite_eq_right (by omega)]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      congr 1
      rw [h3 k (Nat.le_refl k)]
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi; apply Prod.ext <;> dsimp only <;> omega
    have hlen2 : (some (k + 3) :: some k :: some (k + 1) :: decList k).length = k + 3 := by
      simp [decList_length]
    rw [hlen2, h2] at h1
    simp only [List.length_singleton, List.singleton_append, Nat.add_zero, List.map_cons, List.map_map] at h1
    rw [h1]
    congr 1; congr 1
    apply List.map_congr_left
    intro i _; simp only [Function.comp_apply]; apply Prod.ext <;> dsimp only <;> omega
  unfold undoSteps
  cases hcs : carsOf (some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k) with
  | nil => rw [← hst] at hcs; exact absurd hcs hne
  | cons c0 cs0 =>
    have hmax' : listMax (c0 :: cs0) = k + 3 := by rw [← hcs]; exact hmax
    have hlen_st : (some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k).length = k + 4 := by
      simp [decList_length]
    simp only [hmax', hidx, hlen_st, hbt, List.map_cons, List.sum_cons, List.map_map]
    -- Case A: `noBump` -> `uc (split2List (k + 2))`
    have hA : uc ((some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k).set 1 none) =
        uc (split2List (k + 2)) := by
      simp only [List.set_cons_succ, List.set_cons_zero]
      have hspA : some (k + 2) :: none :: some k :: some (k + 1) :: decList k =
          [some (k + 2)] ++ none :: split2List (k + 2) := by
        unfold split2List; rw [ite_eq_right (by omega : ¬ k + 2 < 2)]; simp
      have hdisjA : ∀ x ∈ carsOf [some (k + 2)], ∀ y ∈ carsOf (split2List (k + 2)), x ≠ y := by
        intro x hx y hy; simp [carsOf] at hx; subst hx
        have := (mem_carsOf_split2List (k + 2) y).mp hy; omega
      rw [hspA, uc_append_none _ _ _ rfl hdisjA, uc_singleton, Nat.one_mul]
    -- Case t = 2 -> `2 * motzkin (k + 1)`
    have ht2 : uc (((some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k).set 1 (some k)).set 2 none) =
        2 * motzkin (k + 1) := by
      simpa [List.set_cons_succ, List.set_cons_zero] using uc_sw0123_t2 k
    -- Case t = 3 -> `4 * motzkin k`
    have ht3 : uc (((some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k).set 1 (some (k + 1))).set 3 none) =
        4 * motzkin k := by
      simpa [List.set_cons_succ, List.set_cons_zero] using uc_sw0123_t3 k
    -- Case t = r + 4 (`r ∈ range k`), car `c = k - 1 - r`:
    have ht4 : ((List.range k).map
        (uc ∘ (fun x : Nat × Nat =>
          ((some (k + 2) :: some (k + 3) :: some k :: some (k + 1) :: decList k).set 1 (some x.2)).set x.1 none) ∘
          fun r => (r + 4, k - 1 - r))) =
        (List.range k).map (fun r =>
          (2 * uc (split2List (r + 2)) + 2 * motzkin (r + 1) + 4 * motzkin r +
            2 * sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r) * motzkin (k - 1 - r)) := by
      apply List.map_congr_left
      intro r hr
      rw [List.mem_range] at hr
      simp only [Function.comp_apply, List.set_cons_zero, List.set_cons_succ]
      have hset : some k :: some (k + 1) :: (decList k).set r none =
          split2Shift (k - r) (r + 2) ++ none :: decList (k - 1 - r) := by
        have h := split2List_set_none_ge2 (k + 2) (r + 2) (by omega) (by omega) (by omega)
        unfold split2List at h; rw [ite_eq_right (by omega : ¬ k + 2 < 2)] at h
        have heq0 : k + 2 - 2 = k := by omega
        have heq1 : k + 2 - 1 = k + 1 := by omega
        have heq2 : k + 2 - (r + 2) = k - r := by omega
        have heq3 : k + 1 - (r + 2) = k - 1 - r := by omega
        rw [heq0, heq1, heq2, heq3] at h
        exact h
      rw [hset]
      have heq3 : k + 2 = (k - 1 - r) + (r + 2) + 1 := by omega
      have heq4 : k - r = (k - 1 - r) + 1 := by omega
      rw [heq3, heq4]
      simpa using uc_sw0123_step2 (k - 1 - r) (r + 2) (by omega)
    rw [hA, ht2, ht3, ht4, ← sumRange_eq_list_range_sum]
    -- Now algebraically collapse the Motzkin sum using `uc_split2List` + `motzkin_conv` + `motzkin_triple_conv`!
    -- Rewrite every `uc (split2List m)` using `uc_split2List`:
    -- Let `G r = (2 * uc (split2List (r + 2)) + 2 * M(r+1) + 4 * M(r) + 2 * ∑_{q<r} uc(split2List(q+2)) * M(r-1-q))`
    -- Notice: for EVERY `r`:
    --   `2 * (uc (split2List (r + 2)) + 2 * M(r+1) + M(r)) = 4 * M(r+2)`
    --   So `2 * uc (split2List (r + 2)) + 2 * M(r+1) + 4 * M(r) + 2 * M(r+1) = 4 * M(r+2) + 2 * M(r)`!
    -- Pure-addition inner identity:
    -- `sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r + 4 * M(r + 2) + M(r + 1) = 2 * M(r + 3) + M(r)`!
    have hinner_sum : ∀ r : Nat,
        sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r +
          4 * motzkin (r + 2) + motzkin (r + 1) =
        2 * motzkin (r + 3) + motzkin r := by
      intro r
      cases r with
      | zero => simp [sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3]
      | succ s =>
        simp only [Nat.add_sub_cancel]
        have h1 : sumRange (fun q => (uc (split2List (q + 2)) + 2 * motzkin (q + 1) + motzkin q) * motzkin (s - q)) (s + 1) =
            sumRange (fun q => 2 * motzkin (q + 2) * motzkin (s - q)) (s + 1) := by
          apply sumRange_congr; intro q _
          have hs2 := uc_split2List (q + 2) (by omega)
          have hsub : q + 2 - 1 = q + 1 := by omega
          simp only [Nat.add_sub_cancel, hsub] at hs2
          rw [hs2]
        have h2 : sumRange (fun q => (uc (split2List (q + 2)) + 2 * motzkin (q + 1) + motzkin q) * motzkin (s - q)) (s + 1) =
            sumRange (fun q => uc (split2List (q + 2)) * motzkin (s - q)) (s + 1) +
            2 * sumRange (fun q => motzkin (q + 1) * motzkin (s - q)) (s + 1) +
            sumRange (fun q => motzkin q * motzkin (s - q)) (s + 1) := by
          rw [← sumRange_mul_left, ← sumRange_add, ← sumRange_add]
          apply sumRange_congr; intro q _; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
        have hA : sumRange (fun a => motzkin a * motzkin (s + 2 - a)) (s + 3) =
            motzkin (s + 2) + motzkin (s + 1) + sumRange (fun q => motzkin (q + 2) * motzkin (s - q)) (s + 1) := by
          rw [sumRange_succ_start, sumRange_succ_start]
          have hc : sumRange (fun q => motzkin (q + 1 + 1) * motzkin (s + 2 - (q + 1 + 1))) (s + 1) =
              sumRange (fun q => motzkin (q + 2) * motzkin (s - q)) (s + 1) := by
            apply sumRange_congr; intro q _
            have hsub : s + 2 - (q + 1 + 1) = s - q := by omega
            rw [hsub]
          rw [hc, Nat.sub_zero]
          have hsub1 : s + 2 - 1 = s + 1 := by omega
          rw [hsub1, motzkin_zero, motzkin_one, Nat.one_mul, Nat.one_mul, Nat.add_assoc]
        have hB : sumRange (fun a => motzkin a * motzkin (s + 1 - a)) (s + 2) =
            motzkin (s + 1) + sumRange (fun q => motzkin (q + 1) * motzkin (s - q)) (s + 1) := by
          rw [sumRange_succ_start]
          have hc : sumRange (fun q => motzkin (q + 1) * motzkin (s + 1 - (q + 1))) (s + 1) =
              sumRange (fun q => motzkin (q + 1) * motzkin (s - q)) (s + 1) := by
            apply sumRange_congr; intro q _
            have hsub : s + 1 - (q + 1) = s - q := by omega
            rw [hsub]
          rw [hc, Nat.sub_zero, motzkin_zero, Nat.one_mul]
        have hC : sumRange (fun a => motzkin a * motzkin (s - a)) (s + 1) + motzkin (s + 1) = motzkin (s + 2) :=
          motzkin_conv s
        have hD : sumRange (fun a => motzkin a * motzkin (s + 1 - a)) (s + 2) + motzkin (s + 2) = motzkin (s + 3) :=
          motzkin_conv (s + 1)
        have hE : sumRange (fun a => motzkin a * motzkin (s + 2 - a)) (s + 3) + motzkin (s + 3) = motzkin (s + 4) :=
          motzkin_conv (s + 2)
        have hmul2 : sumRange (fun q => 2 * motzkin (q + 2) * motzkin (s - q)) (s + 1) =
            2 * sumRange (fun q => motzkin (q + 2) * motzkin (s - q)) (s + 1) := by
          rw [← sumRange_mul_left]; apply sumRange_congr; intro q _; exact Nat.mul_assoc _ _ _
        rw [hmul2] at h1
        have e3 : s + 1 + 3 = s + 4 := by omega
        have e2 : s + 1 + 2 = s + 3 := by omega
        have e1 : s + 1 + 1 = s + 2 := by omega
        rw [e3, e2, e1]
        omega
    have hG_exact : ∀ r : Nat,
        (2 * uc (split2List (r + 2)) + 2 * motzkin (r + 1) + 4 * motzkin r +
          2 * sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r) +
          4 * motzkin (r + 2) + 4 * motzkin (r + 1) =
        4 * motzkin (r + 3) + 4 * motzkin r := by
      intro r
      have hs2 := uc_split2List (r + 2) (by omega)
      have hsub : r + 2 - 1 = r + 1 := by omega
      simp only [Nat.add_sub_cancel, hsub] at hs2
      have hi := hinner_sum r
      omega
    -- Now sum `hG_exact r * motzkin (k - 1 - r)` over `r = 0 .. k - 1`!
    cases k with
    | zero =>
      have hs2 := uc_split2List 2 (by omega)
      simp only [Nat.reduceSub, Nat.zero_add, sumRange, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4] at hs2 ⊢
      omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hsumG : sumRange (fun r =>
          ((2 * uc (split2List (r + 2)) + 2 * motzkin (r + 1) + 4 * motzkin r +
            2 * sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r) +
            4 * motzkin (r + 2) + 4 * motzkin (r + 1)) * motzkin (m - r)) (m + 1) =
          sumRange (fun r => (4 * motzkin (r + 3) + 4 * motzkin r) * motzkin (m - r)) (m + 1) := by
        apply sumRange_congr; intro r _; rw [hG_exact r]
      have hsum_lhs : sumRange (fun r =>
          ((2 * uc (split2List (r + 2)) + 2 * motzkin (r + 1) + 4 * motzkin r +
            2 * sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r) +
            4 * motzkin (r + 2) + 4 * motzkin (r + 1)) * motzkin (m - r)) (m + 1) =
          sumRange (fun r =>
            (2 * uc (split2List (r + 2)) + 2 * motzkin (r + 1) + 4 * motzkin r +
              2 * sumRange (fun q => uc (split2List (q + 2)) * motzkin (r - 1 - q)) r) * motzkin (m - r)) (m + 1) +
          4 * sumRange (fun r => motzkin (r + 2) * motzkin (m - r)) (m + 1) +
          4 * sumRange (fun r => motzkin (r + 1) * motzkin (m - r)) (m + 1) := by
        rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add, ← sumRange_add]
        apply sumRange_congr; intro r _; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      have hsum_rhs : sumRange (fun r => (4 * motzkin (r + 3) + 4 * motzkin r) * motzkin (m - r)) (m + 1) =
          4 * sumRange (fun r => motzkin (r + 3) * motzkin (m - r)) (m + 1) +
          4 * sumRange (fun r => motzkin r * motzkin (m - r)) (m + 1) := by
        rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
        apply sumRange_congr; intro r _; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      have hC0 : sumRange (fun a => motzkin a * motzkin (m - a)) (m + 1) + motzkin (m + 1) = motzkin (m + 2) :=
        motzkin_conv m
      have hC1 : motzkin (m + 1) + sumRange (fun r => motzkin (r + 1) * motzkin (m - r)) (m + 1) +
          motzkin (m + 2) = motzkin (m + 3) := by
        have h : sumRange (fun a => motzkin a * motzkin (m + 1 - a)) (m + 2) + motzkin (m + 2) = motzkin (m + 3) :=
          motzkin_conv (m + 1)
        rw [sumRange_succ_start] at h
        have hc : sumRange (fun r => motzkin (r + 1) * motzkin (m + 1 - (r + 1))) (m + 1) =
            sumRange (fun r => motzkin (r + 1) * motzkin (m - r)) (m + 1) := by
          apply sumRange_congr; intro r _
          have hsub : m + 1 - (r + 1) = m - r := by omega
          rw [hsub]
        rw [hc, Nat.sub_zero, motzkin_zero, Nat.one_mul] at h; omega
      have hC2 : motzkin (m + 2) + motzkin (m + 1) + sumRange (fun r => motzkin (r + 2) * motzkin (m - r)) (m + 1) +
          motzkin (m + 3) = motzkin (m + 4) := by
        have h : sumRange (fun a => motzkin a * motzkin (m + 2 - a)) (m + 3) + motzkin (m + 3) = motzkin (m + 4) :=
          motzkin_conv (m + 2)
        rw [sumRange_succ_start, sumRange_succ_start] at h
        have hc : sumRange (fun r => motzkin (r + 1 + 1) * motzkin (m + 2 - (r + 1 + 1))) (m + 1) =
            sumRange (fun r => motzkin (r + 2) * motzkin (m - r)) (m + 1) := by
          apply sumRange_congr; intro r _
          have hsub : m + 2 - (r + 1 + 1) = m - r := by omega
          rw [hsub]
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hc, Nat.sub_zero, hsub1, motzkin_zero, motzkin_one, Nat.one_mul, Nat.one_mul] at h; omega
      have hC3 : motzkin (m + 3) + motzkin (m + 2) + 2 * motzkin (m + 1) +
          sumRange (fun r => motzkin (r + 3) * motzkin (m - r)) (m + 1) +
          motzkin (m + 4) = motzkin (m + 5) := by
        have h : sumRange (fun a => motzkin a * motzkin (m + 3 - a)) (m + 4) + motzkin (m + 4) = motzkin (m + 5) :=
          motzkin_conv (m + 3)
        rw [sumRange_succ_start, sumRange_succ_start, sumRange_succ_start] at h
        have hc : sumRange (fun r => motzkin (r + 1 + 1 + 1) * motzkin (m + 3 - (r + 1 + 1 + 1))) (m + 1) =
            sumRange (fun r => motzkin (r + 3) * motzkin (m - r)) (m + 1) := by
          apply sumRange_congr; intro r _
          have hsub : m + 3 - (r + 1 + 1 + 1) = m - r := by omega
          rw [hsub]
        have hsub1 : m + 3 - 1 = m + 2 := by omega
        have hsub2 : m + 3 - 2 = m + 1 := by omega
        rw [hc, Nat.sub_zero, hsub1, hsub2, motzkin_zero, motzkin_one, motzkin_2, Nat.one_mul, Nat.one_mul] at h
        omega
      have hs2_m3 : uc (split2List (m + 3)) + 2 * motzkin (m + 2) + motzkin (m + 1) = 2 * motzkin (m + 3) := by
        have h := uc_split2List (m + 3) (by omega)
        have hsub1 : m + 3 - 1 = m + 2 := by omega
        have hsub2 : m + 3 - 2 = m + 1 := by omega
        rw [hsub1, hsub2] at h
        exact h
      have e5 : m + 1 + 4 = m + 5 := by omega
      have e4 : m + 1 + 4 - 1 = m + 4 := by omega
      have e3 : m + 1 + 4 - 2 = m + 3 := by omega
      have e2 : m + 1 + 4 - 3 = m + 2 := by omega
      have e1 : m + 1 + 2 = m + 3 := by omega
      have e0 : m + 1 + 1 = m + 2 := by omega
      rw [e5, e4, e3, e2, e1, e0]
      omega

/-- **Theorem 2 (for `mvpFibreCard`)**:
For every `n ≥ 4`,
`mvpFibreCard n (doubleSwapPerm n hn) + 8 * motzkin (n - 1) + 2 * motzkin (n - 2) + motzkin (n - 4) = 4 * motzkin n + 8 * motzkin (n - 3)`. -/
theorem mvpFibreCard_doubleSwapPerm (n : Nat) (hn : 4 ≤ n) :
    mvpFibreCard n (doubleSwapPerm n hn) + 8 * motzkin (n - 1) + 2 * motzkin (n - 2) + motzkin (n - 4) =
      4 * motzkin n + 8 * motzkin (n - 3) := by
  rw [mvpFibreCard_eq_undoCount, permList_doubleSwapPerm n hn, undoCount_eq_uc]
  · exact uc_doubleSwapList n hn
  · unfold doubleSwapList
    simp only [carsOf, List.filterMap_cons, id, List.length_cons]
    have h := carsOf_split2List_length (n - 2)
    unfold carsOf at h; omega

/-! ## Section 7: Elementary Motzkin Inequalities and All-`n ≥ 10` Refutation (Theorem 3) -/

theorem sumRange_mono {f g : Nat → Nat} :
    ∀ (n : Nat), (∀ i < n, f i ≤ g i) → sumRange f n ≤ sumRange g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumRange]
    exact Nat.add_le_add (sumRange_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem motzkin_pos : ∀ n : Nat, 0 < motzkin n
  | 0 => by rw [motzkin_zero]; omega
  | 1 => by rw [motzkin_one]; omega
  | k + 2 => by
    have h := motzkin_pos (k + 1)
    rw [motzkin_succ_succ]; omega

theorem motzkin_mono_step : ∀ n : Nat, motzkin n ≤ motzkin (n + 1)
  | 0 => by rw [motzkin_zero, motzkin_one]; omega
  | k + 1 => by rw [motzkin_succ_succ]; omega

theorem motzkin_mono {a b : Nat} (h : a ≤ b) : motzkin a ≤ motzkin b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (motzkin_mono_step _)

/-- **Lemma 1**: `2 * motzkin k ≤ motzkin (k + 1)` for all `k ≥ 1`. -/
theorem motzkin_ge_two_mul : ∀ k : Nat, 1 ≤ k → 2 * motzkin k ≤ motzkin (k + 1)
  | 0, h => by omega
  | 1, _ => by rw [motzkin_one, motzkin_2]; omega
  | k + 2, _ => by
    have h1 : sumRange (fun a => motzkin a * motzkin (k + 1 - a)) (k + 2) + motzkin (k + 2) = motzkin (k + 3) :=
      motzkin_conv (k + 1)
    have h2 : sumRange (fun a => motzkin a * motzkin (k - a)) (k + 1) + motzkin (k + 1) = motzkin (k + 2) :=
      motzkin_conv k
    rw [sumRange_succ_start] at h1
    have hsum_le : sumRange (fun i => motzkin i * motzkin (k - i)) (k + 1) ≤
        sumRange (fun i => motzkin (i + 1) * motzkin (k + 1 - (i + 1))) (k + 1) := by
      apply sumRange_mono
      intro i _
      have heq : k + 1 - (i + 1) = k - i := by omega
      rw [heq]
      exact Nat.mul_le_mul_right _ (motzkin_mono_step i)
    rw [Nat.sub_zero, motzkin_zero, Nat.one_mul] at h1
    have e3 : k + 2 + 1 = k + 3 := by omega
    rw [e3]
    omega

/-- **Lemma 2**: `2 * motzkin (k + 1) + motzkin k ≤ motzkin (k + 2)` for all `k ≥ 4`
(equivalently `D(n) = S_2(n) - M_n ≥ 0` for all `n ≥ 6`). -/
theorem motzkin_D_nonneg (k : Nat) (hk : 4 ≤ k) :
    2 * motzkin (k + 1) + motzkin k ≤ motzkin (k + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have h1 : sumRange (fun a => motzkin a * motzkin (m + 4 - a)) (m + 5) + motzkin (m + 5) = motzkin (m + 6) :=
    motzkin_conv (m + 4)
  have h2 : sumRange (fun a => motzkin a * motzkin (m + 3 - a)) (m + 4) + motzkin (m + 4) = motzkin (m + 5) :=
    motzkin_conv (m + 3)
  -- Peel `a = 0` and `a = m + 4` from `h1`
  have hpeel1 : sumRange (fun a => motzkin a * motzkin (m + 4 - a)) (m + 5) =
      motzkin (m + 4) + motzkin (m + 4) +
      sumRange (fun i => motzkin (i + 1) * motzkin (m + 3 - i)) (m + 3) := by
    rw [sumRange, Nat.sub_self, motzkin_zero, Nat.mul_one, sumRange_succ_start, Nat.sub_zero, motzkin_zero, Nat.one_mul]
    have hc : sumRange (fun i => motzkin (i + 1) * motzkin (m + 4 - (i + 1))) (m + 3) =
        sumRange (fun i => motzkin (i + 1) * motzkin (m + 3 - i)) (m + 3) := by
      apply sumRange_congr; intro i _
      have hsub : m + 4 - (i + 1) = m + 3 - i := by omega
      rw [hsub]
    rw [hc]; omega
  -- Peel `a = 0` from `h2`
  have hpeel2 : sumRange (fun a => motzkin a * motzkin (m + 3 - a)) (m + 4) =
      motzkin (m + 3) + sumRange (fun i => motzkin (i + 1) * motzkin (m + 2 - i)) (m + 3) := by
    rw [sumRange_succ_start, Nat.sub_zero, motzkin_zero, Nat.one_mul]
    congr 1; apply sumRange_congr; intro i _
    have hsub : m + 3 - (i + 1) = m + 2 - i := by omega
    rw [hsub]
  -- Peel `i = 0` (`a = 1`) and `i = 1` (`a = 2`) from BOTH remaining sums!
  have hS1 : sumRange (fun i => motzkin (i + 1) * motzkin (m + 3 - i)) (m + 3) =
      motzkin (m + 3) + 2 * motzkin (m + 2) +
      sumRange (fun j => motzkin (j + 3) * motzkin (m + 1 - j)) (m + 1) := by
    rw [sumRange_succ_start, sumRange_succ_start]
    have hc : sumRange (fun j => motzkin (j + 1 + 1 + 1) * motzkin (m + 3 - (j + 1 + 1))) (m + 1) =
        sumRange (fun j => motzkin (j + 3) * motzkin (m + 1 - j)) (m + 1) := by
      apply sumRange_congr; intro j _
      have hsub : m + 3 - (j + 1 + 1) = m + 1 - j := by omega
      rw [hsub]
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    rw [hc, Nat.sub_zero, hsub1, motzkin_one, motzkin_2, Nat.one_mul]; omega
  have hS2 : sumRange (fun i => motzkin (i + 1) * motzkin (m + 2 - i)) (m + 3) =
      motzkin (m + 2) + 2 * motzkin (m + 1) +
      sumRange (fun j => motzkin (j + 3) * motzkin (m - j)) (m + 1) := by
    rw [sumRange_succ_start, sumRange_succ_start]
    have hc : sumRange (fun j => motzkin (j + 1 + 1 + 1) * motzkin (m + 2 - (j + 1 + 1))) (m + 1) =
        sumRange (fun j => motzkin (j + 3) * motzkin (m - j)) (m + 1) := by
      apply sumRange_congr; intro j _
      have hsub : m + 2 - (j + 1 + 1) = m - j := by omega
      rw [hsub]
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    rw [hc, Nat.sub_zero, hsub1, motzkin_one, motzkin_2, Nat.one_mul]; omega
  have htail : sumRange (fun j => motzkin (j + 3) * motzkin (m - j)) (m + 1) ≤
      sumRange (fun j => motzkin (j + 3) * motzkin (m + 1 - j)) (m + 1) := by
    apply sumRange_mono; intro j _
    exact Nat.mul_le_mul_left _ (motzkin_mono (by omega))
  have h2m : 2 * motzkin (m + 1) ≤ motzkin (m + 2) := motzkin_ge_two_mul (m + 1) (by omega)
  have e5 : m + 4 + 1 = m + 5 := by omega
  have e6 : m + 4 + 2 = m + 6 := by omega
  rw [e5, e6]
  omega

/-- **Lemma 3**: `3 * motzkin k ≤ motzkin (k + 1) + 3 * motzkin (k - 2)` for all `k ≥ 3`
(proved purely from the convolution recurrence via `M_{m-a} ≥ 2 M_{m-1-a}`!). -/
theorem motzkin_three_bound (k : Nat) (hk : 3 ≤ k) :
    3 * motzkin k ≤ motzkin (k + 1) + 3 * motzkin (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  have hadd1 : m + 3 + 1 = m + 4 := by omega
  rw [hsub2, hadd1]
  have h1 : sumRange (fun a => motzkin a * motzkin (m + 2 - a)) (m + 3) + motzkin (m + 3) = motzkin (m + 4) :=
    motzkin_conv (m + 2)
  have h2 : sumRange (fun a => motzkin a * motzkin (m + 1 - a)) (m + 2) + motzkin (m + 2) = motzkin (m + 3) :=
    motzkin_conv (m + 1)
  have hpeel1 : sumRange (fun a => motzkin a * motzkin (m + 2 - a)) (m + 3) =
      motzkin (m + 2) + motzkin (m + 2) + motzkin (m + 1) +
      sumRange (fun i => motzkin (i + 1) * motzkin (m + 1 - i)) m := by
    rw [sumRange, sumRange, Nat.sub_self, motzkin_zero, Nat.mul_one]
    have hlast : m + 2 - (m + 1) = 1 := by omega
    rw [hlast, motzkin_one, Nat.mul_one, sumRange_succ_start, Nat.sub_zero, motzkin_zero, Nat.one_mul]
    have hc : sumRange (fun i => motzkin (i + 1) * motzkin (m + 2 - (i + 1))) m =
        sumRange (fun i => motzkin (i + 1) * motzkin (m + 1 - i)) m := by
      apply sumRange_congr; intro i _
      have hsub : m + 2 - (i + 1) = m + 1 - i := by omega
      rw [hsub]
    rw [hc]; omega
  have hpeel2 : sumRange (fun a => motzkin a * motzkin (m + 1 - a)) (m + 2) =
      motzkin (m + 1) + motzkin (m + 1) +
      sumRange (fun i => motzkin (i + 1) * motzkin (m - i)) m := by
    rw [sumRange, Nat.sub_self, motzkin_zero, Nat.mul_one, sumRange_succ_start, Nat.sub_zero, motzkin_zero, Nat.one_mul]
    have hc : sumRange (fun i => motzkin (i + 1) * motzkin (m + 1 - (i + 1))) m =
        sumRange (fun i => motzkin (i + 1) * motzkin (m - i)) m := by
      apply sumRange_congr; intro i _
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]
    rw [hc]; omega
  have hdouble : 2 * sumRange (fun i => motzkin (i + 1) * motzkin (m - i)) m ≤
      sumRange (fun i => motzkin (i + 1) * motzkin (m + 1 - i)) m := by
    rw [← sumRange_mul_left]
    apply sumRange_mono; intro i hi
    have h2m : 2 * motzkin (m - i) ≤ motzkin (m + 1 - i) := by
      have hge : 1 ≤ m - i := by omega
      have heq : m + 1 - i = (m - i) + 1 := by omega
      rw [heq]; exact motzkin_ge_two_mul (m - i) hge
    calc 2 * (motzkin (i + 1) * motzkin (m - i))
        = motzkin (i + 1) * (2 * motzkin (m - i)) := by rw [Nat.mul_left_comm]
      _ ≤ motzkin (i + 1) * motzkin (m + 1 - i) := Nat.mul_le_mul_left _ h2m
  omega

/-- **Lemma 4**: `6 * motzkin (k - 2) ≤ motzkin k` and `5 * motzkin k ≤ 2 * motzkin (k + 1)` for all `k ≥ 7`. -/
theorem motzkin_two_five_bound (k : Nat) (hk : 7 ≤ k) :
    5 * motzkin k ≤ 2 * motzkin (k + 1) := by
  have h3a := motzkin_three_bound (k - 1) (by omega)
  have hD := motzkin_D_nonneg (k - 3) (by omega)
  have h3b := motzkin_three_bound k (by omega)
  have e1 : k - 1 + 1 = k := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  have e3 : k - 3 + 1 = k - 2 := by omega
  have e4 : k - 3 + 2 = k - 1 := by omega
  rw [e1, e2] at h3a
  rw [e3, e4] at hD
  -- From `h3a`: `3 M(k-1) ≤ M(k) + 3 M(k-3)`; from `hD`: `2 M(k-2) + M(k-3) ≤ M(k-1)`
  -- Hence `6 M(k-2) ≤ M(k)`!
  -- And `h3b`: `3 M(k) ≤ M(k+1) + 3 M(k-2)`, multiply by 2: `6 M(k) ≤ 2 M(k+1) + 6 M(k-2) ≤ 2 M(k+1) + M(k)`!
  omega

/-- Shifted Motzkin convolution helper: `∑_{a=0}^{m} M(a + d) * M(m - a)`. -/
theorem motzkin_conv_shift (d m : Nat) :
    sumRange (fun j => motzkin j * motzkin (m + d - j)) d +
      sumRange (fun a => motzkin (a + d) * motzkin (m - a)) (m + 1) +
      motzkin (m + d + 1) = motzkin (m + d + 2) := by
  have h := motzkin_conv (m + d)
  have hsplit : ∀ (p q : Nat) (f : Nat → Nat),
      sumRange f (p + q) = sumRange f p + sumRange (fun i => f (i + p)) q := by
    intro p q f
    induction q with
    | zero => simp [sumRange]
    | succ q ih =>
      have : p + (q + 1) = (p + q) + 1 := by omega
      rw [this, sumRange, sumRange, ih, Nat.add_assoc]
      congr 1; congr 1
      have hcomm : q + p = p + q := by omega
      rw [hcomm]
  have hlen : m + d + 1 = d + (m + 1) := by omega
  rw [hlen, hsplit d (m + 1)] at h
  have hc : sumRange (fun i => motzkin (i + d) * motzkin (m + d - (i + d))) (m + 1) =
      sumRange (fun a => motzkin (a + d) * motzkin (m - a)) (m + 1) := by
    apply sumRange_congr; intro a _
    have hsub : m + d - (a + d) = m - a := by omega
    rw [hsub]
  have hback : d + (m + 1) = m + d + 1 := by omega
  rw [hc, hback] at h
  exact h

/-- Explicit shifted convolution identities for `d = 2, 3, 4, 5, 6, 7, 8, 9` (never unfolding `sumRange _ (m + 1)`). -/
theorem motzkin_shift_2 (m : Nat) :
    motzkin (m + 2) + motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 2) * motzkin (m - a)) (m + 1) +
      motzkin (m + 3) = motzkin (m + 4) := by
  have h := motzkin_conv_shift 2 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 2 - j)) 2 = motzkin (m + 2) + motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, Nat.one_mul]
    have e1 : m + 2 - 1 = m + 1 := by omega
    rw [e1]
  rw [hp] at h; exact h

theorem motzkin_shift_3 (m : Nat) :
    motzkin (m + 3) + motzkin (m + 2) + 2 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 3) * motzkin (m - a)) (m + 1) +
      motzkin (m + 4) = motzkin (m + 5) := by
  have h := motzkin_conv_shift 3 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 3 - j)) 3 =
      motzkin (m + 3) + motzkin (m + 2) + 2 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, Nat.one_mul]
    have e1 : m + 3 - 1 = m + 2 := by omega
    have e2 : m + 3 - 2 = m + 1 := by omega
    rw [e1, e2]
  rw [hp] at h; exact h

theorem motzkin_shift_4 (m : Nat) :
    motzkin (m + 4) + motzkin (m + 3) + 2 * motzkin (m + 2) + 4 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 4) * motzkin (m - a)) (m + 1) +
      motzkin (m + 5) = motzkin (m + 6) := by
  have h := motzkin_conv_shift 4 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 4 - j)) 4 =
      motzkin (m + 4) + motzkin (m + 3) + 2 * motzkin (m + 2) + 4 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, Nat.one_mul]
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    rw [e1, e2, e3]
  rw [hp] at h; exact h

theorem motzkin_shift_5 (m : Nat) :
    motzkin (m + 5) + motzkin (m + 4) + 2 * motzkin (m + 3) + 4 * motzkin (m + 2) + 9 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 5) * motzkin (m - a)) (m + 1) +
      motzkin (m + 6) = motzkin (m + 7) := by
  have h := motzkin_conv_shift 5 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 5 - j)) 5 =
      motzkin (m + 5) + motzkin (m + 4) + 2 * motzkin (m + 3) + 4 * motzkin (m + 2) + 9 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, Nat.one_mul]
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    rw [e1, e2, e3, e4]
  rw [hp] at h; exact h

theorem motzkin_shift_6 (m : Nat) :
    motzkin (m + 6) + motzkin (m + 5) + 2 * motzkin (m + 4) + 4 * motzkin (m + 3) + 9 * motzkin (m + 2) +
      21 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 6) * motzkin (m - a)) (m + 1) +
      motzkin (m + 7) = motzkin (m + 8) := by
  have h := motzkin_conv_shift 6 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 6 - j)) 6 =
      motzkin (m + 6) + motzkin (m + 5) + 2 * motzkin (m + 4) + 4 * motzkin (m + 3) +
      9 * motzkin (m + 2) + 21 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, Nat.one_mul]
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e3 : m + 6 - 3 = m + 3 := by omega
    have e4 : m + 6 - 4 = m + 2 := by omega
    have e5 : m + 6 - 5 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5]
  rw [hp] at h; exact h

theorem motzkin_shift_7 (m : Nat) :
    motzkin (m + 7) + motzkin (m + 6) + 2 * motzkin (m + 5) + 4 * motzkin (m + 4) + 9 * motzkin (m + 3) +
      21 * motzkin (m + 2) + 51 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 7) * motzkin (m - a)) (m + 1) +
      motzkin (m + 8) = motzkin (m + 9) := by
  have h := motzkin_conv_shift 7 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 7 - j)) 7 =
      motzkin (m + 7) + motzkin (m + 6) + 2 * motzkin (m + 5) + 4 * motzkin (m + 4) +
      9 * motzkin (m + 3) + 21 * motzkin (m + 2) + 51 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, Nat.one_mul]
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    have e5 : m + 7 - 5 = m + 2 := by omega
    have e6 : m + 7 - 6 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
  rw [hp] at h; exact h

theorem motzkin_shift_8 (m : Nat) :
    motzkin (m + 8) + motzkin (m + 7) + 2 * motzkin (m + 6) + 4 * motzkin (m + 5) + 9 * motzkin (m + 4) +
      21 * motzkin (m + 3) + 51 * motzkin (m + 2) + 127 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 8) * motzkin (m - a)) (m + 1) +
      motzkin (m + 9) = motzkin (m + 10) := by
  have h := motzkin_conv_shift 8 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 8 - j)) 8 =
      motzkin (m + 8) + motzkin (m + 7) + 2 * motzkin (m + 6) + 4 * motzkin (m + 5) +
      9 * motzkin (m + 4) + 21 * motzkin (m + 3) + 51 * motzkin (m + 2) + 127 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, Nat.one_mul]
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    have e5 : m + 8 - 5 = m + 3 := by omega
    have e6 : m + 8 - 6 = m + 2 := by omega
    have e7 : m + 8 - 7 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
  rw [hp] at h; exact h

theorem motzkin_shift_9 (m : Nat) :
    motzkin (m + 9) + motzkin (m + 8) + 2 * motzkin (m + 7) + 4 * motzkin (m + 6) + 9 * motzkin (m + 5) +
      21 * motzkin (m + 4) + 51 * motzkin (m + 3) + 127 * motzkin (m + 2) + 323 * motzkin (m + 1) +
      sumRange (fun a => motzkin (a + 9) * motzkin (m - a)) (m + 1) +
      motzkin (m + 10) = motzkin (m + 11) := by
  have h := motzkin_conv_shift 9 m
  have hp : sumRange (fun j => motzkin j * motzkin (m + 9 - j)) 9 =
      motzkin (m + 9) + motzkin (m + 8) + 2 * motzkin (m + 7) + 4 * motzkin (m + 6) +
      9 * motzkin (m + 5) + 21 * motzkin (m + 4) + 51 * motzkin (m + 3) +
      127 * motzkin (m + 2) + 323 * motzkin (m + 1) := by
    simp only [sumRange, Nat.zero_add, Nat.sub_zero, motzkin_zero, motzkin_one, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8, Nat.one_mul]
    have e1 : m + 9 - 1 = m + 8 := by omega
    have e2 : m + 9 - 2 = m + 7 := by omega
    have e3 : m + 9 - 3 = m + 6 := by omega
    have e4 : m + 9 - 4 = m + 5 := by omega
    have e5 : m + 9 - 5 = m + 4 := by omega
    have e6 : m + 9 - 6 = m + 3 := by omega
    have e7 : m + 9 - 7 = m + 2 := by omega
    have e8 : m + 9 - 8 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
  rw [hp] at h; exact h

/-- `motzkin_D k := M(k) - (2 M(k - 1) + M(k - 2))` (for `k ≥ 6`, exact without truncation). -/
def motzkinD (k : Nat) : Nat :=
  motzkin k - (2 * motzkin (k - 1) + motzkin (k - 2))

theorem motzkinD_add (k : Nat) (hk : 6 ≤ k) :
    motzkinD k + 2 * motzkin (k - 1) + motzkin (k - 2) = motzkin k := by
  unfold motzkinD
  have hD := motzkin_D_nonneg (k - 2) (by omega)
  have e1 : k - 2 + 1 = k - 1 := by omega
  have e2 : k - 2 + 2 = k := by omega
  rw [e1, e2] at hD
  omega

/-- First nonnegative remainder sum `S1 m = ∑_{a=0}^{m} D(a + 7) * M(m - a)`. -/
def remS1 (m : Nat) : Nat :=
  sumRange (fun a => motzkinD (a + 7) * motzkin (m - a)) (m + 1)

/-- Second nonnegative remainder sum `S2 m = ∑_{b=0}^{m-1} S1(b) * M(m - 1 - b)`. -/
def remS2 (m : Nat) : Nat :=
  sumRange (fun b => remS1 b * motzkin (m - 1 - b)) m

theorem remS1_identity (m : Nat) :
    remS1 m + 3 * motzkin (m + 8) =
      motzkin (m + 9) + 2 * motzkin (m + 6) + motzkin (m + 5) +
      motzkin (m + 4) + motzkin (m + 3) + motzkin (m + 2) := by
  have h1 : sumRange (fun a => (motzkinD (a + 7) + 2 * motzkin (a + 6) + motzkin (a + 5)) * motzkin (m - a)) (m + 1) =
      sumRange (fun a => motzkin (a + 7) * motzkin (m - a)) (m + 1) := by
    apply sumRange_congr; intro a _
    have hd := motzkinD_add (a + 7) (by omega)
    have e1 : a + 7 - 1 = a + 6 := by omega
    have e2 : a + 7 - 2 = a + 5 := by omega
    rw [e1, e2] at hd; rw [hd]
  have h2 : sumRange (fun a => (motzkinD (a + 7) + 2 * motzkin (a + 6) + motzkin (a + 5)) * motzkin (m - a)) (m + 1) =
      remS1 m + 2 * sumRange (fun a => motzkin (a + 6) * motzkin (m - a)) (m + 1) +
      sumRange (fun a => motzkin (a + 5) * motzkin (m - a)) (m + 1) := by
    unfold remS1
    rw [← sumRange_mul_left, ← sumRange_add, ← sumRange_add]
    apply sumRange_congr; intro a _; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hs7 := motzkin_shift_7 m
  have hs6 := motzkin_shift_6 m
  have hs5 := motzkin_shift_5 m
  omega

/-- Pure-addition nonnegative identity for `n = m + 10` (`m ≥ 0`):
`6 M(m+9) + 2 M(m+8) + 2 S1(m) + 2 S2(m) = 2 M(m+10) + 8 M(m+7) + 4 M(m+6) + 2 M(m+5) + 2 M(m+4) + 2 M(m+3)`. -/
theorem motzkin_remainder_identity (m : Nat) :
    6 * motzkin (m + 9) + 2 * motzkin (m + 8) + 2 * remS1 m + 2 * remS2 m =
      2 * motzkin (m + 10) + 8 * motzkin (m + 7) + 4 * motzkin (m + 6) +
      2 * motzkin (m + 5) + 2 * motzkin (m + 4) + 2 * motzkin (m + 3) := by
  cases m with
  | zero =>
    have hs1 := remS1_identity 0
    have hs2 : remS2 0 = 0 := rfl
    simp only [Nat.zero_add, motzkin_2, motzkin_3, motzkin_4, motzkin_5, motzkin_6, motzkin_7, motzkin_8,
      motzkin_9, motzkin_10] at hs1 ⊢
    generalize remS1 0 = v1 at hs1 ⊢
    generalize remS2 0 = v2 at hs2 ⊢
    omega
  | succ p =>
    have hs1_top := remS1_identity (p + 1)
    have hsum : sumRange (fun b => (remS1 b + 3 * motzkin (b + 8)) * motzkin (p - b)) (p + 1) =
        sumRange (fun b =>
          (motzkin (b + 9) + 2 * motzkin (b + 6) + motzkin (b + 5) +
            motzkin (b + 4) + motzkin (b + 3) + motzkin (b + 2)) * motzkin (p - b)) (p + 1) := by
      apply sumRange_congr; intro b _; rw [remS1_identity b]
    have hlhs : sumRange (fun b => (remS1 b + 3 * motzkin (b + 8)) * motzkin (p - b)) (p + 1) =
        remS2 (p + 1) + 3 * sumRange (fun b => motzkin (b + 8) * motzkin (p - b)) (p + 1) := by
      unfold remS2
      simp only [Nat.add_sub_cancel]
      rw [← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro b _; rw [Nat.add_mul, Nat.mul_assoc]
    have hrhs : sumRange (fun b =>
          (motzkin (b + 9) + 2 * motzkin (b + 6) + motzkin (b + 5) +
            motzkin (b + 4) + motzkin (b + 3) + motzkin (b + 2)) * motzkin (p - b)) (p + 1) =
        sumRange (fun b => motzkin (b + 9) * motzkin (p - b)) (p + 1) +
        2 * sumRange (fun b => motzkin (b + 6) * motzkin (p - b)) (p + 1) +
        sumRange (fun b => motzkin (b + 5) * motzkin (p - b)) (p + 1) +
        sumRange (fun b => motzkin (b + 4) * motzkin (p - b)) (p + 1) +
        sumRange (fun b => motzkin (b + 3) * motzkin (p - b)) (p + 1) +
        sumRange (fun b => motzkin (b + 2) * motzkin (p - b)) (p + 1) := by
      rw [← sumRange_mul_left, ← sumRange_add, ← sumRange_add, ← sumRange_add, ← sumRange_add, ← sumRange_add]
      apply sumRange_congr; intro b _
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    have hs9 := motzkin_shift_9 p
    have hs8 := motzkin_shift_8 p
    have hs6 := motzkin_shift_6 p
    have hs5 := motzkin_shift_5 p
    have hs4 := motzkin_shift_4 p
    have hs3 := motzkin_shift_3 p
    have hs2 := motzkin_shift_2 p
    have n1 : p + 1 + 10 = p + 11 := by omega
    have n2 : p + 1 + 9 = p + 10 := by omega
    have n3 : p + 1 + 8 = p + 9 := by omega
    have n4 : p + 1 + 7 = p + 8 := by omega
    have n5 : p + 1 + 6 = p + 7 := by omega
    have n6 : p + 1 + 5 = p + 6 := by omega
    have n7 : p + 1 + 4 = p + 5 := by omega
    have n8 : p + 1 + 3 = p + 4 := by omega
    have n9 : p + 1 + 2 = p + 3 := by omega
    rw [n2, n3, n5, n6, n7, n8, n9] at hs1_top
    rw [n1, n2, n3, n4, n5, n6, n7, n8]
    omega

/-- **Theorem 3 (Core inequality for all `n ≥ 10`)**:
`6 * M(n-1) + M(n-2) + M(n-4) < 2 * M(n) + 8 * M(n-3)` for every `n ≥ 10`. -/
theorem motzkin_refutation_ineq (n : Nat) (hn : 10 ≤ n) :
    6 * motzkin (n - 1) + motzkin (n - 2) + motzkin (n - 4) <
      2 * motzkin n + 8 * motzkin (n - 3) := by
  by_cases h10 : n = 10
  · subst h10; simp only [Nat.reduceSub, motzkin_10, motzkin_9, motzkin_8, motzkin_7, motzkin_6]; omega
  by_cases h11 : n = 11
  · subst h11; simp only [Nat.reduceSub, motzkin_11, motzkin_10, motzkin_9, motzkin_8, motzkin_7]; omega
  by_cases h12 : n = 12
  · subst h12; simp only [Nat.reduceSub, motzkin_12, motzkin_11, motzkin_10, motzkin_9, motzkin_8]; omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 13 := ⟨n - 13, by omega⟩
  have hrem := motzkin_remainder_identity (r + 3)
  have h3a := motzkin_three_bound (r + 10) (by omega)
  have h3b := motzkin_three_bound (r + 9) (by omega)
  have h25a := motzkin_two_five_bound (r + 8) (by omega)
  have h25b := motzkin_two_five_bound (r + 7) (by omega)
  have h2c := motzkin_ge_two_mul (r + 6) (by omega)
  have hpos := motzkin_pos (r + 6)
  have e1 : r + 3 + 10 = r + 13 := by omega
  have e2 : r + 3 + 9 = r + 12 := by omega
  have e3 : r + 3 + 8 = r + 11 := by omega
  have e4 : r + 3 + 7 = r + 10 := by omega
  have e5 : r + 3 + 6 = r + 9 := by omega
  have e6 : r + 3 + 5 = r + 8 := by omega
  have e7 : r + 3 + 4 = r + 7 := by omega
  have e8 : r + 3 + 3 = r + 6 := by omega
  have f1 : r + 13 - 1 = r + 12 := by omega
  have f2 : r + 13 - 2 = r + 11 := by omega
  have f3 : r + 13 - 3 = r + 10 := by omega
  have f4 : r + 13 - 4 = r + 9 := by omega
  have g1 : r + 10 + 1 = r + 11 := by omega
  have g2 : r + 10 - 2 = r + 8 := by omega
  have g3 : r + 9 + 1 = r + 10 := by omega
  have g4 : r + 9 - 2 = r + 7 := by omega
  have g5 : r + 8 + 1 = r + 9 := by omega
  have g6 : r + 7 + 1 = r + 8 := by omega
  have g7 : r + 6 + 1 = r + 7 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at hrem
  rw [g1, g2] at h3a
  rw [g3, g4] at h3b
  rw [g5] at h25a
  rw [g6] at h25b
  rw [g7] at h2c
  rw [f1, f2, f3, f4]
  omega

/-- **Main Theorem (All-`n ≥ 10` Refutation of Selig–Zhu Conjecture 6.1)**:
For every `n ≥ 10`, `mvpFibreCard n (splitRightTwoPerm n _) < mvpFibreCard n (doubleSwapPerm n _)`. -/
theorem doubleSwapPerm_gt_splitRightTwoPerm (n : Nat) (hn : 10 ≤ n) :
    mvpFibreCard n (splitRightTwoPerm n (by omega)) < mvpFibreCard n (doubleSwapPerm n (by omega)) := by
  have hs2 := mvpFibreCard_splitRightTwoPerm n (by omega)
  have hsw := mvpFibreCard_doubleSwapPerm n (by omega)
  have hineq := motzkin_refutation_ineq n hn
  omega

/-- **Complete Refutation of `MvpLargestFibreConjecture`** (Selig–Zhu Conjecture 6.1, 2023). -/
theorem refute_mvpLargestFibreConjecture : ¬ MvpLargestFibreConjecture := by
  intro hconj
  have hle := hconj 10 (by omega) (doubleSwapPerm 10 (by omega))
  have hlt := doubleSwapPerm_gt_splitRightTwoPerm 10 (by omega)
  omega

/-! ## Section 8: Concrete `n = 10` Witness Evaluations (`2383`, `2391`, `2400`) -/

/-- Exact evaluation at `n = 10`: `mvpFibreCard 10 (splitRightTwoPerm 10 _) = 2383`. -/
theorem splitRightTwo_ten_eq : mvpFibreCard 10 (splitRightTwoPerm 10 (by omega)) = 2383 := by
  have h := mvpFibreCard_splitRightTwoPerm 10 (by omega)
  simp only [Nat.reduceSub, motzkin_10, motzkin_9, motzkin_8] at h
  generalize mvpFibreCard 10 (splitRightTwoPerm 10 (by omega)) = v at h ⊢
  omega

/-- Exact evaluation at `n = 10`: `mvpFibreCard 10 (doubleSwapPerm 10 _) = 2391`. -/
theorem doubleSwap_ten_eq : mvpFibreCard 10 (doubleSwapPerm 10 (by omega)) = 2391 := by
  have h := mvpFibreCard_doubleSwapPerm 10 (by omega)
  simp only [Nat.reduceSub, motzkin_10, motzkin_9, motzkin_8, motzkin_7, motzkin_6] at h
  generalize mvpFibreCard 10 (doubleSwapPerm 10 (by omega)) = v at h ⊢
  omega

/-- Fast exact evaluation of `uc` on a concrete list via barrier splitting (`uc_append_none`). -/
private theorem uc_barrier_eval (L R st : List (Option Nat)) (hst : st = L ++ none :: R)
    (hdisj : ((carsOf L).all fun a => (carsOf R).all fun b => decide (a ≠ b)) = true) :
    uc st = uc L * uc R := by
  rw [hst]
  apply uc_append_none _ L R rfl
  intro a ha b hb
  rw [List.all_eq_true] at hdisj
  have ha' := hdisj a ha
  rw [List.all_eq_true] at ha'
  exact of_decide_eq_true (ha' b hb)

/-- Fast trailing-`none` removal for a concrete list. -/
private theorem uc_drop_last_none (L st : List (Option Nat)) (hst : st = L ++ [none]) :
    uc st = uc L := by
  rw [hst]; exact uc_append_none_singleton L

/-- Fast evaluation of the 6-car state `[5, 3, 4, 2, 1, 0]` = `50` via 1-step barrier splitting. -/
private theorem uc_534210 :
    uc [some 5, some 3, some 4, some 2, some 1, some 0] = 50 := by
  rw [uc_unfold _ (by decide)]
  have hs : undoSteps [some 5, some 3, some 4, some 2, some 1, some 0] =
      [[none, some 3, some 4, some 2, some 1, some 0],
       [some 3, none, some 4, some 2, some 1, some 0],
       [some 4, some 3, none, some 2, some 1, some 0],
       [some 2, some 3, some 4, none, some 1, some 0],
       [some 1, some 3, some 4, some 2, none, some 0],
       [some 0, some 3, some 4, some 2, some 1, none]] := rfl
  rw [hs]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have e0 : uc [none, some 3, some 4, some 2, some 1, some 0] = 20 := by
    rw [uc_cons_none]
    have hsp : [some 3, some 4, some 2, some 1, some 0] = split2List 5 := rfl
    have h5 := uc_split2List 5 (by omega)
    simp only [Nat.reduceSub, motzkin_5, motzkin_4, motzkin_3] at h5
    rw [hsp]; generalize uc (split2List 5) = v at h5 ⊢; omega
  have e1 : uc [some 3, none, some 4, some 2, some 1, some 0] = 9 := by
    refine (uc_barrier_eval [some 3] [some 4, some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have e2 : uc [some 4, some 3, none, some 2, some 1, some 0] = 8 := by
    refine (uc_barrier_eval [some 4, some 3] [some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have e3 : uc [some 2, some 3, some 4, none, some 1, some 0] = 2 := by
    refine (uc_barrier_eval [some 2, some 3, some 4] [some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have e4 : uc [some 1, some 3, some 4, some 2, none, some 0] = 3 := by
    refine (uc_barrier_eval [some 1, some 3, some 4, some 2] [some 0] _ rfl (by decide)).trans ?_; decide
  have e5 : uc [some 0, some 3, some 4, some 2, some 1, none] = 8 := by
    refine (uc_drop_last_none [some 0, some 3, some 4, some 2, some 1] _ rfl).trans ?_
    rw [uc_cons_min _ 0 [some 3, some 4, some 2, some 1] rfl (by decide)]; decide
  rw [e0, e1, e2, e3, e4, e5]

/-- Fast evaluation of `[7, 5, 6, 4, 3, 2]` = `50` by shifting `uc_534210`. -/
private theorem uc_756432 :
    uc [some 7, some 5, some 6, some 4, some 3, some 2] = 50 := by
  have hm : [some 7, some 5, some 6, some 4, some 3, some 2] =
      ([some 5, some 3, some 4, some 2, some 1, some 0]).map (Option.map (· + 2)) := rfl
  rw [hm, uc_map_strictMono (· + 2) (fun _ _ h => by omega) _ _ rfl, uc_534210]

/-- Fast evaluation of `[8, 3, 7, 5, 6, 4]` = `40` via 1-step barrier splitting. -/
private theorem uc_837564 :
    uc [some 8, some 3, some 7, some 5, some 6, some 4] = 40 := by
  rw [uc_unfold _ (by decide)]
  have hs : undoSteps [some 8, some 3, some 7, some 5, some 6, some 4] =
      [[none, some 3, some 7, some 5, some 6, some 4],
       [some 3, none, some 7, some 5, some 6, some 4],
       [some 7, some 3, none, some 5, some 6, some 4],
       [some 5, some 3, some 7, none, some 6, some 4],
       [some 6, some 3, some 7, some 5, none, some 4],
       [some 4, some 3, some 7, some 5, some 6, none]] := rfl
  rw [hs]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have e0 : uc [none, some 3, some 7, some 5, some 6, some 4] = 8 := by
    rw [uc_cons_none, uc_cons_min _ 3 [some 7, some 5, some 6, some 4] rfl (by decide)]; decide
  have e1 : uc [some 3, none, some 7, some 5, some 6, some 4] = 8 := by
    refine (uc_barrier_eval [some 3] [some 7, some 5, some 6, some 4] _ rfl (by decide)).trans ?_; decide
  have e2 : uc [some 7, some 3, none, some 5, some 6, some 4] = 6 := by
    refine (uc_barrier_eval [some 7, some 3] [some 5, some 6, some 4] _ rfl (by decide)).trans ?_; decide
  have e3 : uc [some 5, some 3, some 7, none, some 6, some 4] = 4 := by
    refine (uc_barrier_eval [some 5, some 3, some 7] [some 6, some 4] _ rfl (by decide)).trans ?_; decide
  have e4 : uc [some 6, some 3, some 7, some 5, none, some 4] = 6 := by
    refine (uc_barrier_eval [some 6, some 3, some 7, some 5] [some 4] _ rfl (by decide)).trans ?_; decide
  have e5 : uc [some 4, some 3, some 7, some 5, some 6, none] = 8 := by
    refine (uc_drop_last_none [some 4, some 3, some 7, some 5, some 6] _ rfl).trans ?_
    rw [uc_cons_cons_lt _ 4 3 [some 7, some 5, some 6] rfl (by omega) (by decide)]; decide
  rw [e0, e1, e2, e3, e4, e5]

/-- Exact evaluation of `uc [7, 5, 6, 4, 3, 2, 1, 0]` = `332` via 1-step barrier splitting. -/
private theorem uc_tau8_sub :
    uc [some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] = 332 := by
  rw [uc_unfold _ (by decide)]
  have hsteps : undoSteps [some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] =
      [[none, some 5, some 6, some 4, some 3, some 2, some 1, some 0],
       [some 5, none, some 6, some 4, some 3, some 2, some 1, some 0],
       [some 6, some 5, none, some 4, some 3, some 2, some 1, some 0],
       [some 4, some 5, some 6, none, some 3, some 2, some 1, some 0],
       [some 3, some 5, some 6, some 4, none, some 2, some 1, some 0],
       [some 2, some 5, some 6, some 4, some 3, none, some 1, some 0],
       [some 1, some 5, some 6, some 4, some 3, some 2, none, some 0],
       [some 0, some 5, some 6, some 4, some 3, some 2, some 1, none]] := rfl
  rw [hsteps]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h0 : uc [none, some 5, some 6, some 4, some 3, some 2, some 1, some 0] = 131 := by
    rw [uc_cons_none]
    have hsp : [some 5, some 6, some 4, some 3, some 2, some 1, some 0] = split2List 7 := rfl
    have h7 := uc_split2List 7 (by omega)
    simp only [Nat.reduceSub, motzkin_7, motzkin_6, motzkin_5] at h7
    rw [hsp]; generalize uc (split2List 7) = v at h7 ⊢; omega
  have h1 : uc [some 5, none, some 6, some 4, some 3, some 2, some 1, some 0] = 51 := by
    refine (uc_barrier_eval [some 5] [some 6, some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.one_mul]
    let f : Nat → Nat := fun v => if v < 5 then v else v + 1
    have hf : ∀ a b, a < b → f a < f b := fun a b hab => by
      dsimp only [f]; by_cases ha : a < 5 <;> by_cases hb : b < 5 <;> simp [ha, hb] <;> omega
    have hm : (decList 6).map (Option.map f) = [some 6, some 4, some 3, some 2, some 1, some 0] := rfl
    rw [← hm, uc_map_strictMono f hf _ _ rfl, uc_decList 6, motzkin_6]
  have h2 : uc [some 6, some 5, none, some 4, some 3, some 2, some 1, some 0] = 42 := by
    refine (uc_barrier_eval [some 6, some 5] [some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    rw [uc_pair_gt (by omega)]
    have h5 : [some 4, some 3, some 2, some 1, some 0] = decList 5 := rfl
    rw [h5, uc_decList 5, motzkin_5]
  have h3 : uc [some 4, some 5, some 6, none, some 3, some 2, some 1, some 0] = 9 := by
    refine (uc_barrier_eval [some 4, some 5, some 6] [some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have h4 : uc [some 3, some 5, some 6, some 4, none, some 2, some 1, some 0] = 12 := by
    refine (uc_barrier_eval [some 3, some 5, some 6, some 4] [some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have h5 : uc [some 2, some 5, some 6, some 4, some 3, none, some 1, some 0] = 16 := by
    refine (uc_barrier_eval [some 2, some 5, some 6, some 4, some 3] [some 1, some 0] _ rfl (by decide)).trans ?_; decide
  have h6 : uc [some 1, some 5, some 6, some 4, some 3, some 2, none, some 0] = 20 := by
    refine (uc_barrier_eval [some 1, some 5, some 6, some 4, some 3, some 2] [some 0] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.mul_one,
        uc_cons_min _ 1 [some 5, some 6, some 4, some 3, some 2] rfl (by decide)]
    have hm : [some 5, some 6, some 4, some 3, some 2] = split2Shift 2 5 := rfl
    rw [hm, uc_split2Shift]
    have h5' := uc_split2List 5 (by omega)
    simp only [Nat.reduceSub, motzkin_5, motzkin_4, motzkin_3] at h5'
    generalize uc (split2List 5) = v at h5' ⊢; omega
  have h7 : uc [some 0, some 5, some 6, some 4, some 3, some 2, some 1, none] = 51 := by
    refine (uc_drop_last_none [some 0, some 5, some 6, some 4, some 3, some 2, some 1] _ rfl).trans ?_
    rw [uc_cons_min _ 0 [some 5, some 6, some 4, some 3, some 2, some 1] rfl (by decide)]
    have hm : [some 5, some 6, some 4, some 3, some 2, some 1] = split2Shift 1 6 := rfl
    rw [hm, uc_split2Shift]
    have h6' := uc_split2List 6 (by omega)
    simp only [Nat.reduceSub, motzkin_6, motzkin_5, motzkin_4] at h6'
    generalize uc (split2List 6) = v at h6' ⊢; omega
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Exact evaluation of `uc [8, 0, 7, 5, 6, 4, 3, 2, 1]` = `658` via 1-step barrier splitting. -/
private theorem uc_tau10_left9 :
    uc [some 8, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1] = 658 := by
  rw [uc_unfold _ (by decide)]
  have hsteps : undoSteps [some 8, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1] =
      [[none, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1],
       [some 0, none, some 7, some 5, some 6, some 4, some 3, some 2, some 1],
       [some 7, some 0, none, some 5, some 6, some 4, some 3, some 2, some 1],
       [some 5, some 0, some 7, none, some 6, some 4, some 3, some 2, some 1],
       [some 6, some 0, some 7, some 5, none, some 4, some 3, some 2, some 1],
       [some 4, some 0, some 7, some 5, some 6, none, some 3, some 2, some 1],
       [some 3, some 0, some 7, some 5, some 6, some 4, none, some 2, some 1],
       [some 2, some 0, some 7, some 5, some 6, some 4, some 3, none, some 1],
       [some 1, some 0, some 7, some 5, some 6, some 4, some 3, some 2, none]] := rfl
  rw [hsteps]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hsub7 : uc [some 7, some 5, some 6, some 4, some 3, some 2, some 1] = 128 := by
    have hm : [some 7, some 5, some 6, some 4, some 3, some 2, some 1] =
        ([some 6, some 4, some 5, some 3, some 2, some 1, some 0]).map (Option.map (· + 1)) := rfl
    rw [hm, uc_map_strictMono (· + 1) (fun _ _ h => by omega) _ _ rfl, uc_unfold _ (by decide)]
    have hs7 : undoSteps [some 6, some 4, some 5, some 3, some 2, some 1, some 0] =
        [[none, some 4, some 5, some 3, some 2, some 1, some 0],
         [some 4, none, some 5, some 3, some 2, some 1, some 0],
         [some 5, some 4, none, some 3, some 2, some 1, some 0],
         [some 3, some 4, some 5, none, some 2, some 1, some 0],
         [some 2, some 4, some 5, some 3, none, some 1, some 0],
         [some 1, some 4, some 5, some 3, some 2, none, some 0],
         [some 0, some 4, some 5, some 3, some 2, some 1, none]] := rfl
    rw [hs7]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have a0 : uc [none, some 4, some 5, some 3, some 2, some 1, some 0] = 51 := by
      rw [uc_cons_none]
      have hsp : [some 4, some 5, some 3, some 2, some 1, some 0] = split2List 6 := rfl
      have h6 := uc_split2List 6 (by omega)
      simp only [Nat.reduceSub, motzkin_6, motzkin_5, motzkin_4] at h6
      rw [hsp]; generalize uc (split2List 6) = v at h6 ⊢; omega
    have a1 : uc [some 4, none, some 5, some 3, some 2, some 1, some 0] = 21 := by
      refine (uc_barrier_eval [some 4] [some 5, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
      rw [uc_singleton, Nat.one_mul]
      let f : Nat → Nat := fun v => if v < 4 then v else v + 1
      have hf : ∀ a b, a < b → f a < f b := fun a b hab => by
        dsimp only [f]; by_cases ha : a < 4 <;> by_cases hb : b < 4 <;> simp [ha, hb] <;> omega
      have hm' : (decList 5).map (Option.map f) = [some 5, some 3, some 2, some 1, some 0] := rfl
      rw [← hm', uc_map_strictMono f hf _ _ rfl, uc_decList 5, motzkin_5]
    have a2 : uc [some 5, some 4, none, some 3, some 2, some 1, some 0] = 18 := by
      refine (uc_barrier_eval [some 5, some 4] [some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
    have a3 : uc [some 3, some 4, some 5, none, some 2, some 1, some 0] = 4 := by
      refine (uc_barrier_eval [some 3, some 4, some 5] [some 2, some 1, some 0] _ rfl (by decide)).trans ?_; decide
    have a4 : uc [some 2, some 4, some 5, some 3, none, some 1, some 0] = 6 := by
      refine (uc_barrier_eval [some 2, some 4, some 5, some 3] [some 1, some 0] _ rfl (by decide)).trans ?_; decide
    have a5 : uc [some 1, some 4, some 5, some 3, some 2, none, some 0] = 8 := by
      refine (uc_barrier_eval [some 1, some 4, some 5, some 3, some 2] [some 0] _ rfl (by decide)).trans ?_; decide
    have a6 : uc [some 0, some 4, some 5, some 3, some 2, some 1, none] = 20 := by
      refine (uc_drop_last_none [some 0, some 4, some 5, some 3, some 2, some 1] _ rfl).trans ?_
      rw [uc_cons_min _ 0 [some 4, some 5, some 3, some 2, some 1] rfl (by decide)]
      have hm' : [some 4, some 5, some 3, some 2, some 1] = split2Shift 1 5 := rfl
      rw [hm', uc_split2Shift]
      have h5 := uc_split2List 5 (by omega)
      simp only [Nat.reduceSub, motzkin_5, motzkin_4, motzkin_3] at h5
      generalize uc (split2List 5) = v at h5 ⊢; omega
    rw [a0, a1, a2, a3, a4, a5, a6]
  have t0 : uc [none, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1] = 128 := by
    rw [uc_cons_none, uc_cons_min _ 0 [some 7, some 5, some 6, some 4, some 3, some 2, some 1] rfl (by decide)]
    exact hsub7
  have t1 : uc [some 0, none, some 7, some 5, some 6, some 4, some 3, some 2, some 1] = 128 := by
    refine (uc_barrier_eval [some 0] [some 7, some 5, some 6, some 4, some 3, some 2, some 1] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.one_mul]
    exact hsub7
  have t2 : uc [some 7, some 0, none, some 5, some 6, some 4, some 3, some 2, some 1] = 102 := by
    refine (uc_barrier_eval [some 7, some 0] [some 5, some 6, some 4, some 3, some 2, some 1] _ rfl (by decide)).trans ?_
    rw [uc_pair_gt (by omega)]
    have hm : [some 5, some 6, some 4, some 3, some 2, some 1] = split2Shift 1 6 := rfl
    rw [hm, uc_split2Shift]
    have h6 := uc_split2List 6 (by omega)
    simp only [Nat.reduceSub, motzkin_6, motzkin_5, motzkin_4] at h6
    generalize uc (split2List 6) = v at h6 ⊢; omega
  have t3 : uc [some 5, some 0, some 7, none, some 6, some 4, some 3, some 2, some 1] = 42 := by
    refine (uc_barrier_eval [some 5, some 0, some 7] [some 6, some 4, some 3, some 2, some 1] _ rfl (by decide)).trans ?_
    have hl : uc [some 5, some 0, some 7] = 2 := by decide
    rw [hl]
    let f : Nat → Nat := fun v => if v < 4 then v + 1 else v + 2
    have hf : ∀ a b, a < b → f a < f b := fun a b hab => by
      dsimp only [f]; by_cases ha : a < 4 <;> by_cases hb : b < 4 <;> simp [ha, hb] <;> omega
    have hm : (decList 5).map (Option.map f) = [some 6, some 4, some 3, some 2, some 1] := rfl
    rw [← hm, uc_map_strictMono f hf _ _ rfl, uc_decList 5, motzkin_5]
  have t4 : uc [some 6, some 0, some 7, some 5, none, some 4, some 3, some 2, some 1] = 54 := by
    refine (uc_barrier_eval [some 6, some 0, some 7, some 5] [some 4, some 3, some 2, some 1] _ rfl (by decide)).trans ?_; decide
  have t5 : uc [some 4, some 0, some 7, some 5, some 6, none, some 3, some 2, some 1] = 32 := by
    refine (uc_barrier_eval [some 4, some 0, some 7, some 5, some 6] [some 3, some 2, some 1] _ rfl (by decide)).trans ?_; decide
  have t6 : uc [some 3, some 0, some 7, some 5, some 6, some 4, none, some 2, some 1] = 32 := by
    refine (uc_barrier_eval [some 3, some 0, some 7, some 5, some 6, some 4] [some 2, some 1] _ rfl (by decide)).trans ?_
    rw [uc_cons_cons_lt _ 3 0 [some 7, some 5, some 6, some 4] rfl (by omega) (by decide)]; decide
  have t7 : uc [some 2, some 0, some 7, some 5, some 6, some 4, some 3, none, some 1] = 40 := by
    refine (uc_barrier_eval [some 2, some 0, some 7, some 5, some 6, some 4, some 3] [some 1] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.mul_one,
        uc_cons_cons_lt _ 2 0 [some 7, some 5, some 6, some 4, some 3] rfl (by omega) (by decide)]
    decide
  have t8 : uc [some 1, some 0, some 7, some 5, some 6, some 4, some 3, some 2, none] = 100 := by
    refine (uc_drop_last_none [some 1, some 0, some 7, some 5, some 6, some 4, some 3, some 2] _ rfl).trans ?_
    rw [uc_cons_cons_lt _ 1 0 [some 7, some 5, some 6, some 4, some 3, some 2] rfl (by omega) (by decide), uc_756432]
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8]

/-- Exact kernel-checked evaluation at `n = 10` for the unique global maximizer
`tauPerm10 = (8, 9, 7, 5, 6, 4, 3, 2, 1, 0)`: `mvpFibreCard 10 tauPerm10 = 2400`. -/
theorem tau_ten_eq : mvpFibreCard 10 tauPerm10 = 2400 := by
  rw [mvpFibreCard_eq_undoCount]
  have hpl : permList 10 tauPerm10 =
      [some 8, some 9, some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] := rfl
  rw [hpl, undoCount_eq_uc (by decide), uc_unfold _ (by decide)]
  have hsteps : undoSteps [some 8, some 9, some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] =
      [[some 8, none, some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0],
       [some 8, some 7, none, some 5, some 6, some 4, some 3, some 2, some 1, some 0],
       [some 8, some 5, some 7, none, some 6, some 4, some 3, some 2, some 1, some 0],
       [some 8, some 6, some 7, some 5, none, some 4, some 3, some 2, some 1, some 0],
       [some 8, some 4, some 7, some 5, some 6, none, some 3, some 2, some 1, some 0],
       [some 8, some 3, some 7, some 5, some 6, some 4, none, some 2, some 1, some 0],
       [some 8, some 2, some 7, some 5, some 6, some 4, some 3, none, some 1, some 0],
       [some 8, some 1, some 7, some 5, some 6, some 4, some 3, some 2, none, some 0],
       [some 8, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1, none]] := rfl
  rw [hsteps]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have b0 : uc [some 8, none, some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] = 332 := by
    refine (uc_barrier_eval [some 8] [some 7, some 5, some 6, some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.one_mul]
    exact uc_tau8_sub
  have b1 : uc [some 8, some 7, none, some 5, some 6, some 4, some 3, some 2, some 1, some 0] = 262 := by
    refine (uc_barrier_eval [some 8, some 7] [some 5, some 6, some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    rw [uc_pair_gt (by omega)]
    have hsp : [some 5, some 6, some 4, some 3, some 2, some 1, some 0] = split2List 7 := rfl
    have h7 := uc_split2List 7 (by omega)
    simp only [Nat.reduceSub, motzkin_7, motzkin_6, motzkin_5] at h7
    rw [hsp]; generalize uc (split2List 7) = v at h7 ⊢; omega
  have b2 : uc [some 8, some 5, some 7, none, some 6, some 4, some 3, some 2, some 1, some 0] = 204 := by
    refine (uc_barrier_eval [some 8, some 5, some 7] [some 6, some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    rw [uc_triple_201 (by omega) (by omega)]
    let f : Nat → Nat := fun v => if v < 5 then v else v + 1
    have hf : ∀ a b, a < b → f a < f b := fun a b hab => by
      dsimp only [f]; by_cases ha : a < 5 <;> by_cases hb : b < 5 <;> simp [ha, hb] <;> omega
    have hm : (decList 6).map (Option.map f) = [some 6, some 4, some 3, some 2, some 1, some 0] := rfl
    rw [← hm, uc_map_strictMono f hf _ _ rfl, uc_decList 6, motzkin_6]
  have b3 : uc [some 8, some 6, some 7, some 5, none, some 4, some 3, some 2, some 1, some 0] = 168 := by
    refine (uc_barrier_eval [some 8, some 6, some 7, some 5] [some 4, some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    have hl : uc [some 8, some 6, some 7, some 5] = 8 := by decide
    have hr : [some 4, some 3, some 2, some 1, some 0] = decList 5 := rfl
    rw [hl, hr, uc_decList 5, motzkin_5]
  have b4 : uc [some 8, some 4, some 7, some 5, some 6, none, some 3, some 2, some 1, some 0] = 162 := by
    refine (uc_barrier_eval [some 8, some 4, some 7, some 5, some 6] [some 3, some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    have hl : uc [some 8, some 4, some 7, some 5, some 6] = 18 := by decide
    have hr : [some 3, some 2, some 1, some 0] = decList 4 := rfl
    rw [hl, hr, uc_decList 4, motzkin_4]
  have b5 : uc [some 8, some 3, some 7, some 5, some 6, some 4, none, some 2, some 1, some 0] = 160 := by
    refine (uc_barrier_eval [some 8, some 3, some 7, some 5, some 6, some 4] [some 2, some 1, some 0] _ rfl (by decide)).trans ?_
    have hr : [some 2, some 1, some 0] = decList 3 := rfl
    rw [uc_837564, hr, uc_decList 3, motzkin_3]
  have b6 : uc [some 8, some 2, some 7, some 5, some 6, some 4, some 3, none, some 1, some 0] = 200 := by
    refine (uc_barrier_eval [some 8, some 2, some 7, some 5, some 6, some 4, some 3] [some 1, some 0] _ rfl (by decide)).trans ?_
    have hl : uc [some 8, some 2, some 7, some 5, some 6, some 4, some 3] = 100 := by
      rw [uc_unfold _ (by decide)]
      have hs6 : undoSteps [some 8, some 2, some 7, some 5, some 6, some 4, some 3] =
          [[none, some 2, some 7, some 5, some 6, some 4, some 3],
           [some 2, none, some 7, some 5, some 6, some 4, some 3],
           [some 7, some 2, none, some 5, some 6, some 4, some 3],
           [some 5, some 2, some 7, none, some 6, some 4, some 3],
           [some 6, some 2, some 7, some 5, none, some 4, some 3],
           [some 4, some 2, some 7, some 5, some 6, none, some 3],
           [some 3, some 2, some 7, some 5, some 6, some 4, none]] := rfl
      rw [hs6]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have c0 : uc [none, some 2, some 7, some 5, some 6, some 4, some 3] = 20 := by
        rw [uc_cons_none, uc_cons_min _ 2 [some 7, some 5, some 6, some 4, some 3] rfl (by decide)]; decide
      have c1 : uc [some 2, none, some 7, some 5, some 6, some 4, some 3] = 20 := by
        refine (uc_barrier_eval [some 2] [some 7, some 5, some 6, some 4, some 3] _ rfl (by decide)).trans ?_
        rw [uc_singleton, Nat.one_mul]; decide
      have c2 : uc [some 7, some 2, none, some 5, some 6, some 4, some 3] = 16 := by
        refine (uc_barrier_eval [some 7, some 2] [some 5, some 6, some 4, some 3] _ rfl (by decide)).trans ?_; decide
      have c3 : uc [some 5, some 2, some 7, none, some 6, some 4, some 3] = 8 := by
        refine (uc_barrier_eval [some 5, some 2, some 7] [some 6, some 4, some 3] _ rfl (by decide)).trans ?_; decide
      have c4 : uc [some 6, some 2, some 7, some 5, none, some 4, some 3] = 12 := by
        refine (uc_barrier_eval [some 6, some 2, some 7, some 5] [some 4, some 3] _ rfl (by decide)).trans ?_; decide
      have c5 : uc [some 4, some 2, some 7, some 5, some 6, none, some 3] = 8 := by
        refine (uc_barrier_eval [some 4, some 2, some 7, some 5, some 6] [some 3] _ rfl (by decide)).trans ?_; decide
      have c6 : uc [some 3, some 2, some 7, some 5, some 6, some 4, none] = 16 := by
        refine (uc_drop_last_none [some 3, some 2, some 7, some 5, some 6, some 4] _ rfl).trans ?_
        rw [uc_cons_cons_lt _ 3 2 [some 7, some 5, some 6, some 4] rfl (by omega) (by decide)]; decide
      rw [c0, c1, c2, c3, c4, c5, c6]
    have hr : [some 1, some 0] = decList 2 := rfl
    rw [hl, hr, uc_decList 2, motzkin_2]
  have b7 : uc [some 8, some 1, some 7, some 5, some 6, some 4, some 3, some 2, none, some 0] = 254 := by
    refine (uc_barrier_eval [some 8, some 1, some 7, some 5, some 6, some 4, some 3, some 2] [some 0] _ rfl (by decide)).trans ?_
    rw [uc_singleton, Nat.mul_one, uc_unfold _ (by decide)]
    have hs7 : undoSteps [some 8, some 1, some 7, some 5, some 6, some 4, some 3, some 2] =
        [[none, some 1, some 7, some 5, some 6, some 4, some 3, some 2],
         [some 1, none, some 7, some 5, some 6, some 4, some 3, some 2],
         [some 7, some 1, none, some 5, some 6, some 4, some 3, some 2],
         [some 5, some 1, some 7, none, some 6, some 4, some 3, some 2],
         [some 6, some 1, some 7, some 5, none, some 4, some 3, some 2],
         [some 4, some 1, some 7, some 5, some 6, none, some 3, some 2],
         [some 3, some 1, some 7, some 5, some 6, some 4, none, some 2],
         [some 2, some 1, some 7, some 5, some 6, some 4, some 3, none]] := rfl
    rw [hs7]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have d0 : uc [none, some 1, some 7, some 5, some 6, some 4, some 3, some 2] = 50 := by
      rw [uc_cons_none, uc_cons_min _ 1 [some 7, some 5, some 6, some 4, some 3, some 2] rfl (by decide), uc_756432]
    have d1 : uc [some 1, none, some 7, some 5, some 6, some 4, some 3, some 2] = 50 := by
      refine (uc_barrier_eval [some 1] [some 7, some 5, some 6, some 4, some 3, some 2] _ rfl (by decide)).trans ?_
      rw [uc_singleton, Nat.one_mul, uc_756432]
    have d2 : uc [some 7, some 1, none, some 5, some 6, some 4, some 3, some 2] = 40 := by
      refine (uc_barrier_eval [some 7, some 1] [some 5, some 6, some 4, some 3, some 2] _ rfl (by decide)).trans ?_
      rw [uc_pair_gt (by omega)]
      have hm : [some 5, some 6, some 4, some 3, some 2] = split2Shift 2 5 := rfl
      rw [hm, uc_split2Shift]
      have h5 := uc_split2List 5 (by omega)
      simp only [Nat.reduceSub, motzkin_5, motzkin_4, motzkin_3] at h5
      generalize uc (split2List 5) = v at h5 ⊢; omega
    have d3 : uc [some 5, some 1, some 7, none, some 6, some 4, some 3, some 2] = 18 := by
      refine (uc_barrier_eval [some 5, some 1, some 7] [some 6, some 4, some 3, some 2] _ rfl (by decide)).trans ?_; decide
    have d4 : uc [some 6, some 1, some 7, some 5, none, some 4, some 3, some 2] = 24 := by
      refine (uc_barrier_eval [some 6, some 1, some 7, some 5] [some 4, some 3, some 2] _ rfl (by decide)).trans ?_; decide
    have d5 : uc [some 4, some 1, some 7, some 5, some 6, none, some 3, some 2] = 16 := by
      refine (uc_barrier_eval [some 4, some 1, some 7, some 5, some 6] [some 3, some 2] _ rfl (by decide)).trans ?_; decide
    have d6 : uc [some 3, some 1, some 7, some 5, some 6, some 4, none, some 2] = 16 := by
      refine (uc_barrier_eval [some 3, some 1, some 7, some 5, some 6, some 4] [some 2] _ rfl (by decide)).trans ?_
      rw [uc_singleton, Nat.mul_one,
          uc_cons_cons_lt _ 3 1 [some 7, some 5, some 6, some 4] rfl (by omega) (by decide)]; decide
    have d7 : uc [some 2, some 1, some 7, some 5, some 6, some 4, some 3, none] = 40 := by
      refine (uc_drop_last_none [some 2, some 1, some 7, some 5, some 6, some 4, some 3] _ rfl).trans ?_
      rw [uc_cons_cons_lt _ 2 1 [some 7, some 5, some 6, some 4, some 3] rfl (by omega) (by decide)]
      have hm : [some 7, some 5, some 6, some 4, some 3] =
          ([some 4, some 2, some 3, some 1, some 0]).map (Option.map (· + 3)) := rfl
      rw [hm, uc_map_strictMono (· + 3) (fun _ _ h => by omega) _ _ rfl]; decide
    rw [d0, d1, d2, d3, d4, d5, d6, d7]
  have b8 : uc [some 8, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1, none] = 658 := by
    refine (uc_drop_last_none [some 8, some 0, some 7, some 5, some 6, some 4, some 3, some 2, some 1] _ rfl).trans ?_
    exact uc_tau10_left9
  rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]

/-- Direct witness refutation at `n = 10` via `tauPerm10` (`2383 < 2400`). -/
theorem tau_ten_beats_splitRightTwo_ten :
    mvpFibreCard 10 (splitRightTwoPerm 10 (by omega)) < mvpFibreCard 10 tauPerm10 := by
  rw [splitRightTwo_ten_eq, tau_ten_eq]; omega

end MvpLargestFibre
