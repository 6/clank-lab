import PCD.Count

/-!
# A faster pattern count

Three weights are counted in one pass, and the last vertex is counted by formula.
-/

namespace PCD

open Finset

abbrev T3 := ℕ × ℕ × ℕ

def tadd : T3 → T3 → T3 := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def tmul (n : ℕ) : T3 → T3 := fun a => (n * a.1, n * a.2.1, n * a.2.2)

def laddT : List T3 → List T3 → List T3
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => tadd a b :: laddT as bs

def lsumT (ok : ℕ → Bool) (f : ℕ → List T3) : ℕ → List T3
  | 0 => []
  | k + 1 => if ok k then laddT (f k) (lsumT ok f k) else lsumT ok f k

def lcount (ok : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ok k then lcount ok k + 1 else lcount ok k

/-- As `cnt`, for three weights at once; `w` looks at the list without the last vertex. -/
def cntT (w : List ℕ → T3) : List (List ℕ) → List ℕ → ℕ → List T3
  | [], _, _ => []
  | nb :: r, idx, k =>
    match r with
    | [] =>
      let v := w idx
      [tmul (lcount (fun j => nb.all fun i => idx.getD i 0 != j) k) v, v]
    | _ :: _ =>
      laddT ((0, 0, 0) :: cntT w r (k :: idx) (k + 1))
        (lsumT (fun j => nb.all fun i => idx.getD i 0 != j) (fun j => cntT w r (j :: idx) k) k)

/-- The three coordinates. -/
def pr : Fin 3 → T3 → ℕ
  | 0, a => a.1
  | 1, a => a.2.1
  | 2, a => a.2.2

lemma pr_tadd (i : Fin 3) (a b : T3) : pr i (tadd a b) = pr i a + pr i b := by
  fin_cases i <;> rfl

lemma pr_tmul (i : Fin 3) (n : ℕ) (a : T3) : pr i (tmul n a) = n * pr i a := by
  fin_cases i <;> rfl

lemma map_laddT (i : Fin 3) (a b : List T3) :
    (laddT a b).map (pr i) = ladd (a.map (pr i)) (b.map (pr i)) := by
  induction a generalizing b with
  | nil => simp [laddT, ladd]
  | cons a as ih =>
    cases b with
    | nil => simp [laddT, ladd]
    | cons b bs => simp [laddT, ladd, pr_tadd, ih]

lemma ev_lsumT (i : Fin 3) (q : ℤ) (m : ℕ) (ok : ℕ → Bool) (f : ℕ → List T3) (k : ℕ) :
    ev q m ((lsumT ok f k).map (pr i))
      = ∑ j ∈ range k, if ok j then ev q m ((f j).map (pr i)) else 0 := by
  induction k with
  | zero => simp [lsumT, ev]
  | succ k ih =>
    rw [sum_range_succ, lsumT]
    split_ifs with h
    · rw [map_laddT, ev_ladd, ih]; ring
    · rw [ih]; ring

lemma lcount_eq (ok : ℕ → Bool) (k : ℕ) (a : ℤ) :
    (∑ j ∈ range k, if ok j then a else 0) = lcount ok k * a := by
  induction k with
  | zero => simp [lcount]
  | succ k ih =>
    rw [sum_range_succ, ih, lcount]
    split_ifs <;> push_cast <;> ring

theorem ev_cntT (i : Fin 3) (w : List ℕ → T3) (w' : List ℕ → Bool)
    (hw : ∀ j idx, (if w' (j :: idx) then 1 else 0) = pr i (w idx))
    (q : ℤ) (steps : List (List ℕ)) (hs : steps ≠ []) (idx : List ℕ) (k : ℕ) :
    ev q k ((cntT w steps idx k).map (pr i)) = ev q k (cnt w' steps idx k) := by
  induction steps generalizing idx k with
  | nil => exact absurd rfl hs
  | cons nb r ih =>
    have hone : ∀ j m, ev q m (cnt w' [] (j :: idx) k) = (pr i (w idx) : ℤ) := by
      intro j m
      rw [cnt, ← hw j idx]
      split_ifs <;> simp [ev]
    cases r with
    | nil =>
      rw [cntT, cnt, ev_ladd, ev_lsum]
      simp only [hone, lcount_eq, List.map_cons, List.map_nil, pr_tmul, ev]
      have : ev q (k + 1) (cnt w' [] (k :: idx) (k + 1)) = (pr i (w idx) : ℤ) := by
        rw [cnt, ← hw k idx]
        split_ifs <;> simp [ev]
      rw [this]; push_cast; ring
    | cons nb' r' =>
      rw [cntT, cnt, map_laddT, ev_ladd, ev_ladd, ev_lsum, ev_lsumT]
      simp only [List.map_cons, ev]
      rw [ih (by simp)]
      have h0 : pr i (0, 0, 0) = 0 := by fin_cases i <;> rfl
      rw [h0]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [ih (by simp)]

end PCD
