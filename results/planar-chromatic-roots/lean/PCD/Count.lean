import Mathlib

/-!
# Counting colourings by patterns

Vertices are coloured one after another. `S` is the plain sum over colours; `cnt` counts colour
patterns; `S_eq_ev` says that the sum is the pattern count weighted by falling factorials.
-/

namespace PCD

open Finset

/-- Coefficientwise sum of two lists. -/
def ladd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: ladd as bs

/-- Sum of `f j` over `j < k` with `ok j`, as lists. -/
def lsum (ok : ℕ → Bool) (f : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => if ok k then ladd (f k) (lsum ok f k) else lsum ok f k

/-- Pattern count. `idx` lists the classes of the vertices coloured so far, latest first; `k` is
the number of classes used; each step lists the earlier neighbours of the next vertex, as positions
in `idx`. Entry `t` of the result counts the patterns that use `t` further classes. -/
def cnt (w : List ℕ → Bool) : List (List ℕ) → List ℕ → ℕ → List ℕ
  | [], idx, _ => if w idx then [1] else []
  | nb :: r, idx, k =>
    ladd (0 :: cnt w r (k :: idx) (k + 1))
      (lsum (fun j => nb.all fun i => idx.getD i 0 != j) (fun j => cnt w r (j :: idx) k) k)

/-- Value of a pattern count when `k` of `q` colours are used already. -/
def ev (q : ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | k, a :: v => a + (q - k) * ev q (k + 1) v

lemma ev_ladd (q : ℤ) (k : ℕ) (a b : List ℕ) : ev q k (ladd a b) = ev q k a + ev q k b := by
  induction a generalizing b k with
  | nil => simp [ladd, ev]
  | cons a as ih =>
    cases b with
    | nil => simp [ladd, ev]
    | cons b bs => simp only [ladd, ev, ih]; push_cast; ring

lemma ev_lsum (q : ℤ) (m : ℕ) (ok : ℕ → Bool) (f : ℕ → List ℕ) (k : ℕ) :
    ev q m (lsum ok f k) = ∑ j ∈ range k, if ok j then ev q m (f j) else 0 := by
  induction k with
  | zero => simp [lsum, ev]
  | succ k ih =>
    rw [sum_range_succ, lsum]
    split_ifs with h
    · rw [ev_ladd, ih]; ring
    · rw [ih]; ring

/-- Plain sum over the colours of the remaining vertices; `L` lists the colours so far, latest
first. -/
def S {q : ℕ} (g : List (Fin q) → ℤ) : List (List ℕ) → List (Fin q) → ℤ
  | [], L => g L
  | nb :: r, L => ∑ c : Fin q, if ∀ i ∈ nb, L[i]? ≠ some c then S g r (c :: L) else 0

/-- **Pattern lemma.** -/
theorem S_eq_ev {q : ℕ} (g : List (Fin q) → ℤ) (w : List ℕ → Bool)
    (hg : ∀ (D : ℕ → Fin q) (idx : List ℕ) (k : ℕ), Set.InjOn D {i | i < k} → (∀ i ∈ idx, i < k) →
      g (idx.map D) = if w idx then 1 else 0)
    (steps : List (List ℕ)) (idx : List ℕ) (k : ℕ) (D : ℕ → Fin q)
    (hD : Set.InjOn D {i | i < k}) (hidx : ∀ i ∈ idx, i < k)
    (hst : ∀ t nb, steps[t]? = some nb → ∀ i ∈ nb, i < idx.length + t) :
    S g steps (idx.map D) = ev q k (cnt w steps idx k) := by
  induction steps generalizing idx k D with
  | nil =>
    rw [S, cnt, hg D idx k hD hidx]
    split_ifs <;> simp [ev]
  | cons nb r ih =>
    have hnb : ∀ i ∈ nb, i < idx.length := by simpa using hst 0 nb (by simp)
    have hst' : ∀ j : ℕ, ∀ t nb', r[t]? = some nb' → ∀ i ∈ nb', i < (j :: idx).length + t := by
      intro j t nb' h i hi
      have := hst (t + 1) nb' (by simpa using h) i hi
      simp only [List.length_cons]; omega
    have hget : ∀ i ∈ nb, (idx.map D)[i]? = some (D (idx.getD i 0)) := by
      intro i hi
      have := hnb i hi
      simp [List.getElem?_map, List.getElem?_eq_getElem this, List.getD_eq_getElem?_getD]
    have hmem : ∀ i ∈ nb, idx.getD i 0 < k := by
      intro i hi
      have := hnb i hi
      have h2 : idx.getD i 0 = idx[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      rw [h2]; exact hidx _ (List.getElem_mem _)
    rw [S, cnt, ev_ladd, ev_lsum]
    set F : Fin q → ℤ := fun c =>
      if ∀ i ∈ nb, (idx.map D)[i]? ≠ some c then S g r (c :: idx.map D) else 0 with hF
    set A : Finset (Fin q) := (range k).image D with hA
    have hinj : Set.InjOn D (range k : Set ℕ) := by
      intro a ha b hb h
      exact hD (by simpa using ha) (by simpa using hb) h
    have hAcard : A.card = k := by rw [hA, card_image_of_injOn hinj, card_range]
    have h1 : ∑ c ∈ A, F c = ∑ j ∈ range k,
        if (nb.all fun i => idx.getD i 0 != j) then ev q k (cnt w r (j :: idx) k) else 0 := by
      rw [hA, sum_image hinj]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < k := by simpa using hj
      have hiff : (∀ i ∈ nb, (idx.map D)[i]? ≠ some (D j)) ↔
          (nb.all fun i => idx.getD i 0 != j) = true := by
        rw [List.all_eq_true]
        refine forall₂_congr fun i hi => ?_
        rw [hget i hi]
        simp only [ne_eq, Option.some.injEq, bne_iff_ne]
        refine not_congr ⟨fun h => hD (hmem i hi) hj' h, fun h => by rw [h]⟩
      simp only [hF, hiff]
      split_ifs with h
      · have := ih (j :: idx) k D hD (by simpa [hj'] using hidx) (hst' j)
        simpa using this
      · rfl
    have h2 : ∑ c ∈ Aᶜ, F c = (q - k : ℤ) * ev q (k + 1) (cnt w r (k :: idx) (k + 1)) := by
      have hconst : ∀ c ∈ Aᶜ, F c = ev q (k + 1) (cnt w r (k :: idx) (k + 1)) := by
        intro c hc
        have hc' : ∀ j < k, D j ≠ c := by
          intro j hj h
          rw [mem_compl, hA, mem_image] at hc
          exact hc ⟨j, by simpa using hj, h⟩
        have hall : ∀ i ∈ nb, (idx.map D)[i]? ≠ some c := by
          intro i hi
          rw [hget i hi]
          simpa using hc' _ (hmem i hi)
        simp only [hF, ite_eq_left hall]
        set D' := Function.update D k c with hD'
        have hlt : ∀ j < k, D' j = D j := fun j hj => Function.update_of_ne hj.ne _ _
        have hmap : idx.map D = idx.map D' :=
          List.map_congr_left fun i hi => (hlt i (hidx i hi)).symm
        have hk : c = D' k := by simp [hD']
        have hinj' : Set.InjOn D' {i | i < k + 1} := by
          intro a ha b hb hab
          have ha' : a < k + 1 := ha
          have hb' : b < k + 1 := hb
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with ha | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with hb | rfl
          · rw [hlt a ha, hlt b hb] at hab; exact hD ha hb hab
          · rw [hlt a ha, ← hk] at hab; exact absurd hab (hc' a ha)
          · rw [hlt b hb, ← hk] at hab; exact absurd hab.symm (hc' b hb)
          · rfl
        have := ih (k :: idx) (k + 1) D' hinj'
          (by
            intro i hi
            rcases List.mem_cons.1 hi with rfl | hi
            · omega
            · have := hidx i hi; omega) (hst' k)
        rw [List.map_cons, ← hk, ← hmap] at this
        exact this
      rw [sum_congr rfl hconst, sum_const, card_compl, hAcard, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub]
      rw [← hAcard]; simpa using card_le_univ A
    have h3 : ∑ c : Fin q, F c = ∑ c ∈ A, F c + ∑ c ∈ Aᶜ, F c := (sum_add_sum_compl A F).symm
    rw [h3, h1, h2, ev]
    push_cast
    ring

/-- `S` as a sum over functions. -/
def chk {q : ℕ} : List (List ℕ) → List (Fin q) → List (Fin q) → Prop
  | [], _, _ => True
  | _ :: _, _, [] => False
  | nb :: r, L, c :: cs => (∀ i ∈ nb, L[i]? ≠ some c) ∧ chk r (c :: L) cs

open Classical in
theorem S_eq_sum {q : ℕ} (g : List (Fin q) → ℤ) (steps : List (List ℕ)) (L : List (Fin q)) :
    S g steps L = ∑ κ : Fin steps.length → Fin q,
      if chk steps L (List.ofFn κ) then g ((List.ofFn κ).reverse ++ L) else 0 := by
  induction steps generalizing L with
  | nil => simp [S, chk]
  | cons nb r ih =>
    rw [S]
    have e := (Fin.consEquiv fun _ : Fin (r.length + 1) => Fin q).sum_comp
      (fun κ : Fin (r.length + 1) → Fin q =>
        if chk (nb :: r) L (List.ofFn κ) then g ((List.ofFn κ).reverse ++ L) else 0)
    simp only [List.length_cons]
    rw [← e, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    have h1 : ∀ κ : Fin r.length → Fin q,
        List.ofFn ((Fin.consEquiv fun _ : Fin (r.length + 1) => Fin q) (c, κ))
          = c :: List.ofFn κ := by
      intro κ; rw [List.ofFn_succ]; simp [Fin.consEquiv]
    simp only [h1, chk]
    by_cases h : ∀ i ∈ nb, L[i]? ≠ some c
    · rw [ite_eq_left h, ih]
      refine sum_congr rfl fun κ _ => ?_
      have h2 : ((∀ i ∈ nb, L[i]? ≠ some c) ∧ chk r (c :: L) (List.ofFn κ)) ↔
          chk r (c :: L) (List.ofFn κ) := and_iff_right h
      simp only [h2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [ite_eq_right h]; symm
      refine sum_eq_zero fun κ _ => ?_
      rw [ite_eq_right]; exact fun hh => h hh.1

end PCD
