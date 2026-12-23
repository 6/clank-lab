import DW.Defs

/-! # Path lists: endpoints, visited points, and their number `W` -/

namespace DW.Lgv

/-- One step. -/
def go (p : ℤ × ℤ) : Step → ℤ × ℤ
  | .up => (p.1 + 1, p.2 + 1)
  | .down => (p.1 + 1, p.2 - 1)
  | .flat => (p.1 + 2, p.2)

/-- The endpoint. -/
def fin (p : ℤ × ℤ) (s : List Step) : ℤ × ℤ := s.foldl go p

@[simp] theorem fin_nil (p : ℤ × ℤ) : fin p [] = p := rfl
@[simp] theorem fin_cons (p : ℤ × ℤ) (c : Step) (s : List Step) :
    fin p (c :: s) = fin (go p c) s := rfl
theorem fin_append (p : ℤ × ℤ) (a b : List Step) : fin p (a ++ b) = fin (fin p a) b :=
  List.foldl_append

@[simp] theorem visits_nil (p : ℤ × ℤ) : visits p [] = [p] := rfl
@[simp] theorem visits_cons (p : ℤ × ℤ) (c : Step) (s : List Step) :
    visits p (c :: s) = p :: visits (go p c) s := by cases c <;> rfl

theorem start_mem (p : ℤ × ℤ) (s : List Step) : p ∈ visits p s := by cases s <;> simp

theorem getLast_visits (p : ℤ × ℤ) (s : List Step) : (visits p s).getLast? = some (fin p s) := by
  induction s generalizing p with
  | nil => rfl
  | cons c s ih =>
    rw [visits_cons, fin_cons, ← ih]
    have : visits (go p c) s ≠ [] := List.ne_nil_of_mem (start_mem _ s)
    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil this]; rfl

theorem isPath_iff {M : ℤ} {p q : ℤ × ℤ} {s : List Step} :
    IsPath M p q s ↔ fin p s = q ∧ ∀ z ∈ visits p s, 0 ≤ z.2 ∧ z.2 < M := by
  rw [IsPath, getLast_visits, Option.some_inj]

theorem fin_mem (p : ℤ × ℤ) (s : List Step) : fin p s ∈ visits p s :=
  List.mem_of_getLast? (getLast_visits p s)

theorem mem_append {p z : ℤ × ℤ} {a b : List Step} :
    z ∈ visits p (a ++ b) ↔ z ∈ visits p a ∨ z ∈ visits (fin p a) b := by
  induction a generalizing p with
  | nil =>
    simp only [List.nil_append, visits_nil, List.mem_singleton, fin_nil]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ start_mem _ _) id⟩
  | cons c a ih => simp only [List.cons_append, visits_cons, List.mem_cons, ih, fin_cons, or_assoc]

/-- A visited point is the start or strictly to its right, and steps have slope at most one. -/
theorem from_start {p z : ℤ × ℤ} {s : List Step} (h : z ∈ visits p s) :
    (z = p ∨ p.1 < z.1) ∧ z.2 - p.2 ≤ z.1 - p.1 := by
  induction s generalizing p with
  | nil => simp at h; subst h; simp
  | cons c s ih =>
    rw [visits_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := ih h
      have h1' : (go p c).1 ≤ z.1 := by rcases h1 with rfl | h1 <;> omega
      cases c <;> simp only [go] at h1' h2 <;> exact ⟨Or.inr (by omega), by omega⟩

/-- The same seen from the endpoint. -/
theorem to_end {p z : ℤ × ℤ} {s : List Step} (h : z ∈ visits p s) :
    (z = fin p s ∨ z.1 < (fin p s).1) ∧ (fin p s).2 - z.2 ≤ (fin p s).1 - z.1 := by
  induction s generalizing p with
  | nil => simp at h; subst h; simp
  | cons c s ih =>
    rw [visits_cons, List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨h1, h2⟩ := from_start (fin_mem (go z c) s)
      rw [fin_cons]
      have h1' : (go z c).1 ≤ (fin (go z c) s).1 := h1.elim (fun h => by rw [h]) le_of_lt
      generalize fin (go z c) s = w at *
      cases c <;> simp only [go] at h1' h2 <;> exact ⟨Or.inr (by omega), by omega⟩
    · exact ih h

/-! ## Counting -/

/-- Add a last step. -/
def snoc (c : Step) (T : Finset (List Step)) : Finset (List Step) := T.image (· ++ [c])

theorem card_snoc (c : Step) (T : Finset (List Step)) : (snoc c T).card = T.card :=
  Finset.card_image_of_injective _ fun _ _ h => List.append_cancel_right h

@[simp] theorem mem_snoc {c c' : Step} {T : Finset (List Step)} {s : List Step} :
    s ++ [c] ∈ snoc c' T ↔ c = c' ∧ s ∈ T := by
  simp only [snoc, Finset.mem_image, List.append_singleton_inj]
  constructor
  · rintro ⟨a, h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨s, h, rfl, rfl⟩

@[simp] theorem nil_snoc {c : Step} {T : Finset (List Step)} : [] ∉ snoc c T := by simp [snoc]

theorem disj_snoc {c c' : Step} (h : c ≠ c') (T T' : Finset (List Step)) :
    Disjoint (snoc c T) (snoc c' T') := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hs
  exact h (mem_snoc.1 hs').1

/-- The path lists from `(0, a)` to `(x, y)` below `M`. -/
def paths (M a : ℤ) : ℕ → ℤ → Finset (List Step)
  | 0, y => if y = a then {[]} else ∅
  | 1, y => if y < M then snoc .up (paths M a 0 (y - 1)) ∪ snoc .down (paths M a 0 (y + 1)) else ∅
  | x + 2, y => if y < M then snoc .up (paths M a (x + 1) (y - 1)) ∪
      snoc .down (paths M a (x + 1) (y + 1)) ∪ snoc .flat (paths M a x y) else ∅

theorem card_paths (M a : ℤ) (x : ℕ) (y : ℤ) : ((paths M a x y).card : ℤ) = W M a x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | _ x ih =>
  match x, ih with
  | 0, _ => simp only [paths, W]; split_ifs <;> rfl
  | 1, ih =>
    rw [paths, W]
    split_ifs
    · rw [Finset.card_union_of_disjoint (disj_snoc (by decide) _ _), card_snoc, card_snoc,
        Nat.cast_add, ih 0 (by omega), ih 0 (by omega)]
    · rfl
  | x + 2, ih =>
    rw [paths, W]
    split_ifs
    · rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (disj_snoc (by decide) _ _),
        card_snoc, card_snoc, card_snoc, Nat.cast_add, Nat.cast_add, ih _ (by omega),
        ih _ (by omega), ih _ (by omega)]
      exact Finset.disjoint_union_left.2 ⟨disj_snoc (by decide) _ _, disj_snoc (by decide) _ _⟩
    · rfl

theorem mem_paths {M a : ℤ} (ha : a < M) (x : ℕ) (y : ℤ) (s : List Step) :
    s ∈ paths M a x y ↔ fin (0, a) s = ((x : ℤ), y) ∧ ∀ z ∈ visits (0, a) s, z.2 < M := by
  induction x using Nat.strong_induction_on generalizing y s with
  | _ x ih =>
  rcases List.eq_nil_or_concat s with rfl | ⟨s, c, rfl⟩
  · match x with
    | 0 => simp only [paths]; split_ifs with h; exacts [by simp [ha, h], by simp [Ne.symm h]]
    | 1 => simp only [paths]; split_ifs <;> simp
    | x + 2 => simp only [paths]; split_ifs <;> simp <;> omega
  · rw [List.concat_eq_append]
    have hr : (fin (0, a) (s ++ [c]) = ((x : ℤ), y) ∧ ∀ z ∈ visits (0, a) (s ++ [c]), z.2 < M) ↔
        go (fin (0, a) s) c = ((x : ℤ), y) ∧ y < M ∧ ∀ z ∈ visits (0, a) s, z.2 < M := by
      rw [fin_append]
      simp only [mem_append, visits_cons, visits_nil, fin_cons, fin_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, by have := h' _ (Or.inr (Or.inr rfl)); rwa [h] at this,
          fun z hz => h' z (Or.inl hz)⟩
      · rintro ⟨h, h1, h2⟩
        refine ⟨h, ?_⟩
        rintro z (hz | rfl | rfl)
        · exact h2 z hz
        · exact h2 _ (fin_mem _ _)
        · rw [h]; exact h1
    have h0 : 0 ≤ (fin (0, a) s).1 := by
      rcases (from_start (fin_mem (0, a) s)).1 with h | h
      · rw [h]
      · exact h.le
    rw [hr]
    generalize hq : fin (0, a) s = q at *
    obtain ⟨q1, q2⟩ := q
    match x, ih with
    | 0, _ =>
      have : s ++ [c] ∉ paths M a 0 y := by simp only [paths]; split_ifs <;> simp
      simp only [this, false_iff]
      rintro ⟨h, -⟩
      cases c <;> simp [go] at h h0 <;> omega
    | 1, ih =>
      rw [paths]
      split_ifs with hy
      · rw [Finset.mem_union, mem_snoc, mem_snoc, ih 0 (by omega), ih 0 (by omega), hq]
        cases c <;> simp [go, hy] at h0 ⊢ <;> intros <;> omega
      · simp [hy]
    | x + 2, ih =>
      rw [paths]
      split_ifs with hy
      · rw [Finset.mem_union, Finset.mem_union, mem_snoc, mem_snoc, mem_snoc, ih _ (by omega),
          ih _ (by omega), ih _ (by omega), hq]
        cases c <;> simp [go, hy] at h0 ⊢ <;> intros <;> omega
      · simp [hy]

/-- Paths to the diagonal never go below zero, so `paths` lists exactly the paths of the
definition. -/
theorem mem_paths_iff {M : ℤ} {i l : ℕ} (hi : 2 * (i : ℤ) < M) (s : List Step) :
    s ∈ paths M (2 * i) l l ↔ IsPath M (0, 2 * i) (l, l) s := by
  rw [mem_paths hi, isPath_iff]
  refine and_congr_right fun h => forall₂_congr fun z hz => (and_iff_right ?_).symm
  have h1 := (to_end hz).2
  have h2 := (from_start hz).1
  rw [h] at h1
  have : 0 ≤ z.1 := by
    rcases h2 with h2 | h2
    · rw [h2]
    · exact h2.le
  simp only at h1; omega

/-! ## Crossing -/

theorem cross_aux (N : ℕ) : ∀ (s s' : List Step) (p q : ℤ × ℤ) (e e' : ℤ),
    s.length + s'.length ≤ N → fin p s = (e, e) → fin q s' = (e', e') → e' < e →
    (2 : ℤ) ∣ p.1 + p.2 + q.1 + q.2 → p.2 < q.2 → p.1 ≤ q.1 + 2 → q.1 ≤ p.1 + 2 →
    ∃ z, z ∈ visits p s ∧ z ∈ visits q s' := by
  induction N with
  | zero =>
    intro s s' p q e e' hN h h' he _ hy _ _
    obtain rfl : s = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : s' = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [fin_nil] at h h'
    subst h h'
    simp only at hy; omega
  | succ N ih =>
    intro s s' p q e e' hN h h' he hd hy h1 h2
    have a1 := from_start (fin_mem p s)
    have a2 := from_start (fin_mem q s')
    have a1' : p.1 ≤ e := by rcases a1.1 with g | g <;> rw [h] at g <;> [rw [← g]; exact g.le]
    have a2' : q.1 ≤ e' := by rcases a2.1 with g | g <;> rw [h'] at g <;> [rw [← g]; exact g.le]
    have b1 := a1.2
    rw [h] at b1
    simp only at b1
    by_cases hq : q.1 ≤ p.1
    · cases s' with
      | nil => simp only [fin_nil] at h'; subst h'; simp only at hq hy; omega
      | cons c s' =>
        by_cases hc : p = go q c
        · exact ⟨p, start_mem _ _, by rw [visits_cons, hc]; exact List.mem_cons_of_mem _ (start_mem _ _)⟩
        · have hc' : ¬ (p.1 = (go q c).1 ∧ p.2 = (go q c).2) := fun g => hc (Prod.ext g.1 g.2)
          obtain ⟨z, hz, hz'⟩ := ih s s' p (go q c) e e' (by simp at hN; omega) h h' he
            (by cases c <;> simp only [go] <;> omega) (by cases c <;> simp only [go] at hc' ⊢ <;> omega)
            (by cases c <;> simp only [go] <;> omega) (by cases c <;> simp only [go] <;> omega)
          exact ⟨z, hz, by rw [visits_cons]; exact List.mem_cons_of_mem _ hz'⟩
    · cases s with
      | nil => simp only [fin_nil] at h; subst h; simp only at hq; omega
      | cons c s =>
        by_cases hc : q = go p c
        · exact ⟨q, by rw [visits_cons, hc]; exact List.mem_cons_of_mem _ (start_mem _ _), start_mem _ _⟩
        · have hc' : ¬ (q.1 = (go p c).1 ∧ q.2 = (go p c).2) := fun g => hc (Prod.ext g.1 g.2)
          obtain ⟨z, hz, hz'⟩ := ih s s' (go p c) q e e' (by simp at hN; omega) h h' he
            (by cases c <;> simp only [go] <;> omega) (by cases c <;> simp only [go] at hc' ⊢ <;> omega)
            (by cases c <;> simp only [go] <;> omega) (by cases c <;> simp only [go] <;> omega)
          exact ⟨z, by rw [visits_cons]; exact List.mem_cons_of_mem _ hz, hz'⟩

end DW.Lgv
