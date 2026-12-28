import Reduction
import Curl

/-!
# A deterministic swap budget

Each step charges its own price after the increment. All lists in a
comparison use the same increment. IDs can distinguish visits to one site.
-/

namespace Traffic.SwapScore
noncomputable section
open Curl

variable {m : ℕ}

/-- Profile after the entire list of steps. -/
def finish (τ : ℝ) : Profile m → List (Fin m) → Profile m
  | p, [] => p
  | p, i :: L => finish τ (p + bump i τ) L

/-- Sum of post-step prices, each weighted by the step size. -/
def score (Y : Prices m) (τ : ℝ) : Profile m → List (Fin m) → ℝ
  | _, [] => 0
  | p, i :: L => τ * Y.price (p + bump i τ) i + score Y τ (p + bump i τ) L

/-- Every visited profile, including the empty prefix, is on the grid. -/
def Legal (g : Grid) (τ : ℝ) : Profile g.m → List (Fin g.m) → Prop
  | p, [] => g.has p
  | p, i :: L => g.has p ∧ Legal g τ (p + bump i τ) L

theorem finish_append (τ : ℝ) (p : Profile m) (L R : List (Fin m)) :
    finish τ p (L ++ R) = finish τ (finish τ p L) R := by
  induction L generalizing p with
  | nil => rfl
  | cons i L ih => exact ih _

theorem score_append (Y : Prices m) (τ : ℝ) (p : Profile m) (L R : List (Fin m)) :
    score Y τ p (L ++ R) = score Y τ p L + score Y τ (finish τ p L) R := by
  induction L generalizing p with
  | nil => simp [score, finish]
  | cons i L ih => rw [List.cons_append, score, ih, score, finish, add_assoc]

variable {g : Grid} {Y : Prices g.m} {τ : ℝ} {p : Profile g.m}
  {i j : Fin g.m} {L R : List (Fin g.m)}

theorem Legal.start (h : Legal g τ p L) : g.has p := by
  cases L with
  | nil => exact h
  | cons => exact h.1

theorem legal_append : Legal g τ p (L ++ R) ↔
    Legal g τ p L ∧ Legal g τ (finish τ p L) R := by
  induction L generalizing p with
  | nil => exact ⟨fun h => ⟨Legal.start h, h⟩, And.right⟩
  | cons a L ih => rw [List.cons_append, Legal, ih, Legal, finish, and_assoc]

theorem legal_iff_prefix : Legal g τ p L ↔
    ∀ U V, L = U ++ V → g.has (finish τ p U) := by
  constructor
  · rintro h U V rfl
    exact (legal_append.mp h).2.start
  · induction L generalizing p with
    | nil => exact fun h => h [] [] rfl
    | cons i L ih =>
      intro h
      exact ⟨h [] (i :: L) rfl, ih fun U V he => h (i :: U) V (congrArg (i :: ·) he)⟩

/-- The exact gain is independent of the suffix and of all prefix payments. -/
theorem gain_eq (Z : Prices m) (t : ℝ) (x : Profile m) (U V : List (Fin m)) (a b : Fin m) :
    score Z t x (U ++ a :: b :: V) - score Z t x (U ++ b :: a :: V) =
      t * D Z (finish t x U) a b t + t * (-D Z (finish t x U) b a t) := by
  rw [score_append, score_append Z t x U (b :: a :: V)]
  simp only [score, D, delta, add_right_comm (finish t x U) (bump a t) (bump b t)]
  ring

/-- One inversion correction pays for both signed price changes.
The starting profile of the pair is the endpoint of the prefix L. -/
theorem swap_budget (ht : Tests g Y) (hτ : 0 < τ) (hij : i < j)
    (h : Legal g τ p (L ++ j :: i :: R)) :
    Legal g τ p (L ++ i :: j :: R) ∧
    finish τ p (L ++ i :: j :: R) = finish τ p (L ++ j :: i :: R) ∧
    score Y τ p (L ++ j :: i :: R) ≤ score Y τ p (L ++ i :: j :: R) ∧
    τ * D Y (finish τ p L) i j τ ≤
      score Y τ p (L ++ i :: j :: R) - score Y τ p (L ++ j :: i :: R) ∧
    τ * (-D Y (finish τ p L) j i τ) ≤
      score Y τ p (L ++ i :: j :: R) - score Y τ p (L ++ j :: i :: R) := by
  obtain ⟨hL, hp, hj, hR⟩ := legal_append.mp h
  let q := finish τ p L
  have hc : q + bump i τ + bump j τ = q + bump j τ + bump i τ := add_right_comm _ _ _
  have hji : g.has (q + bump j τ + bump i τ) := Legal.start hR
  have hi : g.has (q + bump i τ) := by
    intro a
    by_cases ha : a = i
    · subst a
      simpa [bump, hij.ne] using hji i
    · simpa [bump, ha] using hp a
  have h₁ : 0 ≤ τ * D Y q i j τ :=
    mul_nonneg hτ.le (sub_nonneg.mpr (forward_tie ht hj hji hτ.le hij))
  have h₂ : 0 ≤ τ * (-D Y q j i τ) :=
    mul_nonneg hτ.le (neg_nonneg.mpr
      (sub_nonpos.mpr (reverse_tie ht hi (hc.symm ▸ hji) hτ.le hij)))
  refine ⟨legal_append.mpr ⟨hL, hp, hi, ?_⟩, ?_, ?_⟩
  · change Legal g τ (q + bump i τ + bump j τ) R
    rw [hc]
    exact hR
  · rw [finish_append, finish_append τ p L (j :: i :: R)]
    change finish τ (q + bump i τ + bump j τ) R = finish τ (q + bump j τ + bump i τ) R
    rw [hc]
  · rw [← sub_nonneg, gain_eq]
    exact ⟨add_nonneg h₁ h₂, le_add_of_nonneg_right h₂, le_add_of_nonneg_left h₁⟩

/-- A single correction, with arbitrary contexts. -/
inductive Correction : List (Fin m) → List (Fin m) → Prop where
  | swap (U V : List (Fin m)) {a b : Fin m} (hab : a < b) :
      Correction (U ++ b :: a :: V) (U ++ a :: b :: V)

/-- A finite sequence of corrections, including an empty sequence. -/
abbrev Sorts := Relation.ReflTransGen (@Correction m)

theorem Sorts.budget (ht : Tests g Y) (hτ : 0 < τ)
    (s : Sorts L R) (h : Legal g τ p L) :
    Legal g τ p R ∧ finish τ p R = finish τ p L ∧ score Y τ p L ≤ score Y τ p R := by
  induction s with
  | refl => exact ⟨h, rfl, le_rfl⟩
  | tail _ step ih =>
    cases step with
    | swap U V hab =>
      obtain ⟨h', he, hs, _⟩ := swap_budget ht hτ hab ih.1
      exact ⟨h', he.trans ih.2.1, ih.2.2.trans hs⟩

theorem Sorts.cons (a : Fin m) {U V : List (Fin m)} (s : Sorts U V) :
    Sorts (a :: U) (a :: V) := by
  induction s with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | swap X Z hab => exact ih.tail (.swap (a :: X) Z hab)

/-- Move a step left past exactly the given block. -/
theorem move_left (a : Fin m) (U V : List (Fin m)) (h : ∀ b ∈ U, a < b) :
    Sorts (U ++ a :: V) (a :: (U ++ V)) := by
  induction U with
  | nil => exact .refl
  | cons b U ih =>
    have hs := Sorts.cons b (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact hs.tail (.swap [] (U ++ V) (h b List.mem_cons_self))

variable {α : Type*}

/-- A reversal is witnessed by two opposite two-element sublists.
Use distinct IDs for repeated visits to the same site. -/
theorem sorts_map (site : α → Fin m) {xs ys : List α} (hp : xs.Perm ys)
    (hrev : ∀ x y, [x, y].Sublist xs → [y, x].Sublist ys → site y < site x) :
    Sorts (xs.map site) (ys.map site) := by
  induction ys generalizing xs with
  | nil =>
    rw [hp.eq_nil]
  | cons a ys ih =>
    obtain ⟨U, V, rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr List.mem_cons_self)
    have hp' : (U ++ V).Perm ys := (List.perm_middle.symm.trans hp).cons_inv
    have hc : ∀ b ∈ U.map site, site a < b := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have hxy : [x, a].Sublist (U ++ a :: V) :=
        (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr List.mem_cons_self)
      have hyx : [a, x].Sublist (a :: ys) :=
        (List.singleton_sublist.mpr (hp'.mem_iff.mp (List.mem_append_left V hx))).cons_cons a
      exact hrev _ _ hxy hyx
    have hsub : (U ++ V).Sublist (U ++ a :: V) := (List.sublist_cons_self a V).append_left U
    have hs := ih hp' fun x y hxy hyx => hrev x y (hxy.trans hsub) (hyx.cons a)
    rw [List.map_append] at hs
    rw [List.map_append, List.map_cons, List.map_cons]
    exact (move_left _ _ _ hc).trans (Sorts.cons _ hs)

/-- A key comparator may include tie breaking. On each already ordered
pair in the input it must exclude the reverse order. -/
theorem sorts_of_key {β : Type*} (site : α → Fin m) (key : α → β)
    (before : β → β → Prop) {xs ys : List α} (hp : xs.Perm ys)
    (hkeep : xs.Pairwise (fun x y => site x ≤ site y → ¬ before (key y) (key x)))
    (hsorted : ys.Pairwise (fun x y => before (key x) (key y))) :
    Sorts (xs.map site) (ys.map site) := by
  apply sorts_map site hp
  intro x y hxy hyx
  have h₁ := (List.pairwise_cons.mp (hkeep.sublist hxy)).1 y List.mem_cons_self
  have h₂ := (List.pairwise_cons.mp (hsorted.sublist hyx)).1 x List.mem_cons_self
  exact lt_of_not_ge fun hle => h₁ hle h₂

end
end Traffic.SwapScore

#print axioms Traffic.SwapScore.gain_eq
#print axioms Traffic.SwapScore.swap_budget
#print axioms Traffic.SwapScore.Sorts.budget
#print axioms Traffic.SwapScore.sorts_map
#print axioms Traffic.SwapScore.sorts_of_key
#print axioms Traffic.SwapScore.legal_iff_prefix
