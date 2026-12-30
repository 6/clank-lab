import Griggs.Defs

/-!
# Network Flow Foundations in Pure Lean 4

Proves from first principles (zero external axioms):
1. **Integral Max-Flow Min-Cut Theorem** on finite directed networks `(Fin N, s, t, cap)`
   via augmenting paths.
2. **Hoffman's Circulation Integrality Theorem** on rational/scaled-integer circulations
   `M * l ≤ f ≤ M * u` via fractional-cycle rounding, including monotone rounding of a
   designated edge `(a₀, b₀)` (so `M * F a₀ b₀ ≥ f a₀ b₀`).
-/

namespace Griggs

open Classical

/-! ## Part 1: Integral Max-Flow Min-Cut on `Fin N` -/

/-- An integral `s`-`t` flow on `Fin N` with capacities `cap` (assuming no edges into `s`
    or out of `t`). -/
structure IntFlow {N : Nat} (s t : Fin N) (cap : Fin N → Fin N → Nat) where
  f : Fin N → Fin N → Nat
  le_cap : ∀ u v, f u v ≤ cap u v
  cons : ∀ v, v ≠ s → v ≠ t →
    sumFin (fun w => f v w) = sumFin (fun w => f w v)

/-- Residual edge predicate for an integral flow `fl`. -/
def resEdge {N : Nat} {s t : Fin N} {cap : Fin N → Fin N → Nat}
    (fl : IntFlow s t cap) (u v : Fin N) : Prop :=
  fl.f u v < cap u v ∨ 0 < fl.f v u

/-- Residual reachability from `s`. -/
inductive ResReach {N : Nat} {s t : Fin N} {cap : Fin N → Fin N → Nat}
    (fl : IntFlow s t cap) : Fin N → Prop
  | start : ResReach fl s
  | step {u v : Fin N} : ResReach fl u → resEdge fl u v → ResReach fl v

private theorem list_getLast?_append_cons {α : Type} (l : List α) (x : α) (xs : List α) :
    (l ++ x :: xs).getLast? = (x :: xs).getLast? := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simpa [List.cons_append] using ih

private theorem sumFin_lt_of_le_and_lt {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ x, f x ≤ g x) (x₀ : Fin n) (hlt : f x₀ < g x₀) :
    sumFin f < sumFin g := by
  have hu1 := sumFin_update f x₀ 0
  have hu2 := sumFin_update g x₀ 0
  have hle' : sumFin (fun y => if y = x₀ then 0 else f y) ≤
              sumFin (fun y => if y = x₀ then 0 else g y) :=
    sumFin_le _ _ (fun y => by by_cases hy : y = x₀ <;> simp [hy, hle y])
  omega

/-- A directed walk `u :: rest` ending at `target` along relation `R`. -/
def IsWalk {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsWalk R (b :: rest)

theorem isWalk_append_cons {α : Type} {R : α → α → Prop} {p : List α} {a b : α}
    (hw : IsWalk R (p ++ [a])) (hr : R a b) : IsWalk R (p ++ [a, b]) := by
  induction p with
  | nil => exact ⟨hr, trivial⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsWalk] at hw ⊢
      exact ⟨hw.1, hr, trivial⟩
    | cons y ys =>
      simp only [List.cons_append, IsWalk] at hw ⊢
      exact ⟨hw.1, ih hw.2⟩

/-- Extract a walk from `ResReach`. -/
theorem resReach_walk {N : Nat} {s t : Fin N} {cap : Fin N → Fin N → Nat}
    (fl : IntFlow s t cap) {v : Fin N} (hr : ResReach fl v) :
    ∃ p : List (Fin N), p ≠ [] ∧ p.head? = some s ∧ p.getLast? = some v ∧ IsWalk (resEdge fl) p := by
  induction hr with
  | start =>
    exact ⟨[s], by simp, rfl, rfl, trivial⟩
  | @step u w _ hedge ih =>
    rcases ih with ⟨p, hne, hhead, hlast, hwalk⟩
    -- Write `p = init ++ [u]`
    have hp : ∃ init, p = init ++ [u] := by
      cases hp' : p.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hp') hne
      | cons x xs =>
        have hpeq : p = xs.reverse ++ [x] := by
          have := congrArg List.reverse hp'
          simp at this
          exact this
        rw [hpeq] at hlast
        simp at hlast
        subst hlast
        exact ⟨xs.reverse, hpeq⟩
    rcases hp with ⟨init, rfl⟩
    refine ⟨init ++ [u, w], by simp, ?_, ?_, isWalk_append_cons hwalk hedge⟩
    · cases init with
      | nil => simpa using hhead
      | cons a as => simpa using hhead
    · simp

/-- Shortcutting a walk to a `Nodup` (simple) walk with the same endpoints. -/
theorem walk_to_simple {α : Type} {R : α → α → Prop} (p : List α)
    (hne : p ≠ []) (hwalk : IsWalk R p) :
    ∃ q : List α, q ≠ [] ∧ q.Nodup ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? ∧ IsWalk R q := by
  -- Strong induction on `p.length`
  suffices ∀ n (p : List α), p.length ≤ n → p ≠ [] → IsWalk R p →
      ∃ q : List α, q ≠ [] ∧ q.Nodup ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? ∧ IsWalk R q by
    exact this p.length p (Nat.le_refl _) hne hwalk
  intro n
  induction n with
  | zero =>
    intro p hlen hne _
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hlen hne hwalk
    cases p with
    | nil => exact absurd rfl hne
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨[a], by simp, by simp, rfl, rfl, trivial⟩
      | cons b bs =>
        rcases ih (b :: bs) (by simp at hlen; omega) (by simp) hwalk.2 with
          ⟨q, hqne, hqnd, hqhead, hqlast, hqwalk⟩
        -- Check if `a ∈ q`
        by_cases hmem : a ∈ q
        · -- Split `q = pre ++ a :: suf`; then `a :: suf` is a valid simple walk!
          have hsplit : ∃ pre suf, q = pre ++ a :: suf := List.append_of_mem hmem
          rcases hsplit with ⟨pre, suf, rfl⟩
          have hnd_suf : (a :: suf).Nodup := (List.nodup_append.mp hqnd).2.1
          have hwalk_suf : IsWalk R (a :: suf) := by
            clear hqne hqnd hqhead hqlast hmem hnd_suf ih hlen hne hwalk
            induction pre with
            | nil => exact hqwalk
            | cons x xs ihp =>
              cases xs with
              | nil => exact hqwalk.2
              | cons y ys => exact ihp hqwalk.2
          refine ⟨a :: suf, by simp, hnd_suf, rfl, ?_, hwalk_suf⟩
          rw [list_getLast?_append_cons] at hqlast
          simpa using hqlast
        · -- Prepend `a` to `q`
          have hqb : q.head? = some b := by simpa using hqhead
          cases q with
          | nil => exact absurd rfl hqne
          | cons q0 qs =>
            simp at hqb
            subst hqb
            refine ⟨a :: q0 :: qs, by simp, List.nodup_cons.mpr ⟨hmem, hqnd⟩, rfl, ?_, ⟨hwalk.1, hqwalk⟩⟩
            simpa using hqlast

/-- Edges of a list `[v0, v1, ..., vk]` as consecutive pairs. -/
def walkEdges {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: walkEdges (b :: rest)

theorem mem_walkEdges_isWalk {α : Type} {R : α → α → Prop} {p : List α}
    (hw : IsWalk R p) {u v : α} (hmem : (u, v) ∈ walkEdges p) : R u v := by
  induction p with
  | nil => simp [walkEdges] at hmem
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at hmem
    | cons b bs =>
      simp only [walkEdges, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · cases heq; exact hw.1
      · exact ih hw.2 htail

theorem mem_walkEdges_fst {α : Type} {p : List α} {u v : α} (h : (u, v) ∈ walkEdges p) :
    u ∈ p := by
  induction p with
  | nil => simp [walkEdges] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h
    | cons b bs =>
      simp only [walkEdges, List.mem_cons] at h
      rcases h with heq | htail
      · cases heq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih htail)

theorem mem_walkEdges_snd {α : Type} {p : List α} {u v : α} (h : (u, v) ∈ walkEdges p) :
    v ∈ p := by
  induction p with
  | nil => simp [walkEdges] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h
    | cons b bs =>
      simp only [walkEdges, List.mem_cons] at h
      rcases h with heq | htail
      · cases heq; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem a (ih htail)

/-- In a `Nodup` walk, `(u, v)` and `(v, u)` cannot both appear in `walkEdges p`,
    and `u ≠ v`, and no edge appears twice. -/
theorem nodup_walk_no_rev {α : Type} {p : List α} (hnd : p.Nodup) {u v : α}
    (h1 : (u, v) ∈ walkEdges p) : (v, u) ∉ walkEdges p := by
  induction p with
  | nil => simp [walkEdges] at h1
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h1
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [walkEdges, List.mem_cons] at h1 ⊢
      rintro (hrev | htail)
      · cases hrev
        rcases h1 with heq | h1t
        · cases heq; exact hnd.1 (List.mem_cons_self ..)
        · exact hnd.1 (mem_walkEdges_snd h1t)
      · rcases h1 with heq | h1t
        · cases heq; exact hnd.1 (mem_walkEdges_snd htail)
        · exact ih hnd.2 h1t htail

theorem nodup_walk_ne {α : Type} {p : List α} (hnd : p.Nodup) {u v : α}
    (h1 : (u, v) ∈ walkEdges p) : u ≠ v := by
  induction p with
  | nil => simp [walkEdges] at h1
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h1
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [walkEdges, List.mem_cons] at h1
      rcases h1 with heq | htail
      · cases heq; intro he; subst he; exact hnd.1 (List.mem_cons_self ..)
      · exact ih hnd.2 htail

/-- In a `Nodup` walk `p` from `s` to `t`, for every vertex `x`:
    - `outCount(x) = |{y : (x, y) ∈ walkEdges p}| ∈ {0, 1}`
    - `inCount(x) = |{y : (y, x) ∈ walkEdges p}| ∈ {0, 1}`
    - `outCount(x) + (if x = t then 1 else 0) = inCount(x) + (if x = s then 1 else 0)`
    (assuming `s ≠ t`). -/
theorem nodup_walk_out_unique {α : Type} {p : List α} (hnd : p.Nodup) {x y₁ y₂ : α}
    (h1 : (x, y₁) ∈ walkEdges p) (h2 : (x, y₂) ∈ walkEdges p) : y₁ = y₂ := by
  induction p with
  | nil => simp [walkEdges] at h1
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h1
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [walkEdges, List.mem_cons] at h1 h2
      rcases h1 with h1e | h1t <;> rcases h2 with h2e | h2t
      · cases h1e; cases h2e; rfl
      · cases h1e; exact absurd (mem_walkEdges_fst h2t) hnd.1
      · cases h2e; exact absurd (mem_walkEdges_fst h1t) hnd.1
      · exact ih hnd.2 h1t h2t

theorem nodup_walk_in_unique {α : Type} {p : List α} (hnd : p.Nodup) {x y₁ y₂ : α}
    (h1 : (y₁, x) ∈ walkEdges p) (h2 : (y₂, x) ∈ walkEdges p) : y₁ = y₂ := by
  induction p with
  | nil => simp [walkEdges] at h1
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h1
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      simp only [walkEdges, List.mem_cons] at h1 h2
      rcases h1 with h1e | h1t <;> rcases h2 with h2e | h2t
      · cases h1e; cases h2e; rfl
      · cases h1e
        have hb_in_tail : ∀ {q : List α} {u v : α}, (v :: q).Nodup → (u, v) ∈ walkEdges (v :: q) → False := by
          intro q u v hndv hmem
          cases q with
          | nil => simp [walkEdges] at hmem
          | cons c cs =>
            rw [List.nodup_cons] at hndv
            simp only [walkEdges, List.mem_cons] at hmem
            rcases hmem with heq | ht
            · cases heq; exact hndv.1 (List.mem_cons_self ..)
            · exact hndv.1 (mem_walkEdges_snd ht)
        exact (hb_in_tail hnd.2 h2t).elim
      · cases h2e
        have hb_in_tail : ∀ {q : List α} {u v : α}, (v :: q).Nodup → (u, v) ∈ walkEdges (v :: q) → False := by
          intro q u v hndv hmem
          cases q with
          | nil => simp [walkEdges] at hmem
          | cons c cs =>
            rw [List.nodup_cons] at hndv
            simp only [walkEdges, List.mem_cons] at hmem
            rcases hmem with heq | ht
            · cases heq; exact hndv.1 (List.mem_cons_self ..)
            · exact hndv.1 (mem_walkEdges_snd ht)
        exact (hb_in_tail hnd.2 h1t).elim
      · exact ih hnd.2 h1t h2t

/-- Exact out-degree minus in-degree balance of a `Nodup` walk `p` from `s` to `t`. -/
theorem nodup_walk_balance {N : Nat} (p : List (Fin N)) (hnd : p.Nodup)
    (s t : Fin N) (hhead : p.head? = some s) (hlast : p.getLast? = some t)
    (x : Fin N) :
    cardPred N (fun y => (x, y) ∈ walkEdges p) + (if x = t then 1 else 0) =
    cardPred N (fun y => (y, x) ∈ walkEdges p) + (if x = s then 1 else 0) := by
  induction p generalizing s with
  | nil => simp at hhead
  | cons a rest ih =>
    simp at hhead
    subst hhead
    cases rest with
    | nil =>
      simp at hlast
      subst hlast
      have h0 : cardPred N (fun y => (x, y) ∈ walkEdges [a]) = 0 := by
        rw [cardPred_eq_zero_iff]; intro y; simp [walkEdges]
      have h1 : cardPred N (fun y => (y, x) ∈ walkEdges [a]) = 0 := by
        rw [cardPred_eq_zero_iff]; intro y; simp [walkEdges]
      rw [h0, h1]
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      have hlast' : (b :: bs).getLast? = some t := by simpa using hlast
      have hih := ih hnd.2 b rfl hlast'
      -- Out-neighbors of `x` in `a :: b :: bs` = (if x = a then {b} else ∅) ∪ out-neighbors in `b :: bs`
      have hout : cardPred N (fun y => (x, y) ∈ walkEdges (a :: b :: bs)) =
          cardPred N (fun y => (x, y) ∈ walkEdges (b :: bs)) + (if x = a then 1 else 0) := by
        by_cases hxa : x = a
        · subst hxa
          have hno : ∀ y, (x, y) ∉ walkEdges (b :: bs) := fun y hm => hnd.1 (mem_walkEdges_fst hm)
          have h0 : cardPred N (fun y => (x, y) ∈ walkEdges (b :: bs)) = 0 :=
            (cardPred_eq_zero_iff _).mpr hno
          have h1 : cardPred N (fun y => (x, y) ∈ walkEdges (x :: b :: bs)) = 1 := by
            rw [cardPred_congr _ (fun y => y = b) (fun y => by
              simp only [walkEdges, List.mem_cons, Prod.mk.injEq, true_and]
              exact ⟨fun h => h.elim id (fun hm => (hno y hm).elim), Or.inl⟩)]
            exact cardPred_singleton b
          rw [h0, h1]; simp
        · simp only [hxa, ite_false, Nat.add_zero]
          apply cardPred_congr; intro y
          simp only [walkEdges, List.mem_cons, Prod.mk.injEq]
          exact ⟨fun h => h.elim (fun ⟨he, _⟩ => (hxa he).elim) id, Or.inr⟩
      -- In-neighbors of `x` in `a :: b :: bs` = (if x = b then {a} else ∅) ∪ in-neighbors in `b :: bs`
      have hin : cardPred N (fun y => (y, x) ∈ walkEdges (a :: b :: bs)) =
          cardPred N (fun y => (y, x) ∈ walkEdges (b :: bs)) + (if x = b then 1 else 0) := by
        by_cases hxb : x = b
        · subst hxb
          have hno : ∀ y, (y, x) ∉ walkEdges (x :: bs) := by
            intro y hm
            cases bs with
            | nil => simp [walkEdges] at hm
            | cons c cs =>
              rw [List.nodup_cons] at hnd
              simp only [walkEdges, List.mem_cons] at hm
              rcases hm with heq | ht
              · cases heq; exact hnd.2.1 (List.mem_cons_self ..)
              · exact hnd.2.1 (mem_walkEdges_snd ht)
          have h0 : cardPred N (fun y => (y, x) ∈ walkEdges (x :: bs)) = 0 :=
            (cardPred_eq_zero_iff _).mpr hno
          have h1 : cardPred N (fun y => (y, x) ∈ walkEdges (a :: x :: bs)) = 1 := by
            rw [cardPred_congr _ (fun y => y = a) (fun y => by
              simp only [walkEdges, List.mem_cons, Prod.mk.injEq, and_true]
              exact ⟨fun h => h.elim id (fun hm => (hno y hm).elim), Or.inl⟩)]
            exact cardPred_singleton a
          rw [h0, h1]; simp
        · simp only [hxb, ite_false, Nat.add_zero]
          apply cardPred_congr; intro y
          simp only [walkEdges, List.mem_cons, Prod.mk.injEq]
          exact ⟨fun h => h.elim (fun ⟨_, he⟩ => (hxb he).elim) id, Or.inr⟩
      rw [hout, hin]
      omega

/-- Augmenting an integral flow along a simple residual path `p` from `s` to `t` increases
    its value by `1`. -/
theorem augment_flow {N : Nat} {s t : Fin N} (hst : s ≠ t)
    {cap : Fin N → Fin N → Nat} (hcap_s : ∀ w, cap w s = 0)
    (fl : IntFlow s t cap) (hr : ResReach fl t) :
    ∃ fl' : IntFlow s t cap,
      sumFin (fun w => fl'.f s w) = sumFin (fun w => fl.f s w) + 1 := by
  rcases resReach_walk fl hr with ⟨p0, hp0ne, hp0head, hp0last, hp0walk⟩
  rcases walk_to_simple p0 hp0ne hp0walk with ⟨p, _, hpnd, hphead, hplast, hpwalk⟩
  rw [hp0head] at hphead
  rw [hp0last] at hplast
  -- On each edge `(u, v) ∈ walkEdges p`, either `fl.f u v < cap u v` (forward augment)
  -- or `0 < fl.f v u` (backward cancel).
  -- Because `p` is `Nodup`, `(u, v)` and `(v, u)` cannot both be in `walkEdges p`!
  let fwd : Fin N → Fin N → Prop := fun u v => (u, v) ∈ walkEdges p ∧ fl.f u v < cap u v
  let bwd : Fin N → Fin N → Prop := fun u v => (v, u) ∈ walkEdges p ∧ ¬ (fl.f v u < cap v u)
  let f' : Fin N → Fin N → Nat := fun u v =>
    if fwd u v then fl.f u v + 1
    else if bwd u v then fl.f u v - 1
    else fl.f u v
  have hbwd_pos : ∀ u v, bwd u v → 0 < fl.f u v := by
    intro u v ⟨hm, hnot⟩
    have hres := mem_walkEdges_isWalk hpwalk hm
    rcases hres with hlt | hpos
    · exact (hnot hlt).elim
    · exact hpos
  have hdisj_fb : ∀ u v, ¬ (fwd u v ∧ bwd u v) := by
    intro u v ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact nodup_walk_no_rev hpnd h1 h2
  have hle_cap' : ∀ u v, f' u v ≤ cap u v := by
    intro u v
    dsimp [f']
    by_cases hf : fwd u v
    · simp only [hf, ite_true]; have := hf.2; omega
    · simp only [hf, ite_false]
      by_cases hb : bwd u v
      · simp only [hb, ite_true]; have := fl.le_cap u v; omega
      · simp only [hb, ite_false]; exact fl.le_cap u v
  -- Exact out-sum and in-sum changes at every vertex `v`:
  have hout_eq : ∀ v,
      sumFin (fun w => f' v w) + cardPred N (fun w => bwd v w) =
      sumFin (fun w => fl.f v w) + cardPred N (fun w => fwd v w) := by
    intro v
    unfold cardPred
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro w
    dsimp [f']
    by_cases hf : fwd v w
    · have hnb : ¬ bwd v w := fun hb => hdisj_fb v w ⟨hf, hb⟩
      simp [hf, hnb]
    · by_cases hb : bwd v w
      · have hpos := hbwd_pos v w hb
        simp [hf, hb]; omega
      · simp [hf, hb]
  have hin_eq : ∀ v,
      sumFin (fun w => f' w v) + cardPred N (fun w => bwd w v) =
      sumFin (fun w => fl.f w v) + cardPred N (fun w => fwd w v) := by
    intro v
    unfold cardPred
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro w
    dsimp [f']
    by_cases hf : fwd w v
    · have hnb : ¬ bwd w v := fun hb => hdisj_fb w v ⟨hf, hb⟩
      simp [hf, hnb]
    · by_cases hb : bwd w v
      · have hpos := hbwd_pos w v hb
        simp [hf, hb]; omega
      · simp [hf, hb]
  -- Combine `fwd v w` and `bwd w v` (= `(v, w) ∈ walkEdges p`)!
  have hwalk_out : ∀ v,
      cardPred N (fun w => fwd v w) + cardPred N (fun w => bwd w v) =
      cardPred N (fun w => (v, w) ∈ walkEdges p) := by
    intro v
    rw [← cardPred_union_disjoint]
    · apply cardPred_congr; intro w
      dsimp [fwd, bwd]
      by_cases hlt : fl.f v w < cap v w <;> simp [hlt]
    · intro w ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact h2 h1
  have hwalk_in : ∀ v,
      cardPred N (fun w => fwd w v) + cardPred N (fun w => bwd v w) =
      cardPred N (fun w => (w, v) ∈ walkEdges p) := by
    intro v
    rw [← cardPred_union_disjoint]
    · apply cardPred_congr; intro w
      dsimp [fwd, bwd]
      by_cases hlt : fl.f w v < cap w v <;> simp [hlt]
    · intro w ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact h2 h1
  have hcons' : ∀ v, v ≠ s → v ≠ t →
      sumFin (fun w => f' v w) = sumFin (fun w => f' w v) := by
    intro v hvs hvt
    have hbal := nodup_walk_balance p hpnd s t hphead hplast v
    simp only [hvs, hvt, ite_false, Nat.add_zero] at hbal
    have h1 := hout_eq v
    have h2 := hin_eq v
    have h3 := hwalk_out v
    have h4 := hwalk_in v
    have h5 := fl.cons v hvs hvt
    omega
  refine ⟨⟨f', hle_cap', hcons'⟩, ?_⟩
  -- For `s`: `f w s = 0` and `f' w s = 0` for all `w` since `cap w s = 0`!
  have hfs0 : ∀ w, fl.f w s = 0 := fun w => Nat.eq_zero_of_le_zero (Nat.le_trans (fl.le_cap w s) (Nat.le_of_eq (hcap_s w)))
  have hf's0 : ∀ w, f' w s = 0 := fun w => Nat.eq_zero_of_le_zero (Nat.le_trans (hle_cap' w s) (Nat.le_of_eq (hcap_s w)))
  have hsum_fs0 : sumFin (fun w => fl.f w s) = 0 := (sumFin_eq_zero_iff _).mpr hfs0
  have hsum_f's0 : sumFin (fun w => f' w s) = 0 := (sumFin_eq_zero_iff _).mpr hf's0
  have hbal_s := nodup_walk_balance p hpnd s t hphead hplast s
  simp only [hst, ite_false, ite_true, Nat.add_zero] at hbal_s
  have h1 := hout_eq s
  have h2 := hin_eq s
  have h3 := hwalk_out s
  have h4 := hwalk_in s
  rw [hsum_fs0, hsum_f's0] at h2
  dsimp only
  omega

/-- Net flow across any `s`-`t` cut `R` (`R s`, `¬ R t`) equals the flow value. -/
theorem flow_cut_identity {N : Nat} {s t : Fin N}
    {cap : Fin N → Fin N → Nat} (hcap_s : ∀ w, cap w s = 0)
    (fl : IntFlow s t cap) (R : Fin N → Prop) (hRs : R s) (hRt : ¬ R t) :
    sumFin (fun w => fl.f s w) +
      sumFin (fun u => if ¬ R u then sumFin (fun v => if R v then fl.f u v else 0) else 0) =
    sumFin (fun u => if R u then sumFin (fun v => if ¬ R v then fl.f u v else 0) else 0) := by
  -- Sum `out(u)` and `in(u)` over `u ∈ R`:
  have hcons_R :
      sumFin (fun u => if R u then sumFin (fun v => fl.f u v) else 0) =
      sumFin (fun u => if R u then sumFin (fun v => fl.f v u) else 0) +
      sumFin (fun w => fl.f s w) := by
    have hfs0 : sumFin (fun w => fl.f w s) = 0 :=
      (sumFin_eq_zero_iff _).mpr (fun w => Nat.eq_zero_of_le_zero (Nat.le_trans (fl.le_cap w s) (Nat.le_of_eq (hcap_s w))))
    have h1 : sumFin (fun u => if R u then sumFin (fun v => fl.f u v) else 0) =
        sumFin (fun u => (if R u then sumFin (fun v => fl.f v u) else 0) +
                         (if u = s then sumFin (fun w => fl.f s w) else 0)) := by
      apply sumFin_congr; intro u
      by_cases hu : R u
      · by_cases hus : u = s
        · subst hus; simp [hRs, hfs0]
        · have hut : u ≠ t := fun h => hRt (h ▸ hu)
          simp [hu, hus, fl.cons u hus hut]
      · have hus : u ≠ s := fun h => hu (h ▸ hRs)
        simp [hu, hus]
    rw [h1, sumFin_add, sumFin_ite_single]
  -- Split `out(u)` for `u ∈ R` into `v ∈ R` and `v ∉ R`:
  have hsplit_out :
      sumFin (fun u => if R u then sumFin (fun v => fl.f u v) else 0) =
      sumFin (fun u => if R u then sumFin (fun v => if R v then fl.f u v else 0) else 0) +
      sumFin (fun u => if R u then sumFin (fun v => if ¬ R v then fl.f u v else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    by_cases hu : R u
    · simp only [hu, ite_true]; exact (sumFin_split_pred R (fun v => fl.f u v)).symm
    · simp [hu]
  -- Split `in(u)` for `u ∈ R` into `v ∈ R` and `v ∉ R`:
  have hsplit_in :
      sumFin (fun u => if R u then sumFin (fun v => fl.f v u) else 0) =
      sumFin (fun u => if R u then sumFin (fun v => if R v then fl.f v u else 0) else 0) +
      sumFin (fun u => if R u then sumFin (fun v => if ¬ R v then fl.f v u else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    by_cases hu : R u
    · simp only [hu, ite_true]; exact (sumFin_split_pred R (fun v => fl.f v u)).symm
    · simp [hu]
  -- Swap sums on the two `R × R` and `¬R × R` terms:
  have hRR :
      sumFin (fun u => if R u then sumFin (fun v => if R v then fl.f u v else 0) else 0) =
      sumFin (fun u => if R u then sumFin (fun v => if R v then fl.f v u else 0) else 0) := by
    calc sumFin (fun u => if R u then sumFin (fun v => if R v then fl.f u v else 0) else 0)
        = sumFin (fun u => sumFin (fun v => if R u ∧ R v then fl.f u v else 0)) := by
          apply sumFin_congr; intro u; by_cases hu : R u
          · simp only [hu, ite_true]; apply sumFin_congr; intro v; by_cases hv : R v <;> simp [hv]
          · simp only [hu, ite_false]; exact ((sumFin_eq_zero_iff _).mpr (fun v => by simp)).symm
      _ = sumFin (fun v => sumFin (fun u => if R u ∧ R v then fl.f u v else 0)) := sumFin_swap _
      _ = sumFin (fun v => if R v then sumFin (fun u => if R u then fl.f u v else 0) else 0) := by
          apply sumFin_congr; intro v; by_cases hv : R v
          · simp only [hv, ite_true]; apply sumFin_congr; intro u; by_cases hu : R u <;> simp [hu]
          · simp only [hv, ite_false]; exact (sumFin_eq_zero_iff _).mpr (fun u => by simp)
  have hNR :
      sumFin (fun u => if ¬ R u then sumFin (fun v => if R v then fl.f u v else 0) else 0) =
      sumFin (fun v => if R v then sumFin (fun u => if ¬ R u then fl.f u v else 0) else 0) := by
    calc sumFin (fun u => if ¬ R u then sumFin (fun v => if R v then fl.f u v else 0) else 0)
        = sumFin (fun u => sumFin (fun v => if ¬ R u ∧ R v then fl.f u v else 0)) := by
          apply sumFin_congr; intro u; by_cases hu : R u
          · simp only [hu, not_true_eq_false, ite_false]
            exact ((sumFin_eq_zero_iff _).mpr (fun v => by simp)).symm
          · simp only [hu, not_false_eq_true, ite_true]; apply sumFin_congr; intro v
            by_cases hv : R v <;> simp [hv]
      _ = sumFin (fun v => sumFin (fun u => if ¬ R u ∧ R v then fl.f u v else 0)) := sumFin_swap _
      _ = sumFin (fun v => if R v then sumFin (fun u => if ¬ R u then fl.f u v else 0) else 0) := by
          apply sumFin_congr; intro v; by_cases hv : R v
          · simp only [hv, ite_true]; apply sumFin_congr; intro u
            by_cases hu : R u <;> simp [hu]
          · simp only [hv, ite_false]
            exact (sumFin_eq_zero_iff _).mpr (fun u => by simp)
  omega

/-- **Integral Max-Flow Min-Cut Theorem:** On any finite network `(Fin N, s, t, cap)` with
    `s ≠ t` and no incoming edges to `s`, there exists an integral flow `fl` and an `s`-`t` cut
    `R` (`R s`, `¬ R t`) whose capacity equals the value of `fl`. -/
theorem max_flow_min_cut {N : Nat} (s t : Fin N) (hst : s ≠ t)
    (cap : Fin N → Fin N → Nat) (hcap_s : ∀ w, cap w s = 0) :
    ∃ (fl : IntFlow s t cap) (R : Fin N → Prop),
      R s ∧ ¬ R t ∧
      sumFin (fun w => fl.f s w) =
      sumFin (fun u => if R u then sumFin (fun v => if ¬ R v then cap u v else 0) else 0) := by
  let maxCap := sumFin (fun w => cap s w)
  have hbound : ∀ fl : IntFlow s t cap, sumFin (fun w => fl.f s w) ≤ maxCap := fun fl =>
    sumFin_le _ _ (fun w => fl.le_cap s w)
  -- Strong induction on `maxCap - val(fl)`
  suffices ∀ d (fl : IntFlow s t cap), maxCap - sumFin (fun w => fl.f s w) ≤ d →
      ∃ (fl' : IntFlow s t cap) (R : Fin N → Prop),
        R s ∧ ¬ R t ∧
        sumFin (fun w => fl'.f s w) =
        sumFin (fun u => if R u then sumFin (fun v => if ¬ R v then cap u v else 0) else 0) by
    let fl0 : IntFlow s t cap := ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ => by simp [sumFin_zero]⟩
    exact this maxCap fl0 (by omega)
  intro d
  induction d with
  | zero =>
    intro fl hd
    have hfull : sumFin (fun w => fl.f s w) = maxCap := by have := hbound fl; omega
    -- Cut `R := fun u => u = s` has capacity `maxCap` (since `cap s s = 0`)!
    refine ⟨fl, fun u => u = s, rfl, hst.symm, ?_⟩
    rw [hfull]
    have hss : cap s s = 0 := hcap_s s
    have hfull2 : maxCap = sumFin (fun v => if ¬ (v = s) then cap s v else 0) := by
      apply sumFin_congr; intro v
      by_cases hv : v = s
      · subst hv; simp [hss]
      · simp [hv]
    rw [hfull2]
    symm
    rw [sumFin_eq_single _ s (fun u hu => by simp [hu])]
    simp only [ite_true]
    apply sumFin_congr; intro v; by_cases hv : v = s <;> simp [hv]
  | succ k ih =>
    intro fl hd
    by_cases hreach : ResReach fl t
    · rcases augment_flow hst hcap_s fl hreach with ⟨fl', hval'⟩
      have hb := hbound fl'
      exact ih fl' (by omega)
    · -- `R := ResReach fl` is a saturated `s`-`t` cut!
      refine ⟨fl, ResReach fl, ResReach.start, hreach, ?_⟩
      have hid := flow_cut_identity hcap_s fl (ResReach fl) ResReach.start hreach
      have hback0 : sumFin (fun u => if ¬ ResReach fl u then
          sumFin (fun v => if ResReach fl v then fl.f u v else 0) else 0) = 0 := by
        rw [sumFin_eq_zero_iff]; intro u
        by_cases hu : ResReach fl u
        · simp [hu]
        · simp only [hu, not_false_eq_true, ite_true]
          rw [sumFin_eq_zero_iff]; intro v
          by_cases hv : ResReach fl v
          · simp only [hv, ite_true]
            apply Classical.byContradiction; intro hnz
            exact hu (ResReach.step hv (Or.inr (Nat.pos_of_ne_zero hnz)))
          · simp [hv]
      have hfwd_cap :
          sumFin (fun u => if ResReach fl u then
            sumFin (fun v => if ¬ ResReach fl v then fl.f u v else 0) else 0) =
          sumFin (fun u => if ResReach fl u then
            sumFin (fun v => if ¬ ResReach fl v then cap u v else 0) else 0) := by
        apply sumFin_congr; intro u
        by_cases hu : ResReach fl u
        · simp only [hu, ite_true]
          apply sumFin_congr; intro v
          by_cases hv : ResReach fl v
          · simp [hv]
          · simp only [hv, not_false_eq_true, ite_true]
            have hle := fl.le_cap u v
            have hnotlt : ¬ (fl.f u v < cap u v) := fun hlt => hv (ResReach.step hu (Or.inl hlt))
            omega
        · simp [hu]
      omega

/-! ## Part 2: Hoffman's Circulation Integrality Theorem (via Cycle Rounding) -/

/-- A scaled circulation on `Fin N` with denominator `M > 0`:
    `M * l u v ≤ f u v ≤ M * u u v` and conservation at every vertex. -/
structure ScaledCirc (N M : Nat) (l u : Fin N → Fin N → Nat) where
  f : Fin N → Fin N → Nat
  lo : ∀ x y, M * l x y ≤ f x y
  hi : ∀ x y, f x y ≤ M * u x y
  cons : ∀ x, sumFin (fun y => f x y) = sumFin (fun y => f y x)

/-- An integral circulation on `Fin N`: `l x y ≤ F x y ≤ u x y` with conservation. -/
structure IntCirc (N : Nat) (l u : Fin N → Fin N → Nat) where
  F : Fin N → Fin N → Nat
  lo : ∀ x y, l x y ≤ F x y
  hi : ∀ x y, F x y ≤ u x y
  cons : ∀ x, sumFin (fun y => F x y) = sumFin (fun y => F y x)

/-- Number of edges `(x, y)` whose scaled flow is not divisible by `M`. -/
private noncomputable def numFrac {N M : Nat} {l u : Fin N → Fin N → Nat}
    (c : ScaledCirc N M l u) : Nat :=
  sumFin (fun x => cardPred N (fun y => c.f x y % M ≠ 0))

/-- Helper: if `sumFin f = sumFin g`, and every index `y ≠ x₀` has `f y % M = 0` and `g y % M = 0`,
    then `f x₀ % M = g x₀ % M`. -/
private theorem sumFin_mod_unique {N M : Nat} (f g : Fin N → Nat) (x₀ : Fin N)
    (heq : sumFin f = sumFin g)
    (hf : ∀ y, y ≠ x₀ → f y % M = 0)
    (hg : ∀ y, y ≠ x₀ → g y % M = 0) :
    f x₀ % M = g x₀ % M := by
  have hsum_mod : ∀ (h : Fin N → Nat), (∀ y, y ≠ x₀ → h y % M = 0) →
      sumFin h % M = h x₀ % M := by
    intro h hh
    have hsplit := sumFin_update h x₀ 0
    have h2 : M ∣ sumFin (fun y => if y = x₀ then 0 else h y) := by
      suffices ∀ (xs : List (Fin N)), (∀ y ∈ xs, M ∣ (if y = x₀ then 0 else h y)) →
          M ∣ (xs.map (fun y => if y = x₀ then 0 else h y)).sum by
        exact this (List.finRange N) (fun y _ => by
          by_cases hy : y = x₀
          · simp [hy]
          · simp only [hy, ite_false]
            exact Nat.dvd_of_mod_eq_zero (hh y hy))
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.dvd_add (hxs a (List.mem_cons_self ..))
          (ih (fun y hy => hxs y (List.mem_cons_of_mem a hy)))
    rcases h2 with ⟨k, hk⟩
    have htot : h x₀ + M * k = sumFin h := by omega
    rw [← htot, Nat.add_mul_mod_self_left]
  rw [← hsum_mod f hf, ← hsum_mod g hg, heq]

/-- Helper: in any finite simple graph `adj` on `Fin N` where every vertex adjacent to
    something has at least 2 distinct neighbors, any edge `(x₀, y₀)` reaches a simple cycle
    `C` of length `≥ 3` (`C.Nodup`, consecutive pairs + wrap-around `(C.getLast, C.head)` are `adj`). -/
private theorem find_simple_cycle {N : Nat} (adj : Fin N → Fin N → Prop)
    (hirr : ∀ x, ¬ adj x x)
    (hsym : ∀ x y, adj x y → adj y x)
    (hdeg2 : ∀ v u, adj v u → ∃ w, w ≠ u ∧ adj v w)
    (x₀ y₀ : Fin N) (h0 : adj x₀ y₀) :
    ∃ C : List (Fin N), 3 ≤ C.length ∧ C.Nodup ∧
      IsWalk adj C ∧
      match C.head?, C.getLast? with
      | some a, some b => adj b a
      | _, _ => False := by
  -- Build a maximal `Nodup` walk `p` by induction on `N - p.length`
  suffices ∀ d (p : List (Fin N)),
      N + 1 - p.length ≤ d →
      2 ≤ p.length → p.Nodup → IsWalk adj p →
      ∃ C : List (Fin N), 3 ≤ C.length ∧ C.Nodup ∧ IsWalk adj C ∧
        match C.head?, C.getLast? with
        | some a, some b => adj b a
        | _, _ => False by
    have hne0 : x₀ ≠ y₀ := fun heq => hirr x₀ (heq ▸ h0)
    have hnd0 : [x₀, y₀].Nodup := by simp [hne0]
    exact this (N + 1) [x₀, y₀] (by omega) (by simp) hnd0 ⟨h0, trivial⟩
  intro d
  induction d with
  | zero =>
    intro p hd hlen hnd _
    -- A `Nodup` list of `Fin N` has length ≤ N!
    have hleN : p.length ≤ N := by
      have hcard : p.length = cardPred N (fun x => x ∈ p) := by
        have hlen_card : ∀ (q : List (Fin N)), q.Nodup → q.length = cardPred N (fun x => x ∈ q) := by
          intro q hq
          induction q with
          | nil => simp [cardPred_false]
          | cons a as ih =>
            rw [List.nodup_cons] at hq
            simp only [List.length_cons]
            have h1 : cardPred N (fun x => x ∈ a :: as) =
                cardPred N (fun x => x ∈ as ∨ x = a) :=
              cardPred_congr _ _ (fun x => by simp [List.mem_cons, Or.comm])
            rw [h1, cardPred_insert (fun x => x ∈ as) a hq.1, ← ih hq.2]
        exact hlen_card p hnd
      have := cardPred_le_n N (fun x => x ∈ p)
      omega
    omega
  | succ k ih =>
    intro p hd hlen hnd hwalk
    -- Write `p = v :: prev :: rest` (we extend at the head `v`, avoiding `prev`!)
    cases p with
    | nil => simp at hlen
    | cons v rest =>
      cases rest with
      | nil => simp at hlen
      | cons prev bs =>
        rcases hdeg2 v prev hwalk.1 with ⟨w, hwne, hvw⟩
        by_cases hmem : w ∈ v :: prev :: bs
        · -- `w` is in `bs` (since `w ≠ v` by `hirr` and `w ≠ prev` by `hwne`)!
          have hwv : w ≠ v := fun he => hirr v (he ▸ hvw)
          have hwbs : w ∈ bs := by
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | rfl | h
            · exact (hwv rfl).elim
            · exact (hwne rfl).elim
            · exact h
          -- Split `bs = pre ++ w :: suf`; then `C = v :: prev :: pre ++ [w]`!
          rcases List.append_of_mem hwbs with ⟨pre, suf, rfl⟩
          let C := v :: prev :: (pre ++ [w])
          have hC_len : 3 ≤ C.length := by simp [C]
          have hC_nd : C.Nodup := by
            -- `C` is a prefix of `v :: prev :: (pre ++ w :: suf)`
            have hsub : v :: prev :: (pre ++ w :: suf) = C ++ suf := by
              simp [C, List.append_assoc]
            rw [hsub] at hnd
            exact (List.nodup_append.mp hnd).1
          have hC_walk : IsWalk adj C := by
            have hsub : v :: prev :: (pre ++ w :: suf) = C ++ suf := by
              simp [C, List.append_assoc]
            rw [hsub] at hwalk
            have hpre_walk : ∀ (l₁ l₂ : List (Fin N)), IsWalk adj (l₁ ++ l₂) → IsWalk adj l₁ := by
              intro l₁ l₂ hw
              induction l₁ with
              | nil => trivial
              | cons x xs ihc =>
                cases xs with
                | nil => trivial
                | cons y ys =>
                  simp only [List.cons_append, IsWalk] at hw ⊢
                  exact ⟨hw.1, ihc hw.2⟩
            exact hpre_walk C suf hwalk
          refine ⟨C, hC_len, hC_nd, hC_walk, ?_⟩
          have hheadC : C.head? = some v := rfl
          have hlastC : C.getLast? = some w := by
            dsimp [C]
            have : (v :: prev :: (pre ++ [w])) = (v :: prev :: pre) ++ [w] := rfl
            rw [this, list_getLast?_append_cons]
            rfl
          rw [hheadC, hlastC]
          exact hsym v w hvw
        · -- Prepend `w` to `v :: prev :: bs` and recurse!
          exact ih (w :: v :: prev :: bs) (by simp at hd ⊢; omega) (by simp)
            (List.nodup_cons.mpr ⟨hmem, hnd⟩) ⟨hsym v w hvw, hwalk⟩

/-- Cyclic directed edges of a cycle `C` (including the wrap-around `(C.getLast, C.head)`). -/
private def cycleEdges {α : Type} (C : List α) : List (α × α) :=
  match C.head?, C.getLast? with
  | some a, some b => (b, a) :: walkEdges C
  | _, _ => []

/-- Every vertex in a `Nodup` cycle `C` (`3 ≤ C.length`) has equal in-degree and out-degree
    (each `1` if `x ∈ C`, `0` if `x ∉ C`) in `cycleEdges C`, and no edge and its reverse both occur. -/
private theorem cycle_props {N : Nat} (C : List (Fin N)) (hlen : 3 ≤ C.length) (hnd : C.Nodup) :
    (∀ u v, (u, v) ∈ cycleEdges C → (v, u) ∉ cycleEdges C) ∧
    (∀ x : Fin N,
      cardPred N (fun y => (x, y) ∈ cycleEdges C) =
      cardPred N (fun y => (y, x) ∈ cycleEdges C)) := by
  cases C with
  | nil => simp at hlen
  | cons a rest =>
    cases hrev : rest.reverse with
    | nil =>
      have : rest = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; simp at hlen
    | cons b midRev =>
      have hrest : rest = midRev.reverse ++ [b] := by
        have := congrArg List.reverse hrev
        simp at this; exact this
      have hhead : (a :: rest).head? = some a := rfl
      have hlast : (a :: rest).getLast? = some b := by
        rw [hrest]
        have : a :: (midRev.reverse ++ [b]) = (a :: midRev.reverse) ++ [b] := rfl
        rw [this, list_getLast?_append_cons]; rfl
      have hce : cycleEdges (a :: rest) = (b, a) :: walkEdges (a :: rest) := by
        unfold cycleEdges; rw [hhead, hlast]
      have hab : a ≠ b := by
        rw [hrest, List.nodup_cons] at hnd
        intro he; subst he; exact hnd.1 (by simp)
      have hba_not : (b, a) ∉ walkEdges (a :: rest) := by
        rw [List.nodup_cons] at hnd
        intro hm
        -- `a` is head, so `a` cannot be second element of any edge in `walkEdges (a :: rest)`
        cases rest with
        | nil => simp [walkEdges] at hm
        | cons c cs =>
          simp only [walkEdges, List.mem_cons] at hm
          rcases hm with heq | ht
          · cases heq; exact hnd.1 (List.mem_cons_self ..)
          · exact hnd.1 (mem_walkEdges_snd ht)
      have hab_not : (a, b) ∉ walkEdges (a :: rest) := by
        -- Since `3 ≤ (a :: rest).length`, `rest` has length ≥ 2, so `a`'s only out-neighbor is `c ≠ b`!
        cases hmid : midRev.reverse with
        | nil =>
          rw [hmid] at hrest; subst hrest; simp at hlen
        | cons c cs =>
          rw [hmid] at hrest; subst hrest
          rw [List.nodup_cons] at hnd
          intro hm
          simp only [List.cons_append, walkEdges, List.mem_cons] at hm
          rcases hm with heq | ht
          · cases heq
            have hnd2 := List.nodup_cons.mp hnd.2
            exact hnd2.1 (List.mem_append_right cs (List.mem_cons_self ..))
          · exact hnd.1 (mem_walkEdges_fst ht)
      constructor
      · intro u v h1 h2
        rw [hce, List.mem_cons] at h1 h2
        rcases h1 with h1e | h1w <;> rcases h2 with h2e | h2w
        · cases h1e; cases h2e; exact hab rfl
        · cases h1e; exact hab_not h2w
        · cases h2e; exact hab_not h1w
        · exact nodup_walk_no_rev hnd h1w h2w
      · intro x
        have hbal := nodup_walk_balance (a :: rest) hnd a b hhead hlast x
        have hout : cardPred N (fun y => (x, y) ∈ cycleEdges (a :: rest)) =
            cardPred N (fun y => (x, y) ∈ walkEdges (a :: rest)) + (if x = b then 1 else 0) := by
          rw [hce]
          by_cases hxb : x = b
          · subst hxb
            have h1 : cardPred N (fun y => (x, y) ∈ (x, a) :: walkEdges (a :: rest)) =
                cardPred N (fun y => (x, y) ∈ walkEdges (a :: rest) ∨ y = a) :=
              cardPred_congr _ _ (fun y => by
                simp only [List.mem_cons, Prod.mk.injEq, true_and]; exact Or.comm)
            rw [h1, cardPred_insert _ a hba_not]; simp
          · simp only [hxb, ite_false, Nat.add_zero]
            apply cardPred_congr; intro y
            simp only [List.mem_cons, Prod.mk.injEq]
            exact ⟨fun h => h.elim (fun ⟨he, _⟩ => (hxb he).elim) id, Or.inr⟩
        have hin : cardPred N (fun y => (y, x) ∈ cycleEdges (a :: rest)) =
            cardPred N (fun y => (y, x) ∈ walkEdges (a :: rest)) + (if x = a then 1 else 0) := by
          rw [hce]
          by_cases hxa : x = a
          · subst hxa
            have h1 : cardPred N (fun y => (y, x) ∈ (b, x) :: walkEdges (x :: rest)) =
                cardPred N (fun y => (y, x) ∈ walkEdges (x :: rest) ∨ y = b) :=
              cardPred_congr _ _ (fun y => by
                simp only [List.mem_cons, Prod.mk.injEq, and_true]; exact Or.comm)
            rw [h1, cardPred_insert _ b hba_not]; simp
          · simp only [hxa, ite_false, Nat.add_zero]
            apply cardPred_congr; intro y
            simp only [List.mem_cons, Prod.mk.injEq]
            exact ⟨fun h => h.elim (fun ⟨_, he⟩ => (hxa he).elim) id, Or.inr⟩
        rw [hout, hin]
        exact hbal

/-- Helper: reversing a cycle reverses every edge in `cycleEdges`. -/
private theorem mem_walkEdges_reverse {α : Type} (p : List α) (u v : α) :
    (u, v) ∈ walkEdges p.reverse ↔ (v, u) ∈ walkEdges p := by
  induction p with
  | nil => simp [walkEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges]
    | cons b bs =>
      have hrev : (a :: b :: bs).reverse = (b :: bs).reverse ++ [a] := by simp
      have hlast_rev : ∃ pre, (b :: bs).reverse = pre ++ [b] := by
        exact ⟨bs.reverse, by simp⟩
      rcases hlast_rev with ⟨pre, hpre⟩
      have hwe_app : ∀ (l : List α) (x y : α),
          walkEdges (l ++ [x, y]) = walkEdges (l ++ [x]) ++ [(x, y)] := by
        intro l x y
        induction l with
        | nil => rfl
        | cons z zs ihl =>
          cases zs with
          | nil => rfl
          | cons w ws =>
            simp only [List.cons_append, walkEdges]
            exact congrArg ((z, w) :: ·) ihl
      rw [hrev, hpre]
      have h1 : pre ++ [b] ++ [a] = pre ++ [b, a] := by simp [List.append_assoc]
      rw [h1, hwe_app pre b a, List.mem_append, List.mem_singleton, ← hpre, ih]
      simp only [walkEdges, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨rfl, rfl⟩)
        · exact Or.inr h
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | h)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl h

private theorem mem_cycleEdges_reverse {α : Type} (C : List α) (u v : α) :
    (u, v) ∈ cycleEdges C.reverse ↔ (v, u) ∈ cycleEdges C := by
  unfold cycleEdges
  rw [List.head?_reverse, List.getLast?_reverse]
  cases C.head? with
  | none => cases C.getLast? <;> simp
  | some a =>
    cases C.getLast? with
    | none => simp
    | some b =>
      simp only [List.mem_cons, Prod.mk.injEq, mem_walkEdges_reverse]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h

private theorem isWalk_reverse {α : Type} {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    (p : List α) (hw : IsWalk R p) : IsWalk R p.reverse := by
  -- Equivalent to: every edge in `walkEdges p.reverse` satisfies `R`.
  have hall : ∀ q : List α, (∀ u v, (u, v) ∈ walkEdges q → R u v) → IsWalk R q := by
    intro q hq
    induction q with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil => trivial
      | cons b bs =>
        exact ⟨hq a b (List.mem_cons_self ..), ih (fun u v hm => hq u v (List.mem_cons_of_mem _ hm))⟩
  apply hall
  intro u v hm
  rw [mem_walkEdges_reverse] at hm
  exact hsym v u (mem_walkEdges_isWalk hw hm)

/-- Minimum of a nonempty list of positive natural numbers. -/
private def listMinPos : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => min x (listMinPos xs)

private theorem listMinPos_mem {l : List Nat} (hne : l ≠ []) : listMinPos l ∈ l := by
  match l with
  | [] => exact absurd rfl hne
  | [x] => simp [listMinPos]
  | x :: y :: ys =>
    simp only [listMinPos, List.mem_cons]
    by_cases h : x ≤ listMinPos (y :: ys)
    · rw [Nat.min_eq_left h]; exact Or.inl rfl
    · rw [Nat.min_eq_right (by omega)]
      exact Or.inr (List.mem_cons.mp (listMinPos_mem (List.cons_ne_nil y ys)))

private theorem listMinPos_le {l : List Nat} {a : Nat} (hm : a ∈ l) : listMinPos l ≤ a := by
  match l with
  | [] => cases hm
  | [x] =>
    simp at hm; subst hm; exact Nat.le_refl _
  | x :: y :: ys =>
    simp only [listMinPos]
    rw [List.mem_cons] at hm
    rcases hm with rfl | ht
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (listMinPos_le ht)

private theorem list_nodup_reverse {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, ?_⟩
    intro x hx y hy heq
    simp at hy; subst hy; subst heq
    exact h.1 (List.mem_reverse.mp hx)

/-- **Hoffman's Circulation Integrality Theorem (with monotone marked-edge rounding):**
    Given a scaled circulation `c : ScaledCirc N M l u` with `M > 0` and any designated edge
    `(a₀, b₀)`, there exists an integral circulation `F : IntCirc N l u` with
    `c.f a₀ b₀ ≤ M * F.F a₀ b₀`. -/
theorem hoffman_circulation_monotone {N M : Nat} (hM : 0 < M)
    {l u : Fin N → Fin N → Nat} (c : ScaledCirc N M l u) (a₀ b₀ : Fin N) :
    ∃ ic : IntCirc N l u, c.f a₀ b₀ ≤ M * ic.F a₀ b₀ := by
  suffices ∀ k (c : ScaledCirc N M l u), numFrac c ≤ k →
      ∃ ic : IntCirc N l u, c.f a₀ b₀ ≤ M * ic.F a₀ b₀ by
    exact this (numFrac c) c (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro c hk
    have hzero : ∀ x y, c.f x y % M = 0 := by
      have h0 : numFrac c = 0 := Nat.eq_zero_of_le_zero hk
      unfold numFrac at h0
      rw [sumFin_eq_zero_iff] at h0
      intro x y
      have hx := (cardPred_eq_zero_iff _).mp (h0 x) y
      exact Classical.byContradiction hx
    let F : Fin N → Fin N → Nat := fun x y => c.f x y / M
    have hmul : ∀ x y, M * F x y = c.f x y := fun x y => by
      have hdiv := Nat.div_add_mod (c.f x y) M
      rw [hzero x y, Nat.add_zero] at hdiv; exact hdiv
    refine ⟨⟨F, ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      have h1 := c.lo x y
      rw [← hmul x y] at h1
      exact Nat.le_of_mul_le_mul_left h1 hM
    · intro x y
      have h1 := c.hi x y
      rw [← hmul x y] at h1
      exact Nat.le_of_mul_le_mul_left h1 hM
    · intro x
      have h1 : M * sumFin (fun y => F x y) = M * sumFin (fun y => F y x) := by
        rw [← sumFin_mul_left, ← sumFin_mul_left]
        rw [sumFin_congr _ (fun y => c.f x y) (fun y => hmul x y)]
        rw [sumFin_congr _ (fun y => c.f y x) (fun y => hmul y x)]
        exact c.cons x
      exact Nat.eq_of_mul_eq_mul_left hM h1
    · rw [hmul a₀ b₀]; exact Nat.le_refl _
  | succ m ih =>
    intro c hk
    by_cases h0 : numFrac c = 0
    · exact ih c (by omega)
    · -- There is at least one fractional edge `(x₀, y₀)`
      have hex : ∃ x y, c.f x y % M ≠ 0 := by
        unfold numFrac at h0
        have hpos : 0 < sumFin (fun x => cardPred N (fun y => c.f x y % M ≠ 0)) := Nat.pos_of_ne_zero h0
        rcases (sumFin_pos_iff _).mp hpos with ⟨x, hx⟩
        rcases (cardPred_pos_iff _).mp hx with ⟨y, hy⟩
        exact ⟨x, y, hy⟩
      -- Subcase A: fractional self-loop `c.f x x % M ≠ 0`
      by_cases hloop : ∃ x, c.f x x % M ≠ 0
      · rcases hloop with ⟨x, hx⟩
        let newVal := M * (c.f x x / M + 1)
        have hgt : c.f x x < newVal := by
          dsimp [newVal]
          have hdiv := Nat.div_add_mod (c.f x x) M
          have hlt := Nat.mod_lt (c.f x x) hM
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hhi_new : newVal ≤ M * u x x := by
          have h1 := c.hi x x
          have hdiv := Nat.div_add_mod (c.f x x) M
          have hlt : M * (c.f x x / M) < M * u x x := by omega
          have hlt' : c.f x x / M < u x x := Nat.lt_of_mul_lt_mul_left hlt
          exact Nat.mul_le_mul_left M hlt'
        let f' : Fin N → Fin N → Nat := fun p q => if p = x ∧ q = x then newVal else c.f p q
        have hcons' : ∀ z, sumFin (fun y => f' z y) = sumFin (fun y => f' y z) := by
          intro z
          by_cases hzx : z = x
          · subst hzx
            have ho := sumFin_update (fun y => c.f z y) z newVal
            have hi := sumFin_update (fun y => c.f y z) z newVal
            have ho' : sumFin (fun y => f' z y) = sumFin (fun y => if y = z then newVal else c.f z y) :=
              sumFin_congr _ _ (fun y => by dsimp [f']; by_cases hy : y = z <;> simp [hy])
            have hi' : sumFin (fun y => f' y z) = sumFin (fun y => if y = z then newVal else c.f y z) :=
              sumFin_congr _ _ (fun y => by dsimp [f']; by_cases hy : y = z <;> simp [hy])
            have hc := c.cons z
            omega
          · have ho' : sumFin (fun y => f' z y) = sumFin (fun y => c.f z y) :=
              sumFin_congr _ _ (fun y => by dsimp [f']; simp [hzx])
            have hi' : sumFin (fun y => f' y z) = sumFin (fun y => c.f y z) :=
              sumFin_congr _ _ (fun y => by dsimp [f']; simp [hzx])
            rw [ho', hi']; exact c.cons z
        let c' : ScaledCirc N M l u :=
          ⟨f',
           fun p q => by
             dsimp [f']; by_cases h : p = x ∧ q = x
             · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]; have := c.lo q q; omega
             · simp only [h, ite_false]; exact c.lo p q,
           fun p q => by
             dsimp [f']; by_cases h : p = x ∧ q = x
             · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]; exact hhi_new
             · simp only [h, ite_false]; exact c.hi p q,
           hcons'⟩
        have hdrop : numFrac c' < numFrac c := by
          unfold numFrac
          have hsub : ∀ p q, c'.f p q % M ≠ 0 → c.f p q % M ≠ 0 := by
            intro p q hq; dsimp [c', f'] at hq
            by_cases hpq : p = x ∧ q = x
            · rcases hpq with ⟨rfl, rfl⟩; simp only [and_self, ite_true] at hq
              exact (hq (Nat.mul_mod_right M _)).elim
            · simp only [hpq, ite_false] at hq; exact hq
          have hlt_x : cardPred N (fun q => c'.f x q % M ≠ 0) <
                       cardPred N (fun q => c.f x q % M ≠ 0) :=
            cardPred_lt_of_strict_sub _ _ (hsub x) x hx (by
              dsimp [c', f']; simp [newVal, Nat.mul_mod_right])
          exact sumFin_lt_of_le_and_lt _ _ (fun p => cardPred_mono _ _ (hsub p)) x hlt_x
        rcases ih c' (by omega) with ⟨ic, hic⟩
        refine ⟨ic, Nat.le_trans ?_ hic⟩
        dsimp [c', f']; by_cases h : a₀ = x ∧ b₀ = x
        · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]; omega
        · simp [h]
      -- Subcase B: fractional anti-parallel 2-cycle `(x, y)` and `(y, x)` (`x ≠ y`)
      · by_cases h2cyc : ∃ x y, x ≠ y ∧ c.f x y % M ≠ 0 ∧ c.f y x % M ≠ 0
        · rcases h2cyc with ⟨x, y, hxy, hfx, hfy⟩
          let δ := min (M - c.f x y % M) (M - c.f y x % M)
          have hδ_pos : 0 < δ := by
            have := Nat.mod_lt (c.f x y) hM; have := Nat.mod_lt (c.f y x) hM; omega
          have hδ_xy : c.f x y + δ ≤ M * u x y := by
            have h1 := c.hi x y
            have hdiv := Nat.div_add_mod (c.f x y) M
            have hlt : M * (c.f x y / M) < M * u x y := by omega
            have hlt' : c.f x y / M < u x y := Nat.lt_of_mul_lt_mul_left hlt
            have hmul : M * (c.f x y / M + 1) ≤ M * u x y := Nat.mul_le_mul_left M hlt'
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hδle : δ ≤ M - c.f x y % M := Nat.min_le_left _ _
            omega
          have hδ_yx : c.f y x + δ ≤ M * u y x := by
            have h1 := c.hi y x
            have hdiv := Nat.div_add_mod (c.f y x) M
            have hlt : M * (c.f y x / M) < M * u y x := by omega
            have hlt' : c.f y x / M < u y x := Nat.lt_of_mul_lt_mul_left hlt
            have hmul : M * (c.f y x / M + 1) ≤ M * u y x := Nat.mul_le_mul_left M hlt'
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hδle : δ ≤ M - c.f y x % M := Nat.min_le_right _ _
            omega
          let f' : Fin N → Fin N → Nat := fun p q =>
            if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then c.f p q + δ else c.f p q
          have hcons' : ∀ z, sumFin (fun w => f' z w) = sumFin (fun w => f' w z) := by
            intro z
            by_cases hzx : z = x
            · subst hzx
              have ho' : sumFin (fun w => f' z w) = sumFin (fun w => if w = y then c.f z y + δ else c.f z w) :=
                sumFin_congr _ _ (fun w => by dsimp [f']; by_cases hw : w = y <;> simp [hw, hxy])
              have hi' : sumFin (fun w => f' w z) = sumFin (fun w => if w = y then c.f y z + δ else c.f w z) :=
                sumFin_congr _ _ (fun w => by dsimp [f']; by_cases hw : w = y <;> simp [hw, hxy])
              have ho := sumFin_update (fun w => c.f z w) y (c.f z y + δ)
              have hi := sumFin_update (fun w => c.f w z) y (c.f y z + δ)
              have hc := c.cons z; omega
            · by_cases hzy : z = y
              · subst hzy
                have ho' : sumFin (fun w => f' z w) = sumFin (fun w => if w = x then c.f z x + δ else c.f z w) :=
                  sumFin_congr _ _ (fun w => by dsimp [f']; by_cases hw : w = x <;> simp [hw, hxy.symm])
                have hi' : sumFin (fun w => f' w z) = sumFin (fun w => if w = x then c.f x z + δ else c.f w z) :=
                  sumFin_congr _ _ (fun w => by dsimp [f']; by_cases hw : w = x <;> simp [hw, hxy.symm])
                have ho := sumFin_update (fun w => c.f z w) x (c.f z x + δ)
                have hi := sumFin_update (fun w => c.f w z) x (c.f x z + δ)
                have hc := c.cons z; omega
              · have ho' : sumFin (fun w => f' z w) = sumFin (fun w => c.f z w) :=
                  sumFin_congr _ _ (fun w => by dsimp [f']; simp [hzx, hzy])
                have hi' : sumFin (fun w => f' w z) = sumFin (fun w => c.f w z) :=
                  sumFin_congr _ _ (fun w => by dsimp [f']; simp [hzx, hzy])
                rw [ho', hi']; exact c.cons z
          let c' : ScaledCirc N M l u :=
            ⟨f',
             fun p q => by
               dsimp [f']; by_cases h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
               · simp only [h, ite_true]; have := c.lo p q; omega
               · simp only [h, ite_false]; exact c.lo p q,
             fun p q => by
               dsimp [f']; by_cases h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
               · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                 · simp only [and_self, true_or, ite_true]; exact hδ_xy
                 · simp only [and_self, or_true, ite_true]; exact hδ_yx
               · simp only [h, ite_false]; exact c.hi p q,
             hcons'⟩
          -- At least one of `(x, y)` or `(y, x)` becomes `0 mod M`, and no `0 mod M` edge becomes nonzero!
          have hsub : ∀ p q, c'.f p q % M ≠ 0 → c.f p q % M ≠ 0 := by
            intro p q hq
            dsimp [c', f'] at hq
            by_cases h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfx
              · exact hfy
            · simp only [h, ite_false] at hq; exact hq
          have hkill : ∃ p q, c.f p q % M ≠ 0 ∧ c'.f p q % M = 0 := by
            by_cases hle : M - c.f x y % M ≤ M - c.f y x % M
            · refine ⟨x, y, hfx, ?_⟩
              dsimp [c', f', δ]; simp only [true_and, true_or, ite_true]
              rw [Nat.min_eq_left hle]
              have hdiv := Nat.div_add_mod (c.f x y) M
              have hlt := Nat.mod_lt (c.f x y) hM
              have : c.f x y + (M - c.f x y % M) = M * (c.f x y / M + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [this]; exact Nat.mul_mod_right M _
            · refine ⟨y, x, hfy, ?_⟩
              dsimp [c', f', δ]; simp only [true_and, or_true, ite_true]
              rw [Nat.min_eq_right (by omega)]
              have hdiv := Nat.div_add_mod (c.f y x) M
              have hlt := Nat.mod_lt (c.f y x) hM
              have : c.f y x + (M - c.f y x % M) = M * (c.f y x / M + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [this]; exact Nat.mul_mod_right M _
          have hdrop : numFrac c' < numFrac c := by
            rcases hkill with ⟨px, qx, hpx_old, hpx_new⟩
            unfold numFrac
            exact sumFin_lt_of_le_and_lt _ _ (fun p => cardPred_mono _ _ (hsub p)) px
              (cardPred_lt_of_strict_sub _ _ (hsub px) qx hpx_old (fun h => h hpx_new))
          rcases ih c' (by omega) with ⟨ic, hic⟩
          refine ⟨ic, Nat.le_trans ?_ hic⟩
          dsimp [c', f']; split <;> omega
        -- Subcase C: simple fractional graph (`hirr`, exclusive direction) => simple cycle rounding!
        · rcases hex with ⟨x₀, y₀, hxy₀⟩
          let adj : Fin N → Fin N → Prop := fun p q => c.f p q % M ≠ 0 ∨ c.f q p % M ≠ 0
          have hirr : ∀ x, ¬ adj x x := fun x h => by
            rcases h with h1 | h1 <;> exact hloop ⟨x, h1⟩
          have hsym : ∀ x y, adj x y → adj y x := fun x y h => h.symm
          have hexcl : ∀ x y, ¬ (c.f x y % M ≠ 0 ∧ c.f y x % M ≠ 0) := by
            intro x y ⟨h1, h2⟩
            by_cases hxy : x = y
            · subst hxy; exact hloop ⟨x, h1⟩
            · exact h2cyc ⟨x, y, hxy, h1, h2⟩
          have hdeg2 : ∀ v u, adj v u → ∃ w, w ≠ u ∧ adj v w := by
            intro v u hvu
            apply Classical.byContradiction; intro hno
            have hf : ∀ y, y ≠ u → c.f v y % M = 0 := fun y hy =>
              Classical.byContradiction (fun hnz => hno ⟨y, hy, Or.inl hnz⟩)
            have hg : ∀ y, y ≠ u → c.f y v % M = 0 := fun y hy =>
              Classical.byContradiction (fun hnz => hno ⟨y, hy, Or.inr hnz⟩)
            have heqm := sumFin_mod_unique (fun y => c.f v y) (fun y => c.f y v) u (c.cons v) hf hg
            rcases hvu with h1 | h2
            · exact hexcl v u ⟨h1, heqm ▸ h1⟩
            · exact hexcl v u ⟨heqm.symm ▸ h2, h2⟩
          rcases find_simple_cycle adj hirr hsym hdeg2 x₀ y₀ (Or.inl hxy₀) with
            ⟨C0, hC0_len, hC0_nd, hC0_walk, hC0_wrap⟩
          -- Orient `C` so `(a₀, b₀)` is NOT a backward edge of `C`!
          let C := if (b₀, a₀) ∈ cycleEdges C0 then C0.reverse else C0
          have hC_len : 3 ≤ C.length := by
            dsimp [C]; split
            · rw [List.length_reverse]; exact hC0_len
            · exact hC0_len
          have hC_nd : C.Nodup := by
            dsimp [C]; split
            · exact list_nodup_reverse hC0_nd
            · exact hC0_nd
          have hC_adj : ∀ p q, (p, q) ∈ cycleEdges C → adj p q := by
            have hC0_adj : ∀ p q, (p, q) ∈ cycleEdges C0 → adj p q := by
              intro p q hm
              unfold cycleEdges at hm
              cases hhd : C0.head? with
              | none => rw [hhd] at hm; simp at hm
              | some a =>
                cases hlt : C0.getLast? with
                | none => rw [hhd, hlt] at hm; simp at hm
                | some b =>
                  rw [hhd, hlt] at hm hC0_wrap
                  simp only [List.mem_cons] at hm
                  rcases hm with heq | hw
                  · cases heq; exact hC0_wrap
                  · exact mem_walkEdges_isWalk hC0_walk hw
            intro p q hm
            dsimp [C] at hm
            by_cases hrev : (b₀, a₀) ∈ cycleEdges C0
            · simp only [hrev, ite_true] at hm
              rw [mem_cycleEdges_reverse] at hm
              exact hsym q p (hC0_adj q p hm)
            · simp only [hrev, ite_false] at hm
              exact hC0_adj p q hm
          have hC_props := cycle_props C hC_len hC_nd
          have hno_bwd_a0 : (b₀, a₀) ∉ cycleEdges C := by
            dsimp [C]
            by_cases hrev : (b₀, a₀) ∈ cycleEdges C0
            · simp only [hrev, ite_true]
              intro hm; rw [mem_cycleEdges_reverse] at hm
              exact (cycle_props C0 hC0_len hC0_nd).1 b₀ a₀ hrev hm
            · intro hm
              have hm' : (b₀, a₀) ∈ cycleEdges C0 := by
                have heq : (if (b₀, a₀) ∈ cycleEdges C0 then C0.reverse else C0) = C0 :=
                  ite_eq_right_iff.mpr (fun hp => (hrev hp).elim)
                rw [heq] at hm; exact hm
              exact hrev hm'
          -- Define forward and backward edges on `C`
          let fwd : Fin N → Fin N → Prop := fun p q => (p, q) ∈ cycleEdges C ∧ c.f p q % M ≠ 0
          let bwd : Fin N → Fin N → Prop := fun p q => (q, p) ∈ cycleEdges C ∧ c.f p q % M ≠ 0
          -- Compute the slack of each cycle step `(p, q) ∈ cycleEdges C`
          let stepSlack : Fin N × Fin N → Nat := fun e =>
            if c.f e.1 e.2 % M ≠ 0 then M - c.f e.1 e.2 % M else c.f e.2 e.1 % M
          have hCE_ne : cycleEdges C ≠ [] := by
            cases hCeq : C with
            | nil => rw [hCeq] at hC_len; simp at hC_len
            | cons a rest =>
              have hlt : (a :: rest).getLast? ≠ none := by
                intro hn; rw [List.getLast?_eq_none_iff] at hn; cases hn
              unfold cycleEdges
              cases hgl : (a :: rest).getLast? with
              | none => exact (hlt hgl).elim
              | some b => simp
          let slacks := (cycleEdges C).map stepSlack
          have hslacks_ne : slacks ≠ [] := by
            dsimp [slacks]; intro h; exact hCE_ne (List.map_eq_nil_iff.mp h)
          let δ := listMinPos slacks
          have hδ_mem : ∃ e ∈ cycleEdges C, stepSlack e = δ := by
            have hm := listMinPos_mem hslacks_ne
            dsimp [slacks] at hm
            rcases List.mem_map.mp hm with ⟨e, he, hse⟩
            exact ⟨e, he, hse⟩
          have hδ_le : ∀ e ∈ cycleEdges C, δ ≤ stepSlack e := fun e he =>
            listMinPos_le (List.mem_map.mpr ⟨e, he, rfl⟩)
          have hδ_pos : 0 < δ := by
            rcases hδ_mem with ⟨⟨p, q⟩, hpq, heq⟩
            rw [← heq]; dsimp [stepSlack]
            by_cases h1 : c.f p q % M ≠ 0
            · rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim)]
              have := Nat.mod_lt (c.f p q) hM; omega
            · rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim)]
              have h2 : c.f q p % M ≠ 0 := (hC_adj p q hpq).resolve_left h1
              exact Nat.pos_of_ne_zero h2
          -- Update `f'` by `+δ` on `fwd`, `-δ` on `bwd`
          let f' : Fin N → Fin N → Nat := fun p q =>
            if fwd p q then c.f p q + δ
            else if bwd p q then c.f p q - δ
            else c.f p q
          have hdisj_fb : ∀ p q, ¬ (fwd p q ∧ bwd p q) := by
            intro p q ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
            exact hC_props.1 p q h1 h2
          have hfwd_hi : ∀ p q, fwd p q → c.f p q + δ ≤ M * u p q := by
            intro p q ⟨hm, hnz⟩
            have hle := hδ_le (p, q) hm
            dsimp [stepSlack] at hle
            rw [ite_eq_left_iff.mpr (fun hn => (hn hnz).elim)] at hle
            have h1 := c.hi p q
            have hdiv := Nat.div_add_mod (c.f p q) M
            have hlt : M * (c.f p q / M) < M * u p q := by omega
            have hlt' : c.f p q / M < u p q := Nat.lt_of_mul_lt_mul_left hlt
            have hmul : M * (c.f p q / M + 1) ≤ M * u p q := Nat.mul_le_mul_left M hlt'
            rw [Nat.mul_add, Nat.mul_one] at hmul; omega
          have hbwd_lo : ∀ p q, bwd p q → M * l p q + δ ≤ c.f p q := by
            intro p q ⟨hm, hnz⟩
            have hle := hδ_le (q, p) hm
            have hnot_qp : ¬ (c.f q p % M ≠ 0) := fun h => hexcl q p ⟨h, hnz⟩
            dsimp [stepSlack] at hle; simp only [hnot_qp, ite_false] at hle
            have h1 := c.lo p q
            have hdiv := Nat.div_add_mod (c.f p q) M
            have hge : M * l p q ≤ M * (c.f p q / M) := by
              have hlt := Nat.mod_lt (c.f p q) hM
              have hlt2 : M * l p q < M * (c.f p q / M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
              have hlt3 : l p q < c.f p q / M + 1 := Nat.lt_of_mul_lt_mul_left hlt2
              exact Nat.mul_le_mul_left M (by omega)
            omega
          -- Conservation at every vertex `v`!
          have hcons' : ∀ v, sumFin (fun w => f' v w) = sumFin (fun w => f' w v) := by
            intro v
            have hout : sumFin (fun w => f' v w) + δ * cardPred N (fun w => bwd v w) =
                sumFin (fun w => c.f v w) + δ * cardPred N (fun w => fwd v w) := by
              unfold cardPred
              rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
              apply sumFin_congr; intro w
              dsimp [f']
              by_cases hf : fwd v w
              · have hnb : ¬ bwd v w := fun hb => hdisj_fb v w ⟨hf, hb⟩
                simp [hf, hnb]
              · by_cases hb : bwd v w
                · have hlo := hbwd_lo v w hb
                  simp [hf, hb]; omega
                · simp [hf, hb]
            have hin : sumFin (fun w => f' w v) + δ * cardPred N (fun w => bwd w v) =
                sumFin (fun w => c.f w v) + δ * cardPred N (fun w => fwd w v) := by
              unfold cardPred
              rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
              apply sumFin_congr; intro w
              dsimp [f']
              by_cases hf : fwd w v
              · have hnb : ¬ bwd w v := fun hb => hdisj_fb w v ⟨hf, hb⟩
                simp [hf, hnb]
              · by_cases hb : bwd w v
                · have hlo := hbwd_lo w v hb
                  simp [hf, hb]; omega
                · simp [hf, hb]
            have hce_out : cardPred N (fun w => fwd v w) + cardPred N (fun w => bwd w v) =
                cardPred N (fun w => (v, w) ∈ cycleEdges C) := by
              rw [← cardPred_union_disjoint]
              · apply cardPred_congr; intro w
                dsimp [fwd, bwd]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h
                  rcases hC_adj v w h with h1 | h2
                  · exact Or.inl ⟨h, h1⟩
                  · exact Or.inr ⟨h, h2⟩
              · intro w ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact hexcl v w ⟨h1, h2⟩
            have hce_in : cardPred N (fun w => fwd w v) + cardPred N (fun w => bwd v w) =
                cardPred N (fun w => (w, v) ∈ cycleEdges C) := by
              rw [← cardPred_union_disjoint]
              · apply cardPred_congr; intro w
                dsimp [fwd, bwd]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h
                  rcases hC_adj w v h with h1 | h2
                  · exact Or.inl ⟨h, h1⟩
                  · exact Or.inr ⟨h, h2⟩
              · intro w ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact hexcl w v ⟨h1, h2⟩
            have hbal := hC_props.2 v
            have hc := c.cons v
            have hmul_bal : δ * cardPred N (fun w => fwd v w) + δ * cardPred N (fun w => bwd w v) =
                            δ * cardPred N (fun w => fwd w v) + δ * cardPred N (fun w => bwd v w) := by
              rw [← Nat.mul_add, ← Nat.mul_add, hce_out, hce_in, hbal]
            omega
          let c' : ScaledCirc N M l u :=
            ⟨f',
             fun p q => by
               dsimp [f']; by_cases hf : fwd p q
               · simp only [hf, ite_true]; have := c.lo p q; omega
               · simp only [hf, ite_false]; by_cases hb : bwd p q
                 · simp only [hb, ite_true]; have := hbwd_lo p q hb; omega
                 · simp only [hb, ite_false]; exact c.lo p q,
             fun p q => by
               dsimp [f']; by_cases hf : fwd p q
               · simp only [hf, ite_true]; exact hfwd_hi p q hf
               · simp only [hf, ite_false]; by_cases hb : bwd p q
                 · simp only [hb, ite_true]; have := c.hi p q; omega
                 · simp only [hb, ite_false]; exact c.hi p q,
             hcons'⟩
          -- `numFrac c' < numFrac c`
          have hsub : ∀ p q, c'.f p q % M ≠ 0 → c.f p q % M ≠ 0 := by
            intro p q hq
            dsimp [c', f'] at hq
            by_cases hf : fwd p q
            · exact hf.2
            · simp only [hf, ite_false] at hq
              by_cases hb : bwd p q
              · exact hb.2
              · simp only [hb, ite_false] at hq; exact hq
          have hkill : ∃ p q, c.f p q % M ≠ 0 ∧ c'.f p q % M = 0 := by
            rcases hδ_mem with ⟨⟨p, q⟩, hpq, hse⟩
            by_cases h1 : c.f p q % M ≠ 0
            · refine ⟨p, q, h1, ?_⟩
              have hf : fwd p q := ⟨hpq, h1⟩
              dsimp [c', f']; simp only [hf, ite_true]
              dsimp [stepSlack] at hse
              have hδ_eq : δ = M - c.f p q % M := by
                have hif : (if c.f p q % M ≠ 0 then M - c.f p q % M else c.f q p % M) = M - c.f p q % M :=
                  ite_eq_left_iff.mpr (fun hn => (hn h1).elim)
                exact hse.symm.trans hif
              rw [hδ_eq]
              have hdiv := Nat.div_add_mod (c.f p q) M
              have hlt := Nat.mod_lt (c.f p q) hM
              have : c.f p q + (M - c.f p q % M) = M * (c.f p q / M + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [this]; exact Nat.mul_mod_right M _
            · have h2 : c.f q p % M ≠ 0 := (hC_adj p q hpq).resolve_left h1
              refine ⟨q, p, h2, ?_⟩
              have hb : bwd q p := ⟨hpq, h2⟩
              have hnf : ¬ fwd q p := fun hf => hdisj_fb q p ⟨hf, hb⟩
              dsimp [c', f']; simp only [hnf, hb, ite_false, ite_true]
              dsimp [stepSlack] at hse
              have hδ_eq : δ = c.f q p % M := by
                have hif : (if c.f p q % M ≠ 0 then M - c.f p q % M else c.f q p % M) = c.f q p % M :=
                  ite_eq_right_iff.mpr (fun hp => (h1 hp).elim)
                exact hse.symm.trans hif
              rw [hδ_eq]
              have hdiv := Nat.div_add_mod (c.f q p) M
              have : c.f q p - c.f q p % M = M * (c.f q p / M) := by omega
              rw [this]; exact Nat.mul_mod_right M _
          have hdrop : numFrac c' < numFrac c := by
            rcases hkill with ⟨px, qx, hpx_old, hpx_new⟩
            unfold numFrac
            exact sumFin_lt_of_le_and_lt _ _ (fun p => cardPred_mono _ _ (hsub p)) px
              (cardPred_lt_of_strict_sub _ _ (hsub px) qx hpx_old (fun h => h hpx_new))
          rcases ih c' (by omega) with ⟨ic, hic⟩
          refine ⟨ic, Nat.le_trans ?_ hic⟩
          dsimp [c', f']
          have hnb0 : ¬ bwd a₀ b₀ := fun hb => hno_bwd_a0 hb.1
          by_cases hf0 : fwd a₀ b₀
          · simp only [hf0, ite_true]; omega
          · simp [hf0, hnb0]

/-- Standard Hoffman's Circulation Integrality Theorem (discarding the marked edge). -/
theorem hoffman_circulation {N M : Nat} (hM : 0 < M) (hN : 0 < N)
    {l u : Fin N → Fin N → Nat} (c : ScaledCirc N M l u) :
    Nonempty (IntCirc N l u) := by
  rcases hoffman_circulation_monotone hM c ⟨0, hN⟩ ⟨0, hN⟩ with ⟨ic, _⟩
  exact ⟨ic⟩

end Griggs
