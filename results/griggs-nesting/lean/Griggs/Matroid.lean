import Griggs.N123

/-!
# Matroid Structure on `N_123` Big Vertices (`lem:matroid`(b)–(c))

Proves **Lemma 2(b)–(c) (`lem:matroid`)** in Lean:
- `n123_exchange`: Basis exchange on `B(F) = {y ∈ L_3 : F(v3 y, t) = ⌊r1/r3⌋ + 1}`
  via residual-path augmentation on `N_123 \ {s, t}` (zero external hypotheses).
- `n123_rank_lower_bound`: Linear rank lower bound `t * |Y| ≤ r3 * max_F |B(F) ∩ Y|`
  via `hoffman_circulation_monotone` on the 1-extra-vertex network `N_123(Y)`
  (zero external hypotheses).
- `n123_matroid`: Packages `B(F)` into a `FinMatroid r3` with `HasLinearRankLowerBound t`.
- `n123_edmonds_pack_bases` / `n123_edmonds_cover_bases`: Derive `⌊r3 / t⌋` pairwise disjoint
  bases (using `EdmondsPackingHyp` via `edmonds_disjoint_bases`) and two covering bases when
  `2 t ≥ r3` (using `EdmondsPartitionHyp` via `edmonds_covering_bases`), with flow-level
  wrappers `n123_edmonds_pack_flows` and `n123_edmonds_cover_flows` for `AppendixB.lean`.
-/

namespace Griggs

open Classical

/-! ## Part 1: Simple Residual-Path Extraction and Basis Exchange -/

/-- Reachability in a directed graph `E : Fin N → Fin N → Prop`. -/
private inductive DirReach {N : Nat} (E : Fin N → Fin N → Prop) (src : Fin N) : Fin N → Prop where
  | refl : DirReach E src src
  | step {a b : Fin N} : DirReach E src a → E a b → DirReach E src b

/-- A valid directed path `p : List (Fin N)` in `E` from `src` to `dst`. -/
private def IsDirPath {N : Nat} (E : Fin N → Fin N → Prop) : List (Fin N) → Fin N → Fin N → Prop
  | [], _, _ => False
  | [x], src, dst => x = src ∧ x = dst
  | a :: b :: rest, src, dst => a = src ∧ E a b ∧ IsDirPath E (b :: rest) b dst

private theorem dirPath_mem_head {N : Nat} {E : Fin N → Fin N → Prop} {p : List (Fin N)} {s d : Fin N}
    (hp : IsDirPath E p s d) : s ∈ p := by
  cases p with
  | nil => exact hp.elim
  | cons a rest =>
    cases rest with
    | nil => rcases hp with ⟨rfl, _⟩; exact List.Mem.head _
    | cons b rest' => rcases hp with ⟨rfl, _, _⟩; exact List.Mem.head _

private theorem dirPath_mem_last {N : Nat} {E : Fin N → Fin N → Prop} {p : List (Fin N)} {s d : Fin N}
    (hp : IsDirPath E p s d) : d ∈ p := by
  induction p generalizing s with
  | nil => exact hp.elim
  | cons a rest ih =>
    cases rest with
    | nil => rcases hp with ⟨_, rfl⟩; exact List.Mem.head _
    | cons b rest' =>
      rcases hp with ⟨_, _, hrest⟩
      exact List.Mem.tail a (ih hrest)

/-- Given a `DirReach E src dst`, extract a simple (`Nodup`) directed path from `src` to `dst`. -/
private theorem exists_nodup_dirPath {N : Nat} {E : Fin N → Fin N → Prop} {src dst : Fin N}
    (hr : DirReach E src dst) : ∃ p : List (Fin N), p.Nodup ∧ IsDirPath E p src dst := by
  -- Helper: splice out cycles from any path
  have htrim : ∀ (p : List (Fin N)) (s d : Fin N), IsDirPath E p s d →
      ∃ q : List (Fin N), q.Nodup ∧ IsDirPath E q s d := by
    intro p
    induction p with
    | nil => intro s d h; exact h.elim
    | cons a rest ih =>
      intro s d hp
      cases rest with
      | nil =>
        rcases hp with ⟨rfl, rfl⟩
        exact ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, rfl⟩
      | cons b rest' =>
        rcases hp with ⟨rfl, hab, hrest⟩
        rcases ih b d hrest with ⟨q, hqnd, hqp⟩
        by_cases hmem : a ∈ q
        · -- `a` already appears in `q`: take the suffix starting at `a`!
          have hsuf : ∀ (l : List (Fin N)) (u : Fin N), l.Nodup → IsDirPath E l u d → a ∈ l →
              ∃ q' : List (Fin N), q'.Nodup ∧ IsDirPath E q' a d := by
            intro l
            induction l with
            | nil => intro u _ _ h; cases h
            | cons x xs ihl =>
              intro u hnd hl hm
              by_cases hxa : x = a
              · subst hxa
                cases xs with
                | nil => rcases hl with ⟨_, rfl⟩; exact ⟨[x], hnd, rfl, rfl⟩
                | cons y ys => rcases hl with ⟨_, hxy, hy⟩; exact ⟨x :: y :: ys, hnd, rfl, hxy, hy⟩
              · cases xs with
                | nil =>
                  cases hm with
                  | head => exact (hxa rfl).elim
                  | tail _ h => cases h
                | cons y ys =>
                  rcases hl with ⟨_, _, hys⟩
                  have hma : a ∈ y :: ys := by
                    cases hm with
                    | head => exact (hxa rfl).elim
                    | tail _ h => exact h
                  exact ihl y (List.nodup_cons.mp hnd).2 hys hma
          exact hsuf q b hqnd hqp hmem
        · cases q with
          | nil => exact hqp.elim
          | cons q0 qs =>
            have hq0b : q0 = b := by
              cases qs with
              | nil => exact hqp.1
              | cons _ _ => exact hqp.1
            subst hq0b
            exact ⟨a :: q0 :: qs, List.nodup_cons.mpr ⟨hmem, hqnd⟩, rfl, hab, hqp⟩
  -- Build a (possibly non-simple) path by induction on `hr`
  have hraw : ∃ p : List (Fin N), IsDirPath E p src dst := by
    induction hr with
    | refl => exact ⟨[src], rfl, rfl⟩
    | @step a b _ hab ih =>
      rcases ih with ⟨p, hp⟩
      -- Append `b` to `p`
      have happ : ∀ (l : List (Fin N)) (u : Fin N), IsDirPath E l u a →
          ∃ l', IsDirPath E l' u b := by
        intro l
        induction l with
        | nil => intro u h; exact h.elim
        | cons x xs ihl =>
          intro u hl
          cases xs with
          | nil => rcases hl with ⟨rfl, rfl⟩; exact ⟨[x, b], rfl, hab, rfl, rfl⟩
          | cons y ys =>
            rcases hl with ⟨rfl, hxy, hys⟩
            rcases ihl y hys with ⟨l', hl'⟩
            cases l' with
            | nil => exact hl'.elim
            | cons z zs =>
              have hzy : z = y := by cases zs with | nil => exact hl'.1 | cons _ _ => exact hl'.1
              subst hzy
              exact ⟨x :: z :: zs, rfl, hxy, hl'⟩
      exact happ p src hp
  rcases hraw with ⟨p, hp⟩
  exact htrim p src dst hp

/-- Helper: updating a single entry `(a, b)` of a 2D flow `F` by `+1` or `-1` changes row/column sums cleanly. -/
private theorem sumFin_inc_entry {N : Nat} (F : Fin N → Fin N → Nat) (a b : Fin N) :
    let F' : Fin N → Fin N → Nat := fun x y => if x = a ∧ y = b then F x y + 1 else F x y
    (∀ w, sumFin (fun y => F' w y) = sumFin (fun y => F w y) + if w = a then 1 else 0) ∧
    (∀ w, sumFin (fun x => F' x w) = sumFin (fun x => F x w) + if w = b then 1 else 0) := by
  intro F'
  constructor
  · intro w
    by_cases hwa : w = a
    · subst hwa
      have heq : (fun y => F' w y) = (fun y => if y = b then F w b + 1 else F w y) := by
        funext y; dsimp [F']; by_cases hy : y = b <;> simp [hy]
      rw [heq]; simp only [ite_true]
      have hu := sumFin_update (fun y => F w y) b (F w b + 1)
      omega
    · simp only [hwa, ite_false, Nat.add_zero]
      apply sumFin_congr; intro y; dsimp [F']; simp only [hwa, false_and, ite_false]
  · intro w
    by_cases hwb : w = b
    · subst hwb
      have heq : (fun x => F' x w) = (fun x => if x = a then F a w + 1 else F x w) := by
        funext x; dsimp [F']; by_cases hx : x = a <;> simp [hx]
      rw [heq]; simp only [ite_true]
      have hu := sumFin_update (fun x => F x w) a (F a w + 1)
      omega
    · simp only [hwb, ite_false, Nat.add_zero]
      apply sumFin_congr; intro x; dsimp [F']; simp only [hwb, and_false, ite_false]

private theorem sumFin_dec_entry {N : Nat} (F : Fin N → Fin N → Nat) (a b : Fin N) (hpos : 1 ≤ F a b) :
    let F' : Fin N → Fin N → Nat := fun x y => if x = a ∧ y = b then F x y - 1 else F x y
    (∀ w, sumFin (fun y => F' w y) + (if w = a then 1 else 0) = sumFin (fun y => F w y)) ∧
    (∀ w, sumFin (fun x => F' x w) + (if w = b then 1 else 0) = sumFin (fun x => F x w)) := by
  intro F'
  constructor
  · intro w
    by_cases hwa : w = a
    · subst hwa
      have heq : (fun y => F' w y) = (fun y => if y = b then F w b - 1 else F w y) := by
        funext y; dsimp [F']; by_cases hy : y = b <;> simp [hy]
      rw [heq]; simp only [ite_true]
      have hu := sumFin_update (fun y => F w y) b (F w b - 1)
      omega
    · simp only [hwa, ite_false, Nat.add_zero]
      apply sumFin_congr; intro y; dsimp [F']; simp only [hwa, false_and, ite_false]
  · intro w
    by_cases hwb : w = b
    · subst hwb
      have heq : (fun x => F' x w) = (fun x => if x = a then F a w - 1 else F x w) := by
        funext x; dsimp [F']; by_cases hx : x = a <;> simp [hx]
      rw [heq]; simp only [ite_true]
      have hu := sumFin_update (fun x => F x w) a (F a w - 1)
      omega
    · simp only [hwb, ite_false, Nat.add_zero]
      apply sumFin_congr; intro x; dsimp [F']; simp only [hwb, and_false, ite_false]

/-- **Basis exchange on `N_123` (`lem:matroid`(b), part 1):**
    Given two integral circulations `ic1, ic2` on `N_123` and `y1` with `ic1.F (v3 y1) t = k + 1`
    and `ic2.F (v3 y1) t = k`, there exists `y2` with `ic2.F (v3 y2) t = k + 1`, `ic1.F (v3 y2) t = k`,
    and an integral circulation `ic'` whose big set is `(B(ic1) \ {y1}) ∪ {y2}`. -/
theorem n123_exchange {r0 r1 r2 r3 : Nat} {P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)}
    (ic1 ic2 : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P))
    (y1 : Fin r3)
    (hy1_1 : ic1.F (n123Enc (.v3 y1)) (n123Enc .t) = r1 / r3 + 1)
    (hy1_2 : ic2.F (n123Enc (.v3 y1)) (n123Enc .t) = r1 / r3) :
    ∃ (y2 : Fin r3) (ic' : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P)),
      ic2.F (n123Enc (.v3 y2)) (n123Enc .t) = r1 / r3 + 1 ∧
      ic1.F (n123Enc (.v3 y2)) (n123Enc .t) = r1 / r3 ∧
      ∀ z : Fin r3,
        (ic'.F (n123Enc (.v3 z)) (n123Enc .t) = r1 / r3 + 1 ↔
          (ic1.F (n123Enc (.v3 z)) (n123Enc .t) = r1 / r3 + 1 ∧ z ≠ y1) ∨ z = y2) := by
  let N := n123Size r3 r1 r2
  let k := r1 / r3
  let s : Fin N := n123Enc .s
  let t : Fin N := n123Enc .t
  let isInt : Fin N → Prop := fun a => a ≠ s ∧ a ≠ t
  have hisInt_v3 : ∀ y : Fin r3, isInt (n123Enc (.v3 y)) := fun y =>
    ⟨fun h => by have := congrArg n123Dec h; simp [s, n123Dec_enc] at this,
     fun h => by have := congrArg n123Dec h; simp [t, n123Dec_enc] at this⟩
  -- Both `ic1` and `ic2` agree on all arcs incident to `s` and all arcs leaving `t`
  have hzero_hi : ∀ (ic : IntCirc N (n123Lo r3 r1 r2) (n123Hi P)) (a b : Fin N),
      n123HiN P (n123Dec a) (n123Dec b) = 0 → ic.F a b = 0 := fun ic a b h => by
    have := ic.hi a b; dsimp [n123Hi] at this; omega
  have h_s_eq : ∀ w : Fin N, isInt w → ic1.F s w = ic2.F s w ∧ ic1.F w s = 0 ∧ ic2.F w s = 0 := by
    intro w _
    cases hw : n123Dec w with
    | s => exfalso; exact (‹isInt w›).1 (by rw [← n123Enc_dec w, hw])
    | t => exfalso; exact (‹isInt w›).2 (by rw [← n123Enc_dec w, hw])
    | v1 u =>
      have h1a := ic1.lo s w; have h1b := ic1.hi s w
      have h2a := ic2.lo s w; have h2b := ic2.hi s w
      simp only [n123Lo, n123Hi, s, n123Dec_enc, hw, n123LoN, n123HiN] at h1a h1b h2a h2b
      refine ⟨by dsimp [s]; omega,
        hzero_hi ic1 w s (by rw [hw, n123Dec_enc]; rfl),
        hzero_hi ic2 w s (by rw [hw, n123Dec_enc]; rfl)⟩
    | v2i _ | v2o _ | v3 _ =>
      refine ⟨by rw [hzero_hi ic1 s w (by simp [s, n123Dec_enc, hw, n123HiN]),
                     hzero_hi ic2 s w (by simp [s, n123Dec_enc, hw, n123HiN])],
        hzero_hi ic1 w s (by simp [s, n123Dec_enc, hw, n123HiN]),
        hzero_hi ic2 w s (by simp [s, n123Dec_enc, hw, n123HiN])⟩
  have h_t_in0 : ∀ w : Fin N, isInt w → ic1.F t w = 0 ∧ ic2.F t w = 0 := fun w hw => by
    cases hdw : n123Dec w with
    | s => exact (hw.1 (by rw [← n123Enc_dec w, hdw])).elim
    | t => exact (hw.2 (by rw [← n123Enc_dec w, hdw])).elim
    | v1 _ | v2i _ | v2o _ | v3 _ =>
      exact ⟨hzero_hi ic1 t w (by simp [t, n123Dec_enc, hdw, n123HiN]),
             hzero_hi ic2 t w (by simp [t, n123Dec_enc, hdw, n123HiN])⟩
  have h_wt0_nonv3 : ∀ w : Fin N, isInt w → (∀ y : Fin r3, n123Dec w ≠ .v3 y) →
      ic1.F w t = 0 ∧ ic2.F w t = 0 := fun w hw hnv3 => by
    cases hdw : n123Dec w with
    | s => exact (hw.1 (by rw [← n123Enc_dec w, hdw])).elim
    | t => exact (hw.2 (by rw [← n123Enc_dec w, hdw])).elim
    | v3 y => exact (hnv3 y hdw).elim
    | v1 _ | v2i _ | v2o _ =>
      exact ⟨hzero_hi ic1 w t (by simp [t, n123Dec_enc, hdw, n123HiN]),
             hzero_hi ic2 w t (by simp [t, n123Dec_enc, hdw, n123HiN])⟩
  -- Residual flow `res` on internal vertices
  let res : Fin N → Fin N → Nat := fun a b =>
    if isInt a ∧ isInt b then (ic2.F a b - ic1.F a b) + (ic1.F b a - ic2.F b a) else 0
  have hres_edge : ∀ a b : Fin N, isInt a → isInt b →
      res a b + ic1.F a b + ic2.F b a = res b a + ic2.F a b + ic1.F b a := fun a b ha hb => by
    dsimp [res]; simp only [ha, hb, and_self, ite_true]; omega
  -- Pure-`Nat` node balance of `res` at every internal vertex `w`!
  have hres_bal : ∀ w : Fin N, isInt w →
      sumFin (fun b => res w b) + ic2.F w t = sumFin (fun b => res b w) + ic1.F w t := by
    intro w hw
    have hterm : ∀ b : Fin N,
        res w b + ic1.F w b + ic2.F b w + (if b = t then ic2.F w t else 0) =
        res b w + ic2.F w b + ic1.F b w + (if b = t then ic1.F w t else 0) := by
      intro b
      by_cases hbs : b = s
      · subst hbs
        have hres0 : res w s = 0 := by dsimp [res]; simp [isInt]
        have hres0' : res s w = 0 := by dsimp [res]; simp [isInt]
        have hst : s ≠ t := fun h => by have := congrArg Fin.val h; simp [s, t, n123Enc] at this
        have hse := h_s_eq w hw
        simp only [hst, ite_false, Nat.add_zero, hres0, hres0']; omega
      · by_cases hbt : b = t
        · subst hbt
          have hres0 : res w t = 0 := by dsimp [res]; simp [isInt]
          have hres0' : res t w = 0 := by dsimp [res]; simp [isInt]
          have hte := h_t_in0 w hw
          simp only [ite_true, hres0, hres0']; omega
        · have hb_int : isInt b := ⟨hbs, hbt⟩
          simp only [hbt, ite_false, Nat.add_zero]
          exact hres_edge w b hw hb_int
    have hsum_eq := sumFin_congr _ _ hterm
    simp only [sumFin_add] at hsum_eq
    have h1 : sumFin (fun b => ic1.F w b) = sumFin (fun b => ic1.F b w) := ic1.cons w
    have h2 : sumFin (fun b => ic2.F w b) = sumFin (fun b => ic2.F b w) := ic2.cons w
    have ht1 : sumFin (fun b : Fin N => if b = t then ic2.F w t else 0) = ic2.F w t := by
      rw [sumFin_eq_single _ t (fun b hb => by simp [hb])]; simp
    have ht2 : sumFin (fun b : Fin N => if b = t then ic1.F w t else 0) = ic1.F w t := by
      rw [sumFin_eq_single _ t (fun b hb => by simp [hb])]; simp
    rw [ht1, ht2, h1, h2] at hsum_eq
    have hsum_eq' : (sumFin (fun b => res w b) + ic2.F w t) +
        (sumFin (fun b => ic1.F b w) + sumFin (fun b => ic2.F b w)) =
        (sumFin (fun b => res b w) + ic1.F w t) +
        (sumFin (fun b => ic1.F b w) + sumFin (fun b => ic2.F b w)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum_eq
    exact Nat.add_right_cancel hsum_eq'
  -- Reachable set `R` from `v3 y1` in `0 < res a b`
  let E : Fin N → Fin N → Prop := fun a b => 0 < res a b
  let R : Fin N → Prop := fun w => DirReach E (n123Enc (.v3 y1)) w
  have hR_int : ∀ w, R w → isInt w := by
    intro w hr
    induction hr with
    | refl => exact hisInt_v3 y1
    | @step a b _ hab _ =>
      dsimp [E, res] at hab
      by_cases h : isInt a ∧ isInt b
      · exact h.2
      · simp only [h, ite_false] at hab; omega
  have hR_closed : ∀ a b, R a → ¬ R b → res a b = 0 := fun a b ha hnb =>
    Classical.byContradiction (fun hnz => hnb (DirReach.step ha (Nat.pos_of_ne_zero hnz)))
  -- Sum `hres_bal` over `w ∈ R` to show `∃ y2, R (v3 y2) ∧ ic1.F (v3 y2) t < ic2.F (v3 y2) t`
  have hR_out_le_in : sumFin (fun a => if R a then sumFin (fun b => res a b) else 0) ≤
      sumFin (fun b => if R b then sumFin (fun a => res a b) else 0) := by
    have hout : sumFin (fun a => if R a then sumFin (fun b => res a b) else 0) =
        sumFin (fun a => sumFin (fun b => if R a ∧ R b then res a b else 0)) := by
      apply sumFin_congr; intro a
      by_cases ha : R a
      · simp only [ha, ite_true, true_and]
        apply sumFin_congr; intro b
        by_cases hb : R b
        · simp only [hb, ite_true]
        · simp only [hb, ite_false]; exact hR_closed a b ha hb
      · simp only [ha, ite_false, false_and]; exact (sumFin_zero N).symm
    rw [hout, sumFin_swap]
    apply sumFin_le; intro b
    by_cases hb : R b
    · simp only [hb, ite_true, and_true]; apply sumFin_le; intro a; split <;> omega
    · simp only [hb, ite_false, and_false, sumFin_zero]; exact Nat.le_refl 0
  have hR_bal_sum : sumFin (fun w => if R w then sumFin (fun b => res w b) else 0) +
      sumFin (fun w => if R w then ic2.F w t else 0) =
      sumFin (fun w => if R w then sumFin (fun b => res b w) else 0) +
      sumFin (fun w => if R w then ic1.F w t else 0) := by
    rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro w
    by_cases hw : R w
    · simp only [hw, ite_true]; exact hres_bal w (hR_int w hw)
    · simp only [hw, ite_false]
  have h1_le_2 : sumFin (fun w => if R w then ic1.F w t else 0) ≤
      sumFin (fun w => if R w then ic2.F w t else 0) := by omega
  have hex_y2 : ∃ y2 : Fin r3, R (n123Enc (.v3 y2)) ∧
      ic2.F (n123Enc (.v3 y2)) t = k + 1 ∧ ic1.F (n123Enc (.v3 y2)) t = k := by
    apply Classical.byContradiction; intro hno
    -- For every `w`, if `R w` then `ic2.F w t ≤ ic1.F w t`, with strict inequality at `v3 y1`!
    have hle_all : ∀ w : Fin N, (if R w then ic2.F w t else 0) ≤ (if R w then ic1.F w t else 0) := by
      intro w
      by_cases hw : R w
      · simp only [hw, ite_true]
        cases hdw : n123Dec w with
        | s => exact ((hR_int w hw).1 (by rw [← n123Enc_dec w, hdw])).elim
        | t => exact ((hR_int w hw).2 (by rw [← n123Enc_dec w, hdw])).elim
        | v1 _ | v2i _ | v2o _ =>
          have h0 := h_wt0_nonv3 w (hR_int w hw) (fun y hy => by rw [hdw] at hy; cases hy)
          omega
        | v3 y =>
          have hweq : w = n123Enc (.v3 y) := by rw [← n123Enc_dec w, hdw]
          rw [hweq] at hw ⊢
          have h1lo := ic1.lo (n123Enc (.v3 y)) t; have h1hi := ic1.hi (n123Enc (.v3 y)) t
          have h2lo := ic2.lo (n123Enc (.v3 y)) t; have h2hi := ic2.hi (n123Enc (.v3 y)) t
          simp only [n123Lo, n123Hi, t, n123Dec_enc, n123LoN, n123HiN] at h1lo h1hi h2lo h2hi
          by_cases hgt : ic2.F (n123Enc (.v3 y)) t = k + 1 ∧ ic1.F (n123Enc (.v3 y)) t = k
          · exact (hno ⟨y, hw, hgt.1, hgt.2⟩).elim
          · dsimp [k, t] at hgt ⊢; omega
      · simp only [hw, ite_false]; exact Nat.le_refl 0
    have h2_lt_1 : sumFin (fun w => if R w then ic2.F w t else 0) <
        sumFin (fun w => if R w then ic1.F w t else 0) := by
      have hRy1 : R (n123Enc (.v3 y1)) := DirReach.refl
      have hu1 := sumFin_update (fun w => if R w then ic1.F w t else 0) (n123Enc (.v3 y1)) 0
      have hu2 := sumFin_update (fun w => if R w then ic2.F w t else 0) (n123Enc (.v3 y1)) 0
      simp only [hRy1, ite_true, Nat.add_zero] at hu1 hu2
      rw [← hu1, ← hu2]
      have hrest : sumFin (fun y => if y = n123Enc (.v3 y1) then 0 else if R y then ic2.F y t else 0) ≤
          sumFin (fun y => if y = n123Enc (.v3 y1) then 0 else if R y then ic1.F y t else 0) :=
        sumFin_le _ _ (fun y => by
          by_cases hy : y = n123Enc (.v3 y1)
          · simp only [hy, ite_true]; exact Nat.le_refl 0
          · simp only [hy, ite_false]; exact hle_all y)
      have hlt_y1 : ic2.F (n123Enc (.v3 y1)) t < ic1.F (n123Enc (.v3 y1)) t := by
        have h1 : ic1.F (n123Enc (.v3 y1)) t = r1 / r3 + 1 := hy1_1
        have h2 : ic2.F (n123Enc (.v3 y1)) t = r1 / r3 := hy1_2
        omega
      exact Nat.add_lt_add_of_le_of_lt hrest hlt_y1
    omega
  rcases hex_y2 with ⟨y2, hRy2, hy2_2, hy2_1⟩
  -- Extract a simple (`Nodup`) directed path `p` from `v3 y1` to `v3 y2` in `E`
  rcases exists_nodup_dirPath hRy2 with ⟨p, hp_nd, hp_path⟩
  -- Augmenting `ic1.F` along any simple path `q` of `E`-edges from `u` to `v`:
  have haug_path : ∀ (q : List (Fin N)) (u v : Fin N), q.Nodup → IsDirPath E q u v →
      ∃ F' : Fin N → Fin N → Nat,
        (∀ x y, n123Lo r3 r1 r2 x y ≤ F' x y ∧ F' x y ≤ n123Hi P x y) ∧
        (∀ x y, (x ∉ q ∨ y ∉ q) → F' x y = ic1.F x y) ∧
        (∀ w, sumFin (fun y => F' w y) + (if w = v then 1 else 0) =
              sumFin (fun x => F' x w) + (if w = u then 1 else 0)) := by
    intro q
    induction q with
    | nil => intro u v _ h; exact h.elim
    | cons a rest ih =>
      intro u v hnd hpath
      cases rest with
      | nil =>
        rcases hpath with ⟨rfl, rfl⟩
        exact ⟨ic1.F, fun x y => ⟨ic1.lo x y, ic1.hi x y⟩, fun _ _ _ => rfl, fun w => by rw [ic1.cons w]⟩
      | cons b rest' =>
        rcases hpath with ⟨rfl, hab, hrest⟩
        rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, hrest_nd⟩
        rcases ih b v hrest_nd hrest with ⟨F1, hF1_bnd, hF1_unmod, hF1_cons⟩
        have hab_int : isInt a ∧ isInt b := by
          dsimp [E, res] at hab
          by_cases h : isInt a ∧ isInt b
          · exact h
          · simp only [h, ite_false] at hab; omega
        have hab_pos : ic1.F a b < ic2.F a b ∨ ic2.F b a < ic1.F b a := by
          dsimp [E, res] at hab; simp only [hab_int.1, hab_int.2, and_self, ite_true] at hab; omega
        have hF1_ab : F1 a b = ic1.F a b := hF1_unmod a b (Or.inl ha_not_mem)
        have hF1_ba : F1 b a = ic1.F b a := hF1_unmod b a (Or.inr ha_not_mem)
        rcases hab_pos with hfwd | hbwd
        · -- Forward edge `a → b`: set `F2 a b = F1 a b + 1`!
          let F2 : Fin N → Fin N → Nat := fun x y => if x = a ∧ y = b then F1 x y + 1 else F1 x y
          have hinc := sumFin_inc_entry F1 a b
          refine ⟨F2, ?_, ?_, ?_⟩
          · intro x y; dsimp [F2]
            by_cases hxy : x = a ∧ y = b
            · rcases hxy with ⟨hx, hy⟩; subst x; subst y; simp only [and_self, ite_true, hF1_ab]
              exact ⟨Nat.le_trans (ic1.lo a b) (by omega), Nat.le_trans (by omega) (ic2.hi a b)⟩
            · simp only [hxy, ite_false]; exact hF1_bnd x y
          · intro x y hnm; dsimp [F2]
            have hne : ¬ (x = a ∧ y = b) := by
              rintro ⟨hx, hy⟩; subst x; subst y; rcases hnm with hx' | hy'
              · exact hx' (List.Mem.head _)
              · exact hy' (List.Mem.tail a (List.Mem.head _))
            simp only [hne, ite_false]
            exact hF1_unmod x y (hnm.imp (fun h hm => h (List.Mem.tail a hm)) (fun h hm => h (List.Mem.tail a hm)))
          · intro w
            have ho := hinc.1 w; have hi := hinc.2 w; have hc := hF1_cons w
            change sumFin (fun y => F2 w y) = sumFin (fun y => F1 w y) + if w = a then 1 else 0 at ho
            change sumFin (fun x => F2 x w) = sumFin (fun x => F1 x w) + if w = b then 1 else 0 at hi
            omega
        · -- Backward edge `b → a`: set `F2 b a = F1 b a - 1`!
          let F2 : Fin N → Fin N → Nat := fun x y => if x = b ∧ y = a then F1 x y - 1 else F1 x y
          have hdec := sumFin_dec_entry F1 b a (by omega)
          refine ⟨F2, ?_, ?_, ?_⟩
          · intro x y; dsimp [F2]
            by_cases hxy : x = b ∧ y = a
            · rcases hxy with ⟨hx, hy⟩; subst x; subst y; simp only [and_self, ite_true, hF1_ba]
              exact ⟨Nat.le_trans (ic2.lo b a) (by omega), Nat.le_trans (by omega) (ic1.hi b a)⟩
            · simp only [hxy, ite_false]; exact hF1_bnd x y
          · intro x y hnm; dsimp [F2]
            have hne : ¬ (x = b ∧ y = a) := by
              rintro ⟨hx, hy⟩; subst x; subst y; rcases hnm with hx' | hy'
              · exact hx' (List.Mem.tail a (List.Mem.head _))
              · exact hy' (List.Mem.head _)
            simp only [hne, ite_false]
            exact hF1_unmod x y (hnm.imp (fun h hm => h (List.Mem.tail a hm)) (fun h hm => h (List.Mem.tail a hm)))
          · intro w
            have ho := hdec.1 w; have hi := hdec.2 w; have hc := hF1_cons w
            change sumFin (fun y => F2 w y) + (if w = b then 1 else 0) = sumFin (fun y => F1 w y) at ho
            change sumFin (fun x => F2 x w) + (if w = a then 1 else 0) = sumFin (fun x => F1 x w) at hi
            omega
  rcases haug_path p (n123Enc (.v3 y1)) (n123Enc (.v3 y2)) hp_nd hp_path with ⟨Fp, hFp_bnd, hFp_unmod, hFp_cons⟩
  -- Note `t ∉ p` (since every vertex on `p` is reachable from `v3 y1` hence internal!), so `Fp w t = ic1.F w t` for all `w`!
  have ht_not_mem : t ∉ p := by
    have hall_int : ∀ (q : List (Fin N)) (u v : Fin N), IsDirPath E q u v → isInt u → ∀ w ∈ q, isInt w := by
      intro q; induction q with
      | nil => intro _ _ h; exact h.elim
      | cons a rest ih =>
        intro u v hpath hu w hm
        cases rest with
        | nil =>
          rcases hpath with ⟨rfl, _⟩
          cases hm with | head => exact hu | tail _ h => cases h
        | cons b rest' =>
          rcases hpath with ⟨rfl, hab, hrest⟩
          have hb_int : isInt b := by
            dsimp [E, res] at hab
            by_cases h : isInt a ∧ isInt b
            · exact h.2
            · simp only [h, ite_false] at hab; omega
          cases hm with
          | head => exact hu
          | tail _ hm' => exact ih b v hrest hb_int w hm'
    intro ht_m
    exact (hall_int p _ _ hp_path (hisInt_v3 y1) t ht_m).2 rfl
  have hFp_wt : ∀ w, Fp w t = ic1.F w t := fun w => hFp_unmod w t (Or.inr ht_not_mem)
  have hy12_ne : y1 ≠ y2 := fun h => by subst h; dsimp [t, k] at hy2_1; omega
  have hv12_ne : (n123Enc (r0 := r3) (r1 := r1) (r2 := r2) (.v3 y1)) ≠ n123Enc (.v3 y2) := fun h => by
    have := congrArg n123Dec h; simp [n123Dec_enc] at this; exact hy12_ne this
  -- Adjust `(v3 y1, t) ↦ -1` and `(v3 y2, t) ↦ +1`!
  let F1' : Fin N → Fin N → Nat := fun x y => if x = n123Enc (.v3 y1) ∧ y = t then Fp x y - 1 else Fp x y
  have hdec1 := sumFin_dec_entry Fp (n123Enc (.v3 y1)) t (by rw [hFp_wt]; dsimp [t] at hy1_1 ⊢; omega)
  let F2' : Fin N → Fin N → Nat := fun x y => if x = n123Enc (.v3 y2) ∧ y = t then F1' x y + 1 else F1' x y
  have hinc2 := sumFin_inc_entry F1' (n123Enc (.v3 y2)) t
  let ic' : IntCirc N (n123Lo r3 r1 r2) (n123Hi P) := {
    F := F2'
    lo := fun x y => by
      dsimp [F2', F1']
      by_cases h2 : x = n123Enc (.v3 y2) ∧ y = t
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hv12_ne.symm, false_and, ite_false, hFp_wt]
        exact Nat.le_trans (ic1.lo _ _) (Nat.le_succ _)
      · simp only [h2, ite_false]
        by_cases h1 : x = n123Enc (.v3 y1) ∧ y = t
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, hFp_wt]
          simp only [n123Lo, t, n123Dec_enc, n123LoN]
          omega
        · simp only [h1, ite_false]; exact (hFp_bnd x y).1
    hi := fun x y => by
      dsimp [F2', F1']
      by_cases h2 : x = n123Enc (.v3 y2) ∧ y = t
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hv12_ne.symm, false_and, ite_false, hFp_wt]
        simp only [n123Hi, t, n123Dec_enc, n123HiN]
        dsimp [t, k] at hy2_1; omega
      · simp only [h2, ite_false]
        by_cases h1 : x = n123Enc (.v3 y1) ∧ y = t
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [and_self, ite_true]
          exact Nat.le_trans (Nat.sub_le _ 1) (hFp_bnd _ _).2
        · simp only [h1, ite_false]; exact (hFp_bnd x y).2
    cons := fun w => by
      have ho1 := hdec1.1 w; have hi1 := hdec1.2 w
      have ho2 := hinc2.1 w; have hi2 := hinc2.2 w
      have hcp := hFp_cons w
      change sumFin (fun y => F1' w y) + (if w = n123Enc (.v3 y1) then 1 else 0) = sumFin (fun y => Fp w y) at ho1
      change sumFin (fun x => F1' x w) + (if w = t then 1 else 0) = sumFin (fun x => Fp x w) at hi1
      change sumFin (fun y => F2' w y) = sumFin (fun y => F1' w y) + if w = n123Enc (.v3 y2) then 1 else 0 at ho2
      change sumFin (fun x => F2' x w) = sumFin (fun x => F1' x w) + if w = t then 1 else 0 at hi2
      omega
  }
  refine ⟨y2, ic', hy2_2, hy2_1, ?_⟩
  intro z
  change F2' (n123Enc (.v3 z)) t = k + 1 ↔ (ic1.F (n123Enc (.v3 z)) t = k + 1 ∧ z ≠ y1) ∨ z = y2
  dsimp [F2', F1']
  by_cases hz2 : z = y2
  · subst hz2
    simp only [and_self, ite_true, hv12_ne.symm, false_and, ite_false, hFp_wt, or_true, iff_true]
    exact congrArg (· + 1) hy2_1
  · have hvz2 : (n123Enc (r0 := r3) (r1 := r1) (r2 := r2) (.v3 z)) ≠ n123Enc (.v3 y2) := fun h => by
      have := congrArg n123Dec h; simp [n123Dec_enc] at this; exact hz2 this
    simp only [hvz2, false_and, ite_false, hz2, or_false]
    by_cases hz1 : z = y1
    · subst hz1
      simp only [and_self, ite_true, hFp_wt, ne_eq, not_true_eq_false, and_false, iff_false]
      dsimp [k, t] at hy1_1 ⊢; omega
    · have hvz1 : (n123Enc (r0 := r3) (r1 := r1) (r2 := r2) (.v3 z)) ≠ n123Enc (.v3 y1) := fun h => by
        have := congrArg n123Dec h; simp [n123Dec_enc] at this; exact hz1 this
      simp only [hvz1, ite_false, hFp_wt, hz1, not_false_eq_true, and_true]

/-! ## Part 2: Linear Rank Lower Bound (`lem:matroid`(b), part 2) via `hoffman_circulation_monotone` -/

/-- Extended `N_123(Y)` node type: adds one collector node `uY` routing `Y ⊆ L_3` into `t`. -/
private inductive N123YNode (r3 r1 r2 : Nat) where
  | base (n : N123Node r3 r1 r2)
  | uY
  deriving DecidableEq

private def n123YSize (r3 r1 r2 : Nat) : Nat := n123Size r3 r1 r2 + 1

private def n123YEnc {r3 r1 r2 : Nat} : N123YNode r3 r1 r2 → Fin (n123YSize r3 r1 r2)
  | .base n => ⟨(n123Enc n).val, by unfold n123YSize; exact Nat.lt_succ_of_lt (n123Enc n).isLt⟩
  | .uY => ⟨n123Size r3 r1 r2, by unfold n123YSize; omega⟩

private def n123YDec {r3 r1 r2 : Nat} (a : Fin (n123YSize r3 r1 r2)) : N123YNode r3 r1 r2 :=
  if h : a.val < n123Size r3 r1 r2 then .base (n123Dec ⟨a.val, h⟩) else .uY

private theorem n123YDec_enc {r3 r1 r2 : Nat} (x : N123YNode r3 r1 r2) : n123YDec (n123YEnc x) = x := by
  cases x with
  | base n =>
    unfold n123YEnc n123YDec
    have hlt : (n123Enc n).val < n123Size r3 r1 r2 := (n123Enc n).isLt
    simp only [hlt, dite_true]; exact congrArg N123YNode.base (n123Dec_enc n)
  | uY =>
    unfold n123YEnc n123YDec
    have hnot : ¬ (n123Size r3 r1 r2 < n123Size r3 r1 r2) := Nat.lt_irrefl _
    simp only [hnot, dite_false]

private theorem n123YEnc_dec {r3 r1 r2 : Nat} (a : Fin (n123YSize r3 r1 r2)) : n123YEnc (n123YDec a) = a := by
  unfold n123YDec
  split
  · next h =>
    dsimp [n123YEnc]; apply Fin.ext
    have := congrArg Fin.val (n123Enc_dec ⟨a.val, h⟩); exact this
  · next h =>
    dsimp [n123YEnc]; apply Fin.ext; change n123Size r3 r1 r2 = a.val; have ha := a.isLt; unfold n123YSize at ha; omega

private theorem n123YSum_single {r3 r1 r2 : Nat} (g : Fin (n123YSize r3 r1 r2) → Nat)
    (node : N123YNode r3 r1 r2) (hzero : ∀ b, n123YDec b ≠ node → g b = 0) :
    sumFin g = g (n123YEnc node) :=
  sumFin_eq_single g (n123YEnc node) (fun b hb => hzero b (fun h => hb (by rw [← n123YEnc_dec b, h])))

private theorem n123YSum_layer {r3 r1 r2 len : Nat} (g : Fin (n123YSize r3 r1 r2) → Nat)
    (ctor : Fin len → N123YNode r3 r1 r2) (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, n123YDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (n123YEnc (ctor i))) := by
  let emb : Fin len → Fin (n123YSize r3 r1 r2) := fun i => n123YEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg n123YDec h; simp only [emb, n123YDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, n123YEnc_dec]⟩)

/-- **Linear rank lower bound (`lem:matroid`(b), part 2):**
    For every `Y : Fin r3 → Prop`, there exists an integral circulation `ic` on `N_123` with
    `(r1 % r3) * |Y| ≤ r3 * |B(ic) ∩ Y|`. Uses `hoffman_circulation_monotone` (zero external hypotheses). -/
theorem n123_rank_lower_bound {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (_hr31 : r3 < r1) (hr12 : r1 < r2) (Y : Fin r3 → Prop) :
    ∃ ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P),
      (r1 % r3) * cardPred r3 Y ≤
      r3 * cardPred r3 (fun y => ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y) := by
  have hr3 : 0 < r3 := P.pos 3
  have hr1 : 0 < r1 := P.pos 1
  have hr2 : 0 < r2 := P.pos 2
  rcases uniform_nmp_flow hr1 hr2 (P.layer 1 2) (hNMP.layer_nmp (by decide)) with
    ⟨w12, hw12_supp, hw12_row, hw12_col⟩
  rcases uniform_nmp_flow hr2 hr3 (P.layer 2 3) (hNMP.layer_nmp (by decide)) with
    ⟨w23, hw23_supp, hw23_row, hw23_col⟩
  let M := r3 * r2
  have hM : 0 < M := Nat.mul_pos hr3 hr2
  let cY := cardPred r3 Y
  have hcY_le : cY ≤ r3 := cardPred_le_n r3 Y
  let loN : N123YNode r3 r1 r2 → N123YNode r3 r1 r2 → Nat
    | .base .s, .base (.v1 _) => 1
    | .base (.v3 y), .uY => if Y y then r1 / r3 else 0
    | .base (.v3 y), .base .t => if Y y then 0 else r1 / r3
    | .base .t, .base .s => r1
    | _, _ => 0
  let hiN : N123YNode r3 r1 r2 → N123YNode r3 r1 r2 → Nat
    | .base .s, .base (.v1 _) => 1
    | .base (.v1 u), .base (.v2i v) => if P.layer 1 2 u v then 1 else 0
    | .base (.v2i v), .base (.v2o v') => if v = v' then 1 else 0
    | .base (.v2o v), .base (.v3 y) => if P.layer 2 3 v y then 1 else 0
    | .base (.v3 y), .uY => if Y y then r1 / r3 + 1 else 0
    | .base (.v3 y), .base .t => if Y y then 0 else r1 / r3 + 1
    | .uY, .base .t => r1
    | .base .t, .base .s => r1
    | _, _ => 0
  let fN : N123YNode r3 r1 r2 → N123YNode r3 r1 r2 → Nat
    | .base .s, .base (.v1 _) => M
    | .base (.v1 u), .base (.v2i v) => r3 * w12 u v
    | .base (.v2i v), .base (.v2o v') => if v = v' then r3 * r1 else 0
    | .base (.v2o v), .base (.v3 y) => r1 * w23 v y
    | .base (.v3 y), .uY => if Y y then r1 * r2 else 0
    | .base (.v3 y), .base .t => if Y y then 0 else r1 * r2
    | .uY, .base .t => cY * (r1 * r2)
    | .base .t, .base .s => M * r1
    | _, _ => 0
  let lo : Fin (n123YSize r3 r1 r2) → Fin (n123YSize r3 r1 r2) → Nat := fun a b => loN (n123YDec a) (n123YDec b)
  let hi : Fin (n123YSize r3 r1 r2) → Fin (n123YSize r3 r1 r2) → Nat := fun a b => hiN (n123YDec a) (n123YDec b)
  let f : Fin (n123YSize r3 r1 r2) → Fin (n123YSize r3 r1 r2) → Nat := fun a b => fN (n123YDec a) (n123YDec b)
  have hMdiv_lo : M * (r1 / r3) ≤ r1 * r2 := by
    have h1 : r3 * (r1 / r3) ≤ r1 := Nat.mul_div_le r1 r3
    have h2 := Nat.mul_le_mul_right r2 h1
    dsimp [M]; have h3 : r3 * r2 * (r1 / r3) = r3 * (r1 / r3) * r2 := by
      rw [Nat.mul_assoc, Nat.mul_comm r2 (r1 / r3), ← Nat.mul_assoc]
    omega
  have hMdiv_hi : r1 * r2 ≤ M * (r1 / r3 + 1) := by
    have h1 : r1 ≤ r3 * (r1 / r3 + 1) := by
      have := Nat.div_add_mod r1 r3; have := Nat.mod_lt r1 hr3; rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 := Nat.mul_le_mul_right r2 h1
    dsimp [M]; have h3 : r3 * r2 * (r1 / r3 + 1) = r3 * (r1 / r3 + 1) * r2 := by
      rw [Nat.mul_assoc, Nat.mul_comm r2 (r1 / r3 + 1), ← Nat.mul_assoc]
    omega
  have hlo : ∀ a b, M * lo a b ≤ f a b := by
    intro a b; dsimp [lo, f]
    cases ha : n123YDec a with
    | uY => cases n123YDec b <;> dsimp [loN, fN] <;> exact Nat.zero_le _
    | base na =>
      cases hb : n123YDec b with
      | uY =>
        cases na <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
        split
        · exact hMdiv_lo
        · exact Nat.le_refl 0
      | base nb =>
        cases na <;> cases nb <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
        · rw [Nat.mul_one]; exact Nat.le_refl _
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl 0
          · exact hMdiv_lo
  have hhi : ∀ a b, f a b ≤ M * hi a b := by
    intro a b; dsimp [hi, f]
    cases ha : n123YDec a with
    | uY =>
      cases hb : n123YDec b with
      | uY => dsimp [hiN, fN]; exact Nat.le_refl 0
      | base nb =>
        cases nb <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
        have h1 : cY * (r1 * r2) ≤ r3 * (r1 * r2) := Nat.mul_le_mul_right (r1 * r2) hcY_le
        dsimp [M]; have h2 : r3 * r2 * r1 = r3 * (r1 * r2) := by rw [Nat.mul_assoc, Nat.mul_comm r2 r1]
        omega
    | base na =>
      cases hb : n123YDec b with
      | uY =>
        cases na <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
        split
        · exact hMdiv_hi
        · exact Nat.le_refl 0
      | base nb =>
        cases na <;> cases nb <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
        · rw [Nat.mul_one]; exact Nat.le_refl _
        · exact Nat.le_refl _
        · rename_i u v
          by_cases he : P.layer 1 2 u v
          · simp only [he, ite_true, Nat.mul_one]
            have hwle : w12 u v ≤ r1 := by have := sumFin_single_le (fun u' => w12 u' v) u; rw [hw12_col v] at this; exact this
            exact Nat.mul_le_mul_left r3 (Nat.le_trans hwle (by omega))
          · simp only [he, ite_false, Nat.mul_zero]
            have hw0 : w12 u v = 0 := Classical.byContradiction (fun hnz => he (hw12_supp u v (Nat.pos_of_ne_zero hnz)))
            rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
        · split
          · rw [Nat.mul_one]; exact Nat.mul_le_mul_left r3 (by omega)
          · exact Nat.le_refl 0
        · rename_i v y
          by_cases he : P.layer 2 3 v y
          · simp only [he, ite_true, Nat.mul_one]
            have hwle : w23 v y ≤ r3 := by have := sumFin_single_le (fun y' => w23 v y') y; rw [hw23_row v] at this; exact this
            have h1 : r1 * w23 v y ≤ r1 * r3 := Nat.mul_le_mul_left r1 hwle
            have h2 : r1 * r3 ≤ r2 * r3 := Nat.mul_le_mul_right r3 (by omega)
            dsimp [M]; rw [Nat.mul_comm r3 r2]; omega
          · simp only [he, ite_false, Nat.mul_zero]
            have hw0 : w23 v y = 0 := Classical.byContradiction (fun hnz => he (hw23_supp v y (Nat.pos_of_ne_zero hnz)))
            rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
        · split
          · exact Nat.le_refl 0
          · exact hMdiv_hi
  have hcons : ∀ a : Fin (n123YSize r3 r1 r2), sumFin (fun b => f a b) = sumFin (fun b => f b a) := by
    intro a
    cases ha : n123YDec a with
    | uY =>
      have hout : sumFin (fun b => f a b) = cY * (r1 * r2) := by
        rw [n123YSum_single _ (.base .t) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123YDec b with
          | uY => rfl
          | base nb => cases nb <;> try rfl
                       exact (hb hdb).elim)]
        simp only [f, ha, n123YDec_enc, fN]
      have hin : sumFin (fun b => f b a) = cY * (r1 * r2) := by
        rw [n123YSum_layer _ (fun y => .base (.v3 y)) (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123YDec b with
          | uY => rfl
          | base nb => cases nb <;> try rfl
                       rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, n123YDec_enc, fN]
        have h1 : sumFin (fun y : Fin r3 => if Y y then r1 * r2 else 0) = (r1 * r2) * cY := by
          dsimp [cY]; unfold cardPred; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; split <;> simp
        rw [h1, Nat.mul_comm]
      rw [hout, hin]
    | base na =>
      cases na with
      | s =>
        have hout : sumFin (fun b => f a b) = r1 * M := by
          rw [n123YSum_layer _ (fun u => .base (.v1 u)) (fun _ _ h => by cases h; rfl) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i u; exact (hb u hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]; exact sumFin_const r1 M
        have hin : sumFin (fun b => f b a) = M * r1 := by
          rw [n123YSum_single _ (.base .t) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         exact (hb hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]
        rw [hout, hin, Nat.mul_comm]
      | t =>
        have hout : sumFin (fun b => f a b) = M * r1 := by
          rw [n123YSum_single _ (.base .s) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         exact (hb hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]
        -- Inflow to `t` = `f uY t` + `∑_{y ∉ Y} (r1 * r2)` = `cY*(r1*r2) + (r3 - cY)*(r1*r2) = r3*(r1*r2)`!
        have hin : sumFin (fun b => f b a) = r3 * (r1 * r2) := by
          have hu := sumFin_update (fun b => f b a) (n123YEnc .uY) 0
          have hf_uY : f (n123YEnc .uY) a = cY * (r1 * r2) := by simp only [f, ha, n123YDec_enc, fN]
          have hrest : sumFin (fun b => if b = n123YEnc .uY then 0 else f b a) =
              cardPred r3 (fun y => ¬ Y y) * (r1 * r2) := by
            rw [n123YSum_layer _ (fun y => .base (.v3 y)) (fun _ _ h => by cases h; rfl) (fun b hb => by
              by_cases hbu : b = n123YEnc .uY
              · simp only [hbu, ite_true]
              · simp only [hbu, ite_false]; dsimp [f]; rw [ha]
                cases hdb : n123YDec b with
                | uY => exact (hbu (by rw [← n123YEnc_dec b, hdb])).elim
                | base nb => cases nb <;> try rfl
                             rename_i y; exact (hb y hdb).elim)]
            have hcon : sumFin (fun y : Fin r3 =>
                if (n123YEnc (r3 := r3) (r1 := r1) (r2 := r2) (.base (.v3 y))) = n123YEnc .uY then 0
                else f (n123YEnc (.base (.v3 y))) a) =
                sumFin (fun y : Fin r3 => if ¬ Y y then r1 * r2 else 0) := by
              apply sumFin_congr; intro y
              have hne : (n123YEnc (r3 := r3) (r1 := r1) (r2 := r2) (.base (.v3 y))) ≠ n123YEnc .uY := fun h => by
                have := congrArg n123YDec h; simp [n123YDec_enc] at this
              simp only [hne, ite_false, f, ha, n123YDec_enc, fN]
              by_cases hy : Y y <;> simp [hy]
            rw [hcon]
            have hmul : sumFin (fun y : Fin r3 => if ¬ Y y then r1 * r2 else 0) =
                (r1 * r2) * cardPred r3 (fun y => ¬ Y y) := by
              unfold cardPred; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; by_cases hy : Y y <;> simp [hy]
            rw [hmul, Nat.mul_comm]
          have hcompl := cardPred_compl Y
          have hadd : cY * (r1 * r2) + cardPred r3 (fun y => ¬ Y y) * (r1 * r2) = r3 * (r1 * r2) := by
            rw [← Nat.add_mul]; dsimp [cY]; rw [hcompl]
          omega
        rw [hout, hin]; dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm r2 r1]
      | v1 u =>
        have hout : sumFin (fun b => f a b) = r3 * r2 := by
          rw [n123YSum_layer _ (fun v => .base (.v2i v)) (fun _ _ h => by cases h; rfl) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i v; exact (hb v hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]; rw [sumFin_mul_left, hw12_row u]
        have hin : sumFin (fun b => f b a) = M := by
          rw [n123YSum_single _ (.base .s) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         exact (hb hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]
        rw [hout, hin]
      | v2i v =>
        have hout : sumFin (fun b => f a b) = r3 * r1 := by
          rw [n123YSum_single _ (.base (.v2o v)) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i v'; dsimp [fN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
          simp only [f, ha, n123YDec_enc, fN, ite_true]
        have hin : sumFin (fun b => f b a) = r3 * r1 := by
          rw [n123YSum_layer _ (fun u => .base (.v1 u)) (fun _ _ h => by cases h; rfl) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i u; exact (hb u hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]; rw [sumFin_mul_left, hw12_col v]
        rw [hout, hin]
      | v2o v =>
        have hout : sumFin (fun b => f a b) = r1 * r3 := by
          rw [n123YSum_layer _ (fun y => .base (.v3 y)) (fun _ _ h => by cases h; rfl) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i y; exact (hb y hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]; rw [sumFin_mul_left, hw23_row v]
        have hin : sumFin (fun b => f b a) = r3 * r1 := by
          rw [n123YSum_single _ (.base (.v2i v)) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i v'; dsimp [fN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
          simp only [f, ha, n123YDec_enc, fN, ite_true]
        rw [hout, hin, Nat.mul_comm]
      | v3 y =>
        have hout : sumFin (fun b => f a b) = r1 * r2 := by
          by_cases hy : Y y
          · rw [n123YSum_single _ .uY (fun b hb => by
              dsimp [f]; rw [ha]; cases hdb : n123YDec b with
              | uY => exact (hb hdb).elim
              | base nb => cases nb <;> try rfl
                           dsimp [fN]; simp only [hy, ite_true])]
            simp only [f, ha, n123YDec_enc, fN, hy, ite_true]
          · rw [n123YSum_single _ (.base .t) (fun b hb => by
              dsimp [f]; rw [ha]; cases hdb : n123YDec b with
              | uY => dsimp [fN]; simp only [hy, ite_false]
              | base nb => cases nb <;> try rfl
                           exact (hb hdb).elim)]
            simp only [f, ha, n123YDec_enc, fN, hy, ite_false]
        have hin : sumFin (fun b => f b a) = r1 * r2 := by
          rw [n123YSum_layer _ (fun v => .base (.v2o v)) (fun _ _ h => by cases h; rfl) (fun b hb => by
            dsimp [f]; rw [ha]; cases hdb : n123YDec b with
            | uY => rfl
            | base nb => cases nb <;> try rfl
                         rename_i v; exact (hb v hdb).elim)]
          simp only [f, ha, n123YDec_enc, fN]; rw [sumFin_mul_left, hw23_col y]
        rw [hout, hin]
  -- Apply `hoffman_circulation_monotone` with marked edge `(uY, t)`!
  rcases hoffman_circulation_monotone hM ⟨f, hlo, hhi, hcons⟩ (n123YEnc .uY) (n123YEnc (.base .t)) with ⟨icY, hmon⟩
  -- `cY * (r1 * r2) ≤ (r3 * r2) * icY.F uY t`, so cancel `r2`: `cY * r1 ≤ r3 * icY.F uY t`!
  have hmon' : cY * r1 ≤ r3 * icY.F (n123YEnc .uY) (n123YEnc (.base .t)) := by
    simp only [f, n123YDec_enc, fN] at hmon
    have h1 : r2 * (cY * r1) ≤ r2 * (r3 * icY.F (n123YEnc .uY) (n123YEnc (.base .t))) := by
      dsimp [M] at hmon
      have hl : r2 * (cY * r1) = cY * (r1 * r2) := by
        rw [Nat.mul_comm r2 (cY * r1), Nat.mul_assoc]
      have hr : r2 * (r3 * icY.F (n123YEnc .uY) (n123YEnc (.base .t))) =
          r3 * r2 * icY.F (n123YEnc .uY) (n123YEnc (.base .t)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r2 r3]
      omega
    exact Nat.le_of_mul_le_mul_left h1 hr2
  -- Contract `uY` back into `t` to get an `IntCirc` on `N_123`!
  have hY_zero : ∀ a b, hiN (n123YDec a) (n123YDec b) = 0 → icY.F a b = 0 := fun a b h => by
    have := icY.hi a b; dsimp [hi] at this; omega
  let embed : Fin (n123Size r3 r1 r2) → Fin (n123YSize r3 r1 r2) := fun a => n123YEnc (.base (n123Dec a))
  have hembed_dec : ∀ a, n123YDec (embed a) = .base (n123Dec a) := fun a => n123YDec_enc _
  let Fc : Fin (n123Size r3 r1 r2) → Fin (n123Size r3 r1 r2) → Nat := fun a b =>
    match n123Dec a, n123Dec b with
    | .v3 y, .t => if Y y then icY.F (n123YEnc (.base (.v3 y))) (n123YEnc .uY)
                   else icY.F (n123YEnc (.base (.v3 y))) (n123YEnc (.base .t))
    | _, _ => icY.F (embed a) (embed b)
  -- Conservation of `icY` at `uY`: `icY.F uY t = ∑_{y ∈ Y} icY.F (v3 y) uY`
  have huY_cons : icY.F (n123YEnc .uY) (n123YEnc (.base .t)) =
      sumFin (fun y : Fin r3 => if Y y then icY.F (n123YEnc (.base (.v3 y))) (n123YEnc .uY) else 0) := by
    have hc := icY.cons (n123YEnc .uY)
    rw [n123YSum_single _ (.base .t) (fun b hb => hY_zero _ _ (by
      rw [n123YDec_enc]; cases hdb : n123YDec b with
      | uY => rfl
      | base nb => cases nb <;> try rfl
                   exact (hb hdb).elim))] at hc
    rw [n123YSum_layer _ (fun y => .base (.v3 y)) (fun _ _ h => by cases h; rfl) (fun b hb => hY_zero _ _ (by
      rw [n123YDec_enc]; cases hdb : n123YDec b with
      | uY => rfl
      | base nb => cases nb <;> try rfl
                   rename_i y; exact (hb y hdb).elim))] at hc
    rw [hc]; apply sumFin_congr; intro y
    by_cases hy : Y y
    · simp only [hy, ite_true]
    · simp only [hy, ite_false]
      exact hY_zero _ _ (by rw [n123YDec_enc, n123YDec_enc]; dsimp [hiN]; simp only [hy, ite_false])
  -- Helper: sum of `g (embed b)` over `b : Fin n123Size` equals sum over `Fin n123YSize` minus the `uY` term!
  have hsum_emb : ∀ (g : Fin (n123YSize r3 r1 r2) → Nat),
      sumFin g = sumFin (fun b : Fin (n123Size r3 r1 r2) => g (embed b)) + g (n123YEnc .uY) := by
    intro g
    have hu := sumFin_update g (n123YEnc .uY) 0
    have hrest : sumFin (fun b => if b = n123YEnc .uY then 0 else g b) =
        sumFin (fun b : Fin (n123Size r3 r1 r2) => g (embed b)) := by
      have hinj : ∀ a b : Fin (n123Size r3 r1 r2), embed a = embed b → a = b := fun a b h => by
        have h1 := congrArg n123YDec h
        simp only [hembed_dec] at h1; injection h1 with h2
        rw [← n123Enc_dec a, ← n123Enc_dec b, h2]
      rw [sumFin_injection embed hinj g]
      apply sumFin_congr; intro z
      by_cases hzu : z = n123YEnc .uY
      · subst hzu
        have hnex : ¬ ∃ b, embed b = n123YEnc .uY := by
          rintro ⟨b, hb⟩; have := congrArg n123YDec hb; simp [hembed_dec, n123YDec_enc] at this
        simp only [ite_true, hnex, ite_false]
      · have hex : ∃ b, embed b = z := by
          cases hdz : n123YDec z with
          | uY => exact (hzu (by rw [← n123YEnc_dec z, hdz])).elim
          | base nb => exact ⟨n123Enc nb, by dsimp [embed]; rw [n123Dec_enc, ← hdz, n123YEnc_dec]⟩
        simp only [hzu, ite_false, hex, ite_true]
    omega
  -- Verify `IntCirc` for `Fc`!
  let ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P) := {
    F := Fc
    lo := fun a b => by
      dsimp [Fc, n123Lo]
      cases ha : n123Dec a <;> cases hb : n123Dec b <;> dsimp [n123LoN] <;> try exact Nat.zero_le _
      · have := icY.lo (embed a) (embed b); simp only [lo, hembed_dec, ha, hb, loN] at this; exact this
      · have := icY.lo (embed a) (embed b); simp only [lo, hembed_dec, ha, hb, loN] at this; exact this
      · rename_i y
        by_cases hy : Y y
        · simp only [hy, ite_true]
          have := icY.lo (n123YEnc (.base (.v3 y))) (n123YEnc .uY)
          simp only [lo, n123YDec_enc, loN, hy, ite_true] at this; exact this
        · simp only [hy, ite_false]
          have := icY.lo (n123YEnc (.base (.v3 y))) (n123YEnc (.base .t))
          simp only [lo, n123YDec_enc, loN, hy, ite_false] at this; exact this
    hi := fun a b => by
      dsimp [Fc, n123Hi]
      cases ha : n123Dec a <;> cases hb : n123Dec b <;> dsimp [n123HiN]
      all_goals try (have := icY.hi (embed a) (embed b); simp only [hi, hembed_dec, ha, hb, hiN] at this; exact this)
      · rename_i y
        by_cases hy : Y y
        · simp only [hy, ite_true]
          have := icY.hi (n123YEnc (.base (.v3 y))) (n123YEnc .uY)
          simp only [hi, n123YDec_enc, hiN, hy, ite_true] at this; exact this
        · simp only [hy, ite_false]
          have := icY.hi (n123YEnc (.base (.v3 y))) (n123YEnc (.base .t))
          simp only [hi, n123YDec_enc, hiN, hy, ite_false] at this; exact this
    cons := fun a => by
      have hc := icY.cons (embed a)
      rw [hsum_emb (fun b => icY.F (embed a) b), hsum_emb (fun b => icY.F b (embed a))] at hc
      cases ha : n123Dec a with
      | t =>
        have hout_uY : icY.F (embed a) (n123YEnc .uY) = 0 :=
          hY_zero _ _ (by rw [hembed_dec, n123YDec_enc, ha])
        have hout_eq : sumFin (fun b => Fc a b) = sumFin (fun b => icY.F (embed a) (embed b)) := by
          apply sumFin_congr; intro b; dsimp [Fc]; rw [ha]
        have hin_eq : sumFin (fun b => Fc b a) =
            sumFin (fun b => icY.F (embed b) (embed a)) + icY.F (n123YEnc .uY) (embed a) := by
          have hea : embed a = n123YEnc (.base .t) := by dsimp [embed]; rw [ha]
          rw [hea, huY_cons]
          have hsub : sumFin (fun b => Fc b a) =
              sumFin (fun b => icY.F (embed b) (n123YEnc (.base .t)) +
                match n123Dec b with
                | .v3 y => if Y y then icY.F (n123YEnc (.base (.v3 y))) (n123YEnc .uY) else 0
                | _ => 0) := by
            apply sumFin_congr; intro b; dsimp [Fc]; rw [ha]
            cases hdb : n123Dec b with
            | v3 y =>
              have heb : embed b = n123YEnc (.base (.v3 y)) := by dsimp [embed]; rw [hdb]
              rw [heb]
              by_cases hy : Y y
              · simp only [hy, ite_true]
                have h0 := hY_zero (n123YEnc (.base (.v3 y))) (n123YEnc (.base .t))
                  (by rw [n123YDec_enc, n123YDec_enc]; dsimp [hiN]; simp only [hy, ite_true])
                omega
              · simp only [hy, ite_false, Nat.add_zero]
            | s | t | v1 _ | v2i _ | v2o _ =>
              dsimp [embed]; rw [ha, hdb]
          rw [hsub, sumFin_add]
          apply congrArg (sumFin (fun b => icY.F (embed b) (n123YEnc (.base .t))) + ·)
          rw [n123Sum_layer _ N123Node.v3 (fun _ _ h => by cases h; rfl) (fun b hb => by
            cases hdb : n123Dec b <;> try rfl
            rename_i y; exact (hb y hdb).elim)]
          apply sumFin_congr; intro y; rw [n123Dec_enc]
        omega
      | v3 y =>
        have hin_uY : icY.F (n123YEnc .uY) (embed a) = 0 :=
          hY_zero _ _ (by rw [n123YDec_enc, hembed_dec, ha])
        have hin_eq : sumFin (fun b => Fc b a) = sumFin (fun b => icY.F (embed b) (embed a)) := by
          apply sumFin_congr; intro b; dsimp [Fc]; rw [ha]; cases n123Dec b <;> rfl
        have hout_eq : sumFin (fun b => Fc a b) =
            sumFin (fun b => icY.F (embed a) (embed b)) + icY.F (embed a) (n123YEnc .uY) := by
          have hea : embed a = n123YEnc (.base (.v3 y)) := by dsimp [embed]; rw [ha]
          have h1 : sumFin (fun b => Fc a b) = Fc a (n123Enc .t) :=
            n123Sum_single _ .t (fun b hb => by
              dsimp [Fc]; rw [ha]
              cases hdb : n123Dec b with
              | t => exact (hb hdb).elim
              | s | v1 _ | v2i _ | v2o _ | v3 _ =>
                exact hY_zero _ _ (by rw [hembed_dec, hembed_dec, ha, hdb]))
          have h2 : sumFin (fun b => icY.F (embed a) (embed b)) = icY.F (embed a) (n123YEnc (.base .t)) :=
            n123Sum_single _ .t (fun b hb => by
              cases hdb : n123Dec b with
              | t => exact (hb hdb).elim
              | s | v1 _ | v2i _ | v2o _ | v3 _ =>
                exact hY_zero _ _ (by rw [hembed_dec, hembed_dec, ha, hdb]))
          rw [h1, h2, hea]; dsimp [Fc]; rw [ha, n123Dec_enc]
          by_cases hy : Y y
          · simp only [hy, ite_true]
            have h0 := hY_zero (n123YEnc (.base (.v3 y))) (n123YEnc (.base .t))
              (by rw [n123YDec_enc, n123YDec_enc]; dsimp [hiN]; simp only [hy, ite_true])
            omega
          · simp only [hy, ite_false]
            have h0 := hY_zero (n123YEnc (.base (.v3 y))) (n123YEnc .uY)
              (by rw [n123YDec_enc, n123YDec_enc]; dsimp [hiN]; simp only [hy, ite_false])
            omega
        omega
      | s | v1 _ | v2i _ | v2o _ =>
        have ho_uY : icY.F (embed a) (n123YEnc .uY) = 0 :=
          hY_zero _ _ (by rw [hembed_dec, n123YDec_enc, ha])
        have hi_uY : icY.F (n123YEnc .uY) (embed a) = 0 :=
          hY_zero _ _ (by rw [n123YDec_enc, hembed_dec, ha])
        have hout_eq : sumFin (fun b => Fc a b) = sumFin (fun b => icY.F (embed a) (embed b)) := by
          apply sumFin_congr; intro b; dsimp [Fc]; rw [ha]
        have hin_eq : sumFin (fun b => Fc b a) = sumFin (fun b => icY.F (embed b) (embed a)) := by
          apply sumFin_congr; intro b; dsimp [Fc]; rw [ha]; cases n123Dec b <;> rfl
        omega
  }
  -- Compute `icY.F uY t = (r1 / r3) * cY + cardPred r3 (bigSet ic ∧ Y)`!
  have huY_val : icY.F (n123YEnc .uY) (n123YEnc (.base .t)) =
      (r1 / r3) * cY + cardPred r3 (fun y => ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y) := by
    rw [huY_cons]
    have hcon : sumFin (fun y : Fin r3 => if Y y then icY.F (n123YEnc (.base (.v3 y))) (n123YEnc .uY) else 0) =
        sumFin (fun y : Fin r3 => (if Y y then r1 / r3 else 0) +
          (if ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y then 1 else 0)) := by
      apply sumFin_congr; intro y
      by_cases hy : Y y
      · have hFc_eq : ic.F (n123Enc (.v3 y)) (n123Enc .t) = icY.F (n123YEnc (.base (.v3 y))) (n123YEnc .uY) := by
          dsimp [ic, Fc]; simp only [n123Dec_enc, hy, ite_true]
        have hlo1 := ic.lo (n123Enc (.v3 y)) (n123Enc .t)
        have hhi1 := ic.hi (n123Enc (.v3 y)) (n123Enc .t)
        simp only [n123Lo, n123Hi, n123Dec_enc, n123LoN, n123HiN] at hlo1 hhi1
        simp only [hy, ite_true, and_true]
        by_cases hbig : ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1
        · simp only [hbig, ite_true]; omega
        · simp only [hbig, ite_false]; omega
      · simp only [hy, ite_false, and_false]
    rw [hcon, sumFin_add]
    have h1 : sumFin (fun y : Fin r3 => if Y y then r1 / r3 else 0) = (r1 / r3) * cY := by
      dsimp [cY]; unfold cardPred; rw [← sumFin_mul_left]; apply sumFin_congr; intro y; split <;> simp
    have h2 : sumFin (fun y : Fin r3 => if ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y then 1 else 0) =
        cardPred r3 (fun y => ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y) := by
      unfold cardPred; apply sumFin_congr; intro y
      by_cases h : ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1 ∧ Y y <;> simp [h]
    rw [h1, h2]
  refine ⟨ic, ?_⟩
  rw [huY_val, Nat.mul_add] at hmon'
  have hdiv : r3 * (r1 / r3) + r1 % r3 = r1 := Nat.div_add_mod r1 r3
  have hsplit : cY * r1 = r3 * ((r1 / r3) * cY) + (r1 % r3) * cY := by
    calc cY * r1 = cY * (r3 * (r1 / r3) + r1 % r3) := by rw [hdiv]
      _ = cY * (r3 * (r1 / r3)) + cY * (r1 % r3) := Nat.mul_add _ _ _
      _ = r3 * ((r1 / r3) * cY) + (r1 % r3) * cY := by
            rw [Nat.mul_comm cY (r1 % r3), Nat.mul_comm cY (r3 * (r1 / r3)), Nat.mul_assoc]
  dsimp [cY] at hsplit hmon' ⊢
  omega

/-! ## Part 3: Packaging the Matroid and Applying Edmonds's Theorems (`lem:matroid`(c)) -/

/-- The matroid `𝒢` on `L_3 = Fin r3` whose bases are the big-vertex sets `B(F)` of `N_123` flows. -/
noncomputable def n123_matroid {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2) : FinMatroid r3 where
  IsBasis B := ∃ ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P),
    ∀ y, B y ↔ ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1
  nonempty := by
    rcases N123_exists_circ P hNMP hr31 hr12 with ⟨ic⟩
    exact ⟨fun y => ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1, ic, fun _ => Iff.rfl⟩
  exchange := by
    intro B1 B2 ⟨ic1, hB1⟩ ⟨ic2, hB2⟩ y1 hy1 hny1
    have h1 : ic1.F (n123Enc (.v3 y1)) (n123Enc .t) = r1 / r3 + 1 := (hB1 y1).mp hy1
    have h2 : ic2.F (n123Enc (.v3 y1)) (n123Enc .t) = r1 / r3 := by
      have hlo := ic2.lo (n123Enc (.v3 y1)) (n123Enc .t)
      have hhi := ic2.hi (n123Enc (.v3 y1)) (n123Enc .t)
      simp only [n123Lo, n123Hi, n123Dec_enc, n123LoN, n123HiN] at hlo hhi
      have hne : ic2.F (n123Enc (.v3 y1)) (n123Enc .t) ≠ r1 / r3 + 1 := fun h => hny1 ((hB2 y1).mpr h)
      omega
    rcases n123_exchange ic1 ic2 y1 h1 h2 with ⟨y2, ic', hy2_2, hy2_1, hbig'⟩
    refine ⟨y2, (hB2 y2).mpr hy2_2, fun h => by have := (hB1 y2).mp h; omega, ic', ?_⟩
    intro z
    rw [hbig' z]
    constructor
    · rintro (⟨hB, hne⟩ | rfl)
      · exact Or.inl ⟨(hB1 z).mp hB, hne⟩
      · exact Or.inr rfl
    · rintro (⟨hB, hne⟩ | rfl)
      · exact Or.inl ⟨(hB1 z).mpr hB, hne⟩
      · exact Or.inr rfl

theorem n123_matroid_card {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (B : Fin r3 → Prop) (hB : (n123_matroid P hNMP hr31 hr12).IsBasis B) :
    cardPred r3 B = r1 % r3 := by
  rcases hB with ⟨ic, hic⟩
  rcases N123Flow.ofCirc ic with ⟨F, _, _, hF⟩
  have heq : cardPred r3 B = cardPred r3 F.bigSet :=
    cardPred_congr _ _ (fun y => (hic y).trans (by dsimp [N123Flow.bigSet]; rw [hF y]))
  rw [heq]; exact F.card_bigSet (P.pos 3)

theorem n123_matroid_rank_lb {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2) :
    (n123_matroid P hNMP hr31 hr12).HasLinearRankLowerBound (r1 % r3) := by
  intro Y
  rcases n123_rank_lower_bound P hNMP hr31 hr12 Y with ⟨ic, hlb⟩
  exact ⟨fun y => ic.F (n123Enc (.v3 y)) (n123Enc .t) = r1 / r3 + 1, ⟨ic, fun _ => Iff.rfl⟩, hlb⟩

/-- Every basis `B` of `n123_matroid` is realized as the big set of an `N123Flow P`. -/
theorem n123_flow_of_basis {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    {B : Fin r3 → Prop} (hB : (n123_matroid P hNMP hr31 hr12).IsBasis B) :
    ∃ F : N123Flow P, ∀ y, F.bigSet y ↔ B y := by
  rcases hB with ⟨ic, hic⟩
  rcases N123Flow.ofCirc ic with ⟨F, _, _, hF⟩
  exact ⟨F, fun y => by dsimp [N123Flow.bigSet]; rw [hF y]; exact (hic y).symm⟩

/-- **Lemma 2(c) (`lem:matroid`(c)), packing half:** Using `EdmondsPackingHyp`
    (Edmonds 1965b, Theorem 2) via `edmonds_disjoint_bases`, when `t = r1 % r3 ≥ 1`,
    the matroid `𝒢 = n123_matroid P hNMP hr31 hr12` has `⌊r3 / t⌋` pairwise disjoint
    bases, and in particular two disjoint bases when `2 * t ≤ r3`. -/
theorem n123_edmonds_pack_bases {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (ht : 1 ≤ r1 % r3) (hEdmPack : EdmondsPackingHyp) :
    let G := n123_matroid P hNMP hr31 hr12
    (∃ Bs : Fin (r3 / (r1 % r3)) → (Fin r3 → Prop),
      (∀ j, G.IsBasis (Bs j)) ∧
      (∀ j₁ j₂ y, Bs j₁ y → Bs j₂ y → j₁ = j₂)) ∧
    (2 * (r1 % r3) ≤ r3 →
      ∃ B₀ B₁, G.IsBasis B₀ ∧ G.IsBasis B₁ ∧ ∀ y, ¬ (B₀ y ∧ B₁ y)) := by
  have hr3 : 0 < r3 := P.pos 3
  have ht_lt : r1 % r3 < r3 := Nat.mod_lt r1 hr3
  let G := n123_matroid P hNMP hr31 hr12
  rcases edmonds_disjoint_bases G ht ht_lt
      (n123_matroid_card P hNMP hr31 hr12) (n123_matroid_rank_lb P hNMP hr31 hr12) hEdmPack with
    ⟨Bs, hBs_bas, hBs_disj⟩
  refine ⟨⟨Bs, hBs_bas, hBs_disj⟩, ?_⟩
  intro h2t
  have hge2 : 2 ≤ r3 / (r1 % r3) := (Nat.le_div_iff_mul_le ht).mpr h2t
  let j0 : Fin (r3 / (r1 % r3)) := ⟨0, by omega⟩
  let j1 : Fin (r3 / (r1 % r3)) := ⟨1, by omega⟩
  refine ⟨Bs j0, Bs j1, hBs_bas j0, hBs_bas j1, fun y ⟨h0, h1⟩ => ?_⟩
  have heq := hBs_disj j0 j1 y h0 h1
  have hval := congrArg Fin.val heq; dsimp [j0, j1] at hval; omega

/-- **Lemma 2(c) (`lem:matroid`(c)), covering half:** Using `EdmondsPartitionHyp`
    (Edmonds 1965, Theorem 1) via `edmonds_covering_bases`, when `t = r1 % r3 ≥ 1`
    and `r3 ≤ 2 * t`, `𝒢 = n123_matroid P hNMP hr31 hr12` has two bases covering `L_3`. -/
theorem n123_edmonds_cover_bases {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (ht : 1 ≤ r1 % r3) (h2t : r3 ≤ 2 * (r1 % r3)) (hEdmPart : EdmondsPartitionHyp) :
    let G := n123_matroid P hNMP hr31 hr12
    ∃ B₀ B₁, G.IsBasis B₀ ∧ G.IsBasis B₁ ∧ ∀ y, B₀ y ∨ B₁ y := by
  have hr3 : 0 < r3 := P.pos 3
  have ht_lt : r1 % r3 < r3 := Nat.mod_lt r1 hr3
  exact edmonds_covering_bases (n123_matroid P hNMP hr31 hr12) ht ht_lt h2t
    (n123_matroid_rank_lb P hNMP hr31 hr12) hEdmPart

/-- Flow-level packing helper for Appendix B (`thm_twoflow`, `thm_eulerian`),
    taking only `EdmondsPackingHyp`. -/
theorem n123_edmonds_pack_flows {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (ht : 1 ≤ r1 % r3) (hEdmPack : EdmondsPackingHyp) :
    (∃ Fs : Fin (r3 / (r1 % r3)) → N123Flow P,
      ∀ j₁ j₂ y, (Fs j₁).bigSet y → (Fs j₂).bigSet y → j₁ = j₂) ∧
    (2 * (r1 % r3) ≤ r3 → ∃ F₀ F₁ : N123Flow P, ∀ y, ¬ (F₀.bigSet y ∧ F₁.bigSet y)) := by
  rcases n123_edmonds_pack_bases P hNMP hr31 hr12 ht hEdmPack with ⟨⟨Bs, hBs_bas, hBs_disj⟩, hpair⟩
  let Fs : Fin (r3 / (r1 % r3)) → N123Flow P :=
    fun j => Classical.choose (n123_flow_of_basis P hNMP hr31 hr12 (hBs_bas j))
  have hFs_spec : ∀ j y, (Fs j).bigSet y ↔ Bs j y :=
    fun j => Classical.choose_spec (n123_flow_of_basis P hNMP hr31 hr12 (hBs_bas j))
  refine ⟨⟨Fs, fun j₁ j₂ y h1 h2 => hBs_disj j₁ j₂ y ((hFs_spec j₁ y).mp h1) ((hFs_spec j₂ y).mp h2)⟩, ?_⟩
  intro h2t
  rcases hpair h2t with ⟨B0, B1, hB0, hB1, hdisj⟩
  rcases n123_flow_of_basis P hNMP hr31 hr12 hB0 with ⟨F0, hF0⟩
  rcases n123_flow_of_basis P hNMP hr31 hr12 hB1 with ⟨F1, hF1⟩
  exact ⟨F0, F1, fun y ⟨h0, h1⟩ => hdisj y ⟨(hF0 y).mp h0, (hF1 y).mp h1⟩⟩

/-- Flow-level covering helper for Appendix B (`thm_eulerian`), taking only `EdmondsPartitionHyp`. -/
theorem n123_edmonds_cover_flows {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2)
    (ht : 1 ≤ r1 % r3) (h2t : r3 ≤ 2 * (r1 % r3)) (hEdmPart : EdmondsPartitionHyp) :
    ∃ F₀ F₁ : N123Flow P, ∀ y, F₀.bigSet y ∨ F₁.bigSet y := by
  rcases n123_edmonds_cover_bases P hNMP hr31 hr12 ht h2t hEdmPart with ⟨B0, B1, hB0, hB1, hcov⟩
  rcases n123_flow_of_basis P hNMP hr31 hr12 hB0 with ⟨F0, hF0⟩
  rcases n123_flow_of_basis P hNMP hr31 hr12 hB1 with ⟨F1, hF1⟩
  exact ⟨F0, F1, fun y => (hcov y).imp (hF0 y).mpr (hF1 y).mpr⟩

end Griggs
