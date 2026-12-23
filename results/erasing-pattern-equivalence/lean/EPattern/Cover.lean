import EPattern.Rows
import EPattern.Detect
import EPattern.Active

/-! Every instance of `P` is an instance of `Q` when tests catch every candidate word. -/

set_option linter.unusedSimpArgs false

namespace EPattern
open List

local macro "evs" : tactic => `(tactic| simp only [ev_append, ev_l0, ev_l1, ev_tk, ev_vx, ev_vd,
  ev_vR, ev_vT, ev_vz, ev_vA, ev_vB, ev_vh, ev_vj, ev_nil, ev_map_vh, ev_map_vj, ev_flatMap,
  append_nil, nil_append, cons_append, append_assoc])

variable {σ : V → W}

theorem switch_cover {tx r s : W}
    (h : Switch.fits (σ (0, 0, 0)) (σ (14, 0, 0)) (σ (14, 1, 0)) (σ (14, 2, 0)) tx r s) :
    ∃ g : ℕ → ℕ → W, g 0 0 = [] ∧ ∀ τ : V → W, τ (0, 0, 0) = tx → (∀ a b, τ (14, a, b) = g a b) →
      ∀ row ∈ switchRows, ev τ row = ev σ row := by
  obtain ⟨⟨a0, a1, ha⟩, ⟨b0, b1, hb⟩, ⟨c0, c1, hc⟩⟩ := h
  refine ⟨fun a b => if a = 0 then [] else if a = 1 then r else if a = 2 then s else
    if a = 3 then (if b = 0 then σ (14, 3, 0) ++ a0 else a1 ++ σ (14, 3, 1)) else
    if a = 4 then (if b = 0 then σ (14, 4, 0) ++ b0 else b1 ++ σ (14, 4, 1)) else
    (if b = 0 then σ (14, 5, 0) ++ c0 else c1 ++ σ (14, 5, 1)), rfl, ?_⟩
  intro τ hx hg row hrow
  simp only [switchRows, mem_cons, not_mem_nil, or_false] at hrow
  simp only [Switch.four, append_assoc, cons_append, nil_append] at ha hb hc
  rcases hrow with rfl | rfl | rfl
  · evs; simp only [hx, hg]; simp only [reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      one_ne_zero, Nat.reduceEqDiff, nil_append, append_assoc]
    have := congrArg (· ++ σ (14, 3, 1)) ha
    simp only [append_assoc, cons_append, nil_append] at this
    rw [this]
  · evs; simp only [hx, hg]; simp only [reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      one_ne_zero, Nat.reduceEqDiff, nil_append, append_assoc]
    have := congrArg (· ++ σ (14, 4, 1)) hb
    simp only [append_assoc, cons_append, nil_append] at this
    rw [this]
  · evs; simp only [hg]; simp only [reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      one_ne_zero, Nat.reduceEqDiff, nil_append, append_assoc]
    have := congrArg (· ++ σ (14, 5, 1)) hc
    simp only [append_assoc] at this
    rw [this]

theorem no14 {ts : List Test} : ∀ r ∈ restRows ts, ∀ v : V, Sum.inr v ∈ r → v.1 ≠ 14 := by
  have hg : ∀ i m e, (∀ v : V, Sum.inr v ∈ e → v.1 ≠ 14) →
      ∀ r ∈ group i m e, ∀ v : V, Sum.inr v ∈ r → v.1 ≠ 14 := by
    intro i m e he r hr v hv
    by_cases hh : Sum.inr v ∈ e
    · exact he v hh
    simp only [group, mem_cons, not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [vx, vd, l0, l1, tk, hh] at hv <;> aesop
  intro r hr v hv
  simp only [restRows, mem_append, mem_flatMap, mem_range] at hr
  rcases hr with hr | ⟨i, hi, hr⟩
  · simp only [selectRows, mem_cons, not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [vx, vd, l0, l1, tk, vR, vT, vh, vj] at hv <;> aesop
  · simp only [testRows, mem_append, mem_flatMap] at hr
    rcases hr with hr | ⟨s, hs, hr⟩
    · refine hg _ _ _ ?_ r hr v hv
      intro v hv
      simp only [expr, mem_append, mem_flatMap] at hv
      rcases hv with hv | ⟨s, -, hv⟩ | hv
      · split at hv <;> simp [tk] at hv; subst hv; simp
      · rcases s with c | k
        · by_cases h : c = 1 <;> simp [expand, h, vh, vj, tk] at hv <;> subst hv <;> simp
        · simp [expand, vh, tk] at hv; rcases hv with rfl | rfl <;> simp
      · split at hv <;> simp [tk] at hv; subst hv; simp
    · rcases s with c | k
      · simp at hr
      · simp only [Sum.elim_inr, pairRows, mem_append] at hr
        rcases hr with hr | hr <;> refine hg _ _ _ ?_ r hr v hv <;> intro v hv <;>
          simp [vh, tk] at hv <;> rcases hv with rfl | rfl | rfl | rfl <;> simp

/-! ### Letters of a mixed word -/

theorem first_occ {c k : Fin 2} (hck : c ≠ k) {X : W} (h : c ∈ X) :
    ∃ i Y, X = rep k i ++ c :: Y := by
  induction X with
  | nil => simp at h
  | cons a X ih =>
    by_cases ha : a = c
    · exact ⟨0, X, by simp [ha]⟩
    · have hk : a = k := by omega
      obtain ⟨i, Y, e⟩ := ih (by simpa [Ne.symm ha] using h)
      exact ⟨i + 1, Y, by rw [e, hk]; rfl⟩

/-- A letter for the parity of the first run, and half of that run. -/
theorem half {c k : Fin 2} (hck : c ≠ k) {X : W} (h : c ∈ X) :
    ∃ H R Y, X = H ++ (R ++ (R ++ c :: Y)) ∧ (H = [] ∨ H = [k] ∧ ∃ u, X = k :: u) := by
  obtain ⟨i, Y, e⟩ := first_occ hck h
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · exact ⟨[], rep k m, Y, by rw [e, ← append_assoc (rep k m), rep_add]; simp [two_mul], .inl rfl⟩
  · have : X = k :: (rep k m ++ (rep k m ++ c :: Y)) := by
      rw [e, ← append_assoc (rep k m), rep_add, rep_succ, ← two_mul]; rfl
    exact ⟨[k], rep k m, Y, this, .inr ⟨rfl, _, this⟩⟩

theorem half' {c k : Fin 2} (hck : c ≠ k) {X : W} (h : c ∈ X) :
    ∃ J T Y, X = Y ++ c :: (T ++ (T ++ J)) ∧ (J = [] ∨ J = [k] ∧ ∃ u, X = u ++ [k]) := by
  obtain ⟨H, R, Y, e, h'⟩ := half hck (X := X.reverse) (by simpa using h)
  refine ⟨H.reverse, R.reverse, Y.reverse, ?_, ?_⟩
  · have := congrArg reverse e; simpa using this
  · rcases h' with rfl | ⟨rfl, u, hu⟩
    · exact .inl rfl
    · exact .inr ⟨rfl, u.reverse, by have := congrArg reverse hu; simpa using this⟩

theorem pick {n : ℕ} (w : W) {l : List ℕ} (hn : n ∈ l) (hl : l.Nodup) :
    (l.flatMap fun i => if i = n then w else []) = w := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    rw [nodup_cons] at hl
    by_cases ha : a = n
    · subst ha
      have : (l.flatMap fun i => if i = a then w else []) = [] := by
        rw [flatMap_eq_nil_iff]; intro i hi
        rw [ite_eq_right]; rintro rfl; exact hl.1 hi
      simp [this]
    · rw [flatMap_cons, ite_eq_right ha, nil_append]
      exact ih (by simpa [Ne.symm ha] using hn) hl.2

/-- The selecting rows for a mixed switch value; test `n` receives the letters `H`, `J`. -/
theorem select_cover {N n : ℕ} (hn : n < N) {H R Y J T Y' : W}
    (hH : σ (0, 0, 0) = H ++ (R ++ (R ++ 0 :: Y)))
    (hH' : H = [] ∨ H = [1] ∧ ∃ u, σ (0, 0, 0) = 1 :: u)
    (hJ : σ (0, 0, 0) = Y' ++ 1 :: (T ++ (T ++ J)))
    (hJ' : J = [] ∨ J = [0] ∧ ∃ u, σ (0, 0, 0) = u ++ [0])
    (h0 : n = 0 → H = [] ∨ σ (0, 1, 0) = [] ∨ ∃ u, σ (0, 1, 0) = 1 :: u) :
    ∃ g : ℕ → ℕ → W, ∀ τ : V → W, τ (0, 0, 0) = [] → τ (0, 1, 0) = [] → τ (0, 2, 0) = R →
      τ (0, 3, 0) = T → (∀ i, τ (1, i, 0) = if i = n then H else []) →
      (∀ i, τ (1, i, 1) = if i = n then J else []) → (∀ a b, τ (13, a, b) = g a b) →
      ∀ row ∈ selectRows N, ev τ row = ev σ row := by
  have m0 : (0 : Fin 2) ∈ σ (0, 0, 0) := by rw [hH]; simp
  have m1 : (1 : Fin 2) ∈ σ (0, 0, 0) := by rw [hJ]; simp
  obtain ⟨c0, c1, hc⟩ : H ++ J <:+: σ (0, 0, 0) := by
    rcases hH' with rfl | ⟨rfl, u, hu⟩ <;> rcases hJ' with rfl | ⟨rfl, u', hu'⟩
    · exact ⟨[], σ (0, 0, 0), by simp⟩
    · obtain ⟨a, b, e⟩ := append_of_mem m0; exact ⟨a, b, by simp [e]⟩
    · obtain ⟨a, b, e⟩ := append_of_mem m1; exact ⟨a, b, by simp [e]⟩
    · cases u' with
      | nil => rw [hu] at hu'; simp at hu'
      | cons a u' =>
        obtain rfl : (1 : Fin 2) = a := (cons.inj (hu.symm.trans hu')).1
        rw [hu']; exact Switch.turn 1 0 (by decide) u'
  obtain ⟨e0, e1, he⟩ : ∃ e0 e1, σ (0, 1, 0) ++ (σ (0, 0, 0) ++ (σ (1, 0, 0) ++ (σ (13, 9, 0) ++
      0 :: σ (13, 9, 1)))) = (if 0 = n then H else []) ++ (e0 ++ 0 :: e1) := by
    obtain ⟨a, b, e⟩ := append_of_mem m0
    by_cases h : 0 = n
    · rw [ite_eq_left h]
      rcases hH' with rfl | ⟨rfl, u, hu⟩
      · exact ⟨σ (0, 1, 0) ++ a, b ++ (σ (1, 0, 0) ++ (σ (13, 9, 0) ++ 0 :: σ (13, 9, 1))), by rw [e]; simp⟩
      · rcases h0 h.symm with h | h | ⟨v, h⟩
        · simp at h
        · have mu : (0 : Fin 2) ∈ u := by rw [hu] at m0; simpa using m0
          obtain ⟨a, b, e⟩ := append_of_mem mu
          exact ⟨a, b ++ (σ (1, 0, 0) ++ (σ (13, 9, 0) ++ 0 :: σ (13, 9, 1))), by rw [h, hu, e]; simp⟩
        · exact ⟨v ++ a, b ++ (σ (1, 0, 0) ++ (σ (13, 9, 0) ++ 0 :: σ (13, 9, 1))), by rw [h, e]; simp⟩
    · rw [ite_eq_right h]; exact ⟨σ (0, 1, 0) ++ a, b ++ (σ (1, 0, 0) ++ (σ (13, 9, 0) ++ 0 :: σ (13, 9, 1))), by rw [e]; simp⟩
  obtain ⟨f0, f1, hf⟩ := Switch.turn 1 0 (by decide) (σ (0, 0, 0) ++ (σ (0, 1, 0) ++
    (σ (0, 1, 0) ++ (σ (0, 1, 0) ++ σ (0, 1, 0)))))
  refine ⟨fun a b =>
    if a = 3 then Y ++ (((range N).flatMap fun i => σ (1, i, 0)) ++ (σ (0, 2, 0) ++
      (σ (0, 2, 0) ++ 0 :: σ (13, 3, 1)))) else
    if a = 4 then σ (13, 4, 0) ++ 1 :: (σ (0, 3, 0) ++ (σ (0, 3, 0) ++
      (((range N).flatMap fun i => σ (1, i, 1)) ++ Y'))) else
    if a = 5 then (if b = 0 then σ (13, 5, 0) ++ c0 else c1 ++
      (((range N).flatMap fun i => σ (1, i, 0)) ++ (((range N).flatMap fun i => σ (1, i, 1)) ++
        σ (13, 5, 1)))) else
    if a = 6 then (if b = 0 then σ (13, 6, 0) ++ c0 else c1 ++
      (((range N).flatMap fun i => σ (1, i, 0) ++ σ (1, i, 1)) ++ σ (13, 6, 1))) else
    if a = 7 then (if b = 0 then σ (13, 7, 0) ++ c0 else c1 ++
      (((range N).reverse.flatMap fun i => σ (1, i, 0) ++ σ (1, i, 1)) ++ σ (13, 7, 1))) else
    if a = 8 then (if b = 0 then σ (13, 8, 0) ++ f0 else f1 ++ σ (13, 8, 1)) else
    (if b = 0 then e0 else e1), ?_⟩
  intro τ hx hd hR hT hh hj hg row hrow
  have nr : n ∈ range N := mem_range.mpr hn
  have pH := pick H nr nodup_range
  have pJ := pick J nr nodup_range
  have both : (fun i => (if i = n then H else []) ++ if i = n then J else []) =
      fun i => if i = n then H ++ J else [] := by funext i; split <;> simp
  have pS := pick (H ++ J) nr nodup_range
  have pS' := pick (H ++ J) (mem_reverse.mpr nr) (nodup_reverse.mpr nodup_range)
  simp only [selectRows, mem_cons, not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · evs; simp only [hx, hd, hR, hT, hh, hj, hg, pH, nil_append, reduceIte]
    rw [hH]; simp
  · evs; simp only [hx, hd, hR, hT, hh, hj, hg, pJ, nil_append, reduceIte, append_nil,
      Nat.reduceEqDiff]
    conv_rhs => rw [hJ]
    simp
  · evs; simp only [hx, hh, hj, hg, pH, pJ, nil_append, reduceIte, append_nil,
      Nat.reduceEqDiff, one_ne_zero]
    conv_rhs => rw [← hc]
    simp
  · evs; simp only [hx, hh, hj, hg, both, pS, nil_append, reduceIte, append_nil,
      Nat.reduceEqDiff, one_ne_zero]
    conv_rhs => rw [← hc]
    simp
  · evs; simp only [hx, hh, hj, hg, both, pS', nil_append, reduceIte, append_nil,
      Nat.reduceEqDiff, one_ne_zero]
    conv_rhs => rw [← hc]
    simp
  · evs; simp only [hx, hd, hg, nil_append, reduceIte, Nat.reduceEqDiff, one_ne_zero]
    have := congrArg (fun w => σ (13, 8, 0) ++ (w ++ σ (13, 8, 1))) hf
    simpa using this
  · evs; simp only [hx, hd, hh, hg, nil_append, reduceIte, Nat.reduceEqDiff, one_ne_zero]
    exact he.symm

/-- The rows of one group for a mixed switch value and an expression equal to the data. -/
theorem group_cover (m0 : 0 ∈ σ (0, 0, 0)) (m1 : 1 ∈ σ (0, 0, 0)) (i m : ℕ) (e : Row) :
    ∃ p : ℕ → W, ∀ τ : V → W, τ (0, 0, 0) = [] → τ (0, 1, 0) = [] → ev τ e = σ (0, 1, 0) →
      (∀ c, c < 9 → τ (4 + c, i, m) = p c) → ∀ row ∈ group i m e, ev τ row = ev σ row := by
  obtain ⟨u, v, w, y, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨f, hf⟩⟩ :=
    Switch.group_forward (σ (0, 0, 0)) (σ (0, 1, 0))
      (ev σ e ++ (σ (4, i, m) ++ 1 :: σ (8, i, m)))
      (ev σ e ++ (σ (5, i, m) ++ 0 :: σ (9, i, m)))
      (σ (10, i, m) ++ 1 :: (σ (6, i, m) ++ ev σ e))
      (σ (11, i, m) ++ 0 :: (σ (7, i, m) ++ ev σ e))
      (σ (4, i, m) ++ 1 :: σ (12, i, m)) m0 m1
  refine ⟨fun k => if k = 0 then u else if k = 1 then v else if k = 2 then w else
    if k = 3 then y else if k = 4 then a else if k = 5 then b else if k = 6 then c else
    if k = 7 then d else f, ?_⟩
  intro τ hx hd' he hp row hrow
  have p0 := hp 0 (by decide)
  have p1 := hp 1 (by decide)
  have p2 := hp 2 (by decide)
  have p3 := hp 3 (by decide)
  have p4 := hp 4 (by decide)
  have p5 := hp 5 (by decide)
  have p6 := hp 6 (by decide)
  have p7 := hp 7 (by decide)
  have p8 := hp 8 (by decide)
  simp only [Nat.reduceAdd, reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero,
    OfNat.ofNat_ne_one] at p0 p1 p2 p3 p4 p5 p6 p7 p8
  simp only [group, mem_cons, not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl
  · evs; rw [hx, hd', he, p0, p4]; simpa using ha
  · evs; rw [hx, hd', he, p1, p5]; simpa using hb
  · evs; rw [hx, hd', he, p2, p6]; simpa using hc
  · evs; rw [hx, hd', he, p3, p7]; simpa using hd
  · evs; rw [hx, p0, p8]; simpa using hf

/-- Values of the variables of one test that make all of its expressions spell `D`. -/
def Fit (h j : W) (t : Test) (D : W) (F u : ℕ → W) : Prop :=
  ((if t.1 then F 0 else []) ++ (t.2.2.flatMap (Sum.elim (fun a => if a = 1 then h else j)
    (fun k => h ++ u k)) ++ if t.2.1 then F 1 else [])) = D ∧
  ∀ k, Sum.inr k ∈ t.2.2 → F (2 * k + 2) ++ (u k ++ (h ++ F (2 * k + 3))) = D ∧
    F (2 * k + 2) ++ (h ++ (u k ++ F (2 * k + 3))) = D

theorem fit_idle {t : Test} (ht : t.1 = true ∨ t.2.1 = true) (D : W) : ∃ F u, Fit [] [] t D F u := by
  obtain ⟨a, b, l⟩ := t
  have hl : (l.flatMap (Sum.elim (fun a => if a = 1 then ([] : W) else [])
      (fun _ => ([] : W) ++ []))) = [] := by
    rw [flatMap_eq_nil_iff]; rintro (x | x) - <;> simp
  refine ⟨fun k => if k = 0 then (if a then D else []) else if k = 1 then (if a then [] else D) else
    if k % 2 = 0 then D else [], fun _ => [], ?_, ?_⟩
  · dsimp only; rw [hl]
    cases a <;> cases b <;> simp at ht ⊢
  · intro k _; simp [show ¬ (2 * k + 3 = 1) by omega, show (2 * k + 3) % 2 = 1 by omega]

theorem ones_infix {ρ : ℕ → ℕ} {l : List Sym} {k : ℕ} (h : Sum.inr k ∈ l) :
    rep 1 (ρ k + 1) <:+: evB ρ l := by
  obtain ⟨a, b, rfl⟩ := append_of_mem h
  exact ⟨evB ρ a, evB ρ b, by rw [evB_append]; simp [evB]⟩

theorem fit_match {t : Test} {D : W} (h : Matches t D) : ∃ F u, Fit [1] [0] t D F u := by
  obtain ⟨a, b, l⟩ := t
  obtain ⟨ρ, X, Y, e, hX, hY⟩ := h
  dsimp only at e hX hY
  have hu : ∀ k, ∃ L N, Sum.inr k ∈ l → D = L ++ (rep 1 (ρ k + 1) ++ N) := by
    intro k
    by_cases hk : Sum.inr k ∈ l
    · obtain ⟨p, q, hpq⟩ := ones_infix (ρ := ρ) hk
      exact ⟨X ++ p, q ++ Y, fun _ => by rw [e, ← hpq]; simp⟩
    · exact ⟨[], [], fun h => absurd h hk⟩
  choose L N hLN using hu
  have hl : l.flatMap (Sum.elim (fun a => if a = 1 then ([1] : W) else [0])
      (fun k => [1] ++ rep 1 (ρ k))) = evB ρ l := by
    unfold evB; congr 1; funext s
    rcases s with c | k
    · rcases fin2 c with rfl | rfl <;> simp
    · rfl
  refine ⟨fun k => if k = 0 then X else if k = 1 then Y else
    if k % 2 = 0 then L (k / 2 - 1) else N (k / 2 - 1), fun k => rep 1 (ρ k), ?_, ?_⟩
  · dsimp only; rw [hl, e]
    cases a <;> cases b <;> simp_all
  · intro k hk
    have h1 : (2 * k + 2) / 2 - 1 = k := by omega
    have h2 : (2 * k + 3) / 2 - 1 = k := by omega
    simp only [show ¬ (2 * k + 2 = 0) by omega, show ¬ (2 * k + 2 = 1) by omega,
      show ¬ (2 * k + 3 = 0) by omega, show ¬ (2 * k + 3 = 1) by omega,
      show (2 * k + 2) % 2 = 0 by omega, show ¬ ((2 * k + 3) % 2 = 0) by omega, h1, h2, ite_true,
      ite_false]
    constructor
    · conv_rhs => rw [hLN k hk, rep_succ']
      simp
    · conv_rhs => rw [hLN k hk, rep_succ]
      simp

theorem fit_last (h D : W) : ∃ F u, Fit h [] (true, false, [zero]) D F u :=
  ⟨fun _ => D, fun _ => [], by simp [zero], by simp [zero]⟩

/-- The expression of group `m` in test block `i`. -/
def groupExpr (ts : List Test) (i m : ℕ) : Row :=
  if m = 0 then expr i (ts.getD (i - 1) (true, true, [])) else
  if m % 2 = 1 then
    [tk 3 i (2 * (m / 2) + 2), tk 2 i (m / 2), vh i, tk 3 i (2 * (m / 2) + 3)] else
    [tk 3 i (2 * (m / 2 - 1) + 2), vh i, tk 2 i (m / 2 - 1), tk 3 i (2 * (m / 2 - 1) + 3)]

theorem rows_cover {ts : List Test} (h0 : ts.getD 0 (true, true, []) = (true, false, [zero]))
    (hlen : 0 < ts.length) (free : ∀ t ∈ ts, t.1 = true ∨ t.2.1 = true)
    (hit : ∀ D, Zo D → ∃ t ∈ ts, Matches t D) (σ : V → W) :
    ∃ τ : V → W, τ (14, 0, 0) = [] ∧
      (¬ (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0)) → ∀ v : V, v.1 ≠ 14 → τ v = σ v) ∧
      (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0) → τ (0, 0, 0) = []) ∧
      ∀ r ∈ rows ts, ev τ r = ev σ r := by
  have unary : ¬ (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0)) → ∀ r s,
      Switch.fits (σ (0, 0, 0)) (σ (14, 0, 0)) (σ (14, 1, 0)) (σ (14, 2, 0))
      (σ (0, 0, 0)) r s → ∃ τ : V → W, τ (14, 0, 0) = [] ∧
      (¬ (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0)) → ∀ v : V, v.1 ≠ 14 → τ v = σ v) ∧
      (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0) → τ (0, 0, 0) = []) ∧
      ∀ r ∈ rows ts, ev τ r = ev σ r := by
    intro hm r s h
    obtain ⟨g, g0, hg⟩ := switch_cover h
    refine ⟨fun v => if v.1 = 14 then g v.2.1 v.2.2 else σ v, by simpa using g0,
      fun _ v hv => ite_eq_right hv, fun h => absurd h hm, ?_⟩
    intro row hrow
    rcases mem_append.mp hrow with hrow | hrow
    · exact hg _ (by simp) (by simp) row hrow
    · exact ev_congr fun v hv => ite_eq_right (no14 row hrow v hv)
  by_cases hm : 0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0)
  swap
  · rcases Switch.trigger_forward (σ (0, 0, 0)) (σ (14, 0, 0)) (σ (14, 1, 0)) (σ (14, 2, 0)) with
      h | h | ⟨m0, m1, -⟩
    · exact unary hm _ _ h
    · exact unary hm _ _ h
    · exact absurd ⟨m0, m1⟩ hm
  have h := Switch.mixed_forward (x := σ (0, 0, 0)) (σ (14, 0, 0)) (σ (14, 1, 0)) (σ (14, 2, 0))
  obtain ⟨m0, m1⟩ := hm
  obtain ⟨g, g0, hg⟩ := switch_cover h
  obtain ⟨H, R, Y, hH, hH'⟩ := half (c := 0) (k := 1) (by decide) m0
  obtain ⟨J, T, Y', hJ, hJ'⟩ := half' (c := 1) (k := 0) (by decide) m1
  -- choose the test
  obtain ⟨n, hn, hn0, hfit⟩ : ∃ n < ts.length + 1,
      (n = 0 → H = [] ∨ σ (0, 1, 0) = [] ∨ ∃ u, σ (0, 1, 0) = 1 :: u) ∧
      (∀ i, n = i + 1 → ∃ F u, Fit H J (ts.getD i (true, true, [])) (σ (0, 1, 0)) F u) := by
    rcases hJ' with rfl | ⟨rfl, -⟩
    · refine ⟨1, by omega, by simp, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rw [h0]; exact fit_last _ _
    rcases hH' with rfl | ⟨rfl, -⟩
    · exact ⟨0, by omega, fun _ => .inl rfl, by simp⟩
    by_cases hz : Zo (σ (0, 1, 0))
    · obtain ⟨t, ht, hm⟩ := hit _ hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      refine ⟨i + 1, by omega, by simp, fun k hk => ?_⟩
      obtain rfl : i = k := by omega
      have : ts.getD i (true, true, []) = ts[i] := by simp [hi]
      rw [this]; exact fit_match hm
    · rcases hD : σ (0, 1, 0) with _ | ⟨a, D⟩
      · exact ⟨0, by omega, fun _ => .inr (.inl rfl), by simp⟩
      rcases fin2 a with rfl | rfl
      · refine ⟨1, by omega, by simp, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        rw [h0]
        rcases eq_nil_or_concat (0 :: D) with h | ⟨D', b, h⟩
        · simp at h
        · rcases fin2 b with rfl | rfl
          · exact fit_match ⟨fun _ => 0, D', [], by simp [h, evB_zero], by simp, by simp⟩
          · exact absurd ⟨⟨D, hD⟩, D', by rw [hD, h]; simp⟩ hz
      · exact ⟨0, by omega, fun _ => .inr (.inr ⟨D, rfl⟩), by simp⟩
  have fits : ∀ i, ∃ F u, i < ts.length → Fit (if i + 1 = n then H else [])
      (if i + 1 = n then J else []) (ts.getD i (true, true, [])) (σ (0, 1, 0)) F u := by
    intro i
    by_cases hi : i < ts.length
    · by_cases hin : i + 1 = n
      · obtain ⟨F, u, h⟩ := hfit i hin.symm
        exact ⟨F, u, fun _ => by simpa [hin] using h⟩
      · obtain ⟨F, u, h⟩ := fit_idle (t := ts.getD i (true, true, []))
          (free _ (by simp [hi])) (σ (0, 1, 0))
        exact ⟨F, u, fun _ => by simpa [hin] using h⟩
    · exact ⟨fun _ => [], fun _ => [], fun h => absurd h hi⟩
  choose F u hF using fits
  obtain ⟨st, hst⟩ := select_cover (N := ts.length + 1) hn hH hH' hJ hJ' hn0
  choose p hp using fun i m => group_cover m0 m1 i m (groupExpr ts i m)
  let τ : V → W := fun v =>
    if v.1 = 0 then (if v.2.1 = 2 then R else if v.2.1 = 3 then T else []) else
    if v.1 = 1 then (if v.2.1 = n then (if v.2.2 = 0 then H else J) else []) else
    if v.1 = 2 then u (v.2.1 - 1) v.2.2 else
    if v.1 = 3 then F (v.2.1 - 1) v.2.2 else
    if v.1 = 13 then st v.2.1 v.2.2 else
    if v.1 = 14 then g v.2.1 v.2.2 else p v.2.1 v.2.2 (v.1 - 4)
  have t1 : ∀ i, τ (1, i, 0) = if i = n then H else [] := fun i => by simp [τ]
  have t1' : ∀ i, τ (1, i, 1) = if i = n then J else [] := fun i => by simp [τ]
  have t2 : ∀ i k, τ (2, i + 1, k) = u i k := fun i k => by simp [τ]
  have t3 : ∀ i k, τ (3, i + 1, k) = F i k := fun i k => by simp [τ]
  refine ⟨τ, by simpa [τ] using g0, fun h => absurd ⟨m0, m1⟩ h, fun _ => by simp [τ], ?_⟩
  intro row hrow
  simp only [rows, restRows, mem_append, mem_flatMap, mem_range] at hrow
  rcases hrow with hrow | hrow | ⟨i, hi, hrow⟩
  · exact hg τ (by simp [τ]) (by simp [τ]) row hrow
  · exact hst τ (by simp [τ]) (by simp [τ]) (by simp [τ]) (by simp [τ]) t1 t1' (by simp [τ]) row hrow
  · have hf := hF i hi
    have grp : ∀ m, ev τ (groupExpr ts (i + 1) m) = σ (0, 1, 0) →
        ∀ row ∈ group (i + 1) m (groupExpr ts (i + 1) m), ev τ row = ev σ row := by
      intro m he
      refine hp (i + 1) m τ (by simp [τ]) (by simp [τ]) he ?_
      intro c hc
      simp only [τ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    simp only [testRows, mem_append, mem_flatMap] at hrow
    rcases hrow with hrow | ⟨s, hs, hrow⟩
    · refine grp 0 ?_ row (by simpa [groupExpr] using hrow)
      simp only [groupExpr, reduceIte, Nat.add_sub_cancel, ev_expr, t1, t1', t2, t3]
      exact hf.1
    · rcases s with c | k
      · simp at hrow
      · obtain ⟨h1, h2⟩ := hf.2 k hs
        have g1 : groupExpr ts (i + 1) (2 * k + 1) =
            [tk 3 (i + 1) (2 * k + 2), tk 2 (i + 1) k, vh (i + 1), tk 3 (i + 1) (2 * k + 3)] := by
          simp only [groupExpr, show ¬ (2 * k + 1 = 0) by omega, show (2 * k + 1) % 2 = 1 by omega,
            show (2 * k + 1) / 2 = k by omega, ite_false, ite_true]
        have g2 : groupExpr ts (i + 1) (2 * k + 2) =
            [tk 3 (i + 1) (2 * k + 2), vh (i + 1), tk 2 (i + 1) k, tk 3 (i + 1) (2 * k + 3)] := by
          simp only [groupExpr, show ¬ (2 * k + 2 = 0) by omega,
            show ¬ ((2 * k + 2) % 2 = 1) by omega, show (2 * k + 2) / 2 - 1 = k by omega, ite_false]
        simp only [Sum.elim_inr, pairRows, mem_append] at hrow
        rcases hrow with hrow | hrow
        · refine grp (2 * k + 1) ?_ row (by rw [g1]; exact hrow)
          rw [g1]; evs; simp only [t1, t2, t3]; exact h1
        · refine grp (2 * k + 2) ?_ row (by rw [g2]; exact hrow)
          rw [g2]; evs; simp only [t1, t2, t3]; exact h2

end EPattern
