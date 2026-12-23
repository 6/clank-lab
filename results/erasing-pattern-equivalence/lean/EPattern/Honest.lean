import EPattern.Detect
import EPattern.Core

/-! If the machine halts, its history is a clean word caught by no test. -/

namespace EPattern
open List

/-- `Hist M c l`: the word `l` lists the configurations from `c` to a stop, then `0^E 11`. -/
inductive Hist (M : Machine) : Config → W → Prop
  | stop {c} : step M c = none → Hist M c (cfg M.length c ++ (rep 0 (M.length + 3) ++ rep 1 2))
  | more {c d l} : step M c = some d → Hist M d l → Hist M c (cfg M.length c ++ l)

theorem Halts.hist {M : Machine} {c : Config} (h : Halts M c) : ∃ l, Hist M c l := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction hb fun a _ ih => ?_
  cases hs : step M a with
  | none => exact ⟨_, .stop hs⟩
  | some d => obtain ⟨l, hl⟩ := ih d hs; exact ⟨_, .more hs hl⟩

theorem cfg_zero (h : ℕ) (c : Config) : ∃ u, cfg h c = 0 :: u := ⟨_, by
  rw [cfg, lab, rep_succ]; rfl⟩

theorem Hist.zero {M : Machine} {c : Config} {l : W} (h : Hist M c l) : ∃ u, l = 0 :: u := by
  cases h with
  | stop h => obtain ⟨u, hu⟩ := cfg_zero M.length c; exact ⟨_, by rw [hu]; rfl⟩
  | more h _ => obtain ⟨u, hu⟩ := cfg_zero M.length c; exact ⟨_, by rw [hu]; rfl⟩

theorem Hist.head {M : Machine} {c : Config} {l : W} (h : Hist M c l) :
    ∃ u, l = cfg M.length c ++ 0 :: u := by
  cases h with
  | stop h => exact ⟨_, rfl⟩
  | more h h' => obtain ⟨u, hu⟩ := h'.zero; exact ⟨u, by rw [hu]⟩

theorem Hist.last {M : Machine} {c : Config} {l : W} (h : Hist M c l) :
    ∃ u, l = u ++ [1, 1] := by
  induction h with
  | @stop c h => exact ⟨cfg M.length c ++ rep 0 (M.length + 3), by simp [rep]⟩
  | @more c d l h _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨cfg M.length c ++ u, by simp [hu]⟩

theorem zle_cfg (h : ℕ) (c : Config) {v : W} (hv : Zle (h + 3) v) :
    Zle (h + 3) (cfg h c ++ v) := by
  have z : ∀ n ≤ h + 3, Zle (h + 3) (rep 0 n) := fun n hn =>
    (zle_length _).mono (by simpa using hn)
  have e : cfg h c ++ v = rep 0 (lab h c.1) ++ 1 :: (rep 1 c.2.1 ++ (rep 0 (h + 2) ++
      1 :: (rep 1 c.2.2 ++ v))) := by simp [cfg, rep_succ 1]
  rw [e]
  refine (z _ (by unfold lab; omega)).sep (zle_ones _ _ ((z _ (by omega)).sep (zle_ones _ _ hv)))

theorem Hist.zle {M : Machine} {c : Config} {l : W} (h : Hist M c l) : Zle (M.length + 3) l := by
  induction h with
  | stop h =>
    refine zle_cfg _ _ ?_
    exact ((zle_length _).mono (by simp)).sep (zle_ones _ 1 (v := []) (by
      intro m h; have := h.length_le; simp at this; omega))
  | more h _ ih => exact zle_cfg _ _ ih

/-- An occurrence of `10` after a separated run is at its end or later. -/
theorem skip {i m : ℕ} {L X R : W}
    (e : 1 :: (rep 0 (i + 1) ++ (rep 1 (m + 1) ++ L)) = X ++ 1 :: 0 :: R) :
    (X = [] ∧ rep 0 (i + 1) ++ (rep 1 (m + 1) ++ L) = 0 :: R) ∨
      ∃ X', 1 :: L = X' ++ 1 :: 0 :: R := by
  cases X with
  | nil => exact .inl ⟨rfl, (cons.inj e).2⟩
  | cons a X =>
    right
    have e : rep 0 (i + 1) ++ (rep 1 (m + 1) ++ L) = X ++ 1 :: 0 :: R := (cons.inj e).2
    rw [rep_succ 1 m, cons_append] at e
    obtain ⟨X1, -, e1⟩ := rep_eq_split (R := rep 1 m ++ L) e
    clear * - e1
    induction m generalizing X1 with
    | zero => exact ⟨X1, e1⟩
    | succ m ih =>
      cases X1 with
      | nil => simp [rep_succ] at e1
      | cons b X1 =>
        exact ih X1 (by simpa [rep_succ] using (cons.inj e1).2)

theorem off_zero {n : ℕ} (hn : 0 < n) (u : W) : Off 1 (rep 0 n ++ u) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact off_cons (by decide) _

theorem off_one (n : ℕ) (u : W) : Off 0 (rep 1 (n + 1) ++ u) := off_cons (by decide) _

theorem cell_inj {i j m n : ℕ} {u v : W} (hu : Off 1 u) (hv : Off 1 v)
    (e : rep 0 i ++ (rep 1 (m + 1) ++ u) = rep 0 j ++ (rep 1 (n + 1) ++ v)) :
    i = j ∧ m = n ∧ u = v := by
  obtain ⟨h, e⟩ := run_inj (off_one _ _) (off_one _ _) e
  obtain ⟨h', e⟩ := run_inj hu hv e
  exact ⟨h, by omega, e⟩

theorem step_none {M : Machine} {c : Config} (h : step M c = none) : M.length ≤ c.1 := by
  by_contra hc
  obtain ⟨q, a, b⟩ := c
  have hq : M[q]? = some (M[q]'(by simpa using hc)) := List.getElem?_eq_getElem _
  rcases hx : M[q]'(by simpa using hc) with ⟨c, _ | j⟩ <;> rw [hx] at hq <;> cases c <;>
    cases a <;> cases b <;> simp [step, hq] at h

theorem lab_eq {h q p : ℕ} (hq : q < h) (e : lab h p = q + 1) : p = q := by
  unfold lab at e; omega

/-- A configuration pattern with a running address occurs only at a configuration. -/
theorem Hist.find {M : Machine} {c : Config} {l : W} (h : Hist M c l) {q m n : ℕ}
    (hq : q < M.length) {X Y : W} (e : 1 :: l = X ++ 1 :: (cfg M.length (q, m, n) ++ 0 :: Y)) :
    ∃ d, step M (q, m, n) = some d ∧ Hist M d (0 :: Y) := by
  have he : ∀ Y, cfg M.length (q, m, n) ++ 0 :: Y = 0 :: (rep 0 q ++ (rep 1 (m + 1) ++
      (rep 0 (M.length + 2) ++ (rep 1 (n + 1) ++ 0 :: Y)))) := by
    intro Y; simp [cfg, lab_lt hq, rep_succ 0 q]
  have key : ∀ (c : Config) (l X : W), (∃ u, l = 0 :: u) →
      1 :: (cfg M.length c ++ l) = X ++ 1 :: (cfg M.length (q, m, n) ++ 0 :: Y) →
      (c = (q, m, n) ∧ l = 0 :: Y) ∨
        ∃ X', 1 :: l = X' ++ 1 :: (cfg M.length (q, m, n) ++ 0 :: Y) := by
    rintro ⟨p, a, b⟩ l X ⟨u, rfl⟩ e
    have e0 := e
    rw [he] at e
    have el : cfg M.length (p, a, b) ++ 0 :: u = rep 0 (min p M.length + 1) ++ (rep 1 (a + 1) ++
        (rep 0 (M.length + 1 + 1) ++ (rep 1 (b + 1) ++ 0 :: u))) := by simp [cfg, lab]
    rw [el] at e
    rcases skip e with ⟨rfl, -⟩ | ⟨X', e⟩
    · left
      have e1 := (cons.inj e0).2
      simp only [cfg, append_assoc] at e1
      obtain ⟨h1, rfl, e2⟩ := cell_inj (off_zero (by omega) _) (off_zero (by omega) _) e1
      obtain ⟨-, rfl, e3⟩ := cell_inj (off_cons (by decide) _) (off_cons (by decide) _) e2
      rw [lab_lt hq] at h1
      exact ⟨by rw [lab_eq hq h1], e3⟩
    · right
      rcases skip e with ⟨rfl, e1⟩ | ⟨X', e⟩
      · exfalso
        have : 0 :: (rep 0 q ++ (rep 1 (m + 1) ++ (rep 0 (M.length + 2) ++
            (rep 1 (n + 1) ++ 0 :: Y)))) = rep 0 (q + 1) ++ (rep 1 (m + 1) ++
            (rep 0 (M.length + 2) ++ (rep 1 (n + 1) ++ 0 :: Y))) := by simp [rep_succ 0 q]
        rw [this] at e1
        have := (cell_inj (off_cons (by decide) _) (off_zero (by omega) _) e1).1
        omega
      · exact ⟨X', by rw [he]; exact e⟩
  induction h generalizing X with
  | @stop c h =>
    exfalso
    rcases key c _ X ⟨rep 0 (M.length + 2) ++ rep 1 2, by rw [rep_succ]; rfl⟩ e with ⟨rfl, -⟩ | ⟨X', e⟩
    · have := step_none h; simp at this; omega
    · rw [he] at e
      have e' : 1 :: (rep 0 (M.length + 2 + 1) ++ (rep 1 (1 + 1) ++ [])) = X' ++ 1 :: 0 ::
          (rep 0 q ++ (rep 1 (m + 1) ++ (rep 0 (M.length + 2) ++ (rep 1 (n + 1) ++ 0 :: Y)))) := by
        rw [← e]; simp
      rcases skip e' with ⟨-, e1⟩ | ⟨X', e⟩
      · have : 0 :: (rep 0 q ++ (rep 1 (m + 1) ++ (rep 0 (M.length + 2) ++
            (rep 1 (n + 1) ++ 0 :: Y)))) = rep 0 (q + 1) ++ (rep 1 (m + 1) ++
            (rep 0 (M.length + 2) ++ (rep 1 (n + 1) ++ 0 :: Y))) := by simp [rep_succ 0 q]
        rw [this] at e1
        have := (cell_inj (off_nil _) (off_zero (by omega) _) e1).1
        omega
      · have := congrArg length e; simp at this; omega
  | @more c d l h h' ih =>
    rcases key c l X h'.zero e with ⟨rfl, rfl⟩ | ⟨X', e⟩
    · exact ⟨d, h, h'⟩
    · exact ih e

/-- The last label of a history is the final marker. -/
theorem Hist.end {M : Machine} {c : Config} {l : W} (h : Hist M c l) {i u : ℕ} {X : W}
    (e : 1 :: l = X ++ 1 :: (rep 0 (i + 1) ++ rep 1 (u + 1))) : i = M.length + 2 := by
  have he : rep 0 (i + 1) ++ rep 1 (u + 1) = 0 :: (rep 0 i ++ (rep 1 (u + 1) ++ [])) := by
    simp [rep_succ 0]
  have he' : 0 :: (rep 0 i ++ (rep 1 (u + 1) ++ [])) = rep 0 (i + 1) ++ (rep 1 (u + 1) ++ []) := by
    simp [rep_succ 0]
  have key : ∀ (c : Config) (l X : W), (∃ v, l = 0 :: v) →
      1 :: (cfg M.length c ++ l) = X ++ 1 :: (rep 0 (i + 1) ++ rep 1 (u + 1)) →
        ∃ X', 1 :: l = X' ++ 1 :: (rep 0 (i + 1) ++ rep 1 (u + 1)) := by
    rintro ⟨p, a, b⟩ l X ⟨v, rfl⟩ e
    have el : cfg M.length (p, a, b) ++ 0 :: v = rep 0 (min p M.length + 1) ++ (rep 1 (a + 1) ++
        (rep 0 (M.length + 1 + 1) ++ (rep 1 (b + 1) ++ 0 :: v))) := by simp [cfg, lab]
    rw [el, he] at e
    rcases skip e with ⟨-, e⟩ | ⟨X', e⟩
    · rw [he'] at e
      have := (cell_inj (off_zero (by omega) _) (off_nil _) e).2.2
      simp [rep_succ] at this
    · rcases skip e with ⟨-, e⟩ | ⟨X', e⟩
      · rw [he'] at e
        have := (cell_inj (off_cons (by decide) _) (off_nil _) e).2.2
        simp at this
      · exact ⟨X', by rw [he]; exact e⟩
  induction h generalizing X with
  | @stop c h =>
    obtain ⟨X', e⟩ := key c _ X ⟨rep 0 (M.length + 2) ++ rep 1 2, by rw [rep_succ]; rfl⟩ e
    have e' : 1 :: (rep 0 (M.length + 2 + 1) ++ (rep 1 (1 + 1) ++ [])) = X' ++ 1 :: 0 ::
        (rep 0 i ++ (rep 1 (u + 1) ++ [])) := by rw [← he, ← e]; simp
    rcases skip e' with ⟨-, e⟩ | ⟨X', e⟩
    · rw [he'] at e
      have := (cell_inj (off_nil _) (off_nil _) e).1
      omega
    · have := congrArg length e; simp at this; omega
  | @more c d l h h' ih =>
    obtain ⟨X', e⟩ := key c l X h'.zero e
    exact ih e

/-- The data word of a history. -/
def data (h : ℕ) (l : W) : W := rep 0 (h + 4) ++ 1 :: l

theorem data_clean {M : Machine} {c : Config} {l : W} (h : Hist M c l) :
    Switch.clean (data M.length l) := by
  obtain ⟨p, hp⟩ := h.last
  refine ⟨⟨_, rfl⟩, ⟨rep 0 (M.length + 4) ++ 1 :: p, by simp [data, hp]⟩, ?_⟩
  intro v hv hs
  by_contra hne
  push Not at hne
  obtain ⟨hne, hne'⟩ := hne
  rcases prefix_or_prefix_of_prefix hv (prefix_append (rep 0 (M.length + 4)) (1 :: l)) with g | ⟨v', g⟩
  · -- a run of zeros cannot be a suffix
    rcases eq_nil_or_concat v with rfl | ⟨w, a, rfl⟩
    · exact hne rfl
    · have ha : a = 0 := mem_rep (n := M.length + 4) (g.subset (by simp))
      obtain ⟨s, e⟩ := hs
      have := congrArg reverse e
      simp [data, hp, ha] at this
  · obtain ⟨s, e⟩ := hs
    cases s with
    | nil => exact hne' (by simpa using e)
    | cons a s =>
      have e1 : s ++ (rep 0 (M.length + 4) ++ v') = rep 0 (M.length + 3) ++ 1 :: l := by
        rw [← g, data, rep_succ 0 (M.length + 3)] at e
        exact (cons.inj e).2
      have hz : Zle (M.length + 3) (rep 0 (M.length + 3) ++ 1 :: l) :=
        ((zle_length _).mono (by simp)).sep h.zle
      have := hz _ ⟨s, v', by rw [append_assoc, e1]⟩
      omega

theorem data_zle {M : Machine} {c : Config} {l : W} (h : Hist M c l) :
    Zle (M.length + 4) (data M.length l) :=
  ((zle_length _).mono (by simp)).sep (h.zle.mono (by omega))

theorem take_getD {w : W} {n : ℕ} (h : n < w.length) :
    w = w.take n ++ w.getD n 0 :: w.drop (n + 1) := by
  induction w generalizing n with
  | nil => simp at h
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n =>
      have := ih (n := n) (by simpa using h)
      rw [take_succ_cons, drop_succ_cons, cons_append, List.getD_cons_succ, ← this]

/-- No test matches the data word of a halting history. -/
theorem honest {M : Machine} {c : Config} {l : W} (h : Hist M c l) :
    ∀ t ∈ tests M c, ¬ Matches t (data M.length l) := by
  obtain ⟨u0, hu0⟩ := h.head
  obtain ⟨p, hp⟩ := h.last
  have hstart : data M.length l = start M.length c ++ u0 := by
    simp [data, start, hu0]
  -- a factor beginning with `1` lies in the history
  have cut : ∀ X R : W, data M.length l = X ++ 1 :: R → ∃ X', 1 :: l = X' ++ 1 :: R := by
    intro X R e
    obtain ⟨a, -, ha⟩ := rep_eq_split e
    exact ⟨a, ha⟩
  intro t ht
  simp only [tests, mem_append, mem_singleton, mem_map, mem_range, mem_flatMap, instrTests] at ht
  rintro ⟨ρ, X, Y, e, hX, hY⟩
  rcases ht with rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨q, hq, br, ⟨ins, hins, hbr⟩, ht⟩
  · -- final letter
    obtain rfl := hY rfl
    have := congrArg reverse e
    simp [data, hp, evB_zero] at this
  · -- deviation from the start
    obtain rfl := hX rfl
    simp only [evB_lit] at e
    have hs : start M.length c = (start M.length c).take n ++
        (start M.length c).getD n 0 :: (start M.length c).drop (n + 1) := by
      exact take_getD hn
    rw [hstart] at e
    conv_lhs at e => rw [hs]
    simp only [nil_append, append_assoc] at e
    have e := (cons.inj (append_cancel_left e)).1
    generalize (start M.length c).getD n 0 = a at e
    revert e; revert a; decide
  · -- borders
    obtain rfl := hY rfl
    simp only [evB_lit, append_nil] at e
    have hpre : (start M.length c).take (n + 1) <+: data M.length l :=
      hstart ▸ (take_prefix _ _).trans (prefix_append _ _)
    rcases (data_clean h).2.2 _ hpre ⟨X, e.symm⟩ with g | g
    · have := congrArg length g; simp only [length_take, length_nil] at this; omega
    · have g1 := congrArg length g
      have g2 := congrArg length hstart
      have hu : u0 = [] := by
        apply length_eq_zero_iff.mp
        simp only [length_append, length_take] at g1 g2; omega
      rw [hu] at hu0
      have := congrArg reverse (hu0.symm.trans hp)
      simp at this
  · -- the last label
    obtain rfl := hY rfl
    rw [evB_one, evB_append, evB_zs, evB_ones] at e
    obtain ⟨X', e⟩ := cut X (rep 0 (i + 1) ++ rep 1 (ρ 0 + 1)) (by
      rw [e]; simp [rep_succ 1 0])
    have := h.end e; omega
  · -- transitions
    have hins : M[q]? = some ins := by simpa using hins
    obtain ⟨RA, RB, gA, gB, hstep⟩ := branch_good hins hbr
    -- the common part of all transition tests
    have go : ∀ (o p r : List Sym) (m e' n f : ℕ), t = full (pre M.length q o p ++ r) →
        evB ρ o = rep 1 m → RA m e' → evB ρ p = rep 1 n → RB n f →
        (∃ v, evB ρ r ++ Y = 0 :: v) →
        ∃ v, evB ρ r ++ Y = rep 0 (lab M.length br.2.2) ++ (rep 1 (e' - 1 + 1) ++
          (rep 0 (M.length + 2) ++ (rep 1 (f - 1 + 1) ++ 0 :: v))) := by
      rintro o p r m e' n f rfl ho hA hp hB ⟨v, hv⟩
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := gA.pos _ _ hA; omega⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := gB.pos _ _ hB; omega⟩
      simp only [full] at e
      rw [pre_eval hq r ho hp] at e
      obtain ⟨X', e⟩ := cut X (cfg M.length (q, m, n) ++ 0 :: v) (by rw [e, ← hv]; simp)
      obtain ⟨d, hd, h'⟩ := h.find hq e
      rw [hstep m n _ _ hA hB] at hd
      obtain rfl := (Option.some.inj hd).symm
      obtain ⟨w, hw⟩ := h'.head
      exact ⟨w, by rw [hv, hw]; simp [cfg]⟩
    obtain ⟨m, e', hA, hoA⟩ := gA.base_run ρ
    obtain ⟨n, f, hB, hoB⟩ := gB.base_run ρ
    have hl : ∀ k : ℕ, 0 < lab k br.2.2 := fun k => by unfold lab; omega
    simp only [branchTests, mem_append, mem_map, mem_range, mem_singleton] at ht
    rcases ht with ⟨i, hi, rfl⟩ | rfl | ⟨ow, how, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | ⟨ow, how, rfl⟩
    · obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl hoA hA hoB hB (by
        rw [evB_append, evB_zs]; exact ⟨_, rfl⟩)
      rw [evB_append, evB_zs, evB_one, append_assoc] at hv
      have := (run_inj (off_cons (by decide) _) (off_one _ _) hv).1
      unfold lab at this; omega
    · obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl hoA hA hoB hB (by
        rw [evB_zs]; exact ⟨_, rfl⟩)
      rw [evB_zs, ← rep_add, append_assoc] at hv
      have := append_cancel_left hv
      simp [rep_succ] at this
    · obtain ⟨m, e', hA, ho, hw⟩ := gA.dev_run ow how ρ
      obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl ho hA hoB hB (by
        rw [evB_append, evB_zs]
        obtain ⟨k, hk⟩ : ∃ k, lab M.length br.2.2 = k + 1 := ⟨_, rfl⟩
        rw [hk]; exact ⟨_, rfl⟩)
      have := gA.pos _ _ hA
      rw [evB_append, evB_zs, append_assoc] at hv
      have hv := append_cancel_left hv
      rcases hw with ⟨k, hk, hk', hw⟩ | hw <;> rw [hw] at hv
      · rw [append_assoc] at hv
        have := (run_inj (off_cons (by decide) _) (off_zero (by omega) _) hv).1
        omega
      · rw [show e' - 1 + 1 = e' by omega, ← rep_add, append_assoc] at hv
        have := append_cancel_left hv
        simp [rep_succ] at this
    · obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl hoA hA hoB hB (by
        rw [evB_append, evB_zs]; exact ⟨_, rfl⟩)
      rw [evB_append, evB_zs, evB_ones, evB_append, evB_zs, evB_one, append_assoc] at hv
      have hv := append_cancel_left hv
      simp only [append_assoc] at hv
      have hv := (run_inj (off_zero (by omega) _) (off_zero (by omega) _) hv).2
      have := (run_inj (off_cons (by decide) _) (off_one _ _) hv).1
      omega
    · obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl hoA hA hoB hB (by
        rw [evB_append, evB_zs]; exact ⟨_, rfl⟩)
      rw [evB_append, evB_zs, evB_ones, evB_zs, append_assoc] at hv
      have hv := append_cancel_left hv
      simp only [append_assoc] at hv
      have hv := (run_inj (off_zero (by omega) _) (off_zero (by omega) _) hv).2
      rw [show M.length + 3 = M.length + 2 + 1 from rfl, ← rep_add, append_assoc] at hv
      have := append_cancel_left hv
      simp [rep_succ] at this
    · obtain ⟨n, f, hB, ho, hw⟩ := gB.dev_run ow how ρ
      obtain ⟨v, hv⟩ := go _ _ _ _ _ _ _ rfl hoA hA ho hB (by
        rw [evB_append, evB_zs]; exact ⟨_, rfl⟩)
      have := gB.pos _ _ hB
      rw [evB_append, evB_zs, evB_ones, evB_append, evB_zs, append_assoc] at hv
      have hv := append_cancel_left hv
      simp only [append_assoc] at hv
      have hv := (run_inj (off_zero (by omega) _) (off_zero (by omega) _) hv).2
      have hv := append_cancel_left hv
      rcases hw with ⟨k, hk, hk', hw⟩ | hw <;> rw [hw] at hv
      · rw [append_assoc] at hv
        have := (run_inj (off_cons (by decide) _) (off_cons (by decide) _) hv).1
        omega
      · rw [show f - 1 + 1 = f by omega, ← rep_add, append_assoc] at hv
        have := append_cancel_left hv
        simp [rep_succ] at this

end EPattern
