import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Challenge
import Sweeps

/-!
# Drawing a sweep

A picture is a finite upward planar drawing whose right boundary contains a directed
path, the frontier. `Good.bulge` replaces a segment of the frontier by a new directed
path drawn just to its right. `realize` carries this out for every move of a sweep and
shows that a book embedding of the resulting digraph gives a `Trace` of the sweep.
-/

namespace UpwardBooks

open Upward (Sweep Layout Trace Side Chain)

/-- An arc from `u` to `v` drawn as the curve with first coordinate `c h` at height `h`. -/
structure Drawn where
  u : ℕ
  v : ℕ
  c : ℝ → ℝ

/-- Vertices `0, …, N-1` at the points `(x a, y a)`, drawn arcs, the right boundary
curve `f` and the frontier path `l`. -/
structure Picture where
  N : ℕ
  x : ℕ → ℝ
  y : ℕ → ℝ
  arcs : Set Drawn
  f : ℝ → ℝ
  l : List ℕ

def Picture.Arc (P : Picture) (a b : ℕ) : Prop := ∃ e ∈ P.arcs, e.u = a ∧ e.v = b

structure Good (P : Picture) : Prop where
  mem : ∀ e ∈ P.arcs, e.u < P.N ∧ e.v < P.N
  front_mem : ∀ a ∈ P.l, a < P.N ∧ P.x a = P.f (P.y a)
  front_up : P.l.Pairwise fun a b => P.y a < P.y b
  front_arc : P.l.IsChain P.Arc
  f_cont : Continuous P.f
  c_cont : ∀ e ∈ P.arcs, Continuous e.c
  up : ∀ e ∈ P.arcs, P.y e.u < P.y e.v
  c_start : ∀ e ∈ P.arcs, e.c (P.y e.u) = P.x e.u
  c_end : ∀ e ∈ P.arcs, e.c (P.y e.v) = P.x e.v
  below : ∀ e ∈ P.arcs, ∀ h, P.y e.u ≤ h → h ≤ P.y e.v → e.c h ≤ P.f h
  left : ∀ a < P.N, P.x a ≤ P.f (P.y a)
  inj : ∀ a < P.N, ∀ b < P.N, P.x a = P.x b → P.y a = P.y b → a = b
  avoid : ∀ e ∈ P.arcs, ∀ a < P.N, P.y e.u ≤ P.y a → P.y a ≤ P.y e.v →
    e.c (P.y a) = P.x a → a = e.u ∨ a = e.v
  planar : ∀ e ∈ P.arcs, ∀ e' ∈ P.arcs, e ≠ e' → ∀ h, P.y e.u ≤ h → h ≤ P.y e.v →
    P.y e'.u ≤ h → h ≤ P.y e'.v → e.c h = e'.c h → ∃ a < P.N, P.y a = h ∧ P.x a = e.c h

/-- A bump supported on the interval from `s` to `t`. -/
noncomputable def bump (s t h : ℝ) : ℝ := max 0 ((h - s) * (t - h))

theorem bump_nonneg (s t h : ℝ) : 0 ≤ bump s t h := le_max_left _ _

theorem bump_pos {s t h : ℝ} (h1 : s < h) (h2 : h < t) : 0 < bump s t h :=
  lt_max_of_lt_right (mul_pos (by linarith) (by linarith))

theorem bump_out {s t h : ℝ} (st : s < t) (o : h ≤ s ∨ t ≤ h) : bump s t h = 0 := by
  apply max_eq_left
  rcases o with o | o <;> nlinarith

theorem bump_cont (s t : ℝ) : Continuous (bump s t) := by
  unfold bump
  fun_prop

/-- Replace the frontier segment `a, I, b` by a new path through `j` new vertices. -/
theorem Good.bulge {P : Picture} (G : Good P) (j : ℕ) {pre I post : List ℕ} {a b : ℕ}
    (hl : P.l = pre ++ (a :: I ++ [b]) ++ post) :
    ∃ P' : Picture, Good P' ∧ P'.l = pre ++ (a :: List.range' P.N j ++ [b]) ++ post ∧
      P'.N = P.N + j ∧ P.arcs ⊆ P'.arcs := by
  have hl' : P.l = pre ++ a :: (I ++ b :: post) := by simp [hl]
  have ma : a ∈ P.l := by simp [hl]
  have mb : b ∈ P.l := by simp [hl]
  have aN := (G.front_mem a ma).1
  have bN := (G.front_mem b mb).1
  have pw := G.front_up
  rw [hl', List.pairwise_append, List.pairwise_cons, List.pairwise_append,
    List.pairwise_cons] at pw
  obtain ⟨pwpre, ⟨aAll, pwI, ⟨bAll, pwpost⟩, Ib⟩, preAll⟩ := pw
  have st : P.y a < P.y b := aAll b (by simp)
  set s := P.y a with hs
  set t := P.y b with ht
  set f' : ℝ → ℝ := fun h => P.f h + bump s t h with hf'
  have fge : ∀ h, P.f h ≤ f' h := fun h => by have := bump_nonneg s t h; simp [hf']; linarith
  have fgt : ∀ h, s < h → h < t → P.f h < f' h := fun h h1 h2 => by
    have := bump_pos h1 h2; simp [hf']; linarith
  have fout : ∀ h, h ≤ s ∨ t ≤ h → f' h = P.f h := fun h o => by simp [hf', bump_out st o]
  have fend : ∀ h, s ≤ h → h ≤ t → f' h ≤ P.f h → h = s ∨ h = t := by
    intro h h1 h2 h3
    by_contra hne
    push Not at hne
    have := fgt h (lt_of_le_of_ne h1 (Ne.symm hne.1)) (lt_of_le_of_ne h2 hne.2)
    linarith
  -- heights of the new path
  let θ : ℕ → ℝ := fun k => s + k / (j + 1) * (t - s)
  have j1 : (0 : ℝ) < j + 1 := by positivity
  have θmono : StrictMono θ := by
    intro k k' h
    have : (k : ℝ) < k' := by exact_mod_cast h
    have : (k : ℝ) / (j + 1) < k' / (j + 1) := by gcongr
    have := mul_lt_mul_of_pos_right this (sub_pos.mpr st)
    simp only [θ]; linarith
  have θ0 : θ 0 = s := by simp [θ]
  have θj : θ (j + 1) = t := by simp only [θ]; push_cast; field_simp; ring
  let q : ℕ → ℕ := fun k => if k = 0 then a else if k = j + 1 then b else P.N + (k - 1)
  let y' : ℕ → ℝ := fun v => if v < P.N then P.y v else θ (v - P.N + 1)
  let x' : ℕ → ℝ := fun v => if v < P.N then P.x v else f' (y' v)
  have yold : ∀ v < P.N, y' v = P.y v := fun v h => by simp [y', h]
  have xold : ∀ v < P.N, x' v = P.x v := fun v h => by simp [x', h]
  have q0 : q 0 = a := by simp [q]
  have qj : q (j + 1) = b := by simp [q]
  have qmid : ∀ k, k ≠ 0 → k ≠ j + 1 → q k = P.N + (k - 1) := fun k h1 h2 => by simp [q, h1, h2]
  have yq : ∀ k ≤ j + 1, y' (q k) = θ k := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [q0, yold a aN, θ0]
    by_cases h1 : k = j + 1
    · subst h1; rw [qj, yold b bN, θj]
    rw [qmid k h0 h1]
    have : ¬ P.N + (k - 1) < P.N := by omega
    simp only [y', this, ite_false]
    congr 1; omega
  have qN : ∀ k ≤ j + 1, q k < P.N + j := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [q0]; omega
    by_cases h1 : k = j + 1
    · subst h1; rw [qj]; omega
    rw [qmid k h0 h1]; omega
  have θin : ∀ k ≤ j + 1, s ≤ θ k ∧ θ k ≤ t := fun k hk =>
    ⟨θ0 ▸ θmono.monotone (Nat.zero_le k), θj ▸ θmono.monotone hk⟩
  have fa : P.x a = P.f s := (G.front_mem a ma).2
  have fb : P.x b = P.f t := (G.front_mem b mb).2
  have xq : ∀ k ≤ j + 1, x' (q k) = f' (θ k) := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [q0, xold a aN, θ0, fout s (.inl le_rfl), fa]
    by_cases h1 : k = j + 1
    · subst h1; rw [qj, xold b bN, θj, fout t (.inr le_rfl), fb]
    have : ¬ q k < P.N := by rw [qmid k h0 h1]; omega
    simp only [x', this, ite_false, yq k hk]
  -- every new vertex is some q k with 1 ≤ k ≤ j
  have new : ∀ v, ¬ v < P.N → v < P.N + j → ∃ k, 1 ≤ k ∧ k ≤ j ∧ v = q k := by
    intro v h1 h2
    refine ⟨v - P.N + 1, by omega, by omega, ?_⟩
    rw [qmid _ (by omega) (by omega)]; omega
  let P' : Picture :=
    { N := P.N + j, x := x', y := y', f := f'
      arcs := P.arcs ∪ {e | ∃ k ≤ j, e = ⟨q k, q (k + 1), f'⟩}
      l := pre ++ (a :: List.range' P.N j ++ [b]) ++ post }
  have rangeq : a :: List.range' P.N j ++ [b] = (List.range (j + 2)).map q := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_range]
    rcases n with _ | n
    · simp [q0]
    · by_cases hn : n < j
      · rw [qmid _ (by omega) (by omega)]
        simp [hn]
      · have : n = j := by omega
        subst this
        simp [qj]
  have oldy : ∀ e ∈ P.arcs, y' e.u = P.y e.u ∧ y' e.v = P.y e.v := fun e he =>
    ⟨yold _ (G.mem e he).1, yold _ (G.mem e he).2⟩
  -- an old arc meets the new path only at its two ends
  have meet : ∀ e ∈ P.arcs, ∀ h, P.y e.u ≤ h → h ≤ P.y e.v → s ≤ h → h ≤ t → e.c h = f' h →
      h = s ∨ h = t := fun e he h h1 h2 h3 h4 h5 =>
    fend h h3 h4 (h5 ▸ G.below e he h h1 h2)
  have chainNew : ((List.range (j + 2)).map q).IsChain P'.Arc := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨⟨q i, q (i + 1), f'⟩, .inr ⟨i, by omega, rfl⟩, rfl, rfl⟩
  have arcMono : ∀ u v, P.Arc u v → P'.Arc u v := fun u v ⟨e, he, h⟩ => ⟨e, .inl he, h⟩
  have outside : ∀ v ∈ pre ++ post, v < P.N ∧ P.x v = P.f (P.y v) ∧ (P.y v ≤ s ∨ t ≤ P.y v) := by
    intro v hv
    have hv' : v ∈ P.l := by simp only [hl, List.mem_append] at hv ⊢; tauto
    refine ⟨(G.front_mem v hv').1, (G.front_mem v hv').2, ?_⟩
    rcases List.mem_append.mp hv with h | h
    · exact .inl (preAll v h a (by simp)).le
    · exact .inr (bAll v h).le
  refine ⟨P', ?_, rfl, rfl, Set.subset_union_left⟩
  constructor
  · -- mem
    rintro e (he | ⟨k, hk, rfl⟩)
    · have := G.mem e he
      exact ⟨by simp only [P']; omega, by simp only [P']; omega⟩
    · exact ⟨qN k (by omega), qN (k + 1) (by omega)⟩
  · -- front_mem
    intro v hv
    simp only [P', rangeq] at hv ⊢
    by_cases ho : v ∈ pre ++ post
    · obtain ⟨h1, h2, h3⟩ := outside v ho
      rw [yold v h1, xold v h1, fout _ h3]
      exact ⟨by omega, h2⟩
    · simp only [List.mem_append, List.mem_map, List.mem_range, not_or] at hv ho
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < j + 2 ∧ q k = v := by tauto
      rw [yq k (by omega), xq k (by omega)]
      exact ⟨qN k (by omega), rfl⟩
  · -- front_up
    simp only [P', rangeq]
    have yo : ∀ v ∈ pre ++ post, y' v = P.y v := fun v hv => yold v (outside v hv).1
    have hmid : ∀ v ∈ (List.range (j + 2)).map q, s ≤ y' v ∧ y' v ≤ t := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hk
      rw [yq k (by omega)]; exact θin k (by omega)
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine pwpre.imp_of_mem fun {u v} hu hv h => ?_
      rwa [yo u (by simp [hu]), yo v (by simp [hv])]
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {u v} hu hv h => ?_
      rw [List.mem_range] at hu hv
      rw [yq u (by omega), yq v (by omega)]; exact θmono h
    · intro u hu v hv
      rw [yo u (by simp [hu])]
      exact lt_of_lt_of_le (preAll u hu a (by simp)) (hmid v hv).1
    · refine pwpost.imp_of_mem fun {u v} hu hv h => ?_
      rwa [yo u (by simp [hu]), yo v (by simp [hv])]
    · intro u hu v hv
      rw [yo v (by simp [hv])]
      rcases List.mem_append.mp hu with hu | hu
      · rw [yo u (by simp [hu])]
        exact preAll u hu v (by simp [hv])
      · exact lt_of_le_of_lt (hmid u hu).2 (bAll v hv)
  · -- front_arc
    have c := G.front_arc.imp arcMono
    rw [hl', List.isChain_split] at c
    obtain ⟨c1, c2⟩ := c
    rw [← List.cons_append, List.isChain_split] at c2
    have e : P'.l = pre ++ a :: (List.range' P.N j ++ b :: post) := by simp [P']
    rw [e, List.isChain_split]
    refine ⟨c1, ?_⟩
    rw [← List.cons_append, List.isChain_split]
    refine ⟨?_, c2.2⟩
    rw [rangeq]; exact chainNew
  · exact G.f_cont.add (bump_cont s t)
  · rintro e (he | ⟨k, hk, rfl⟩)
    · exact G.c_cont e he
    · exact G.f_cont.add (bump_cont s t)
  · rintro e (he | ⟨k, hk, rfl⟩)
    · simp only [P', oldy e he]; exact G.up e he
    · simp only [P', yq k (by omega), yq (k + 1) (by omega)]; exact θmono (Nat.lt_succ_self k)
  · rintro e (he | ⟨k, hk, rfl⟩)
    · simp only [P', oldy e he, xold _ (G.mem e he).1]; exact G.c_start e he
    · simp only [P', yq k (by omega), xq k (by omega)]
  · rintro e (he | ⟨k, hk, rfl⟩)
    · simp only [P', oldy e he, xold _ (G.mem e he).2]; exact G.c_end e he
    · simp only [P', yq (k + 1) (by omega), xq (k + 1) (by omega)]
  · rintro e (he | ⟨k, hk, rfl⟩) h h1 h2
    · simp only [P', oldy e he] at h1 h2
      exact (G.below e he h h1 h2).trans (fge h)
    · exact le_rfl
  · -- left
    intro v hv
    by_cases o : v < P.N
    · simp only [P', yold v o, xold v o]; exact (G.left v o).trans (fge _)
    · simp only [P', x', o, ite_false]; exact le_rfl
  · -- inj
    have mixed : ∀ v < P.N, ∀ w, ¬ w < P.N → w < P.N + j → x' v = x' w → y' v = y' w → False := by
      intro v hv w hw hw' hx hy
      obtain ⟨k, k1, k2, rfl⟩ := new w hw hw'
      rw [xold v hv, xq k (by omega)] at hx
      rw [yold v hv, yq k (by omega)] at hy
      have h1 := G.left v hv
      have h2 := fgt (θ k) (θ0 ▸ θmono (by omega)) (θj ▸ θmono (by omega))
      rw [hy] at h1; linarith
    intro v hv w hw hx hy
    simp only [P'] at hv hw hx hy
    by_cases o : v < P.N <;> by_cases o' : w < P.N
    · rw [xold v o, xold w o'] at hx
      rw [yold v o, yold w o'] at hy
      exact G.inj v o w o' hx hy
    · exact (mixed v o w o' hw hx hy).elim
    · exact (mixed w o' v o hv hx.symm hy.symm).elim
    · obtain ⟨k, k1, k2, rfl⟩ := new v o hv
      obtain ⟨k', k1', k2', rfl⟩ := new w o' hw
      rw [yq k (by omega), yq k' (by omega)] at hy
      rw [θmono.injective hy]
  · -- avoid
    rintro e (he | ⟨k, hk, rfl⟩) v hv h1 h2 h3
    · simp only [P', oldy e he] at h1 h2 h3
      by_cases o : v < P.N
      · simp only [yold v o, xold v o] at h1 h2 h3
        exact G.avoid e he v o h1 h2 h3
      · obtain ⟨i, i1, i2, rfl⟩ := new v o hv
        rw [yq i (by omega)] at h1 h2 h3
        rw [xq i (by omega)] at h3
        have := G.below e he _ h1 h2
        have := fgt (θ i) (θ0 ▸ θmono (by omega)) (θj ▸ θmono (by omega))
        linarith
    · simp only [P', yq k (by omega), yq (k + 1) (by omega)] at h1 h2 h3 ⊢
      have key : ∀ i ≤ j + 1, y' v = θ i → i = k ∨ i = k + 1 := by
        intro i hi e
        rw [e] at h1 h2
        have := θmono.le_iff_le.mp h1
        have := θmono.le_iff_le.mp h2
        omega
      by_cases o : v < P.N
      · have hh : y' v = s ∨ y' v = t := by
          apply fend
          · exact (θin k (by omega)).1.trans h1
          · exact h2.trans (θin (k + 1) (by omega)).2
          · rw [h3, xold v o, yold v o]; exact G.left v o
        rcases hh with hh | hh
        · have : v = a := by
            rw [hh, xold v o, fout s (.inl le_rfl)] at h3
            exact G.inj v o a aN (by rw [← h3, fa]) (by rw [← yold v o, hh])
          have := key 0 (by omega) (hh.trans θ0.symm)
          have k0 : k = 0 := by omega
          subst k0; left; rwa [q0]
        · have : v = b := by
            rw [hh, xold v o, fout t (.inr le_rfl)] at h3
            exact G.inj v o b bN (by rw [← h3, fb]) (by rw [← yold v o, hh])
          have := key (j + 1) le_rfl (hh.trans θj.symm)
          have k0 : k = j := by omega
          subst k0; right; rwa [qj]
      · obtain ⟨i, i1, i2, rfl⟩ := new v o hv
        rcases key i (by omega) (yq i (by omega)) with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
  · -- planar
    have endpoint : ∀ h, h = s ∨ h = t → ∃ v < P.N + j, y' v = h ∧ x' v = f' h := by
      rintro h (rfl | rfl)
      · exact ⟨q 0, qN 0 (by omega), by rw [yq 0 (by omega), θ0],
          by rw [xq 0 (by omega), θ0]⟩
      · exact ⟨q (j + 1), qN _ le_rfl, by rw [yq _ le_rfl, θj], by rw [xq _ le_rfl, θj]⟩
    have consecutive : ∀ k k', k < k' → k' ≤ j → ∀ h, h ≤ θ (k + 1) → θ k' ≤ h →
        ∃ v < P.N + j, y' v = h ∧ x' v = f' h := by
      intro k k' lt hk' h h1 h2
      have : h = θ k' := le_antisymm (h1.trans (θmono.monotone lt)) h2
      subst this
      exact ⟨q k', qN k' (by omega), yq k' (by omega), xq k' (by omega)⟩
    rintro e (he | ⟨k, hk, rfl⟩) e' (he' | ⟨k', hk', rfl⟩) ne h h1 h2 h3 h4 h5
    · simp only [P', oldy e he, oldy e' he'] at h1 h2 h3 h4
      obtain ⟨v, hv, h6, h7⟩ := G.planar e he e' he' ne h h1 h2 h3 h4 h5
      exact ⟨v, by simp only [P']; omega, by simp only [P', yold v hv, h6],
        by simp only [P', xold v hv, h7]⟩
    · simp only [P', oldy e he, yq k' (by omega), yq (k' + 1) (by omega)] at h1 h2 h3 h4 h5 ⊢
      rw [h5]
      exact endpoint h (meet e he h h1 h2 ((θin k' (by omega)).1.trans h3)
        (h4.trans (θin (k' + 1) (by omega)).2) h5)
    · simp only [P', oldy e' he', yq k (by omega), yq (k + 1) (by omega)] at h1 h2 h3 h4 h5 ⊢
      exact endpoint h (meet e' he' h h3 h4 ((θin k (by omega)).1.trans h1)
        (h2.trans (θin (k + 1) (by omega)).2) h5.symm)
    · simp only [P', yq k (by omega), yq (k + 1) (by omega), yq k' (by omega),
        yq (k' + 1) (by omega)] at h1 h2 h3 h4 ⊢
      rcases lt_trichotomy k k' with lt | rfl | lt
      · exact consecutive k k' lt hk' h h2 h3
      · exact absurd rfl ne
      · exact consecutive k' k lt hk h h4 h1

theorem chain_map {p : ℕ} {g : Layout p} {σ : ℕ → ℕ} {R : ℕ → ℕ → Prop}
    (hR : ∀ a b, R a b → g.E (σ a) (σ b)) :
    ∀ {l : List ℕ}, l.IsChain R → Chain g (l.map σ)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    exact ⟨hR _ _ h.1, chain_map hR h.2⟩

/-- Every sweep can be drawn, starting from a frontier that contains its input path.
A book embedding of any digraph containing the arcs of the result gives a trace. -/
theorem realize {m n : ℕ} (w : Sweep m n) :
    ∀ (P : Picture), Good P → ∀ pre l post : List ℕ, P.l = pre ++ l ++ post → l.length = m →
    ∃ (P' : Picture) (r : List ℕ), Good P' ∧ P'.l = pre ++ r ++ post ∧ r.length = n ∧
      P.N ≤ P'.N ∧ P.arcs ⊆ P'.arcs ∧ (∀ a ∈ r, a ∈ l ∨ P.N ≤ a) ∧
      ∀ (p : ℕ) (g : Layout p) (σ : ℕ → ℕ), Set.InjOn σ {a | a < P'.N} →
        (∀ e ∈ P'.arcs, g.E (σ e.u) (σ e.v)) →
        Trace g w (l.map σ) (r.map σ)
          (fun s => ∃ a, σ a = s ∧ (a ∈ l ∨ (P.N ≤ a ∧ a < P'.N))) := by
  -- the two outer paths of a trace
  have sides : ∀ {P P' : Picture}, Good P → Good P' → P.arcs ⊆ P'.arcs →
      ∀ {pre l r post : List ℕ}, P.l = pre ++ l ++ post → P'.l = pre ++ r ++ post →
      (∀ a ∈ r, a ∈ l ∨ P.N ≤ a) → ∀ {p : ℕ} (g : Layout p) (σ : ℕ → ℕ),
      (∀ e ∈ P'.arcs, g.E (σ e.u) (σ e.v)) →
      Side g (fun s => ∃ a, σ a = s ∧ (a ∈ l ∨ (P.N ≤ a ∧ a < P'.N))) l.length (l.map σ) ∧
      Side g (fun s => ∃ a, σ a = s ∧ (a ∈ l ∨ (P.N ≤ a ∧ a < P'.N))) r.length (r.map σ) := by
    intro P P' G G' sub pre l r post hl hr fresh p g σ hE
    have hc := G.front_arc
    rw [hl] at hc
    have hc' := G'.front_arc
    rw [hr] at hc'
    refine ⟨⟨by simp, chain_map ?_ hc.left_of_append.right_of_append, ?_⟩,
      ⟨by simp, chain_map ?_ hc'.left_of_append.right_of_append, ?_⟩⟩
    · rintro a b ⟨e, he, rfl, rfl⟩; exact hE e (sub he)
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact ⟨a, rfl, .inl ha⟩
    · rintro a b ⟨e, he, rfl, rfl⟩; exact hE e he
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      have : a < P'.N := (G'.front_mem a (by simp [hr, ha])).1
      exact ⟨a, rfl, (fresh a ha).imp id fun h => ⟨h, this⟩⟩
  induction w with
  | face i j =>
    intro P G pre l post hl len
    obtain ⟨a, b, I, rfl, hI⟩ := Upward.split2 len
    obtain ⟨P', G', hl', hN, sub⟩ := G.bulge j hl
    have fresh : ∀ v ∈ a :: List.range' P.N j ++ [b], v ∈ a :: I ++ [b] ∨ P.N ≤ v := by
      intro v hv
      simp only [List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil] at hv ⊢
      tauto
    refine ⟨P', _, G', hl', by simp, by omega, sub, fresh, ?_⟩
    intro p g σ inj hE
    obtain ⟨s1, s2⟩ := sides G G' sub hl hl' fresh g σ hE
    rw [Trace]
    refine ⟨len ▸ s1, ?_, σ a, σ b, I.map σ, (List.range' P.N j).map σ, by simp, by simp, ?_, ?_⟩
    · have e : (a :: List.range' P.N j ++ [b]).length = j + 2 := by simp
      exact e ▸ s2
    · intro s hs hs'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hs'
      have uN : u < P.N := (G.front_mem u (by simp [hl, hu])).1
      rw [List.mem_range'_1] at hv
      have := inj (show v < P'.N by omega) (show u < P'.N by omega) e
      omega
    · intro s
      simp only [List.mem_map]
      constructor
      · rintro ⟨u, rfl, h | h⟩
        · exact .inl ⟨u, h, rfl⟩
        · refine .inr ⟨u, ?_, rfl⟩
          simp only [List.mem_append, List.mem_cons, List.mem_range'_1]
          have : u < P.N + j := by omega
          tauto
      · rintro (⟨u, h, rfl⟩ | ⟨u, h, rfl⟩)
        · exact ⟨u, rfl, .inl h⟩
        · have : u < P'.N := (G'.front_mem u (by
            rw [hl']; exact List.mem_append_left _ (List.mem_append_right _ h))).1
          exact ⟨u, rfl, (fresh u h).imp id fun h => ⟨h, this⟩⟩
  | @pad c m n w d ih =>
    intro P G pre l post hl len
    obtain ⟨i, v, k, rfl, hi, hv, hk⟩ : ∃ i v k : List ℕ, l = i ++ v ++ k ∧ i.length = c ∧
        v.length = m ∧ k.length = d := by
      refine ⟨l.take c, (l.drop c).take m, (l.drop c).drop m, ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      all_goals simp only [List.length_take, List.length_drop]; omega
    obtain ⟨P', z, G', hl', hz, hN, sub, fresh, tr⟩ :=
      ih P G (pre ++ i) v (k ++ post) (by simp [hl]) hv
    have hr : P'.l = pre ++ (i ++ z ++ k) ++ post := by simp [hl']
    have fresh' : ∀ a ∈ i ++ z ++ k, a ∈ i ++ v ++ k ∨ P.N ≤ a := by
      intro a ha
      simp only [List.mem_append] at ha ⊢
      have := fresh a
      tauto
    refine ⟨P', i ++ z ++ k, G', hr, by simp [hi, hz, hk, Nat.add_assoc], hN, sub, fresh', ?_⟩
    intro p g σ inj hE
    obtain ⟨s1, s2⟩ := sides G G' sub hl hr fresh' g σ hE
    have e : (i ++ z ++ k).length = c + n + d := by
      simp [hi, hz, hk, Nat.add_assoc]
    -- the frontier has no repeated vertex
    have nd := G.front_up
    rw [show P.l = pre ++ (i ++ (v ++ (k ++ post))) by simp [hl], List.pairwise_append,
      List.pairwise_append, List.pairwise_append, List.pairwise_append] at nd
    obtain ⟨_, ⟨_, ⟨_, _, vk⟩, iv⟩, _⟩ := nd
    have low : ∀ u ∈ i ++ v ++ k, u < P.N := fun u hu =>
      (G.front_mem u (by rw [hl]; exact List.mem_append_left _ (List.mem_append_right _ hu))).1
    rw [Trace]
    refine ⟨len ▸ s1, e ▸ s2, i.map σ, k.map σ, v.map σ, z.map σ, _, by simp [hi], by simp [hk],
      by simp, by simp, tr p g σ inj hE, ?_, ?_⟩
    · rintro s ⟨u, rfl, hu⟩
      have uN : u < P'.N := by
        rcases hu with hu | hu
        · have := low u (by simp [hu]); omega
        · exact hu.2
      constructor
      · intro h
        obtain ⟨u', hu', e⟩ := List.mem_map.mp h
        have l' := low u' (by simp [hu'])
        have := inj (show u' < P'.N by omega) uN e
        subst this
        rcases hu with hu | hu
        · exact lt_irrefl _ (iv u' hu' u' (by simp [hu]))
        · omega
      · intro h
        obtain ⟨u', hu', e⟩ := List.mem_map.mp h
        have l' := low u' (by simp [hu'])
        have := inj (show u' < P'.N by omega) uN e
        subst this
        rcases hu with hu | hu
        · exact lt_irrefl _ (vk u' hu u' (by simp [hu']))
        · omega
    · intro s
      simp only [List.mem_map, List.mem_append]
      constructor
      · rintro ⟨u, rfl, h⟩
        have : (∃ a, a ∈ i ∧ σ a = σ u) ∨ (∃ a, σ a = σ u ∧ (a ∈ v ∨ P.N ≤ a ∧ a < P'.N)) ∨
            ∃ a, a ∈ k ∧ σ a = σ u := by
          rcases h with ((h | h) | h) | h
          · exact .inl ⟨u, h, rfl⟩
          · exact .inr (.inl ⟨u, rfl, .inl h⟩)
          · exact .inr (.inr ⟨u, h, rfl⟩)
          · exact .inr (.inl ⟨u, rfl, .inr h⟩)
        exact this
      · rintro (⟨u, h, rfl⟩ | ⟨u, rfl, h⟩ | ⟨u, h, rfl⟩)
        · exact ⟨u, rfl, .inl (.inl (.inl h))⟩
        · exact ⟨u, rfl, h.imp (fun h => .inl (.inr h)) id⟩
        · exact ⟨u, rfl, .inl (.inr h)⟩
  | @join m n k w z ih jh =>
    intro P G pre l post hl len
    obtain ⟨P₁, v, G₁, hl₁, hv, hN₁, sub₁, fresh₁, tr₁⟩ := ih P G pre l post hl len
    obtain ⟨P₂, r, G₂, hl₂, hr, hN₂, sub₂, fresh₂, tr₂⟩ := jh P₁ G₁ pre v post hl₁ hv
    have fresh : ∀ a ∈ r, a ∈ l ∨ P.N ≤ a := by
      intro a ha
      rcases fresh₂ a ha with h | h
      · exact fresh₁ a h
      · exact .inr (hN₁.trans h)
    refine ⟨P₂, r, G₂, hl₂, hr, hN₁.trans hN₂, sub₁.trans sub₂, fresh, ?_⟩
    intro p g σ inj hE
    obtain ⟨s1, s2⟩ := sides G G₂ (sub₁.trans sub₂) hl hl₂ fresh g σ hE
    have low : ∀ u ∈ l, u < P.N := fun u hu =>
      (G.front_mem u (by rw [hl]; exact List.mem_append_left _ (List.mem_append_right _ hu))).1
    have low₁ : ∀ u ∈ v, u < P₁.N := fun u hu =>
      (G₁.front_mem u (by rw [hl₁]; exact List.mem_append_left _ (List.mem_append_right _ hu))).1
    rw [Trace]
    refine ⟨len ▸ s1, hr ▸ s2, v.map σ, _, _,
      tr₁ p g σ (inj.mono fun a (ha : a < P₁.N) => (show a < P₂.N by omega))
        (fun e he => hE e (sub₂ he)), tr₂ p g σ inj hE, ?_, ?_⟩
    · rintro s ⟨u, rfl, hu⟩ ⟨u', e, hu'⟩
      have uN : u < P₁.N := by
        rcases hu with hu | hu
        · have := low u hu; omega
        · exact hu.2
      have uN' : u' < P₂.N := by
        rcases hu' with hu' | hu'
        · have := low₁ u' hu'; omega
        · exact hu'.2
      have := inj uN' (show u < P₂.N by omega) e
      subst this
      rcases hu' with hu' | hu'
      · exact List.mem_map_of_mem hu'
      · omega
    · intro s
      constructor
      · rintro ⟨u, rfl, h | h⟩
        · exact .inl ⟨u, rfl, .inl h⟩
        · by_cases o : u < P₁.N
          · exact .inl ⟨u, rfl, .inr ⟨h.1, o⟩⟩
          · exact .inr ⟨u, rfl, .inr ⟨by omega, h.2⟩⟩
      · rintro (⟨u, rfl, h | h⟩ | ⟨u, rfl, h | h⟩)
        · exact ⟨u, rfl, .inl h⟩
        · exact ⟨u, rfl, .inr ⟨h.1, by omega⟩⟩
        · have := low₁ u h
          exact ⟨u, rfl, (fresh₁ u h).imp id fun h => ⟨h, by omega⟩⟩
        · exact ⟨u, rfl, .inr ⟨by omega, h.2⟩⟩

end UpwardBooks
