/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The curves of a cut system, drawn on a surface. A flat strip runs along the guide, and the
curve `v` crosses it in straight fibers. The curve of the region of `z` follows `v`, except
that every arc behind a chord on the boundary of the region is replaced by a cap in the
strip. This file proves that the result is a simple closed curve.
-/
import Region
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.AddCircle.Defs

open Set

namespace DiskGraphs

variable {V Λ S : Type*} [TopologicalSpace S] {d : Drawing V Λ} {C : Finset (ℕ × ℕ)} {v : V}

/-- The flat strip along the guide. -/
def Strip : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-2) 2

open Classical in
/-- `1` if the statement holds, else `-1`. -/
noncomputable def sg (p : Prop) : ℝ := if p then 1 else -1

theorem sg_cases (p : Prop) : (p ∧ sg p = 1) ∨ (¬ p ∧ sg p = -1) := by
  unfold sg; by_cases h : p <;> simp [h]

/-- A path `γ` that follows the curve `v` past flat strips. The hit `u` has the coordinate `ξ u`
on the guide, the middle line, and there `γ` is a straight fiber of the strip `Ψ u`. On the
surface all these strips are one. In a covering space they are lifts of one strip. -/
structure Track (d : Drawing V Λ) (v : V) (Ψ : ℕ → ℝ × ℝ → S) (ξ : ℕ → ℝ) (γ : ℝ → S)
    (L : ℝ) : Prop where
  strip_cont : ∀ u, ContinuousOn (Ψ u) Strip
  coord : ∀ u < d.N, 0 < ξ u ∧ ξ u < 1
  coord_lt : ∀ u u', u < u' → u' < d.N → ξ u < ξ u'
  len : 0 < L
  cont : Continuous γ
  place_lt : ∀ u, d.Hit v u → (d.pl u : ℝ) + 2 ≤ L
  fiber : ∀ u, d.Hit v u → ∀ s ∈ Ioo (-2 : ℝ) 2, γ (d.pl u + s) = Ψ u (ξ u, sg (d.up u) * s)

/-- The curve `v` in good position with respect to the guide. The chart `Φ` maps the strip
into the surface. The curve `v` is the path `γ` on `[0, L]`, and its place `s` is the point
`γ s`. -/
structure Position (d : Drawing V Λ) (v : V) (Φ : ℝ × ℝ → S) (ξ : ℕ → ℝ) (γ : ℝ → S)
    (L : ℝ) : Prop extends Track d v (fun _ => Φ) ξ γ L where
  strip_inj : InjOn Φ Strip
  closed : γ 0 = γ L
  inj : InjOn γ (Ico 0 L)
  /-- the curve meets the strip in these fibers only -/
  only : ∀ t ∈ Icc 0 L, ∀ q ∈ Strip, γ t = Φ q → ∃ u, d.Hit v u ∧ |t - d.pl u| < 2

/-- The depth of the cap from `p` to `q`: it has the shape of a V. -/
noncomputable def dep (p q x : ℝ) : ℝ := min (x - p) (q - x)

/-- The point of the cap from `p` to `q` at the fraction `σ` of the way. -/
noncomputable def capPt (ε p q σ : ℝ) : ℝ × ℝ :=
  (p + (q - p) * σ, ε * (1 - |q - p| * min σ (1 - σ)))

theorem capPt_eq {p q σ ε : ℝ} (h : p < q) :
    capPt ε p q σ = (p + (q - p) * σ, ε * (1 - dep p q (p + (q - p) * σ))) := by
  unfold capPt dep
  rw [abs_of_pos (sub_pos.2 h), mul_min_of_nonneg _ _ (sub_pos.2 h).le]
  congr 4 <;> ring

theorem capPt_eq' {p q σ ε : ℝ} (h : q < p) :
    capPt ε p q σ = (p + (q - p) * σ, ε * (1 - dep q p (p + (q - p) * σ))) := by
  unfold capPt dep
  rw [abs_of_neg (sub_neg.2 h), mul_min_of_nonneg _ _ (by linarith : 0 ≤ -(q - p)), min_comm]
  congr 4 <;> ring

theorem dep_cont (p q : ℝ) : Continuous (dep p q) := by unfold dep; fun_prop

theorem dep_mem {p q x : ℝ} (hp : 0 < p) (hq : q < 1) (h1 : p ≤ x) (h2 : x ≤ q) :
    0 ≤ dep p q x ∧ dep p q x < 1 / 2 := by
  unfold dep
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  rcases min_cases (x - p) (q - x) with ⟨e, k⟩ | ⟨e, k⟩ <;> rw [e] <;> linarith

/-- Two caps on one side with four different ends meet only if their ends alternate. -/
theorem dep_ne {p q p' q' x : ℝ} (n1 : p ≠ p') (n4 : q ≠ q') (h1 : p ≤ x) (h2 : x ≤ q)
    (h1' : p' ≤ x) (h2' : x ≤ q') (e : dep p q x = dep p' q' x) :
    (p < p' ∧ p' < q ∧ q < q' ∧ x = (p' + q) / 2) ∨
      (p' < p ∧ p < q' ∧ q' < q ∧ x = (p + q') / 2) ∨ p = q' ∨ p' = q := by
  unfold dep at e
  rcases min_cases (x - p) (q - x) with ⟨e1, k1⟩ | ⟨e1, k1⟩ <;>
    rcases min_cases (x - p') (q' - x) with ⟨e2, k2⟩ | ⟨e2, k2⟩ <;> rw [e1, e2] at e
  · exact absurd (by linarith) n1
  · by_cases k : p = q'
    · exact Or.inr (Or.inr (Or.inl k))
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_, by linarith⟩)
      · by_contra w; exact n1 (by linarith)
      · by_contra w; exact k (by linarith)
      · by_contra w; exact n4 (by linarith)
  · by_cases k : p' = q
    · exact Or.inr (Or.inr (Or.inr k))
    · refine Or.inl ⟨?_, ?_, ?_, by linarith⟩
      · by_contra w; exact n1 (by linarith)
      · by_contra w; exact k (by linarith)
      · by_contra w; exact n4 (by linarith)
  · exact absurd (by linarith) n4

theorem capPt_cont (ε p q : ℝ) : Continuous (capPt ε p q) := by
  unfold capPt; fun_prop

theorem strip_mem {x y : ℝ} (p : Prop) (hy : 0 ≤ y) (hy' : y < 1 / 2) (hx : 0 < x)
    (hx' : x < 1) : (x, sg p * (1 - y)) ∈ Strip := by
  refine ⟨⟨hx, hx'⟩, ?_⟩
  rcases sg_cases p with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> constructor <;> simp only <;> linarith

/-- The end of a chord with the smaller place. -/
def Drawing.eLo (d : Drawing V Λ) (c : ℕ × ℕ) : ℕ := if d.pl c.1 < d.pl c.2 then c.1 else c.2
/-- The end of a chord with the larger place. -/
def Drawing.eHi (d : Drawing V Λ) (c : ℕ × ℕ) : ℕ := if d.pl c.1 < d.pl c.2 then c.2 else c.1

theorem pl_eLo (c : ℕ × ℕ) : d.pl (d.eLo c) = d.lo c := by
  unfold Drawing.eLo Drawing.lo; split_ifs <;> omega
theorem pl_eHi (c : ℕ × ℕ) : d.pl (d.eHi c) = d.hi c := by
  unfold Drawing.eHi Drawing.hi; split_ifs <;> omega
theorem e_cases (c : ℕ × ℕ) :
    (d.eLo c = c.1 ∧ d.eHi c = c.2) ∨ (d.eLo c = c.2 ∧ d.eHi c = c.1) := by
  unfold Drawing.eLo Drawing.eHi; split_ifs <;> simp

open Classical in
/-- How far along the cap the parameter `t` is. If the region is between the ends of the
chord, the arc that is replaced contains the base point `0 = L`. -/
noncomputable def frac (d : Drawing V Λ) (L : ℝ) (z : ℕ) (c : ℕ × ℕ) (t : ℝ) : ℝ :=
  if d.Ins c z then
    (if t ≤ d.lo c + 1 then (L - d.hi c + 1 + t) / (L - d.hi c + d.lo c + 2)
      else (t - d.hi c + 1) / (L - d.hi c + d.lo c + 2))
  else (t - d.lo c + 1) / (d.hi c - d.lo c + 2)

open Classical in
/-- The cap along `c`, as a path in the surface. -/
noncomputable def capPath (d : Drawing V Λ) (Ψ : ℕ → ℝ × ℝ → S) (ξ : ℕ → ℝ) (L : ℝ) (z : ℕ)
    (c : ℕ × ℕ) (t : ℝ) : S :=
  if d.Ins c z then Ψ c.1 (capPt (sg (d.Above c z)) (ξ (d.eHi c)) (ξ (d.eLo c)) (frac d L z c t))
  else Ψ c.1 (capPt (sg (d.Above c z)) (ξ (d.eLo c)) (ξ (d.eHi c)) (frac d L z c t))

open Classical in
/-- The curve of the region of `z` in the cut system `C`. -/
noncomputable def drawn (d : Drawing V Λ) (Ψ : ℕ → ℝ × ℝ → S) (ξ : ℕ → ℝ) (γ : ℝ → S) (L : ℝ)
    (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (t : ℝ) : S :=
  if h : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c then capPath d Ψ ξ L z h.choose t else γ t

variable {Ψ : ℕ → ℝ × ℝ → S} {Φ : ℝ × ℝ → S} {ξ : ℕ → ℝ} {γ : ℝ → S} {L : ℝ} {z : ℕ}

theorem drawn_cap (P : Places d v) (h : d.Ok C v) {c : ℕ × ℕ} (hc : d.Cap C v z c) {t : ℝ}
    (ht : t ∈ CutC d z c) : drawn d Ψ ξ γ L C v z t = capPath d Ψ ξ L z c t := by
  have ex : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c := ⟨c, hc, ht⟩
  have : ex.choose = c := by
    by_contra n
    exact cutC_disjoint P h ex.choose_spec.1 hc n ex.choose_spec.2 ht
  unfold drawn
  rw [dif_pos ex, this]

theorem drawn_off {t : ℝ} (ht : ∀ c, d.Cap C v z c → t ∉ CutC d z c) :
    drawn d Ψ ξ γ L C v z t = γ t := by
  unfold drawn
  rw [dif_neg]
  rintro ⟨c, h1, h2⟩
  exact ht c h1 h2

/-- What is used about a chord with a cap: its two ends and the size of its places. -/
theorem chord_facts (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : d.Hit v (d.eLo c) ∧ d.Hit v (d.eHi c) ∧ (4 : ℝ) ≤ d.lo c ∧
      (d.lo c : ℝ) + 4 ≤ d.hi c ∧ (d.hi c : ℝ) + 2 ≤ L ∧ c.1 < c.2 ∧ c.2 < d.N := by
  obtain ⟨h1, h2, h3, -⟩ := h.chord c hc.1 hc.2
  obtain ⟨l1, l2, l3, l4⟩ := lo_hi P h hc
  have a : (4 : ℝ) ≤ d.lo c := by
    have : 4 ≤ d.lo c := by omega
    exact_mod_cast this
  have hi : d.Hit v (d.eHi c) := by rcases e_cases (d := d) c with ⟨-, e⟩ | ⟨-, e⟩ <;> rwa [e]
  have lo : d.Hit v (d.eLo c) := by rcases e_cases (d := d) c with ⟨e, -⟩ | ⟨e, -⟩ <;> rwa [e]
  refine ⟨lo, hi, a, gap l4 l1 l2, ?_, h1, h3.1⟩
  have := Q.place_lt _ hi
  rwa [pl_eHi] at this

theorem frac_mem (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) {t : ℝ} (ht : t ∈ CutC d z c) (hL : t ∈ Icc 0 L) :
    frac d L z c t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, a, b, e, -, -⟩ := chord_facts P Q h hc
  have hM : 0 < L - d.hi c + d.lo c + 2 := by linarith
  have hM' : (0 : ℝ) < d.hi c - d.lo c + 2 := by linarith
  unfold frac
  rcases ht with ⟨i, ht⟩ | ⟨i, h1, h2⟩
  · rw [if_pos i]
    split_ifs with k
    · exact ⟨div_nonneg (by linarith [hL.1]) hM.le, (div_le_one hM).2 (by linarith)⟩
    · have : (d.hi c : ℝ) - 1 ≤ t := ht.resolve_left k
      exact ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith [hL.2])⟩
  · rw [if_neg i]
    exact ⟨div_nonneg (by linarith) hM'.le, (div_le_one hM').2 (by linarith)⟩

open Classical in
/-- The coordinate along the guide of a point of the cap. -/
noncomputable def capX (d : Drawing V Λ) (ξ : ℕ → ℝ) (L : ℝ) (z : ℕ) (c : ℕ × ℕ) (t : ℝ) : ℝ :=
  if d.Ins c z then ξ (d.eHi c) + (ξ (d.eLo c) - ξ (d.eHi c)) * frac d L z c t
  else ξ (d.eLo c) + (ξ (d.eHi c) - ξ (d.eLo c)) * frac d L z c t

/-- A point of a cap in the coordinates of the strip. -/
theorem capPath_eq (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) (t : ℝ) : capPath d Ψ ξ L z c t =
      Ψ c.1 (capX d ξ L z c t, sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) (capX d ξ L z c t))) := by
  obtain ⟨h1, h2, -, -, -, l, l'⟩ := chord_facts P Q h hc
  have k := Q.coord_lt _ _ l l'
  unfold capPath capX
  split_ifs with i <;> rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
    first | rw [capPt_eq k] | rw [capPt_eq' k]

theorem capX_mem (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) {t : ℝ} (ht : t ∈ CutC d z c) (hL : t ∈ Icc 0 L) :
    ξ c.1 ≤ capX d ξ L z c t ∧ capX d ξ L z c t ≤ ξ c.2 := by
  obtain ⟨h1, h2, -, -, -, l, l'⟩ := chord_facts P Q h hc
  have k := Q.coord_lt _ _ l l'
  obtain ⟨m0, m1⟩ := frac_mem P Q h hc ht hL
  unfold capX
  split_ifs with i <;> rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
    constructor <;> nlinarith [mul_nonneg (sub_pos.2 k).le m0,
      mul_nonneg (sub_pos.2 k).le (sub_nonneg.2 m1)]

theorem capPath_spec (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) {t : ℝ} (ht : t ∈ CutC d z c) (hL : t ∈ Icc 0 L) :
    ∃ x, capPath d Ψ ξ L z c t = Ψ c.1 (x, sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) x)) ∧
      ξ c.1 ≤ x ∧ x ≤ ξ c.2 ∧ 0 ≤ dep (ξ c.1) (ξ c.2) x ∧ dep (ξ c.1) (ξ c.2) x < 1 / 2 ∧
      0 < x ∧ x < 1 := by
  obtain ⟨h1, h2, -, -, -, l, l'⟩ := chord_facts P Q h hc
  obtain ⟨a, b⟩ := capX_mem P Q h hc ht hL
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
  exact ⟨_, capPath_eq P Q h hc t, a, b, y0, y1, by linarith, by linarith⟩

/-- At the ends of the arc that is replaced, the cap and the curve agree. -/
theorem capPath_end (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v)
    (hΨ : ∀ c, On d C v c → Ψ c.1 = Ψ c.2)
    (hs : ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2)) {c : ℕ × ℕ} (hc : On d C v c) {t : ℝ}
    (ht : t ∈ CutC d z c) (ht' : t ∉ Cut d z c) : capPath d Ψ ξ L z c t = γ t := by
  obtain ⟨h1, h2, a, b, e, -, -⟩ := chord_facts P Q h hc
  have hM : L - d.hi c + d.lo c + 2 ≠ 0 := by linarith
  have hM' : (d.hi c : ℝ) - d.lo c + 2 ≠ 0 := by linarith
  have up : d.up (d.eLo c) ↔ ¬ d.up (d.eHi c) := by
    have := hs c hc
    rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto
  have ab : d.Above c z ↔ (d.up (d.eLo c) ↔ d.Ins c z) := Iff.rfl
  have f1 := Q.fiber _ h1
  have f2 := Q.fiber _ h2
  have g1 : Ψ (d.eLo c) = Ψ c.1 := by
    have := hΨ c hc; rcases e_cases (d := d) c with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]; exact this.symm
  have g2 : Ψ (d.eHi c) = Ψ c.1 := by
    have := hΨ c hc; rcases e_cases (d := d) c with ⟨-, a⟩ | ⟨-, a⟩ <;> rw [a]; exact this.symm
  rw [pl_eLo, g1] at f1
  rw [pl_eHi, g2] at f2
  have one : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have mone : (-1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have at0 : ∀ ε p q : ℝ, capPt ε p q 0 = (p, ε) := by intro ε p q; simp [capPt]
  have at1 : ∀ ε p q : ℝ, capPt ε p q 1 = (q, ε) := by intro ε p q; simp [capPt]
  unfold capPath frac
  rcases ht with ⟨i, ht⟩ | ⟨i, k1, k2⟩
  · rw [if_pos i, if_pos i]
    have : t = d.lo c + 1 ∨ t = d.hi c - 1 := by
      by_contra n
      push Not at n
      exact ht' (Or.inl ⟨i, ht.imp (fun q => lt_of_le_of_ne q n.1)
        (fun q => lt_of_le_of_ne q n.2.symm)⟩)
    rcases this with rfl | rfl
    · rw [if_pos le_rfl, show L - d.hi c + 1 + ((d.lo c : ℝ) + 1) = L - d.hi c + d.lo c + 2 by ring,
        div_self hM, at1, f1 1 one, mul_one]
      congr 2
      rcases sg_cases (d.Above c z) with ⟨q, r⟩ | ⟨q, r⟩ <;>
        rcases sg_cases (d.up (d.eLo c)) with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [r, r'] <;> tauto
    · rw [if_neg (by linarith), show (d.hi c : ℝ) - 1 - d.hi c + 1 = 0 by ring, zero_div, at0,
        sub_eq_add_neg, f2 (-1) mone]
      congr 2
      rcases sg_cases (d.Above c z) with ⟨q, r⟩ | ⟨q, r⟩ <;>
        rcases sg_cases (d.up (d.eHi c)) with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [r, r'] <;>
        first | (norm_num; done) | (exfalso; tauto)
  · rw [if_neg i, if_neg i]
    have : t = d.lo c - 1 ∨ t = d.hi c + 1 := by
      by_contra n
      push Not at n
      exact ht' (Or.inr ⟨i, lt_of_le_of_ne k1 n.1.symm, lt_of_le_of_ne k2 n.2⟩)
    rcases this with rfl | rfl
    · rw [show (d.lo c : ℝ) - 1 - d.lo c + 1 = 0 by ring, zero_div, at0, sub_eq_add_neg,
        f1 (-1) mone]
      congr 2
      rcases sg_cases (d.Above c z) with ⟨q, r⟩ | ⟨q, r⟩ <;>
        rcases sg_cases (d.up (d.eLo c)) with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [r, r'] <;>
        first | (norm_num; done) | (exfalso; tauto)
    · rw [show (d.hi c : ℝ) + 1 - d.lo c + 1 = d.hi c - d.lo c + 2 by ring, div_self hM', at1,
        f2 1 one, mul_one]
      congr 2
      rcases sg_cases (d.Above c z) with ⟨q, r⟩ | ⟨q, r⟩ <;>
        rcases sg_cases (d.up (d.eHi c)) with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [r, r'] <;> tauto

theorem frac_cont (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : ContinuousOn (frac d L z c) (CutC d z c) := by
  obtain ⟨-, -, a, b, e, -, -⟩ := chord_facts P Q h hc
  by_cases i : d.Ins c z
  · have c1 : ContinuousOn (frac d L z c) (Iic ((d.lo c : ℝ) + 1)) := by
      refine ContinuousOn.congr (f := fun t =>
        (L - d.hi c + 1 + t) / (L - d.hi c + d.lo c + 2)) (by fun_prop) ?_
      intro t ht
      unfold frac
      rw [if_pos i, if_pos (show t ≤ (d.lo c : ℝ) + 1 from ht)]
    have c2 : ContinuousOn (frac d L z c) (Ici ((d.hi c : ℝ) - 1)) := by
      refine ContinuousOn.congr (f := fun t =>
        (t - d.hi c + 1) / (L - d.hi c + d.lo c + 2)) (by fun_prop) ?_
      intro t ht
      have : (d.hi c : ℝ) - 1 ≤ t := ht
      unfold frac
      rw [if_pos i, if_neg (by linarith)]
    refine (c1.union_of_isClosed c2 isClosed_Iic isClosed_Ici).mono ?_
    rintro t (⟨-, k⟩ | ⟨k, -⟩)
    · exact k
    · exact absurd i k
  · refine ContinuousOn.congr (f := fun t : ℝ => (t - d.lo c + 1) / (d.hi c - d.lo c + 2))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro t _
    unfold frac
    rw [if_neg i]

theorem capPath_cont (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : ContinuousOn (capPath d Ψ ξ L z c) (CutC d z c ∩ Icc 0 L) := by
  obtain ⟨h1, h2, -, -, -, l, l'⟩ := chord_facts P Q h hc
  have fc := (frac_cont (z := z) P Q h hc).mono (inter_subset_left (t := Icc 0 L))
  have cx : ContinuousOn (capX d ξ L z c) (CutC d z c ∩ Icc 0 L) := by
    unfold capX
    by_cases i : d.Ins c z
    · simp only [if_pos i]; exact continuousOn_const.add (continuousOn_const.mul fc)
    · simp only [if_neg i]; exact continuousOn_const.add (continuousOn_const.mul fc)
  have e : ContinuousOn (fun t => Ψ c.1 (capX d ξ L z c t,
      sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) (capX d ξ L z c t))))
      (CutC d z c ∩ Icc 0 L) := by
    refine (Q.strip_cont c.1).comp (cx.prodMk (continuousOn_const.mul
      (continuousOn_const.sub ?_))) ?_
    · exact (dep_cont _ _).comp_continuousOn cx
    · rintro t ⟨ht, hL⟩
      obtain ⟨a, b⟩ := capX_mem P Q h hc ht hL
      have p1 := Q.coord _ (l.trans l')
      have p2 := Q.coord _ l'
      obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
      exact strip_mem _ y0 y1 (by linarith) (by linarith)
  exact e.congr fun t _ => capPath_eq P Q h hc t

theorem cut_open (c : ℕ × ℕ) : IsOpen (Cut d z c) := by
  by_cases i : d.Ins c z
  · have : Cut d z c = Iio ((d.lo c : ℝ) + 1) ∪ Ioi ((d.hi c : ℝ) - 1) := by
      ext t; simp [Cut, i]
    rw [this]; exact isOpen_Iio.union isOpen_Ioi
  · have : Cut d z c = Ioo ((d.lo c : ℝ) - 1) (d.hi c + 1) := by
      ext t; simp [Cut, i]
    rw [this]; exact isOpen_Ioo

theorem cutC_closed (c : ℕ × ℕ) : IsClosed (CutC d z c) := by
  by_cases i : d.Ins c z
  · have : CutC d z c = Iic ((d.lo c : ℝ) + 1) ∪ Ici ((d.hi c : ℝ) - 1) := by
      ext t; simp [CutC, i]
    rw [this]; exact isClosed_Iic.union isClosed_Ici
  · have : CutC d z c = Icc ((d.lo c : ℝ) - 1) (d.hi c + 1) := by
      ext t; simp [CutC, i]
    rw [this]; exact isClosed_Icc

theorem drawn_cont (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v)
    (hΨ : ∀ c, On d C v c → Ψ c.1 = Ψ c.2)
    (hs : ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2)) :
    ContinuousOn (drawn d Ψ ξ γ L C v z) (Icc 0 L) := by
  -- the closed pieces: what is kept of the curve, and one arc for every cap
  let F : Option {c // d.Cap C v z c} → Set ℝ := fun o => match o with
    | none => Icc 0 L \ ⋃ c : {c // d.Cap C v z c}, Cut d z c.1
    | some c => CutC d z c.1 ∩ Icc 0 L
  haveI : Finite {c // d.Cap C v z c} :=
    Finite.of_injective (β := C) (fun c => ⟨c.1, c.2.1⟩) fun a b e => by
      simpa [Subtype.ext_iff] using e
  have cover : Icc 0 L ⊆ ⋃ o, F o := by
    intro t ht
    by_cases k : ∃ c : {c // d.Cap C v z c}, t ∈ Cut d z c.1
    · obtain ⟨c, hc⟩ := k
      exact mem_iUnion.2 ⟨some c, cut_subset _ _ hc, ht⟩
    · exact mem_iUnion.2 ⟨none, ht, fun m => k (mem_iUnion.1 m)⟩
  refine ContinuousOn.mono ?_ cover
  refine (locallyFinite_of_finite F).continuousOn_iUnion ?_ ?_
  · rintro (_ | c)
    · exact isClosed_Icc.sdiff (isOpen_iUnion fun c => cut_open _)
    · exact (cutC_closed _).inter isClosed_Icc
  · rintro (_ | c)
    · refine Q.cont.continuousOn.congr ?_
      rintro t ⟨ht, ht'⟩
      by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
      · obtain ⟨c, hc, m⟩ := k
        rw [drawn_cap P h hc m]
        exact capPath_end P Q h hΨ hs ⟨hc.1, hc.2.1⟩ m
          fun m' => ht' (mem_iUnion.2 ⟨⟨c, hc⟩, m'⟩)
      · exact drawn_off fun c hc m => k ⟨c, hc, m⟩
    · refine (capPath_cont P Q h ⟨c.2.1, c.2.2.1⟩).congr ?_
      rintro t ⟨ht, -⟩
      exact drawn_cap P h c.2 ht

theorem drawn_closed (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v)
    (closed : γ 0 = γ L) :
    drawn d Ψ ξ γ L C v z 0 = drawn d Ψ ξ γ L C v z L := by
  by_cases k : ∃ c, d.Cap C v z c ∧ d.Ins c z
  · obtain ⟨c, hc, i⟩ := k
    obtain ⟨-, -, a, b, e, -, -⟩ := chord_facts P Q h ⟨hc.1, hc.2.1⟩
    rw [drawn_cap P h hc (Or.inl ⟨i, Or.inl (by linarith)⟩),
      drawn_cap P h hc (Or.inl ⟨i, Or.inr (by linarith)⟩)]
    unfold capPath frac
    rw [if_pos i, if_pos i, if_pos i, if_pos i, if_pos (by linarith), if_neg (by linarith)]
    congr 3
    ring
  · have off : ∀ t : ℝ, t = 0 ∨ t = L → ∀ c, d.Cap C v z c → t ∉ CutC d z c := by
      rintro t ht c hc (⟨i, -⟩ | ⟨-, m1, m2⟩)
      · exact k ⟨c, hc, i⟩
      · obtain ⟨-, -, a, b, e, -, -⟩ := chord_facts P Q h ⟨hc.1, hc.2.1⟩
        rcases ht with rfl | rfl <;> linarith
    rw [drawn_off (off 0 (Or.inl rfl)), drawn_off (off L (Or.inr rfl)), closed]

theorem frac_inj (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : InjOn (frac d L z c) (CutC d z c ∩ Ico 0 L) := by
  obtain ⟨-, -, a, b, e, -, -⟩ := chord_facts P Q h hc
  have hM : L - d.hi c + d.lo c + 2 ≠ 0 := by linarith
  have hM' : (d.hi c : ℝ) - d.lo c + 2 ≠ 0 := by linarith
  rintro t ⟨ht, t0, t1⟩ s ⟨hs, s0, s1⟩ E
  unfold frac at E
  rcases ht with ⟨i, ht⟩ | ⟨i, -⟩
  · rw [if_pos i, if_pos i] at E
    split_ifs at E with k k'
    all_goals
      have E' := (div_left_inj' hM).1 E
      linarith
  · rw [if_neg i, if_neg i] at E
    have E' := (div_left_inj' hM').1 E
    linarith

theorem capX_inj (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : InjOn (capX d ξ L z c) (CutC d z c ∩ Ico 0 L) := by
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q h hc
  have k := Q.coord_lt _ _ l l'
  have ne : ξ (d.eLo c) - ξ (d.eHi c) ≠ 0 := by
    rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> intro e <;> linarith
  intro t ht s hs E
  refine frac_inj (z := z) P Q h hc ht hs ?_
  unfold capX at E
  by_cases i : d.Ins c z
  · rw [if_pos i, if_pos i] at E
    exact mul_left_cancel₀ ne (by linarith)
  · rw [if_neg i, if_neg i] at E
    exact mul_left_cancel₀ ne (by linarith)

theorem capPath_inj (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) : InjOn (capPath d (fun _ => Φ) ξ L z c) (CutC d z c ∩ Ico 0 L) := by
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h hc
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  have mem : ∀ t ∈ CutC d z c ∩ Ico 0 L, (capX d ξ L z c t, sg (d.Above c z) *
      (1 - dep (ξ c.1) (ξ c.2) (capX d ξ L z c t))) ∈ Strip := by
    rintro t ⟨ht, hL⟩
    obtain ⟨a, b⟩ := capX_mem P Q.toTrack h hc ht (Ico_subset_Icc_self hL)
    obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
    exact strip_mem _ y0 y1 (by linarith) (by linarith)
  intro t ht s hs E
  rw [capPath_eq P Q.toTrack h hc, capPath_eq P Q.toTrack h hc] at E
  exact capX_inj P Q.toTrack h hc ht hs
    (congrArg Prod.fst (Q.strip_inj (mem t ht) (mem s hs) E))

theorem coord_iff (Q : Position d v Φ ξ γ L) {u u' : ℕ} (hu : u < d.N) (hu' : u' < d.N) :
    ξ u < ξ u' ↔ u < u' := by
  constructor
  · intro k
    by_contra n
    rcases Nat.lt_or_eq_of_le (not_lt.1 n) with m | rfl
    · exact absurd (Q.coord_lt _ _ m hu) (by linarith)
    · exact lt_irrefl _ k
  · exact fun k => Q.coord_lt _ _ k hu'

/-- Two caps of one curve do not meet, also when they belong to two regions. The two caps of one
chord lie on different sides. -/
theorem caps_disjoint (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v)
    {c c' : ℕ × ℕ} {z' : ℕ} (hc : On d C v c) (hc' : On d C v c')
    (n : c ≠ c' ∨ ¬ (d.Ins c z ↔ d.Ins c z')) {t s : ℝ}
    (ht : t ∈ CutC d z c) (hs : s ∈ CutC d z' c') (tL : t ∈ Icc 0 L) (sL : s ∈ Icc 0 L) :
    capPath d (fun _ => Φ) ξ L z c t ≠ capPath d (fun _ => Φ) ξ L z' c' s := by
  obtain ⟨x, e, a, b, y0, y1, x0, x1⟩ := capPath_spec P Q.toTrack h hc ht tL
  obtain ⟨x', e', a', b', y0', y1', x0', x1'⟩ := capPath_spec P Q.toTrack h hc' hs sL
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h hc
  obtain ⟨-, -, -, -, -, k, k'⟩ := chord_facts P Q.toTrack h hc'
  intro E
  rw [e, e'] at E
  have E' := Q.strip_inj (strip_mem _ y0 y1 x0 x1) (strip_mem _ y0' y1' x0' x1') E
  have xx : x = x' := congrArg Prod.fst E'
  have yy : sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) x) =
    sg (d.Above c' z') * (1 - dep (ξ c'.1) (ξ c'.2) x') := congrArg Prod.snd E'
  subst xx
  have side : (d.Above c z ↔ d.Above c' z') ∧
      dep (ξ c.1) (ξ c.2) x = dep (ξ c'.1) (ξ c'.2) x := by
    rcases sg_cases (d.Above c z) with ⟨r0, r⟩ | ⟨r0, r⟩ <;>
      rcases sg_cases (d.Above c' z') with ⟨r0', r'⟩ | ⟨r0', r'⟩ <;> rw [r, r'] at yy <;>
      first
        | exact ⟨iff_of_true r0 r0', by linarith⟩
        | exact ⟨iff_of_false r0 r0', by linarith⟩
        | (exfalso; linarith)
  by_cases cc : c = c'
  · subst cc
    have := n.resolve_left (fun w => w rfl)
    have s := side.1
    unfold Drawing.Above at s
    tauto
  obtain ⟨n1, n2, n3, n4⟩ := h.ends c hc.1 c' hc'.1 hc.2 hc'.2 cc
  have nl := h.pos c hc.1 c' hc'.1 hc.2 hc'.2
  have ne : ∀ a b : ℕ, a < d.N → b < d.N → a ≠ b → ξ a ≠ ξ b := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with q | q
    · exact (Q.coord_lt _ _ q hb).ne
    · exact (Q.coord_lt _ _ q ha).ne'
  have c1 : c.1 < d.N := l.trans l'
  have c1' : c'.1 < d.N := k.trans k'
  unfold Drawing.Link Drawing.Und at nl
  rcases dep_ne (ne _ _ c1 c1' n1) (ne _ _ l' k' n4) a b a' b' side.2 with
    ⟨w1, w2, w3, -⟩ | ⟨w1, w2, w3, -⟩ | w | w
  · rw [coord_iff Q c1 c1'] at w1
    rw [coord_iff Q c1' l'] at w2
    rw [coord_iff Q l' k'] at w3
    omega
  · rw [coord_iff Q c1' c1] at w1
    rw [coord_iff Q c1 k'] at w2
    rw [coord_iff Q k' l'] at w3
    omega
  · exact ne _ _ c1 k' n2 w
  · exact ne _ _ l' c1' n3 w.symm

/-- A cap does not meet what is left of the curve, in the same region or in another. -/
theorem cap_arc (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v) {c : ℕ × ℕ} {z' : ℕ}
    (oc : On d C v c) {t s : ℝ} (ht : t ∈ CutC d z c) (tL : t ∈ Icc 0 L) (sL : s ∈ Icc 0 L)
    (hs : ∀ e, d.Cap C v z' e → s ∉ CutC d z' e) :
    capPath d (fun _ => Φ) ξ L z c t ≠ γ s := by
  obtain ⟨x, e, a, b, y0, y1, x0, x1⟩ := capPath_spec P Q.toTrack h oc ht tL
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h oc
  intro E
  rw [e] at E
  obtain ⟨u, hu, au⟩ := Q.only s sL _ (strip_mem _ y0 y1 x0 x1) E.symm
  have au' := abs_lt.1 au
  have f := Q.fiber u hu (s - d.pl u) au'
  rw [add_sub_cancel] at f
  rw [f] at E
  have mem : (ξ u, sg (d.up u) * (s - d.pl u)) ∈ Strip := by
    refine ⟨Q.coord _ hu.1, ?_⟩
    rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> constructor <;> simp only <;>
      linarith [au'.1, au'.2]
  have E' := Q.strip_inj (strip_mem _ y0 y1 x0 x1) mem E
  have xx : x = ξ u := congrArg Prod.fst E'
  have yy : sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) x) = sg (d.up u) * (s - d.pl u) :=
    congrArg Prod.snd E'
  -- the hit is not an end of a chord of the curve
  have near : (d.pl u : ℝ) - 1 ≤ s ∧ s ≤ (d.pl u : ℝ) + 1 := by
    rcases sg_cases (d.Above c z) with ⟨-, r⟩ | ⟨-, r⟩ <;>
      rcases sg_cases (d.up u) with ⟨-, r'⟩ | ⟨-, r'⟩ <;> rw [r, r'] at yy <;>
      constructor <;> linarith
  have free : ∀ c', On d C v c' → u ≠ c'.1 ∧ u ≠ c'.2 := by
    intro c' hc'
    by_contra k
    have k' : u = c'.1 ∨ u = c'.2 := by tauto
    obtain ⟨e, he, hse⟩ := near_endC P h (z := z') hc' k' near.1 near.2
    exact hs e he hse
  have sv : d.Surv C u := fun c' h1 h2 => free c' ⟨h1, h2.trans hu.2⟩
  -- it lies strictly inside the interval of the cap, which the last condition excludes
  rw [xx] at a b
  have fc := free c oc
  have u1 : c.1 < u := by
    by_contra q
    exact absurd (Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) fc.1) (l.trans l')) (by linarith)
  have u2 : u < c.2 := by
    by_contra q
    exact absurd (Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) fc.2.symm) hu.1) (by linarith)
  exact h.clear c oc.1 u oc.2 hu ⟨u1, u2⟩ sv

/-- **The curve of a region is a simple closed curve.** -/
theorem drawn_inj (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v) :
    InjOn (drawn d (fun _ => Φ) ξ γ L C v z) (Ico 0 L) := by
  intro t ht s hs E
  have tL := Ico_subset_Icc_self ht
  have sL := Ico_subset_Icc_self hs
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  · obtain ⟨c, hc, mt⟩ := k
    rw [drawn_cap P h hc mt] at E
    by_cases k' : ∃ c, d.Cap C v z c ∧ s ∈ CutC d z c
    · obtain ⟨c', hc', ms⟩ := k'
      rw [drawn_cap P h hc' ms] at E
      by_cases n : c = c'
      · subst n
        exact capPath_inj P Q h ⟨hc.1, hc.2.1⟩ ⟨mt, ht⟩ ⟨ms, hs⟩ E
      · exact absurd E (caps_disjoint P Q h ⟨hc.1, hc.2.1⟩ ⟨hc'.1, hc'.2.1⟩ (.inl n) mt ms tL sL)
    · push Not at k'
      rw [drawn_off k'] at E
      exact absurd E (cap_arc P Q h ⟨hc.1, hc.2.1⟩ mt tL sL k')
  · push Not at k
    rw [drawn_off k] at E
    by_cases k' : ∃ c, d.Cap C v z c ∧ s ∈ CutC d z c
    · obtain ⟨c', hc', ms⟩ := k'
      rw [drawn_cap P h hc' ms] at E
      exact absurd E.symm (cap_arc P Q h ⟨hc'.1, hc'.2.1⟩ ms sL tL k)
    · push Not at k'
      rw [drawn_off k'] at E
      exact Q.inj ht hs E

/-- The curves of two different regions are disjoint. -/
theorem drawn_disjoint (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v) {z' : ℕ}
    (n : ¬ d.Same C v z z') {t s : ℝ} (tL : t ∈ Ico 0 L) (sL : s ∈ Ico 0 L) :
    drawn d (fun _ => Φ) ξ γ L C v z t ≠ drawn d (fun _ => Φ) ξ γ L C v z' s := by
  have tL' := Ico_subset_Icc_self tL
  have sL' := Ico_subset_Icc_self sL
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  · obtain ⟨c, hc, mt⟩ := k
    rw [drawn_cap P h hc mt]
    by_cases k' : ∃ c, d.Cap C v z' c ∧ s ∈ CutC d z' c
    · obtain ⟨c', hc', ms⟩ := k'
      rw [drawn_cap P h hc' ms]
      refine caps_disjoint P Q h ⟨hc.1, hc.2.1⟩ ⟨hc'.1, hc'.2.1⟩ ?_ mt ms tL' sL'
      by_contra w
      push Not at w
      obtain ⟨rfl, w⟩ := w
      refine n fun e he hv => ?_
      by_cases q : e = c
      · rw [q]; exact w
      · rw [hc.2.2 e he hv q, hc'.2.2 e he hv q]
    · push Not at k'
      rw [drawn_off k']
      exact cap_arc P Q h ⟨hc.1, hc.2.1⟩ mt tL' sL' k'
  · push Not at k
    rw [drawn_off k]
    by_cases k' : ∃ c, d.Cap C v z' c ∧ s ∈ CutC d z' c
    · obtain ⟨c', hc', ms⟩ := k'
      rw [drawn_cap P h hc' ms]
      exact (cap_arc P Q h ⟨hc'.1, hc'.2.1⟩ ms sL' tL' k).symm
    · push Not at k'
      rw [drawn_off k']
      intro E
      have := Q.inj tL sL E
      subst this
      obtain ⟨c, hc, hv, w⟩ : ∃ c ∈ C, d.own c.1 = v ∧ ¬ (d.Ins c z ↔ d.Ins c z') := by
        unfold Drawing.Same at n; push Not at n
        obtain ⟨c, h1, h2, h3⟩ := n
        exact ⟨c, h1, h2, by tauto⟩
      exact no_common P h ⟨hc, hv⟩ w k k'

/-- The same as a map of the circle: the drawn curve is the image of an injective
continuous map from a circle. -/
theorem drawn_simple (P : Places d v) (Q : Position d v Φ ξ γ L) (h : d.Ok C v)
    (hs : ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2)) (z : ℕ) :
    ∃ f : C(AddCircle L, S), Function.Injective f ∧
      ∀ t ∈ Ico 0 L, f t = drawn d (fun _ => Φ) ξ γ L C v z t := by
  haveI : Fact (0 < L) := ⟨Q.len⟩
  have c0 : ContinuousOn (drawn d (fun _ => Φ) ξ γ L C v z) (Icc 0 (0 + L)) := by
    rw [zero_add]; exact drawn_cont P Q.toTrack h (fun _ _ => rfl) hs
  have e0 : drawn d (fun _ => Φ) ξ γ L C v z 0 = drawn d (fun _ => Φ) ξ γ L C v z (0 + L) := by
    rw [zero_add]; exact drawn_closed P Q.toTrack h Q.closed
  refine ⟨⟨AddCircle.liftIco L 0 (drawn d (fun _ => Φ) ξ γ L C v z), AddCircle.liftIco_continuous e0 c0⟩,
    ?_, ?_⟩
  · intro a b E
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 (0 + L), (t : AddCircle L) = a := by
      have := AddCircle.coe_image_Ico_eq L 0 ▸ mem_univ a
      exact this
    obtain ⟨s, hs', rfl⟩ : ∃ t ∈ Ico 0 (0 + L), (t : AddCircle L) = b := by
      have := AddCircle.coe_image_Ico_eq L 0 ▸ mem_univ b
      exact this
    simp only [ContinuousMap.coe_mk] at E
    rw [AddCircle.liftIco_coe_apply ht, AddCircle.liftIco_coe_apply hs'] at E
    rw [zero_add] at ht hs'
    rw [drawn_inj P Q h ht hs' E]
  · intro t ht
    simp only [ContinuousMap.coe_mk]
    exact AddCircle.liftIco_coe_apply (by rwa [zero_add])

end DiskGraphs

#print axioms DiskGraphs.drawn_simple
