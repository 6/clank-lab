import PCD.Paths

/-!
# Two copies of a disk

A disk is drawn in the square with corners `(0, 1)`, `(-1, 0)`, `(0, -1)`, `(1, 0)`. A second copy
is put next to it by the map `sh`, which moves the left sides of the square onto the right sides.
One more edge joins the two outer vertices.
-/

namespace PCD

open Set

/-- The square is given by `nr z ≤ 1`. -/
def nr (z : Plane) : ℝ := |z.1| + |z.2|

/-- `G` drawn in the square. The vertices `l, x, r, X` are the corners, in this order, and the
sides are edges. All other vertices, and the inner points of all other edges, are strictly inside. -/
structure InSquare {V : Type*} (G : SimpleGraph V) (l x r X : V) (p : V → Plane)
    (γ : V → V → ℝ → Plane) : Prop where
  inj : Function.Injective p
  arcs : ∀ u v, G.Adj u v →
      ContinuousOn (γ u v) (Icc 0 1) ∧ InjOn (γ u v) (Icc 0 1) ∧
      γ u v 0 = p u ∧ γ u v 1 = p v ∧
      (∀ w, p w ∈ γ u v '' Icc 0 1 → w = u ∨ w = v) ∧
      ∀ u' v', G.Adj u' v' → s(u, v) ≠ s(u', v') →
        ∀ z ∈ γ u v '' Icc 0 1 ∩ γ u' v' '' Icc 0 1,
          ∃ w, z = p w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')
  corners : p l = (0, 1) ∧ p x = (-1, 0) ∧ p r = (0, -1) ∧ p X = (1, 0)
  sides : G.Adj l x ∧ G.Adj x r ∧ G.Adj r X ∧ G.Adj X l
  inside : ∀ w, w ≠ l → w ≠ x → w ≠ r → w ≠ X → |(p w).1| + |(p w).2| < 1
  edges : ∀ u v, G.Adj u v →
    (∀ t ∈ Ioo (0 : ℝ) 1, |(γ u v t).1| + |(γ u v t).2| < 1) ∨
    ((s(u, v) = s(l, x) ∨ s(u, v) = s(x, r) ∨ s(u, v) = s(r, X) ∨ s(u, v) = s(X, l)) ∧
      γ u v '' Icc 0 1 = segment ℝ (p u) (p v))

/-- The map that puts the second copy next to the first. -/
noncomputable def sh (z : Plane) : Plane := (z.1 + 2 * (1 - |z.2|), z.2)

lemma sh_inj : Function.Injective sh := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [sh, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  simp only [Prod.mk.injEq, and_true]; linarith

lemma sh_cont : Continuous sh := by unfold sh; fun_prop

lemma sh_meet {y : Plane} (hy : nr y ≤ 1) (hz : nr (sh y) ≤ 1) :
    y.1 = -(sh y).1 ∧ y.2 = (sh y).2 ∧ nr y = 1 ∧ nr (sh y) = 1 ∧ 0 ≤ (sh y).1 := by
  obtain ⟨a, b⟩ := y
  simp only [nr, sh] at *
  have h1 := neg_abs_le a
  have h2 := le_abs_self (a + 2 * (1 - |b|))
  have h3 := abs_nonneg a
  have e : a = -(1 - |b|) := by linarith
  have e2 : a + 2 * (1 - |b|) = 1 - |b| := by linarith
  have e3 : 0 ≤ 1 - |b| := by linarith
  rw [e2, abs_of_nonneg e3, e, abs_neg, abs_of_nonneg e3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | exact e3 | ring

variable {V : Type} {G : SimpleGraph V} {l x r X : V} {p : V → Plane} {γ : V → V → ℝ → Plane}

namespace InSquare

lemma ne (h : InSquare G l x r X p γ) :
    l ≠ x ∧ l ≠ r ∧ l ≠ X ∧ x ≠ r ∧ x ≠ X ∧ r ≠ X := by
  obtain ⟨h1, h2, h3, h4⟩ := h.corners
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have e' := congrArg p e <;>
    simp only [h1, h2, h3, h4, Prod.mk.injEq] at e' <;> norm_num at e'

lemma le_vertex (h : InSquare G l x r X p γ) (w : V) : nr (p w) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.corners
  by_cases a : w = l
  · subst a; simp [nr, h1]
  by_cases b : w = x
  · subst b; simp [nr, h2]
  by_cases c : w = r
  · subst c; simp [nr, h3]
  by_cases d : w = X
  · subst d; simp [nr, h4]
  exact (h.inside w a b c d).le

lemma corner (h : InSquare G l x r X p γ) {w : V} (hw : nr (p w) = 1) :
    w = l ∨ w = x ∨ w = r ∨ w = X := by
  by_contra hc
  push Not at hc
  exact absurd hw (h.inside w hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).ne

/-- Where an edge meets the boundary of the square. -/
lemma bd (h : InSquare G l x r X p γ) {u v : V} (huv : G.Adj u v) {z : Plane}
    (hz : z ∈ γ u v '' Icc 0 1) :
    nr z < 1 ∨ (nr z = 1 ∧ ((z = (0, 1) ∧ l ∈ s(u, v)) ∨ (z = (-1, 0) ∧ x ∈ s(u, v)) ∨
      (z = (0, -1) ∧ r ∈ s(u, v)) ∨ (z = (1, 0) ∧ X ∈ s(u, v)) ∨
      (s(u, v) = s(l, x) ∧ z.1 < 0 ∧ 0 < z.2) ∨ (s(u, v) = s(x, r) ∧ z.1 < 0 ∧ z.2 < 0) ∨
      (s(u, v) = s(r, X) ∧ 0 < z.1 ∧ z.2 < 0) ∨ (s(u, v) = s(X, l) ∧ 0 < z.1 ∧ 0 < z.2))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.corners
  have hv : ∀ w, w ∈ s(u, v) → nr (p w) < 1 ∨ (nr (p w) = 1 ∧
      ((p w = (0, 1) ∧ l ∈ s(u, v)) ∨ (p w = (-1, 0) ∧ x ∈ s(u, v)) ∨
      (p w = (0, -1) ∧ r ∈ s(u, v)) ∨ (p w = (1, 0) ∧ X ∈ s(u, v)))) := by
    intro w hw
    rcases (h.le_vertex w).lt_or_eq with a | a
    · exact Or.inl a
    · refine Or.inr ⟨a, ?_⟩
      rcases h.corner a with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨h1, hw⟩
      · exact Or.inr (Or.inl ⟨h2, hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3, hw⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h4, hw⟩))
  have hv' : ∀ w, w ∈ s(u, v) → z = p w → nr z < 1 ∨ (nr z = 1 ∧ ((z = (0, 1) ∧ l ∈ s(u, v)) ∨
      (z = (-1, 0) ∧ x ∈ s(u, v)) ∨
      (z = (0, -1) ∧ r ∈ s(u, v)) ∨ (z = (1, 0) ∧ X ∈ s(u, v)) ∨
      (s(u, v) = s(l, x) ∧ z.1 < 0 ∧ 0 < z.2) ∨ (s(u, v) = s(x, r) ∧ z.1 < 0 ∧ z.2 < 0) ∨
      (s(u, v) = s(r, X) ∧ 0 < z.1 ∧ z.2 < 0) ∨ (s(u, v) = s(X, l) ∧ 0 < z.1 ∧ 0 < z.2))) := by
    rintro w hw rfl
    rcases hv w hw with a | ⟨a, b | b | b | b⟩
    · exact Or.inl a
    all_goals exact Or.inr ⟨a, by tauto⟩
  obtain ⟨-, -, e0, e1, -, -⟩ := h.arcs u v huv
  rcases h.edges u v huv with hin | ⟨hside, himg⟩
  · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    rcases ht0.lt_or_eq with a | rfl
    · rcases ht1.lt_or_eq with b | rfl
      · exact Or.inl (hin t ⟨a, b⟩)
      · exact hv' v (Sym2.mem_mk_right u v) e1
    · exact hv' u (Sym2.mem_mk_left u v) e0
  · rw [himg] at hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rcases ha.lt_or_eq with ha | rfl
    swap
    · have : b = 1 := by linarith
      subst this
      exact hv' v (Sym2.mem_mk_right u v) (by simp)
    rcases hb.lt_or_eq with hb | rfl
    swap
    · have : a = 1 := by linarith
      subst this
      exact hv' u (Sym2.mem_mk_left u v) (by simp)
    right
    rcases hside with hs | hs | hs | hs <;>
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [h1, h2, h3, h4, nr, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one,
        mul_neg, add_zero, zero_add, abs_neg, abs_of_pos ha, abs_of_pos hb, neg_neg_iff_pos,
        neg_pos, true_and, hs]
    all_goals refine ⟨by linarith, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha⟩))))))

lemma le_edge (h : InSquare G l x r X p γ) {u v : V} (huv : G.Adj u v) {z : Plane}
    (hz : z ∈ γ u v '' Icc 0 1) : nr z ≤ 1 := by
  rcases h.bd huv hz with a | a
  · exact a.le
  · exact a.1.le

end InSquare

/-! ### The graph -/

/-- The vertices of the second copy that are not in the first. -/
abbrev New (l x r : V) := {v : V // v ≠ l ∧ v ≠ x ∧ v ≠ r}

open Classical in
/-- The second copy. Its vertices `l, r` are those of the first copy, and its `x` is the first
copy's `X`. -/
noncomputable def i2 (l x r X : V) (v : V) : V ⊕ New l x r :=
  if h : v ≠ l ∧ v ≠ x ∧ v ≠ r then Sum.inr ⟨v, h⟩ else if v = x then Sum.inl X else Sum.inl v

/-- Two copies of `G` with a common path `l, X, r`, and an edge between the outer vertices. -/
def Double (G : SimpleGraph V) (l x r X : V) : SimpleGraph (V ⊕ New l x r) :=
  SimpleGraph.fromRel fun a b =>
    (∃ u v, G.Adj u v ∧ a = Sum.inl u ∧ b = Sum.inl v) ∨
    (∃ u v, G.Adj u v ∧ a = i2 l x r X u ∧ b = i2 l x r X v) ∨
    (a = Sum.inl x ∧ b = i2 l x r X X)

section maps
variable (hne : l ≠ x ∧ l ≠ r ∧ l ≠ X ∧ x ≠ r ∧ x ≠ X ∧ r ≠ X)
include hne

lemma i2_l : i2 l x r X l = Sum.inl l := by simp [i2, hne.1]
lemma i2_r : i2 l x r X r = Sum.inl r := by simp [i2, hne.2.2.2.1.symm]
omit hne in
lemma i2_x : i2 l x r X x = Sum.inl X := by simp [i2]
omit hne in
lemma i2_new {v : V} (h : v ≠ l ∧ v ≠ x ∧ v ≠ r) : i2 l x r X v = Sum.inr ⟨v, h⟩ := by
  rw [i2, dite_eq_left h]
lemma i2_X : i2 l x r X X = Sum.inr ⟨X, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm⟩ :=
  i2_new _

lemma i2_inj : Function.Injective (i2 l x r X) := by
  intro a b hab
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  unfold i2 at hab
  split_ifs at hab <;> simp_all <;> tauto

end maps

/-- The positions of the vertices. -/
noncomputable def pp (l x r : V) (p : V → Plane) : V ⊕ New l x r → Plane :=
  Sum.elim p fun v => sh (p v)

namespace InSquare
variable (h : InSquare G l x r X p γ)
include h

lemma sh_l : sh (p l) = p l := by rw [h.corners.1]; simp [sh]
lemma sh_r : sh (p r) = p r := by rw [h.corners.2.2.1]; simp [sh]
lemma sh_x : sh (p x) = p X := by rw [h.corners.2.1, h.corners.2.2.2]; simp [sh]; norm_num

lemma pp_i2 (v : V) : pp l x r p (i2 l x r X v) = sh (p v) := by
  by_cases hv : v ≠ l ∧ v ≠ x ∧ v ≠ r
  · rw [i2_new hv]; rfl
  · by_cases h1 : v = l
    · subst h1; rw [i2_l h.ne, h.sh_l]; rfl
    by_cases h2 : v = x
    · subst h2; rw [i2_x, h.sh_x]; rfl
    by_cases h3 : v = r
    · subst h3; rw [i2_r h.ne, h.sh_r]; rfl
    exact absurd ⟨h1, h2, h3⟩ hv

/-- A vertex of the first copy at a point of the second copy is a common vertex. -/
lemma common {v : V} {y : Plane} (hy : nr y ≤ 1) (e : p v = sh y) :
    ∃ w, y = p w ∧ (Sum.inl v : V ⊕ New l x r) = i2 l x r X w := by
  obtain ⟨-, -, -, m4, m5⟩ := sh_meet hy (e ▸ h.le_vertex v)
  rw [← e] at m4 m5
  rcases h.corner m4 with rfl | rfl | rfl | rfl
  · exact ⟨v, sh_inj (by rw [← e, h.sh_l]), (i2_l h.ne).symm⟩
  · rw [h.corners.2.1] at m5; norm_num at m5
  · exact ⟨v, sh_inj (by rw [← e, h.sh_r]), (i2_r h.ne).symm⟩
  · exact ⟨x, sh_inj (by rw [← e, h.sh_x]), i2_x.symm⟩

lemma pp_inj : Function.Injective (pp l x r p) := by
  have key : ∀ (a : V) (b : New l x r), p a ≠ sh (p b) := by
    intro a b e
    obtain ⟨w, hw, e2⟩ := h.common (h.le_vertex b) e
    rw [← h.inj hw, i2_new b.2] at e2
    simp at e2
  rintro (a | a) (b | b) e
  · exact congrArg _ (h.inj e)
  · exact absurd e (key a b)
  · exact absurd e.symm (key b a)
  · exact congrArg _ (Subtype.ext (h.inj (sh_inj e)))

end InSquare

/-- The outer edge. -/
noncomputable def out (t : ℝ) : Plane := (-1 + 4 * t, 8 * t * (1 - t))

lemma out_first {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : nr (out t) ≤ 1) : t = 0 := by
  simp only [nr, out] at h
  have a1 := le_abs_self (-1 + 4 * t)
  have a2 := neg_abs_le (-1 + 4 * t)
  have a3 := le_abs_self (8 * t * (1 - t))
  by_contra hne
  have hp : 0 < t := lt_of_le_of_ne h0 (Ne.symm hne)
  rcases le_total t (1 / 4) with ht | ht
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h1)]

lemma out_second {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {y : Plane} (hy : nr y ≤ 1)
    (h : out t = sh y) : t = 1 := by
  obtain ⟨a, b⟩ := y
  simp only [nr, out, sh, Prod.mk.injEq] at *
  obtain ⟨e1, rfl⟩ := h
  have hb : 0 ≤ 8 * t * (1 - t) := by
    have := sub_nonneg.2 h1; positivity
  rw [abs_of_nonneg hb] at *
  have a1 := le_abs_self a
  have a2 := neg_abs_le a
  by_contra hne
  have hp : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne h1 hne)
  have c1 : (1 - t) * (24 * t - 4) ≤ 0 := by nlinarith
  have c2 : 24 * t - 4 ≤ 0 := by
    by_contra hc
    exact absurd c1 (not_le.2 (mul_pos hp (not_le.1 hc)))
  nlinarith

/-! ### The drawing -/

/-- The edges of the double with their arcs. -/
inductive Arc (G : SimpleGraph V) (l x r X : V) (γ : V → V → ℝ → Plane) :
    Sym2 (V ⊕ New l x r) → Set Plane → Prop
  | one {u v : V} (huv : G.Adj u v) : Arc G l x r X γ s(Sum.inl u, Sum.inl v) (γ u v '' Icc 0 1)
  | two {u v : V} (huv : G.Adj u v) :
      Arc G l x r X γ s(i2 l x r X u, i2 l x r X v) (sh '' (γ u v '' Icc 0 1))
  | out : Arc G l x r X γ s(Sum.inl x, i2 l x r X X) (out '' Icc 0 1)

namespace InSquare
variable (h : InSquare G l x r X p γ)
include h

lemma arc_vertex {e : Sym2 (V ⊕ New l x r)} {S : Set Plane} (hS : Arc G l x r X γ e S)
    {w : V ⊕ New l x r} (hw : pp l x r p w ∈ S) : w ∈ e := by
  have hor : (∃ v, w = Sum.inl v) ∨ ∃ v, w = i2 l x r X v := by
    rcases w with v | v
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨v, (i2_new v.2).symm⟩
  have old : ∀ {u v w : V}, G.Adj u v → p w ∈ γ u v '' Icc 0 1 → w = u ∨ w = v :=
    fun huv hw => (h.arcs _ _ huv).2.2.2.2.1 _ hw
  cases hS with
  | one huv =>
    rcases hor with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rcases old huv hw with rfl | rfl <;> simp
    · rw [h.pp_i2] at hw
      have hn := h.le_edge huv hw
      obtain ⟨-, -, m3, -, -⟩ := sh_meet (h.le_vertex v) hn
      rcases h.corner m3 with rfl | rfl | rfl | rfl
      · rw [h.sh_l] at hw
        rw [i2_l h.ne]
        rcases old huv hw with rfl | rfl <;> simp
      · rw [h.sh_x] at hw
        rw [i2_x]
        rcases old huv hw with rfl | rfl <;> simp
      · rw [h.sh_r] at hw
        rw [i2_r h.ne]
        rcases old huv hw with rfl | rfl <;> simp
      · exfalso
        rw [h.corners.2.2.2] at hn
        norm_num [nr, sh] at hn
  | @two u u' huv =>
    have main : ∀ v, sh (p v) ∈ sh '' (γ u u' '' Icc 0 1) →
        i2 l x r X v ∈ s(i2 l x r X u, i2 l x r X u') := by
      intro v hv
      rw [sh_inj.mem_set_image] at hv
      rcases old huv hv with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    rcases hor with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨y, hy, e⟩ := hw
      obtain ⟨w, rfl, e2⟩ := h.common (h.le_edge huv hy) e.symm
      rw [e2]
      exact main w ⟨_, hy, rfl⟩
    · rw [h.pp_i2] at hw
      exact main v hw
  | out =>
    obtain ⟨t, ⟨h0, h1⟩, e⟩ := hw
    rcases hor with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have ht : t = 0 := out_first h0 h1 (by rw [e]; exact h.le_vertex v)
      subst ht
      have : p v = p x := by rw [h.corners.2.1]; change _ = p v at e; rw [← e]; norm_num [PCD.out]
      rw [h.inj this]; simp
    · rw [h.pp_i2] at e
      have ht : t = 1 := out_second h0 h1 (h.le_vertex v) e
      subst ht
      have : sh (p v) = sh (p X) := by rw [h.corners.2.2.2, ← e]; norm_num [PCD.out, sh]
      rw [h.inj (sh_inj this)]; simp

lemma arc_meet {e e' : Sym2 (V ⊕ New l x r)} {S S' : Set Plane} (hS : Arc G l x r X γ e S)
    (hS' : Arc G l x r X γ e' S') (hne : e ≠ e') {z : Plane} (hz : z ∈ S) (hz' : z ∈ S') :
    ∃ w, z = pp l x r p w ∧ w ∈ e ∧ w ∈ e' := by
  have hc := h.corners
  -- the two copies
  have c12 : ∀ {u v u' v' : V}, G.Adj u v → G.Adj u' v' →
      s((Sum.inl u : V ⊕ New l x r), Sum.inl v) ≠ s(i2 l x r X u', i2 l x r X v') →
      ∀ {z : Plane}, z ∈ γ u v '' Icc 0 1 → z ∈ sh '' (γ u' v' '' Icc 0 1) →
      ∃ w, z = pp l x r p w ∧ w ∈ s((Sum.inl u : V ⊕ New l x r), Sum.inl v) ∧
        w ∈ s(i2 l x r X u', i2 l x r X v') := by
    rintro u v u' v' huv huv' hne z hz ⟨y, hy, rfl⟩
    obtain ⟨m1, m2, m3, m4, m5⟩ := sh_meet (h.le_edge huv' hy) (h.le_edge huv hz)
    have w1 : ∀ w : V, w ∈ s(u, v) →
        (Sum.inl w : V ⊕ New l x r) ∈ s((Sum.inl u : V ⊕ New l x r), Sum.inl v) := by
      intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl <;> simp
    have w2 : ∀ w : V, w ∈ s(u', v') → i2 l x r X w ∈ s(i2 l x r X u', i2 l x r X v') := by
      intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl <;> simp
    have e1 : ∀ a b : V, s(u, v) = s(a, b) →
        s((Sum.inl u : V ⊕ New l x r), Sum.inl v) = s(Sum.inl a, Sum.inl b) := fun a b e =>
      congrArg (Sym2.map Sum.inl) e
    have e2 : ∀ a b : V, s(u', v') = s(a, b) →
        s(i2 l x r X u', i2 l x r X v') = s(i2 l x r X a, i2 l x r X b) := fun a b e =>
      congrArg (Sym2.map (i2 l x r X)) e
    rcases h.bd huv hz with a | ⟨-, a⟩
    · exact absurd m4 a.ne
    rcases h.bd huv' hy with b | ⟨-, b⟩
    · exact absurd m3 b.ne
    generalize sh y = z at *
    rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ |
        ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
      rcases b with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ |
        ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;>
      first
      | (exfalso; norm_num at m1 m2 m5; done)
      | (exfalso; norm_num at m1 m2 m5 b1 b2; linarith)
      | (exfalso; norm_num at m1 m2 m5 a1 a2; linarith)
      | (exfalso; linarith)
      | exact ⟨Sum.inl l, hc.1.symm, w1 _ a, i2_l h.ne ▸ w2 _ b⟩
      | exact ⟨Sum.inl r, hc.2.2.1.symm, w1 _ a, i2_r h.ne ▸ w2 _ b⟩
      | exact ⟨Sum.inl X, hc.2.2.2.symm, w1 _ a, (i2_x (l := l) (x := x) (r := r) (X := X)) ▸ w2 _ b⟩
      | (refine absurd ?_ hne
         rw [e1 _ _ a, e2 _ _ b, i2_x]
         first
         | rw [i2_l h.ne, Sym2.eq_swap]
         | rw [i2_r h.ne, Sym2.eq_swap])
  have c1o : ∀ {u v : V}, G.Adj u v → ∀ {z : Plane}, z ∈ γ u v '' Icc 0 1 → z ∈ PCD.out '' Icc 0 1 →
      z = pp l x r p (Sum.inl x) := by
    rintro u v huv z hz ⟨t, ⟨h0, h1⟩, rfl⟩
    have ht := out_first h0 h1 (h.le_edge huv hz)
    subst ht
    change _ = p x
    rw [hc.2.1]; norm_num [PCD.out]
  have c2o : ∀ {u v : V}, G.Adj u v → ∀ {z : Plane}, z ∈ sh '' (γ u v '' Icc 0 1) →
      z ∈ PCD.out '' Icc 0 1 → z = pp l x r p (i2 l x r X X) := by
    rintro u v huv z ⟨y, hy, rfl⟩ ⟨t, ⟨h0, h1⟩, e⟩
    have ht := out_second h0 h1 (h.le_edge huv hy) e
    subst ht
    rw [h.pp_i2, hc.2.2.2, ← e]; norm_num [PCD.out, sh]
  have fin : ∀ w, z = pp l x r p w → ∃ w, z = pp l x r p w ∧ w ∈ e ∧ w ∈ e' := fun w hw =>
    ⟨w, hw, h.arc_vertex hS (hw ▸ hz), h.arc_vertex hS' (hw ▸ hz')⟩
  cases hS with
  | one huv =>
    cases hS' with
    | one huv' =>
      obtain ⟨w, hw, -, -⟩ := (h.arcs _ _ huv).2.2.2.2.2 _ _ huv'
        (fun e => hne (congrArg (Sym2.map Sum.inl) e)) z ⟨hz, hz'⟩
      exact fin (Sum.inl w) hw
    | two huv' => exact c12 huv huv' hne hz hz'
    | out => exact fin _ (c1o huv hz hz')
  | two huv =>
    cases hS' with
    | one huv' =>
      obtain ⟨w, a, b, c⟩ := c12 huv' huv hne.symm hz' hz
      exact ⟨w, a, c, b⟩
    | two huv' =>
      obtain ⟨y, hy, rfl⟩ := hz
      rw [sh_inj.mem_set_image] at hz'
      obtain ⟨w, hw, -, -⟩ := (h.arcs _ _ huv).2.2.2.2.2 _ _ huv'
        (fun e => hne (congrArg (Sym2.map (i2 l x r X)) e)) y ⟨hy, hz'⟩
      exact fin (i2 l x r X w) (by rw [h.pp_i2, hw])
    | out => exact fin _ (c2o huv hz hz')
  | out =>
    cases hS' with
    | one huv' => exact fin _ (c1o huv' hz' hz)
    | two huv' => exact fin _ (c2o huv' hz' hz)
    | out => exact absurd rfl hne

/-- Every edge of the double has an arc. -/
lemma arc_exists {a b : V ⊕ New l x r} (hab : (Double G l x r X).Adj a b) :
    ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f 0 = pp l x r p a ∧
      f 1 = pp l x r p b ∧ Arc G l x r X γ s(a, b) (f '' Icc 0 1) := by
  have half : ∀ a b : V ⊕ New l x r, ((∃ u v, G.Adj u v ∧ a = Sum.inl u ∧ b = Sum.inl v) ∨
      (∃ u v, G.Adj u v ∧ a = i2 l x r X u ∧ b = i2 l x r X v) ∨
      (a = Sum.inl x ∧ b = i2 l x r X X)) →
      ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f 0 = pp l x r p a ∧
      f 1 = pp l x r p b ∧ Arc G l x r X γ s(a, b) (f '' Icc 0 1) := by
    rintro a b (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨a1, a2, a3, a4, -⟩ := h.arcs u v huv
      exact ⟨γ u v, a1, a2, a3, a4, Arc.one huv⟩
    · obtain ⟨a1, a2, a3, a4, -⟩ := h.arcs u v huv
      refine ⟨sh ∘ γ u v, sh_cont.comp_continuousOn a1, sh_inj.comp_injOn a2, ?_, ?_, ?_⟩
      · rw [h.pp_i2, ← a3]; rfl
      · rw [h.pp_i2, ← a4]; rfl
      · rw [image_comp]; exact Arc.two huv
    · refine ⟨PCD.out, by unfold PCD.out; fun_prop, ?_, ?_, ?_, Arc.out⟩
      · intro s _ t _ e
        simp only [PCD.out, Prod.mk.injEq] at e
        linarith [e.1]
      · change _ = p x; rw [h.corners.2.1]; norm_num [PCD.out]
      · rw [h.pp_i2, h.corners.2.2.2]; norm_num [PCD.out, sh]
  rcases hab.2 with hab | hab
  · exact half a b hab
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := half b a hab
    have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨f ∘ fun t => 1 - t, h1.comp (by fun_prop) hm, h2.comp ?_ hm, ?_, ?_, ?_⟩
    · intro s _ t _ e; simpa using e
    · simpa using h4
    · simpa using h3
    · have : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by simp
      rw [image_comp, this, Sym2.eq_swap]; exact h5

/-- The double is planar. -/
theorem double_planar : IsPlanar (Double G l x r X) := by
  classical
  refine ⟨pp l x r p, fun a b => if hab : (Double G l x r X).Adj a b then
    (h.arc_exists hab).choose else fun _ => 0, h.pp_inj, fun a b hab => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := (h.arc_exists hab).choose_spec
  simp only [dite_eq_left hab]
  refine ⟨f1, f2, f3, f4, fun w hw => Sym2.mem_iff.1 (h.arc_vertex f5 hw), ?_⟩
  intro a' b' hab' hne z hz
  simp only [dite_eq_left hab'] at hz
  obtain ⟨-, -, -, -, g5⟩ := (h.arc_exists hab').choose_spec
  obtain ⟨w, h1, h2, h3⟩ := h.arc_meet f5 g5 hne hz.1 hz.2
  exact ⟨w, h1, Sym2.mem_iff.1 h2, Sym2.mem_iff.1 h3⟩

end InSquare

end PCD
