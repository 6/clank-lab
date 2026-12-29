import Et0l.Geometry.Routing

/-!
# From geodesic spaces to graphs

A connected graph with edge lengths in `ℕ` (zero allowed) is realized as a geodesic metric space:
each two vertices of distance at most `q` are joined by a segment, and vertices of distance zero
are identified. This turns `TwoPathsInput` into a statement on walks, `graph_two_paths`.
-/

namespace Et0l.Routing

open Topology

/-- The total length of a walk, for lengths in `ℕ`. -/
def cost {W : Type} {G : SimpleGraph W} (l : Sym2 W → ℕ) {u v : W} (w : G.Walk u v) : ℕ :=
  (w.edges.map l).sum

section Cost
variable {W : Type} {G : SimpleGraph W} (l : Sym2 W → ℕ)

@[simp] lemma cost_nil (u : W) : cost l (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by simp [cost]

@[simp] lemma cost_cons {u v x : W} (h : G.Adj u v) (w : G.Walk v x) :
    cost l (.cons h w) = l s(u, v) + cost l w := by simp [cost]

@[simp] lemma cost_append {u v x : W} (w : G.Walk u v) (w' : G.Walk v x) :
    cost l (w.append w') = cost l w + cost l w' := by simp [cost, SimpleGraph.Walk.edges_append]

@[simp] lemma cost_reverse {u v : W} (w : G.Walk u v) : cost l w.reverse = cost l w := by
  simp [cost, SimpleGraph.Walk.edges_reverse, List.sum_reverse]

/-- The distance given by the lengths. -/
noncomputable def gd (G : SimpleGraph W) (l : Sym2 W → ℕ) (u v : W) : ℕ :=
  sInf {n | ∃ w : G.Walk u v, cost l w = n}

lemma gd_le {u v : W} (w : G.Walk u v) : gd G l u v ≤ cost l w := Nat.sInf_le ⟨w, rfl⟩

lemma exists_gd (hG : G.Connected) (u v : W) : ∃ w : G.Walk u v, cost l w = gd G l u v := by
  obtain ⟨w⟩ := hG.preconnected u v
  exact Nat.sInf_mem (s := {n | ∃ w : G.Walk u v, cost l w = n}) ⟨_, w, rfl⟩

@[simp] lemma gd_self (u : W) : gd G l u u = 0 :=
  Nat.le_zero.1 ((gd_le l (.nil : G.Walk u u)).trans (by simp))

lemma gd_comm (hG : G.Connected) (u v : W) : gd G l u v = gd G l v u := by
  have key : ∀ u v, gd G l u v ≤ gd G l v u := fun u v => by
    obtain ⟨w, hw⟩ := exists_gd l hG v u
    have := gd_le l w.reverse
    simpa [hw] using this
  exact le_antisymm (key u v) (key v u)

lemma gd_triangle (hG : G.Connected) (u v x : W) : gd G l u x ≤ gd G l u v + gd G l v x := by
  obtain ⟨w, hw⟩ := exists_gd l hG u v
  obtain ⟨w', hw'⟩ := exists_gd l hG v x
  have := gd_le l (w.append w')
  simpa [hw, hw'] using this

lemma gd_support {u v x : W} (w : G.Walk u v) (hx : x ∈ w.support) :
    gd G l u x + gd G l x v ≤ cost l w := by
  classical
  have h := congrArg (cost l) (w.take_spec hx)
  rw [cost_append] at h
  have h1 := gd_le l (w.takeUntil x hx)
  have h2 := gd_le l (w.dropUntil x hx)
  omega

end Cost

/-- A graph with lengths, bundled for the construction. -/
structure LGraph (W : Type) where
  G : SimpleGraph W
  conn : G.Connected
  l : Sym2 W → ℕ
  q : ℕ
  q_pos : 0 < q
  le_q : ∀ e ∈ G.edgeSet, l e ≤ q

namespace LGraph
variable {W : Type} (Λ : LGraph W)

noncomputable def d (u v : W) : ℕ := gd Λ.G Λ.l u v

lemma d_self (u : W) : Λ.d u u = 0 := gd_self _ u
lemma d_comm (u v : W) : Λ.d u v = Λ.d v u := gd_comm _ Λ.conn u v
lemma d_tri (u v x : W) : (Λ.d u x : ℝ) ≤ Λ.d u v + Λ.d v x := by
  exact_mod_cast gd_triangle _ Λ.conn u v x
lemma d_adj {u v : W} (h : Λ.G.Adj u v) : Λ.d u v ≤ Λ.q := by
  refine (gd_le Λ.l (.cons h .nil)).trans ?_
  simpa using Λ.le_q _ ((Λ.G.mem_edgeSet).2 h)

/-- A point on the segment from `u` to `v`, at distance `t` from `u`. -/
structure Pt where
  u : W
  v : W
  short : Λ.d u v ≤ Λ.q
  t : ℝ
  t_nonneg : 0 ≤ t
  t_le : t ≤ Λ.d u v

variable {Λ}

/-- The two ends of the segment of a point. -/
def Pt.nd (x : Λ.Pt) : Bool → W
  | false => x.u
  | true => x.v

/-- The distance to an end along the segment. -/
noncomputable def Pt.off (x : Λ.Pt) : Bool → ℝ
  | false => x.t
  | true => Λ.d x.u x.v - x.t

lemma Pt.off_nonneg (x : Λ.Pt) (i : Bool) : 0 ≤ x.off i := by
  cases i
  · exact x.t_nonneg
  · exact sub_nonneg.2 x.t_le

lemma Pt.off_le (x : Λ.Pt) (i : Bool) : x.off i ≤ Λ.q := by
  have h : (Λ.d x.u x.v : ℝ) ≤ Λ.q := by exact_mod_cast x.short
  have h1 := x.t_nonneg
  have h2 := x.t_le
  cases i <;> simp only [Pt.off] <;> linarith

lemma Pt.off_add (x : Λ.Pt) (i j : Bool) : (Λ.d (x.nd i) (x.nd j) : ℝ) ≤ x.off i + x.off j := by
  have h1 := x.t_nonneg
  have h2 := x.t_le
  cases i <;> cases j <;> simp only [Pt.off, Pt.nd, Λ.d_self, Λ.d_comm x.v x.u] <;>
    push_cast <;> linarith

/-- The length of the way from `x` to `y` through the ends `i` and `j`. -/
noncomputable def thr (x y : Λ.Pt) (i j : Bool) : ℝ :=
  x.off i + Λ.d (x.nd i) (y.nd j) + y.off j

noncomputable def thrMin (x y : Λ.Pt) : ℝ :=
  min (min (thr x y false false) (thr x y false true))
    (min (thr x y true false) (thr x y true true))

lemma thrMin_le (x y : Λ.Pt) (i j : Bool) : thrMin x y ≤ thr x y i j := by
  unfold thrMin
  cases i <;> cases j <;> simp

lemma exists_thrMin (x y : Λ.Pt) : ∃ i j, thrMin x y = thr x y i j := by
  unfold thrMin
  rcases min_choice (min (thr x y false false) (thr x y false true))
    (min (thr x y true false) (thr x y true true)) with h | h <;> rw [h]
  · rcases min_choice (thr x y false false) (thr x y false true) with h | h <;> rw [h] <;>
      exact ⟨_, _, rfl⟩
  · rcases min_choice (thr x y true false) (thr x y true true) with h | h <;> rw [h] <;>
      exact ⟨_, _, rfl⟩

def Same (x y : Λ.Pt) : Prop := x.u = y.u ∧ x.v = y.v

open Classical in
noncomputable def pd (x y : Λ.Pt) : ℝ :=
  if Same x y then min |x.t - y.t| (thrMin x y) else thrMin x y

lemma pd_le_thr (x y : Λ.Pt) (i j : Bool) : pd x y ≤ thr x y i j := by
  refine le_trans ?_ (thrMin_le x y i j)
  unfold pd
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

lemma pd_le_same {x y : Λ.Pt} (h : Same x y) : pd x y ≤ |x.t - y.t| := by
  unfold pd
  rw [ite_eq_left h]
  exact min_le_left _ _

lemma pd_cases (x y : Λ.Pt) :
    (Same x y ∧ pd x y = |x.t - y.t|) ∨ ∃ i j, pd x y = thr x y i j := by
  unfold pd
  split_ifs with h
  · rcases min_choice |x.t - y.t| (thrMin x y) with h' | h' <;> rw [h']
    · exact .inl ⟨h, rfl⟩
    · exact .inr (exists_thrMin x y)
  · exact .inr (exists_thrMin x y)

lemma Same.nd {x y : Λ.Pt} (h : Same x y) (i : Bool) : x.nd i = y.nd i := by
  cases i
  · exact h.1
  · exact h.2

lemma Same.off {x y : Λ.Pt} (h : Same x y) (i : Bool) : x.off i ≤ |x.t - y.t| + y.off i := by
  have h1 := le_abs_self (x.t - y.t)
  have h2 := neg_abs_le (x.t - y.t)
  cases i <;> simp only [Pt.off, h.1, h.2] <;> linarith

lemma Same.symm {x y : Λ.Pt} (h : Same x y) : Same y x := ⟨h.1.symm, h.2.symm⟩

lemma thr_comm (x y : Λ.Pt) (i j : Bool) : thr x y i j = thr y x j i := by
  unfold thr
  rw [Λ.d_comm]
  ring

lemma pd_symm_le (x y : Λ.Pt) : pd x y ≤ pd y x := by
  rcases pd_cases y x with ⟨h, e⟩ | ⟨i, j, e⟩ <;> rw [e]
  · rw [abs_sub_comm]
    exact pd_le_same h.symm
  · rw [thr_comm]
    exact pd_le_thr _ _ _ _

lemma pd_self (x : Λ.Pt) : pd x x = 0 := by
  refine le_antisymm ((pd_le_same ⟨rfl, rfl⟩).trans (by simp)) ?_
  rcases pd_cases x x with ⟨_, e⟩ | ⟨i, j, e⟩ <;> rw [e]
  · positivity
  · have := x.off_nonneg i
    have := x.off_nonneg j
    unfold thr
    positivity

lemma pd_triangle (x y z : Λ.Pt) : pd x z ≤ pd x y + pd y z := by
  rcases pd_cases x y with ⟨h, e⟩ | ⟨i, j, e⟩ <;> rcases pd_cases y z with ⟨h', e'⟩ | ⟨j', k, e'⟩ <;>
    rw [e, e']
  · refine (pd_le_same ⟨h.1.trans h'.1, h.2.trans h'.2⟩).trans ?_
    exact abs_sub_le _ _ _
  · refine (pd_le_thr x z j' k).trans ?_
    have := h.off j'
    unfold thr
    rw [h.nd j']
    linarith
  · refine (pd_le_thr x z i j).trans ?_
    have := h'.symm.off j
    rw [abs_sub_comm] at this
    unfold thr
    rw [h'.nd j]
    linarith
  · refine (pd_le_thr x z i k).trans ?_
    have h1 := y.off_add j j'
    have h2 := Λ.d_tri (x.nd i) (y.nd j) (z.nd k)
    have h3 := Λ.d_tri (y.nd j) (y.nd j') (z.nd k)
    unfold thr
    linarith

noncomputable instance : PseudoMetricSpace Λ.Pt where
  dist := pd
  dist_self := pd_self
  dist_comm x y := le_antisymm (pd_symm_le x y) (pd_symm_le y x)
  dist_triangle := pd_triangle

lemma dist_eq (x y : Λ.Pt) : dist x y = pd x y := rfl

/-- A vertex as a point. -/
noncomputable def vx (w : W) : Λ.Pt := ⟨w, w, by simp [Λ.d_self], 0, le_rfl, by simp⟩

@[simp] lemma vx_nd (w : W) (i : Bool) : (vx w : Λ.Pt).nd i = w := by cases i <;> rfl
@[simp] lemma vx_off (w : W) (i : Bool) : (vx w : Λ.Pt).off i = 0 := by
  cases i <;> simp [Pt.off, vx, Λ.d_self]

lemma dist_vx_le (x : Λ.Pt) (i : Bool) (w : W) : dist x (vx w) ≤ x.off i + Λ.d (x.nd i) w := by
  have := pd_le_thr x (vx w) i false
  rw [thr, vx_nd, vx_off, add_zero] at this
  exact this

lemma dist_vx (u v : W) : dist (vx u : Λ.Pt) (vx v) = Λ.d u v := by
  rcases pd_cases (vx u : Λ.Pt) (vx v) with ⟨h, e⟩ | ⟨i, j, e⟩
  · have : u = v := h.1
    subst this
    simp [Λ.d_self]
  · rw [dist_eq, e]
    simp [thr]

/-- The points of the segment from `u` to `v`. -/
noncomputable def seg (u v : W) (h : Λ.d u v ≤ Λ.q) (r : ℝ) : Λ.Pt :=
  ⟨u, v, h, max 0 (min r (Λ.d u v)), le_max_left _ _, by simp⟩

lemma dist_seg (u v : W) (h : Λ.d u v ≤ Λ.q) (r s : ℝ) :
    dist (seg u v h r) (seg u v h s) ≤ |r - s| := by
  refine (pd_le_same (x := seg u v h r) (y := seg u v h s) ⟨rfl, rfl⟩).trans ?_
  simp only [seg]
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-! ### Curves -/

/-- There is a curve of length at most `r` from `x` to `y`. -/
def Curve {X : Type} [PseudoMetricSpace X] (x y : X) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ g : ℝ → X, g 0 = x ∧ g r = y ∧
    ∀ s ∈ Set.Icc 0 r, ∀ t ∈ Set.Icc 0 r, dist (g s) (g t) ≤ |s - t|

section Curves
variable {X : Type} [PseudoMetricSpace X]

lemma Curve.symm {x y : X} {r : ℝ} (h : Curve x y r) : Curve y x r := by
  obtain ⟨hr, g, h0, h1, hg⟩ := h
  refine ⟨hr, fun t => g (r - t), by simpa using h1, by simpa using h0, fun s hs t ht => ?_⟩
  refine (hg _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
    ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans ?_
  rw [abs_sub_comm]
  simp

lemma Curve.trans {x y z : X} {r r' : ℝ} (h : Curve x y r) (h' : Curve y z r') :
    Curve x z (r + r') := by
  obtain ⟨hr, g, h0, h1, hg⟩ := h
  obtain ⟨hr', g', h0', h1', hg'⟩ := h'
  refine ⟨by linarith, fun t => if t ≤ r then g t else g' (t - r), by simp [hr, h0], ?_, ?_⟩
  · by_cases h : r' = 0
    · subst h
      simp only [add_zero, le_refl, ite_true]
      rw [h1, ← h0', h1']
    · have : ¬ r + r' ≤ r := by
        have : 0 < r' := lt_of_le_of_ne hr' (Ne.symm h)
        linarith
      simp only [this, ite_false]
      rw [add_sub_cancel_left, h1']
  · have key : ∀ s ∈ Set.Icc 0 (r + r'), ∀ t ∈ Set.Icc 0 (r + r'), s ≤ t →
        dist (if s ≤ r then g s else g' (s - r)) (if t ≤ r then g t else g' (t - r)) ≤ |s - t| := by
      intro s hs t ht hst
      obtain ⟨hs0, hs1⟩ := hs
      obtain ⟨ht0, ht1⟩ := ht
      by_cases h2 : t ≤ r
      · rw [ite_eq_left (hst.trans h2), ite_eq_left h2]
        exact hg _ ⟨hs0, hst.trans h2⟩ _ ⟨ht0, h2⟩
      · push Not at h2
        rw [ite_eq_right (not_le.2 h2)]
        by_cases h3 : s ≤ r
        · rw [ite_eq_left h3]
          have e1 := hg s ⟨hs0, h3⟩ r ⟨hr, le_rfl⟩
          have e2 := hg' 0 ⟨le_rfl, hr'⟩ (t - r) ⟨by linarith, by linarith⟩
          rw [h1] at e1
          rw [h0'] at e2
          rw [abs_of_nonpos (by linarith)] at e1 e2 ⊢
          linarith [dist_triangle (g s) y (g' (t - r))]
        · push Not at h3
          rw [ite_eq_right (not_le.2 h3)]
          refine (hg' _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩).trans ?_
          simp
    intro s hs t ht
    rcases le_total s t with h | h
    · exact key s hs t ht h
    · rw [dist_comm, abs_sub_comm]
      exact key t ht s hs h

lemma Curve.stay (x : X) {r : ℝ} (hr : 0 ≤ r) : Curve x x r :=
  ⟨hr, fun _ => x, rfl, rfl, fun s _ t _ => by simp⟩

lemma Curve.mono {x y : X} {r r' : ℝ} (h : Curve x y r) (hr : r ≤ r') : Curve x y r' := by
  have := h.trans (Curve.stay y (sub_nonneg.2 hr))
  rwa [add_sub_cancel] at this

lemma Curve.isometry {x y : X} (h : Curve x y (dist x y)) :
    ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (g s) (g t) = |s - t| := by
  obtain ⟨hr, g, h0, h1, hg⟩ := h
  refine ⟨g, h0, h1, ?_⟩
  have key : ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), s ≤ t →
      dist (g s) (g t) = |s - t| := by
    intro s hs t ht hst
    refine le_antisymm (hg s hs t ht) ?_
    have e1 := hg 0 ⟨le_rfl, hr⟩ s hs
    have e2 := hg t ht _ ⟨hr, le_rfl⟩
    rw [h0, abs_of_nonpos (by linarith [hs.1])] at e1
    rw [h1, abs_of_nonpos (by linarith [ht.2])] at e2
    rw [abs_of_nonpos (by linarith)]
    linarith [dist_triangle4 x (g s) (g t) y]
  intro s hs t ht
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [dist_comm, abs_sub_comm]
    exact key t ht s hs h

end Curves

lemma seg_t (x : Λ.Pt) : seg x.u x.v x.short x.t = x := by
  have h1 := x.t_nonneg
  have h2 := x.t_le
  cases x
  simp_all [seg]

lemma curve_seg (u v : W) (h : Λ.d u v ≤ Λ.q) {a b : ℝ} (hab : a ≤ b) :
    Curve (seg u v h a) (seg u v h b) (b - a) := by
  refine ⟨sub_nonneg.2 hab, fun t => seg u v h (a + t), by simp, by simp, fun s _ t _ => ?_⟩
  refine (dist_seg u v h _ _).trans ?_
  simp

lemma dist_seg_zero (u v : W) (h : Λ.d u v ≤ Λ.q) : dist (seg u v h 0) (vx u) ≤ 0 := by
  refine (dist_vx_le _ false u).trans ?_
  simp [seg, Pt.off, Pt.nd, Λ.d_self]

lemma dist_seg_end (u v : W) (h : Λ.d u v ≤ Λ.q) : dist (seg u v h (Λ.d u v)) (vx v) ≤ 0 := by
  refine (dist_vx_le _ true v).trans ?_
  simp [seg, Pt.off, Pt.nd, Λ.d_self]

variable (Λ) in
/-- The realization. -/
abbrev Rl : Type := SeparationQuotient Λ.Pt

variable (Λ) in
noncomputable def pr (x : Λ.Pt) : Λ.Rl := SeparationQuotient.mk x

variable (Λ) in
noncomputable def io (w : W) : Λ.Rl := Λ.pr (vx w)

lemma dist_mk (x y : Λ.Pt) : dist (Λ.pr x) (Λ.pr y) = dist x y := SeparationQuotient.dist_mk x y

lemma pr_surj (p : Λ.Rl) : ∃ x, Λ.pr x = p := SeparationQuotient.surjective_mk p

lemma dist_io (u v : W) : dist (Λ.io u) (Λ.io v) = Λ.d u v := by
  rw [io, io, dist_mk, dist_vx]

lemma pr_seg_zero (u v : W) (h : Λ.d u v ≤ Λ.q) : Λ.pr (seg u v h 0) = Λ.io u :=
  dist_le_zero.1 ((dist_mk _ _).trans_le (dist_seg_zero u v h))

lemma pr_seg_end (u v : W) (h : Λ.d u v ≤ Λ.q) : Λ.pr (seg u v h (Λ.d u v)) = Λ.io v :=
  dist_le_zero.1 ((dist_mk _ _).trans_le (dist_seg_end u v h))

lemma Curve.pr {x y : Λ.Pt} {r : ℝ} (h : Curve x y r) : Curve (Λ.pr x) (Λ.pr y) r := by
  obtain ⟨hr, g, h0, h1, hg⟩ := h
  exact ⟨hr, fun t => Λ.pr (g t), by simp [h0], by simp [h1],
    fun s hs t ht => (dist_mk _ _).trans_le (hg s hs t ht)⟩

lemma curve_end (x : Λ.Pt) (i : Bool) : Curve (Λ.pr x) (Λ.io (x.nd i)) (x.off i) := by
  cases i
  · have := (curve_seg x.u x.v x.short x.t_nonneg).pr.symm
    rw [seg_t, pr_seg_zero, sub_zero] at this
    exact this
  · have := (curve_seg x.u x.v x.short x.t_le).pr
    rw [seg_t, pr_seg_end] at this
    exact this

lemma curve_adj {u v : W} (h : Λ.G.Adj u v) : Curve (Λ.io u) (Λ.io v) (Λ.l s(u, v)) := by
  have := (curve_seg u v (Λ.d_adj h) (Nat.cast_nonneg (Λ.d u v))).pr
  rw [pr_seg_zero, pr_seg_end, sub_zero] at this
  refine this.mono ?_
  have h1 := gd_le Λ.l (.cons h .nil)
  simp only [cost_cons, cost_nil, add_zero] at h1
  exact_mod_cast h1

lemma curve_walk {u v : W} (w : Λ.G.Walk u v) : Curve (Λ.io u) (Λ.io v) (cost Λ.l w) := by
  induction w with
  | nil => simpa using Curve.stay _ le_rfl
  | cons h p ih =>
    rw [cost_cons, Nat.cast_add]
    exact (curve_adj h).trans ih

lemma isGeodesic : IsGeodesicSpace Λ.Rl := by
  intro p p'
  obtain ⟨x, rfl⟩ := pr_surj p
  obtain ⟨y, rfl⟩ := pr_surj p'
  apply Curve.isometry
  rw [dist_mk]
  rcases pd_cases x y with ⟨h, e⟩ | ⟨i, j, e⟩ <;> rw [dist_eq, e]
  · have e1 : Λ.pr y = Λ.pr (seg x.u x.v x.short y.t) := by
      congr 1
      conv_lhs => rw [← seg_t y]
      simp only [seg, h.1, h.2]
    have e2 : Λ.pr x = Λ.pr (seg x.u x.v x.short x.t) := by rw [seg_t]
    rw [e1, e2]
    rcases le_total x.t y.t with h' | h'
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact (curve_seg _ _ _ h').pr
    · rw [abs_of_nonneg (by linarith)]
      exact (curve_seg _ _ _ h').pr.symm
  · obtain ⟨w, hw⟩ := exists_gd Λ.l Λ.conn (x.nd i) (y.nd j)
    have h1 := curve_walk w
    rw [hw] at h1
    exact ((curve_end x i).trans h1).trans (curve_end y j).symm

/-! ### Walks and paths -/

lemma Curve.joinedIn {x y : Λ.Rl} {r : ℝ} (h : Curve x y r) :
    JoinedIn {p | dist x p ≤ r} x y := by
  obtain ⟨hr, g, h0, h1, hg⟩ := h
  have hm : ∀ t ∈ unitInterval, r * t ∈ Set.Icc 0 r := fun t ht =>
    ⟨mul_nonneg hr ht.1, by nlinarith [ht.2]⟩
  refine JoinedIn.ofLine (f := fun t => g (r * t)) ?_ (by simp [h0]) (by simp [h1]) ?_
  · have : LipschitzOnWith (Real.toNNReal r) (fun t => g (r * t)) unitInterval := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      refine (hg _ (hm s hs) _ (hm t ht)).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hr, Real.coe_toNNReal r hr, Real.dist_eq]
    exact this.continuousOn
  · rintro _ ⟨t, ht, rfl⟩
    have := hg 0 ⟨le_rfl, hr⟩ _ (hm t ht)
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (hm t ht).1] at this
    exact this.trans (hm t ht).2

/-- The points near a set of vertices. -/
def nearV (Λ : LGraph W) (S : Set W) : Set Λ.Rl := {p | ∃ x ∈ S, dist (Λ.io x) p ≤ Λ.q}

lemma joinedIn_walk {u v : W} (w : Λ.G.Walk u v) :
    JoinedIn (Λ.nearV {x | x ∈ w.support}) (Λ.io u) (Λ.io v) := by
  induction w with
  | @nil u =>
    refine JoinedIn.refl ?_
    exact ⟨u, by simp, by simp⟩
  | @cons u v x h p ih =>
    have h1 := ((curve_adj h).mono (Nat.cast_le.2 (Λ.le_q _ ((Λ.G.mem_edgeSet).2 h)))).joinedIn
    have h2 : JoinedIn (Λ.nearV {z | z ∈ (SimpleGraph.Walk.cons h p).support}) (Λ.io u) (Λ.io v) :=
      h1.mono fun y hy => ⟨u, by simp, hy⟩
    refine h2.trans (ih.mono ?_)
    rintro y ⟨z, hz, hy⟩
    exact ⟨z, by simp [show z ∈ p.support from hz], hy⟩

end LGraph

/-- `u` and `v` are joined by a walk in `S`. -/
def Jn {V : Type} (Y : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  ∃ w : Y.Walk u v, ∀ x ∈ w.support, x ∈ S

section Jn
variable {V : Type} {Y : SimpleGraph V} {S T : Set V} {u v x : V}

lemma Jn.symm (h : Jn Y S u v) : Jn Y S v u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

lemma Jn.trans (h : Jn Y S u v) (h' : Jn Y S v x) : Jn Y S u x := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', fun y hy => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hy with h | h
  · exact hw y h
  · exact hw' y h

lemma Jn.mono (h : Jn Y S u v) (hS : S ⊆ T) : Jn Y T u v := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x hx => hS (hw x hx)⟩

lemma Jn.refl (h : u ∈ S) : Jn Y S u u := ⟨.nil, by simpa using h⟩

end Jn

namespace LGraph
variable {W : Type} {Λ : LGraph W}

/-- The vertices near a set of points. -/
def nearP (Λ : LGraph W) (F : Set Λ.Rl) : Set W := {x | ∃ p ∈ F, dist p (Λ.io x) ≤ Λ.q}

lemma jn_same {F : Set Λ.Rl} (x : Λ.Pt) (hx : Λ.pr x ∈ F) (i j : Bool) :
    Jn Λ.G (Λ.nearP F) (x.nd i) (x.nd j) := by
  have key : Jn Λ.G (Λ.nearP F) x.u x.v := by
    obtain ⟨w, hw⟩ := exists_gd Λ.l Λ.conn x.u x.v
    refine ⟨w, fun z hz => ⟨_, hx, ?_⟩⟩
    have h1 : ((Λ.d x.u z : ℝ) + Λ.d z x.v) ≤ Λ.d x.u x.v := by
      have := gd_support Λ.l w hz
      rw [hw] at this
      exact_mod_cast this
    have h2 := dist_vx_le x false z
    have h3 := dist_vx_le x true z
    have h4 : (Λ.d x.u x.v : ℝ) ≤ Λ.q := by exact_mod_cast x.short
    simp only [Pt.off, Pt.nd] at h2 h3
    rw [Λ.d_comm x.v z] at h3
    rw [io, dist_mk]
    linarith
  have hu : ∀ i, x.nd i ∈ Λ.nearP F := fun i => ⟨_, hx, by
    rw [io, dist_mk]
    refine (dist_vx_le x i _).trans ?_
    simpa [Λ.d_self] using x.off_le i⟩
  cases i <;> cases j
  · exact Jn.refl (hu false)
  · exact key
  · exact key.symm
  · exact Jn.refl (hu true)

lemma jn_close {F : Set Λ.Rl} (x y : Λ.Pt) (hx : Λ.pr x ∈ F) (hy : Λ.pr y ∈ F)
    (h : dist x y ≤ Λ.q) (i j : Bool) : Jn Λ.G (Λ.nearP F) (x.nd i) (y.nd j) := by
  rcases pd_cases x y with ⟨h', _⟩ | ⟨i', j', e⟩
  · rw [← h'.nd j]
    exact jn_same x hx i j
  · refine ((jn_same x hx i i').trans ?_).trans (jn_same y hy j' j)
    obtain ⟨w, hw⟩ := exists_gd Λ.l Λ.conn (x.nd i') (y.nd j')
    refine ⟨w, fun z hz => ⟨_, hx, ?_⟩⟩
    have h1 : ((Λ.d (x.nd i') z : ℝ) + Λ.d z (y.nd j')) ≤ Λ.d (x.nd i') (y.nd j') := by
      have := gd_support Λ.l w hz
      rw [hw] at this
      exact_mod_cast this
    have h2 := dist_vx_le x i' z
    have h3 := y.off_nonneg j'
    have h4 : (0 : ℝ) ≤ Λ.d z (y.nd j') := Nat.cast_nonneg _
    rw [dist_eq, e, thr] at h
    rw [io, dist_mk]
    linarith

lemma jn_path {a z : W} (g : Path (Λ.io a) (Λ.io z)) :
    Jn Λ.G (Λ.nearP (Set.range g)) a z := by
  set F := Set.range g with hF
  have hc : IsPreconnected F := isPreconnected_range g.continuous
  let R : Λ.Rl → Λ.Rl → Prop := fun p p' =>
    ∀ x y : Λ.Pt, Λ.pr x = p → Λ.pr y = p' → ∀ i j, Jn Λ.G (Λ.nearP F) (x.nd i) (y.nd j)
  have hR : R (Λ.io a) (Λ.io z) := by
    refine hc.induction₂ R ?_ ?_ ?_ ⟨0, g.source⟩ ⟨1, g.target⟩
    · intro p hp
      have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hq)]
        with p' hp' hd x y hx hy i j
      subst hx hy
      refine jn_close x y hp hp' ?_ i j
      rw [← dist_mk, dist_comm]
      exact (Metric.mem_ball.1 hd).le
    · intro p p' p'' _ _ _ h1 h2 x y hx hy i j
      obtain ⟨m, hm⟩ := pr_surj p'
      exact (h1 x m hx hm i false).trans (h2 m y hm hy false j)
    · intro p p' _ _ h x y hx hy i j
      exact (h y x hy hx j i).symm
  simpa using hR (vx a) (vx z) rfl rfl false false

end LGraph

/-- `TwoPathsInput` for graphs with lengths in `ℕ`. -/
theorem graph_two_paths (H : TwoPathsInput) {W : Type} (Λ : LGraph W) (A Z : Set W) (K : ℝ)
    (hK : 0 < K) :
    (∃ S : Set W, (∀ x ∈ S, ∀ y ∈ S, (Λ.d x y : ℝ) ≤ K + 2 * Λ.q) ∧
      ∀ a ∈ A, ∀ z ∈ Z, ∀ w : Λ.G.Walk a z, ∃ x ∈ w.support, x ∈ S) ∨
    ∃ a ∈ A, ∃ z ∈ Z, ∃ a' ∈ A, ∃ z' ∈ Z, ∃ (P : Λ.G.Walk a z) (Q : Λ.G.Walk a' z'),
      ∀ x ∈ P.support, ∀ y ∈ Q.support, K / 272 ≤ Λ.d x y + 2 * Λ.q := by
  rcases H Λ.Rl LGraph.isGeodesic (Λ.io '' A) (Λ.io '' Z) K hK with ⟨S, hS, h⟩ | h
  · left
    refine ⟨{x | ∃ s ∈ S, dist (Λ.io x) s ≤ Λ.q}, ?_, ?_⟩
    · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
      rw [← LGraph.dist_io]
      have h1 := dist_triangle4 (Λ.io x) s t (Λ.io y)
      rw [dist_comm t] at h1
      linarith [hS s hs t ht]
    · intro a ha z hz w
      obtain ⟨g, hg⟩ := LGraph.joinedIn_walk w
      obtain ⟨t, ht⟩ := h _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩ g
      obtain ⟨x, hx, hd⟩ := hg t
      exact ⟨x, hx, _, ht, hd⟩
  · right
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨z, hz, rfl⟩, _, ⟨a', ha', rfl⟩, _, ⟨z', hz', rfl⟩, g, g', h⟩ := h
    obtain ⟨P, hP⟩ := LGraph.jn_path g
    obtain ⟨Q, hQ⟩ := LGraph.jn_path g'
    refine ⟨a, ha, z, hz, a', ha', z', hz', P, Q, fun x hx y hy => ?_⟩
    obtain ⟨_, ⟨s, rfl⟩, h1⟩ := hP x hx
    obtain ⟨_, ⟨t, rfl⟩, h2⟩ := hQ y hy
    have h3 := h s t
    have h4 := dist_triangle4 (g s) (Λ.io x) (Λ.io y) (g' t)
    rw [LGraph.dist_io, dist_comm (Λ.io y)] at h4
    linarith

end Et0l.Routing
