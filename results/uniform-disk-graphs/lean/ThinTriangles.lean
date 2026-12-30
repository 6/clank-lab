import Filling

/-!
# From the area bound to one thinness constant
-/

open SimpleGraph

namespace DiskGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Every geodesic triangle with vertices as corners is `δ`-thin: each vertex on one side
is within `δ` of a vertex on one of the other two. As `x`, `y`, `z` are arbitrary, this
covers all three sides. -/
def ThinTriangles (G : SimpleGraph V) (δ : ℕ) : Prop :=
  ∀ (x y z : V) (α : G.Walk x y) (β : G.Walk x z) (γ : G.Walk y z),
    α.length = G.dist x y → β.length = G.dist x z → γ.length = G.dist y z →
    ∀ a ∈ α.support, ∃ b, (b ∈ β.support ∨ b ∈ γ.support) ∧ G.dist a b ≤ δ

/-- If `g` grows by one at each step, the sum controls the change of `f ^ 2`. -/
theorem area_sq {f g : V → ℤ} (hf : Lip G f) (hf0 : ∀ v, 0 ≤ f v) (hg : Lip G g) {u v : V}
    (p : G.Walk u v) (h : g v - g u = p.length) :
    |f u ^ 2 - f v ^ 2| ≤ area f g p := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h1 := hg _ _ e
    have h2 := hg.walk p
    rw [Walk.length_cons] at h; push_cast at h
    have h3 : g w - g u = 1 := by rw [abs_le] at *; linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := ih (by linarith)
    have h5 := hf _ _ e
    have h6 : |f u ^ 2 - f w ^ 2| ≤ f u + f w := by
      rw [show f u ^ 2 - f w ^ 2 = (f u - f w) * (f u + f w) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hf0 u) (hf0 w))]
      nlinarith [hf0 u, hf0 w]
    rw [area_cons, form, h3, mul_one]
    calc _ = |(f u ^ 2 - f w ^ 2) + (f w ^ 2 - f v ^ 2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h6 h4

theorem area_zero {f g : V → ℤ} {u v : V} (p : G.Walk u v) (h : ∀ w ∈ p.support, f w = 0) :
    area f g p = 0 := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [area_cons, form, h _ (by simp), h _ (by simp), ih fun w hw => h w (by simp [hw])]
    simp

theorem lip_dist (hG : G.Connected) (b : V) : Lip G fun v => (G.dist b v : ℤ) := by
  intro u v h
  have h1 := hG.dist_triangle (u := b) (v := u) (w := v)
  have h2 := hG.dist_triangle (u := b) (v := v) (w := u)
  rw [dist_eq_one_iff_adj.2 h] at h1
  rw [dist_eq_one_iff_adj.2 h.symm] at h2
  rw [abs_le]; constructor <;> push_cast <;> omega

/-- Distance to a nonempty finite set. -/
noncomputable def distTo (G : SimpleGraph V) (T : Finset V) (hT : T.Nonempty) (v : V) : ℕ :=
  T.inf' hT fun w => G.dist v w

theorem lip_distTo (hG : G.Connected) (T : Finset V) (hT : T.Nonempty) :
    Lip G fun v => (distTo G T hT v : ℤ) := by
  have key : ∀ u v, G.Adj u v → distTo G T hT u ≤ distTo G T hT v + 1 := by
    intro u v h
    obtain ⟨w, hw, hw'⟩ := T.exists_mem_eq_inf' hT fun w => G.dist v w
    have h1 := hG.dist_triangle (u := u) (v := v) (w := w)
    rw [dist_eq_one_iff_adj.2 h] at h1
    have h2 : distTo G T hT u ≤ G.dist u w := T.inf'_le _ hw
    have h3 : distTo G T hT v = G.dist v w := hw'
    omega
  intro u v h
  have h1 := key u v h
  have h2 := key v u h.symm
  rw [abs_le]; constructor <;> push_cast <;> omega

/-- A point of a geodesic far from a second path with the same ends forces length. -/
theorem far_point (h : HasSurgery G) {b c : V} (σ : G.Walk b c) (hσ : σ.length = G.dist b c)
    (τ : G.Walk c b) (a : V) (ha : a ∈ σ.support) (D : ℕ)
    (hD : ∀ w ∈ τ.support, D ≤ G.dist a w) :
    2 * (D : ℤ) ^ 2 ≤ areaBound * (σ.length + τ.length) := by
  classical
  have hG := h.1
  let T := τ.support.toFinset
  have hT : T.Nonempty := ⟨c, by simp [T]⟩
  let f : V → ℤ := fun v => distTo G T hT v
  let g : V → ℤ := fun v => G.dist b v
  have hf : Lip G f := lip_distTo hG T hT
  have hg : Lip G g := lip_dist hG b
  have f0 : ∀ v, 0 ≤ f v := fun v => Int.natCast_nonneg _
  have fT : ∀ w ∈ τ.support, f w = 0 := by
    intro w hw
    have h1 : distTo G T hT w ≤ G.dist w w := T.inf'_le _ (by simpa [T] using hw)
    rw [SimpleGraph.dist_self] at h1
    simp only [f]; omega
  have fa : (D : ℤ) ≤ f a := by
    have : D ≤ distTo G T hT a := T.le_inf' hT _ fun w hw => hD w (by simpa [T] using hw)
    exact Int.ofNat_le.2 this
  have split := σ.take_spec ha
  have hl : (σ.takeUntil a ha).length + (σ.dropUntil a ha).length = σ.length := by
    rw [← Walk.length_append, split]
  have d1 := G.dist_le (σ.takeUntil a ha)
  have d2 := G.dist_le (σ.dropUntil a ha)
  have d3 := hG.dist_triangle (u := b) (v := a) (w := c)
  have s1 := area_sq hf f0 hg (σ.takeUntil a ha) (by simp only [g, SimpleGraph.dist_self]; push_cast; omega)
  have s2 := area_sq hf f0 hg (σ.dropUntil a ha) (by simp only [g]; omega)
  have t := area_zero (g := g) τ fT
  have hb := fT b τ.end_mem_support
  have hc := fT c τ.start_mem_support
  have main := area_le h hf hg _ b (σ.append τ) rfl
  rw [area_append, t, add_zero, ← split, area_append, split, Walk.length_append] at main
  push_cast at main
  rw [hb] at s1; rw [hc] at s2
  have sq : (D : ℤ) ^ 2 ≤ f a ^ 2 := by
    have : (0 : ℤ) ≤ D := Int.natCast_nonneg _
    nlinarith
  rw [abs_le] at *
  linarith [main.2, s1.1, s2.2]

theorem split_geodesic (hG : G.Connected) [DecidableEq V] {x y v : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) (hv : v ∈ p.support) :
    (p.takeUntil v hv).length = G.dist x v ∧ (p.dropUntil v hv).length = G.dist v y := by
  have h1 : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    rw [← Walk.length_append, p.take_spec hv]
  have d1 := G.dist_le (p.takeUntil v hv)
  have d2 := G.dist_le (p.dropUntil v hv)
  have d3 := hG.dist_triangle (u := x) (v := v) (w := y)
  omega

/-- All geodesic triangles of perimeter at most `n` are `D`-thin. -/
def ThinUpTo (G : SimpleGraph V) (n D : ℕ) : Prop :=
  ∀ (x y z : V) (α : G.Walk x y) (β : G.Walk x z) (γ : G.Walk y z),
    α.length = G.dist x y → β.length = G.dist x z → γ.length = G.dist y z →
    α.length + β.length + γ.length ≤ n →
    ∀ a ∈ α.support, ∃ b, (b ∈ β.support ∨ b ∈ γ.support) ∧ G.dist a b ≤ D

/-- Connect two nearby points on two geodesics with a common end, far from `a`. -/
theorem bridge (hG : G.Connected) {n D : ℕ} (hD : 0 < D) (P : ThinUpTo G n D)
    {x y z : V} (β : G.Walk x z) (γ : G.Walk y z) (hβ : β.length = G.dist x z)
    (hγ : γ.length = G.dist y z) (a b c : V) (hb : b ∈ β.support) (hc : c ∈ γ.support)
    (fβ : ∀ w ∈ β.support, D ≤ G.dist a w) (fγ : ∀ w ∈ γ.support, D ≤ G.dist a w)
    (hab : G.dist a b ≤ 3 * D) (hbc : G.dist b c ≤ 6 * D)
    (per : G.dist b z + G.dist b c + G.dist c z ≤ n) :
    ∃ w : G.Walk c b, w.length ≤ 26 * D ∧ ∀ v ∈ w.support, D ≤ G.dist a v := by
  classical
  obtain ⟨-, l1⟩ := split_geodesic hG β hβ hb
  obtain ⟨-, l2⟩ := split_geodesic hG γ hγ hc
  have fβ' : ∀ w ∈ (β.dropUntil b hb).support, D ≤ G.dist a w := fun w hw =>
    fβ w (β.support_dropUntil_subset_support hb hw)
  have fγ' : ∀ w ∈ (γ.dropUntil c hc).support, D ≤ G.dist a w := fun w hw =>
    fγ w (γ.support_dropUntil_subset_support hc hw)
  generalize β.dropUntil b hb = β' at l1 fβ'
  generalize γ.dropUntil c hc = γ' at l2 fγ'
  have t1 := hG.dist_triangle (u := c) (v := b) (w := z)
  rw [G.dist_comm (u := c) (v := b)] at t1
  rcases Nat.lt_or_ge (9 * D) β'.length with hlong | hshort
  · obtain ⟨ρ, hρ⟩ := hG.exists_walk_length_eq_dist b c
    have he := β'.getVert_mem_support (9 * D)
    obtain ⟨m1, -⟩ := split_geodesic hG β' l1 he
    have hbe : G.dist b (β'.getVert (9 * D)) = 9 * D := by
      obtain ⟨w, w1, -, -⟩ := exists_segment (fun _ => 0) (fun _ => 0) β'.getVert β'.length
        (fun i hi => β'.adj_getVert_succ hi) (Nat.zero_le (9 * D)) hlong.le
      obtain ⟨w', w1', -, -⟩ := exists_segment (fun _ => 0) (fun _ => 0) β'.getVert β'.length
        (fun i hi => β'.adj_getVert_succ hi) hlong.le le_rfl
      have h1 := (G.dist_le w).trans_eq w1
      have h2 := (G.dist_le w').trans_eq w1'
      rw [Walk.getVert_zero] at h1
      rw [Walk.getVert_length] at h2
      have h3 := hG.dist_triangle (u := b) (v := β'.getVert (9 * D)) (w := z)
      omega
    generalize β'.getVert (9 * D) = e at he hbe m1
    obtain ⟨e', he', hee⟩ := P b z c β' ρ γ'.reverse l1 hρ
      (by rw [Walk.length_reverse, l2, G.dist_comm]) (by rw [Walk.length_reverse]; omega) e he
    rcases he' with he' | he'
    · exfalso
      obtain ⟨h1, -⟩ := split_geodesic hG ρ hρ he'
      have h2 := ρ.length_takeUntil_le_length he'
      have h3 := hG.dist_triangle (u := b) (v := e') (w := e)
      rw [G.dist_comm (u := e') (v := e)] at h3
      omega
    · rw [Walk.support_reverse, List.mem_reverse] at he'
      obtain ⟨n1, -⟩ := split_geodesic hG γ' l2 he'
      obtain ⟨u, hu⟩ := hG.exists_walk_length_eq_dist e' e
      have h1 := hG.dist_triangle (u := c) (v := b) (w := e')
      have h2 := hG.dist_triangle (u := b) (v := e) (w := e')
      rw [G.dist_comm (u := c) (v := b)] at h1
      rw [G.dist_comm (u := e') (v := e)] at hu
      refine ⟨(γ'.takeUntil e' he').append (u.append (β'.takeUntil e he).reverse), ?_, ?_⟩
      · rw [Walk.length_append, Walk.length_append, Walk.length_reverse]; omega
      · intro v hv
        rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
          List.mem_reverse] at hv
        rcases hv with hv | hv | hv
        · exact fγ' v (γ'.support_takeUntil_subset_support he' hv)
        · have h3 := G.dist_le (u.dropUntil v hv)
          have h4 := u.length_dropUntil_le_length hv
          have h5 := hG.dist_triangle (u := b) (v := a) (w := e)
          have h6 := hG.dist_triangle (u := a) (v := v) (w := e)
          rw [G.dist_comm (u := b) (v := a)] at h5
          omega
        · exact fβ' v (β'.support_takeUntil_subset_support he hv)
  · refine ⟨γ'.append β'.reverse, ?_, ?_⟩
    · rw [Walk.length_append, Walk.length_reverse]; omega
    · intro v hv
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
      exact hv.elim (fγ' v) (fβ' v)

/-- Two points on one geodesic. -/
theorem bridge_same (hG : G.Connected) {D : ℕ} {x z : V} (β : G.Walk x z)
    (hβ : β.length = G.dist x z) (a b c : V) (hb : b ∈ β.support) (hc : c ∈ β.support)
    (fβ : ∀ w ∈ β.support, D ≤ G.dist a w) (hbc : G.dist b c ≤ 6 * D) :
    ∃ w : G.Walk c b, w.length ≤ 26 * D ∧ ∀ v ∈ w.support, D ≤ G.dist a v := by
  classical
  have hs := β.take_spec hc
  have hb' := hb
  rw [← hs, Walk.mem_support_append_iff] at hb'
  obtain ⟨l1, l2⟩ := split_geodesic hG β hβ hc
  rcases hb' with hb' | hb'
  · obtain ⟨-, m⟩ := split_geodesic hG _ l1 hb'
    refine ⟨((β.takeUntil c hc).dropUntil b hb').reverse, ?_, ?_⟩
    · rw [Walk.length_reverse, m]; omega
    · intro v hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact fβ v (β.support_takeUntil_subset_support hc (Walk.support_dropUntil_subset_support _ hb' hv))
  · obtain ⟨m, -⟩ := split_geodesic hG _ l2 hb'
    refine ⟨(β.dropUntil c hc).takeUntil b hb', ?_, ?_⟩
    · rw [m, G.dist_comm]; omega
    · intro v hv
      exact fβ v (β.support_dropUntil_subset_support hc (Walk.support_takeUntil_subset_support _ hb' hv))

/-- A short path from a point of the first side to the other two, far from `a`. -/
theorem foot (hG : G.Connected) {D : ℕ} (B : V → Prop) (a b : V)
    (far : ∀ w, B w → D ≤ G.dist a w) (near : ∃ b', B b' ∧ G.dist b b' ≤ D)
    (hb : B b ∨ G.dist a b = 2 * D) :
    ∃ b', B b' ∧ ∃ w : G.Walk b b', w.length ≤ D ∧ ∀ v ∈ w.support, D ≤ G.dist a v := by
  classical
  rcases hb with hb | hb
  · exact ⟨b, hb, .nil, by simp, by simpa using far b hb⟩
  · obtain ⟨b', h1, h2⟩ := near
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist b b'
    refine ⟨b', h1, w, by omega, fun v hv => ?_⟩
    have h3 := G.dist_le (w.takeUntil v hv)
    have h4 := w.length_takeUntil_le_length hv
    have h5 := hG.dist_triangle (u := a) (v := v) (w := b)
    rw [G.dist_comm (u := v) (v := b)] at h5
    omega

/-- The two ends of the piece of the first side around `a`. -/
theorem window (hG : G.Connected) {x y : V} (α : G.Walk x y) (hα : α.length = G.dist x y)
    (a : V) (ha : a ∈ α.support) (D : ℕ) :
    ∃ (b c : V) (σ : G.Walk b c), σ.length = G.dist b c ∧ a ∈ σ.support ∧
      b ∈ α.support ∧ c ∈ α.support ∧ (b = x ∨ G.dist a b = 2 * D) ∧
      (c = y ∨ G.dist a c = 2 * D) ∧ G.dist a b ≤ 2 * D ∧ G.dist a c ≤ 2 * D := by
  classical
  have half : ∀ (u v : V) (p : G.Walk u v), p.length = G.dist u v →
      ∃ c ∈ p.support, ∃ q : G.Walk u c, q.length = G.dist u c ∧
        (c = v ∨ G.dist u c = 2 * D) ∧ G.dist u c ≤ 2 * D ∧ G.dist u c + G.dist c v = G.dist u v := by
    intro u v p hp
    rcases Nat.lt_or_ge (2 * D) p.length with h | h
    · obtain ⟨w, w1, -, -⟩ := exists_segment (fun _ => 0) (fun _ => 0) p.getVert p.length
        (fun i hi => p.adj_getVert_succ hi) (Nat.zero_le (2 * D)) h.le
      obtain ⟨w', w1', -, -⟩ := exists_segment (fun _ => 0) (fun _ => 0) p.getVert p.length
        (fun i hi => p.adj_getVert_succ hi) h.le le_rfl
      have h1 := (G.dist_le w).trans_eq w1
      have h2 := (G.dist_le w').trans_eq w1'
      rw [Walk.getVert_zero] at h1
      rw [Walk.getVert_length] at h2
      have h3 := hG.dist_triangle (u := u) (v := p.getVert (2 * D)) (w := v)
      have hm := p.getVert_mem_support (2 * D)
      exact ⟨_, hm, p.takeUntil _ hm, (split_geodesic hG p hp hm).1, Or.inr (by omega),
        by omega, by omega⟩
    · exact ⟨v, p.end_mem_support, p, hp, Or.inl rfl, by omega, by simp⟩
  obtain ⟨l1, l2⟩ := split_geodesic hG α hα ha
  have tot : (α.takeUntil a ha).length + (α.dropUntil a ha).length = α.length := by
    rw [← Walk.length_append, α.take_spec ha]
  obtain ⟨b, b1, p, p1, p2, p3, p4⟩ := half a x (α.takeUntil a ha).reverse
    (by rw [Walk.length_reverse, l1, G.dist_comm])
  obtain ⟨c, c1, q, q1, q2, q3, q4⟩ := half a y (α.dropUntil a ha) l2
  rw [Walk.support_reverse, List.mem_reverse] at b1
  refine ⟨b, c, p.reverse.append q, ?_, ?_, α.support_takeUntil_subset_support ha b1,
    α.support_dropUntil_subset_support ha c1, p2, q2, p3, q3⟩
  · have d1 := G.dist_le (p.reverse.append q)
    rw [Walk.length_append, Walk.length_reverse] at *
    have d2 := hG.dist_triangle (u := x) (v := b) (w := y)
    have d3 := hG.dist_triangle (u := b) (v := c) (w := y)
    rw [G.dist_comm (u := x) (v := b)] at d2
    rw [G.dist_comm (u := a) (v := x)] at p4
    omega
  · rw [Walk.mem_support_append_iff]; exact Or.inr q.start_mem_support

theorem improve (h : HasSurgery G) {n D : ℕ} (hD : 16 * areaBound < (D : ℤ) + 1)
    (P : ThinUpTo G n (D + 1)) : ThinUpTo G n D := by
  classical
  have hG := h.1
  intro x y z α β γ hα hβ hγ hper a ha
  by_contra hcon
  push Not at hcon
  set E := D + 1 with hE
  have far : ∀ w, (w ∈ β.support ∨ w ∈ γ.support) → E ≤ G.dist a w := fun w hw => hcon w hw
  obtain ⟨b, c, σ, s1, s2, s3, s4, s5, s6, s7, s8⟩ := window hG α hα a ha E
  obtain ⟨b', hb', u, u1, u2⟩ := foot hG (fun w => w ∈ β.support ∨ w ∈ γ.support) a b far
    (P x y z α β γ hα hβ hγ hper b s3)
    (s5.imp (fun e => by rw [e]; exact Or.inl β.start_mem_support) id)
  obtain ⟨c', hc', v, v1, v2⟩ := foot hG (fun w => w ∈ β.support ∨ w ∈ γ.support) a c far
    (P x y z α β γ hα hβ hγ hper c s4)
    (s6.imp (fun e => by rw [e]; exact Or.inr γ.start_mem_support) id)
  have k1 := G.dist_le u
  have k2 := G.dist_le v
  have k3 := hG.dist_triangle (u := a) (v := b) (w := b')
  have k4 := hG.dist_triangle (u := a) (v := c) (w := c')
  have k5 := hG.dist_triangle (u := b') (v := a) (w := c')
  rw [G.dist_comm (u := b') (v := a)] at k5
  have fβ : ∀ w ∈ β.support, E ≤ G.dist a w := fun w hw => far w (Or.inl hw)
  have fγ : ∀ w ∈ γ.support, E ≤ G.dist a w := fun w hw => far w (Or.inr hw)
  -- perimeter of the small triangle at `z`
  have small : ∀ p ∈ β.support, ∀ q ∈ γ.support,
      G.dist p z + G.dist p q + G.dist q z ≤ n := by
    intro p hp q hq
    obtain ⟨a1, a2⟩ := split_geodesic hG β hβ hp
    obtain ⟨b1, b2⟩ := split_geodesic hG γ hγ hq
    have a3 : (β.takeUntil p hp).length + (β.dropUntil p hp).length = β.length := by
      rw [← Walk.length_append, β.take_spec hp]
    have b3 : (γ.takeUntil q hq).length + (γ.dropUntil q hq).length = γ.length := by
      rw [← Walk.length_append, γ.take_spec hq]
    have t1 := hG.dist_triangle (u := p) (v := x) (w := q)
    have t2 := hG.dist_triangle (u := x) (v := y) (w := q)
    rw [G.dist_comm (u := p) (v := x)] at t1
    omega
  obtain ⟨w, w1, w2⟩ : ∃ w : G.Walk c' b', w.length ≤ 26 * E ∧
      ∀ v ∈ w.support, E ≤ G.dist a v := by
    rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc'
    · exact bridge_same hG β hβ a b' c' hb' hc' fβ (by omega)
    · exact bridge hG (by omega) P β γ hβ hγ a b' c' hb' hc' fβ fγ (by omega) (by omega)
        (small b' hb' c' hc')
    · refine bridge hG (by omega) P γ β hγ hβ a b' c' hb' hc' fγ fβ (by omega) (by omega) ?_
      have := small c' hc' b' hb'
      rw [G.dist_comm (u := c') (v := b')] at this
      omega
    · exact bridge_same hG γ hγ a b' c' hb' hc' fγ (by omega)
  have main := far_point h σ s1 (v.append (w.append u.reverse)) a s2 E (by
    intro q hq
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hq
    exact hq.elim (v2 q) fun hq => hq.elim (w2 q) (u2 q))
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at main
  have k6 := hG.dist_triangle (u := b) (v := a) (w := c)
  rw [G.dist_comm (u := b) (v := a)] at k6
  have total : ((σ.length : ℤ) + ((v.length + (w.length + u.length) : ℕ) : ℤ)) ≤ 32 * E := by
    have : σ.length + (v.length + (w.length + u.length)) ≤ 32 * E := by omega
    exact_mod_cast this
  have hE' : 16 * areaBound < (E : ℤ) := by rw [hE]; push_cast; exact hD
  unfold areaBound at *
  nlinarith

/-- The common thinness constant. It is not optimized. -/
def thinness : ℕ := 1540000

/-- **Uniform hyperbolicity from surgery.** -/
theorem thin_of_surgery (h : HasSurgery G) : ThinTriangles G thinness := by
  have hG := h.1
  have down : ∀ n k : ℕ, ThinUpTo G n (thinness + k) → ThinUpTo G n thinness := by
    intro n k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      exact ih (improve h (by unfold areaBound thinness; push_cast; linarith) hk)
  intro x y z α β γ hα hβ hγ a ha
  refine down (α.length + β.length + γ.length) (α.length + β.length + γ.length) ?_
    x y z α β γ hα hβ hγ le_rfl a ha
  classical
  intro x' y' z' α' β' γ' hα' hβ' hγ' hper a' ha'
  refine ⟨x', Or.inl β'.start_mem_support, ?_⟩
  have h1 := G.dist_le (α'.takeUntil a' ha')
  have h2 := α'.length_takeUntil_le_length ha'
  rw [G.dist_comm]
  omega

end DiskGraphs

