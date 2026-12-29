import Et0l.Geometry.Closing

/-!
# Two separated paths near a given set: the proof

Steps 4 to 6 of the proof of Proposition E.2, and the proposition `routing`. Instead of
contracting the components of the exterior and the terminals, their edges get length zero.

The only cited input is `TwoPathsInput`. The source is A. Georgakopoulos and P. Papasoglu,
*Graph minors and metric spaces*, Combinatorica 45 (2025), article 33, Theorem 8.1, on
pages 15 and 16 of 29 (page 16 of arXiv:2305.07456v3). It reads:

"Theorem 8.1. Let X be a graph or a geodesic metric space, and A, Z two subsets of X. For every
K > 0, there is either (i) a set S ⊂ X with diam(S) ≤ K such that X \ S contains no path joining
A to Z, or (ii) two paths joining A to Z at distance at least a = K/(16 · 17) = K/272 from each
other. Moreover, for every x ∈ A, z ∈ Z, we can choose the paths of (ii) so that both x, z are
among their four endpoints."

`TwoPathsInput` is the case of geodesic metric spaces without the sentence "Moreover, ...".
-/

namespace Et0l.Routing

open SimpleGraph

variable {V : Type} {Y : SimpleGraph V} {len : Sym2 V → ℚ}

lemma exists_denominator {S : Set ℚ} (hS : S.Finite) (h0 : ∀ x ∈ S, 0 ≤ x) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ S, ∃ n : ℕ, (n : ℚ) = q * x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨q, hq, h⟩ := ih fun x hx => h0 x (.inr hx)
    refine ⟨q * a.den, Nat.mul_pos hq a.den_pos, ?_⟩
    rintro x (rfl | hx)
    · refine ⟨q * x.num.toNat, ?_⟩
      have h1 : ((x.num.toNat : ℤ) : ℚ) = x.num := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (h0 x (.inl rfl)))]
      push_cast at h1 ⊢
      rw [h1, mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨n, hn⟩ := h x hx
      refine ⟨n * a.den, ?_⟩
      push_cast
      rw [hn]
      ring

lemma mem_map_support {T : Set V} {u v : T} (w : (Y.induce T).Walk u v) {x : V} :
    x ∈ (w.map (Embedding.induce T).toHom).support ↔ ∃ y ∈ w.support, y.1 = x := by
  have h := Walk.support_map (Embedding.induce (G := Y) T).toHom w
  exact (iff_of_eq (congrArg (x ∈ ·) h)).trans List.mem_map

lemma jn_of_connected {S : Set V} (h : (Y.induce S).Connected) {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) : Jn Y S u v := by
  obtain ⟨w⟩ := h.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨w.map (Embedding.induce S).toHom, fun x hx => ?_⟩
  obtain ⟨y, _, rfl⟩ := (mem_map_support w).1 hx
  exact y.2

section Quotient

variable (Y len) in
/-- The outer vertices. -/
def Out (C : Set V) : Set V := {x | ¬ ∃ c ∈ C, Near Y len 95000 c x}

variable (Y len) in
/-- The neighborhood of radius `L`. -/
def NL (C : Set V) : Set V := {x | ∃ c ∈ C, Near Y len (100000 : ℕ) c x}

variable (Y len) in
/-- The closed up exterior. -/
def Ex (C : Set V) : Set V := rdU Y len (Out Y len C) (Out Y len C ∩ NL Y len C)

variable (Y len) in
def V₁ (C : Set V) : Set V := NL Y len C ∪ Ex Y len C

variable {C : Set V} {D : Fin 4 → Set V} {δ : ℕ} {lam : ℚ} {c p : ℕ}

lemma Setup.nonneg (S : Setup Y len C D δ lam c p) : ∀ e ∈ Y.edgeSet, 0 ≤ len e :=
  fun e he => S.lam_pos.le.trans (S.lam_le e he)

lemma Setup.toLocal (S : Setup Y len C D δ lam c p) (σ : ℕ) :
    Local Y len C Set.univ σ lam c p :=
  ⟨S.lam_pos, fun _ _ _ h => S.lam_le _ ((Y.mem_edgeSet).2 h), fun y _ t _ => S.poly y t⟩

lemma Setup.rank (S : Setup Y len C D δ lam c p) (k : ℕ) :
    ∀ y ∈ rd Y len (Out Y len C) (Out Y len C ∩ NL Y len C) k,
      Rk Y len (Out Y len C) (Out Y len C ∩ NL Y len C) (threshold 100000 δ lam c p) y :=
  rank_global S.nonneg S.degree S.toLocal (fun _ ht => ht.2) k

lemma ex_out : Ex Y len C ⊆ Out Y len C :=
  Set.iUnion_subset fun k => rd_outer Set.inter_subset_left k

lemma Setup.near_zero {x : V} (hx : x ∈ C) : x ∈ NL Y len C :=
  ⟨x, hx, (Near.refl x).mono (by norm_num)⟩

lemma Setup.jn_core (S : Setup Y len C D δ lam c p) {x : V} (hx : x ∈ V₁ Y len C) :
    ∃ y ∈ C, Jn Y (V₁ Y len C) y x := by
  have key : ∀ x ∈ NL Y len C, ∃ y ∈ C, Jn Y (V₁ Y len C) y x := by
    rintro x ⟨y, hy, w, hw⟩
    exact ⟨y, hy, w, fun z hz => .inl ⟨y, hy, (near_support S.nonneg w hw hz).1⟩⟩
  rcases hx with hx | hx
  · exact key x hx
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    obtain ⟨t, ht, h1, _⟩ := (S.rank k x hk).descend S.nonneg k hk
    obtain ⟨y, hy, h2⟩ := key t ht.2
    exact ⟨y, hy, h2.trans (h1.symm.mono fun z hz => .inr (rd_sub k hz))⟩

lemma Setup.connected (S : Setup Y len C D δ lam c p) : (Y.induce (V₁ Y len C)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := S.core_conn.nonempty
  have key : ∀ x : V₁ Y len C,
      (Y.induce (V₁ Y len C)).Reachable ⟨x₀, .inl (Setup.near_zero hx₀)⟩ x := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := S.jn_core hx
    obtain ⟨w, hw⟩ := ((jn_of_connected S.core_conn hx₀ hy).mono
      (fun z hz => .inl (Setup.near_zero hz))).trans h
    exact ⟨w.induce _ hw⟩
  exact { preconnected := fun u v => (key u).symm.trans (key v)
          nonempty := ⟨⟨x₀, .inl (Setup.near_zero hx₀)⟩⟩ }

variable (Y len C D) in
/-- The edges inside the exterior or inside a terminal. -/
def Zero (e : Sym2 (V₁ Y len C)) : Prop :=
  (∀ x ∈ e, x.1 ∈ Ex Y len C) ∨ ∃ i, ∀ x ∈ e, x.1 ∈ D i

variable (Y len C D) in
open Classical in
/-- The new lengths, in units of `1 / q`. -/
noncomputable def nl (q : ℕ) (e : Sym2 (V₁ Y len C)) : ℕ :=
  if Zero Y len C D e then 0 else ⌊(q : ℚ) * len (e.map Subtype.val)⌋₊

/-- The graph of Step 4. -/
noncomputable def gr (S : Setup Y len C D δ lam c p) {q : ℕ} (hq : 0 < q) :
    LGraph (V₁ Y len C) where
  G := Y.induce (V₁ Y len C)
  conn := S.connected
  l := nl Y len C D q
  q := q
  q_pos := hq
  le_q := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      unfold nl
      split_ifs
      · exact Nat.zero_le _
      · refine Nat.floor_le_of_le ?_
        have h1 : Y.Adj u.1 v.1 := he
        have h2 := S.le_one _ ((Y.mem_edgeSet).2 h1)
        have hq' : (0 : ℚ) < q := by exact_mod_cast hq
        rw [Sym2.map_mk]
        exact mul_le_of_le_one_right hq'.le h2

variable (S : Setup Y len C D δ lam c p) {q : ℕ} (hq : 0 < q)
  (hd : ∀ e ∈ Y.edgeSet, ∃ n : ℕ, (n : ℚ) = q * len e)

include hd in
/-- An edge has length zero or keeps its length. -/
lemma edge_cases {u v : V₁ Y len C} (h : (gr S hq).G.Adj u v) :
    (u.1 ∈ Ex Y len C ∧ v.1 ∈ Ex Y len C) ∨ (∃ i, u.1 ∈ D i ∧ v.1 ∈ D i) ∨
      ((gr S hq).l s(u, v) : ℚ) = q * len s(u.1, v.1) := by
  by_cases hz : Zero Y len C D s(u, v)
  · rcases hz with hz | ⟨i, hz⟩
    · exact .inl ⟨hz u (by simp), hz v (by simp)⟩
    · exact .inr (.inl ⟨i, hz u (by simp), hz v (by simp)⟩)
  · right; right
    obtain ⟨n, hn⟩ := hd s(u.1, v.1) ((Y.mem_edgeSet).2 h)
    change ((nl Y len C D q s(u, v) : ℕ) : ℚ) = _
    unfold nl
    rw [ite_eq_right hz, Sym2.map_mk, ← hn, Nat.floor_natCast]

lemma edge_le {u v : V₁ Y len C} (h : (gr S hq).G.Adj u v) :
    ((gr S hq).l s(u, v) : ℚ) ≤ q * len s(u.1, v.1) := by
  have h0 : 0 ≤ (q : ℚ) * len s(u.1, v.1) :=
    mul_nonneg (Nat.cast_nonneg q) (S.nonneg _ ((Y.mem_edgeSet).2 h))
  change ((nl Y len C D q s(u, v) : ℕ) : ℚ) ≤ _
  unfold nl
  split_ifs
  · simpa using h0
  · rw [Sym2.map_mk]
    exact Nat.floor_le h0

/-- The underlying walk in `Y`. -/
def down {u v : V₁ Y len C} (w : (gr S hq).G.Walk u v) : Y.Walk u.1 v.1 :=
  Walk.map (Embedding.induce (V₁ Y len C)).toHom w

lemma mem_down {u v : V₁ Y len C} (w : (gr S hq).G.Walk u v) {x : V} :
    x ∈ (down S hq w).support ↔ ∃ y ∈ w.support, y.1 = x := mem_map_support w

lemma down_cons {u v x : V₁ Y len C} (h : (gr S hq).G.Adj u v) (w : (gr S hq).G.Walk v x) :
    down S hq (.cons h w) = .cons (show Y.Adj u.1 v.1 from h) (down S hq w) := rfl

lemma cost_le {u v : V₁ Y len C} (w : (gr S hq).G.Walk u v) :
    (cost (gr S hq).l w : ℚ) ≤ q * walkLen len (down S hq w) := by
  induction w with
  | nil =>
    change ((0 : ℕ) : ℚ) ≤ q * walkLen len Walk.nil
    simp
  | cons h p ih =>
    rw [down_cons, cost_cons, walkLen_cons]
    push_cast
    have := edge_le S hq h
    linarith

lemma d_zero {T : Set V} (hT : T ⊆ V₁ Y len C)
    (hz : ∀ e : Sym2 (V₁ Y len C), (∀ x ∈ e, x.1 ∈ T) → Zero Y len C D e)
    {u v : V₁ Y len C} (h : Jn Y T u.1 v.1) : (gr S hq).d u v = 0 := by
  obtain ⟨w, hw⟩ := h
  let w' : (gr S hq).G.Walk u v := w.induce _ fun x hx => hT (hw x hx)
  have hw' : ∀ x ∈ w'.support, x.1 ∈ T := by
    intro x hx
    apply hw
    have h1 : w'.support = w.support.attachWith _ _ :=
      Walk.support_induce w fun x hx => hT (hw x hx)
    rw [h1, List.mem_attachWith] at hx
    exact hx
  have key : ∀ {a b : V₁ Y len C} (r : (gr S hq).G.Walk a b), (∀ x ∈ r.support, x.1 ∈ T) →
      cost (gr S hq).l r = 0 := by
    intro a b r
    induction r with
    | nil => simp
    | @cons a b e h r ih =>
      intro hr
      rw [cost_cons, ih fun x hx => hr x (by simp [hx]), add_zero]
      have : Zero Y len C D s(a, b) := hz _ fun x hx => by
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact hr _ (by simp)
        · exact hr _ (by simp)
      change nl Y len C D q s(a, b) = 0
      unfold nl
      rw [ite_eq_left this]
  have := gd_le (gr S hq).l w'
  rw [key w' hw'] at this
  exact Nat.le_zero.1 this

lemma d_terminal {i : Fin 4} {u v : V₁ Y len C} (hu : u.1 ∈ D i) (hv : v.1 ∈ D i) :
    (gr S hq).d u v = 0 :=
  d_zero S hq (T := D i) (fun _ hx => .inl (Setup.near_zero (S.sub i hx)))
    (fun _ he => .inr ⟨i, he⟩) (jn_of_connected (S.term_conn i) hu hv)

/-- Step 4: vertices of distance at most `1` in `Y` have distance at most `1` in the quotient. -/
lemma d_le_of_near {u v : V₁ Y len C} (h : Near Y len 1 u.1 v.1) : (gr S hq).d u v ≤ q := by
  obtain ⟨w, hw⟩ := h
  by_cases ho : ∀ x ∈ w.support, x ∈ Out Y len C
  · have hE : ∀ x : V₁ Y len C, x.1 ∈ Out Y len C → x.1 ∈ Ex Y len C := by
      rintro ⟨x, hx | hx⟩ hx'
      · exact rd_sub 0 ⟨hx', hx⟩
      · exact hx
    rw [d_zero S hq (T := Ex Y len C) (fun _ hx => .inr hx) (fun _ he => .inl he)
      (rdU_closed (hE u (ho _ w.start_mem_support)) (hE v (ho _ w.end_mem_support)) w hw ho)]
    exact Nat.zero_le _
  · push Not at ho
    obtain ⟨x, hx, hxo⟩ := ho
    obtain ⟨y, hy, hyx⟩ := not_not.1 hxo
    have hall : ∀ z ∈ w.support, z ∈ V₁ Y len C := fun z hz =>
      .inl ⟨y, hy, ((hyx.trans (near_support S.nonneg w hw hx).1.symm).trans
        (near_support S.nonneg w hw hz).1).mono (by norm_num)⟩
    let w' : (gr S hq).G.Walk u v := w.induce _ hall
    have h1 : down S hq w' = w := Walk.map_induce w hall
    have h2 := cost_le S hq w'
    rw [h1] at h2
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have h3 : (cost (gr S hq).l w' : ℚ) ≤ q := by nlinarith
    exact (gd_le _ w').trans (by exact_mod_cast h3)

/-- No outer vertex is within `5000` of `C`. -/
lemma not_ex {x y : V} (hx : x ∈ Ex Y len C) (hy : y ∈ C) {r : ℚ} (hr : r ≤ 5000) :
    ¬ Near Y len r x y :=
  fun h => ex_out hx ⟨y, hy, h.symm.mono (by linarith)⟩

include hd in
/-- A short walk to a terminal lifts. -/
lemma lift_terminal {i : Fin 4} {v u : V₁ Y len C} (w : (gr S hq).G.Walk v u) (hu : u.1 ∈ D i)
    (hw : cost (gr S hq).l w ≤ 5000 * q) :
    ∃ y ∈ D i, Near Y len (cost (gr S hq).l w / q) v.1 y := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  induction w with
  | nil => exact ⟨_, hu, (Near.refl _).mono (by simp)⟩
  | @cons v v' u h r ih =>
    rw [cost_cons] at hw ⊢
    obtain ⟨y, hy, hn⟩ := ih hu (by omega)
    have hr : (cost (gr S hq).l r : ℚ) / q ≤ 5000 := by
      rw [div_le_iff₀ hq']
      exact_mod_cast (by omega : cost (gr S hq).l r ≤ 5000 * q)
    rcases edge_cases S hq hd h with ⟨_, h2⟩ | ⟨k, h1, h2⟩ | h1
    · exact absurd hn (not_ex h2 (S.sub i hy) hr)
    · by_cases hk : k = i
      · subst hk
        exact ⟨v.1, h1, (Near.refl _).mono (by positivity)⟩
      · exact absurd (hn.mono (by linarith)) (S.term_far k i hk _ h2 _ hy)
    · refine ⟨y, hy, ?_⟩
      have h3 : Near Y len (len s(v.1, v'.1)) v.1 v'.1 :=
        ⟨.cons (show Y.Adj v.1 v'.1 from h) .nil, by simp⟩
      refine (h3.trans hn).mono (le_of_eq ?_)
      push_cast
      rw [h1]
      field_simp

include hd in
/-- A short walk to a vertex of `C` far from the terminals lifts. -/
lemma lift_core {v u : V₁ Y len C} (w : (gr S hq).G.Walk v u) (hu : u.1 ∈ C)
    (hf : ∀ i, ∀ t : V₁ Y len C, t.1 ∈ D i → 1500 * q < (gr S hq).d t u)
    (hw : cost (gr S hq).l w ≤ 1500 * q) :
    Near Y len (cost (gr S hq).l w / q) v.1 u.1 := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  induction w with
  | nil => exact (Near.refl _).mono (by simp)
  | @cons v v' u h r ih =>
    rw [cost_cons] at hw ⊢
    have hn := ih hu hf (by omega)
    have hr : (cost (gr S hq).l r : ℚ) / q ≤ 5000 := by
      rw [div_le_iff₀ hq']
      exact_mod_cast (by omega : cost (gr S hq).l r ≤ 5000 * q)
    rcases edge_cases S hq hd h with ⟨_, h2⟩ | ⟨k, _, h2⟩ | h1
    · exact absurd hn (not_ex h2 hu hr)
    · have h3 := hf k v' h2
      have h4 : (gr S hq).d v' u ≤ _ := gd_le _ r
      omega
    · have h3 : Near Y len (len s(v.1, v'.1)) v.1 v'.1 :=
        ⟨.cons (show Y.Adj v.1 v'.1 from h) .nil, by simp⟩
      refine (h3.trans hn).mono (le_of_eq ?_)
      push_cast
      rw [h1]
      field_simp

include hd in
/-- Step 5: no small set separates. -/
lemma no_separator (T : Set (V₁ Y len C)) (hT : ∀ x ∈ T, ∀ y ∈ T, (gr S hq).d x y ≤ 1002 * q)
    (hs : ∀ a : V₁ Y len C, a.1 ∈ D 0 ∪ D 1 → ∀ z : V₁ Y len C, z.1 ∈ D 2 ∪ D 3 →
      ∀ w : (gr S hq).G.Walk a z, ∃ x ∈ w.support, x ∈ T) : False := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hC : ∀ x ∈ C, x ∈ V₁ Y len C := fun x hx => .inl (Setup.near_zero hx)
  -- a walk in `C` between the terminals meets `T`
  have meet : ∀ {a z : V}, a ∈ D 0 ∪ D 1 → z ∈ D 2 ∪ D 3 → ∀ w : Y.Walk a z,
      (∀ x ∈ w.support, x ∈ C) → ∃ x : V₁ Y len C, x.1 ∈ w.support ∧ x ∈ T := by
    intro a z ha hz w hw
    have hall : ∀ x ∈ w.support, x ∈ V₁ Y len C := fun x hx => hC x (hw x hx)
    let w' : (gr S hq).G.Walk ⟨a, hall _ w.start_mem_support⟩ ⟨z, hall _ w.end_mem_support⟩ :=
      w.induce _ hall
    obtain ⟨x, hx, hxT⟩ := hs _ ha _ hz w'
    refine ⟨x, ?_, hxT⟩
    have h1 : down S hq w' = w := Walk.map_induce w hall
    rw [← h1]
    exact (mem_down S hq w').2 ⟨x, hx, rfl⟩
  obtain ⟨⟨y₀, _⟩⟩ := S.core_conn.nonempty
  obtain ⟨a, ha, z, hz, w, hw⟩ := S.ball y₀
  obtain ⟨x₀, hx₀, hx₀T⟩ := meet ha hz w fun x hx => (hw x hx).1
  have hx₀C : x₀.1 ∈ C := (hw _ hx₀).1
  by_cases hf : ∀ i, ∀ t : V₁ Y len C, t.1 ∈ D i → 1500 * q < (gr S hq).d t x₀
  · obtain ⟨a, ha, z, hz, w, hw⟩ := S.ball x₀.1
    obtain ⟨x, hx, hxT⟩ := meet ha hz w fun x hx => (hw x hx).1
    obtain ⟨r, hr⟩ := exists_gd (gr S hq).l (gr S hq).conn x x₀
    have h1 : (gr S hq).d x x₀ ≤ 1002 * q := hT x hxT x₀ hx₀T
    have h2 : cost (gr S hq).l r ≤ 1002 * q := hr.trans_le h1
    have h3 := lift_core S hq hd r hx₀C hf (by omega)
    refine (hw _ hx).2 (h3.symm.mono ?_)
    rw [div_le_iff₀ hq']
    exact_mod_cast (by omega : cost (gr S hq).l r ≤ 3000 * q)
  · push Not at hf
    obtain ⟨i, t, ht, htd⟩ := hf
    obtain ⟨a, ha, z, hz, w, hw⟩ := S.nbhd i
    obtain ⟨x, hx, hxT⟩ := meet ha hz w fun x hx => (hw x hx).1
    obtain ⟨r, hr⟩ := exists_gd (gr S hq).l (gr S hq).conn x t
    have h1 : (gr S hq).d x x₀ ≤ 1002 * q := hT x hxT x₀ hx₀T
    have h2 : (gr S hq).d x t ≤ (gr S hq).d x x₀ + (gr S hq).d x₀ t :=
      gd_triangle _ (gr S hq).conn _ _ _
    rw [(gr S hq).d_comm x₀ t] at h2
    have h3 : cost (gr S hq).l r ≤ 2502 * q := by
      refine hr.trans_le (h2.trans ?_)
      omega
    obtain ⟨y, hy, h4⟩ := lift_terminal S hq hd r ht (by omega)
    refine (hw _ hx).2 y hy (h4.symm.mono ?_)
    rw [div_le_iff₀ hq']
    exact_mod_cast (by omega : cost (gr S hq).l r ≤ 3000 * q)

end Quotient

/-- Proposition E.2 of the paper, from the theorem of Georgakopoulos and Papasoglu. -/
theorem routing (H : TwoPathsInput) : Statement := by
  refine ⟨fun δ lam c p => threshold 100000 δ lam c p,
    fun δ lam c p => threshold 100000 δ lam c p,
    fun δ lam c p _ _ _ => 2 * (threshold 100000 δ lam c p *
      (2 * threshold 100000 δ lam c p + 100000)) + 2, ?_⟩
  intro V _ Y len C D δ lam c p S
  obtain ⟨q, hq, hd⟩ := exists_denominator S.finite_len
    (by rintro _ ⟨e, he, rfl⟩; exact S.nonneg e he)
  replace hd : ∀ e ∈ Y.edgeSet, ∃ n : ℕ, (n : ℚ) = q * len e := fun e he => hd _ ⟨e, he, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- distances from `C`
  have hM : ∀ x ∈ V₁ Y len C,
      ∃ y ∈ C, Near Y len (100000 + threshold 100000 δ lam c p) y x := by
    rintro x (⟨y, hy, h⟩ | hx)
    · exact ⟨y, hy, h.mono (by push_cast; linarith [(threshold 100000 δ lam c p).cast_nonneg (α := ℚ)])⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      obtain ⟨t, ht, _, h1⟩ := (S.rank k x hk).descend S.nonneg k hk
      obtain ⟨y, hy, h2⟩ := ht.2
      exact ⟨y, hy, (h2.trans h1.symm).mono (by push_cast; linarith)⟩
  have hm : ∀ (Ω : Set V) (σ : ℕ) (lam' : ℚ) (c' p' : ℕ), Local Y len C Ω σ lam' c' p' →
      2 * (threshold 100000 δ lam c p * (2 * threshold 100000 δ lam c p + 100000)) + 2 ≤ σ →
      ∀ x ∈ V₁ Y len C, (∃ o ∈ Ω, Near Y len (σ / 2) o x) →
        ∃ y ∈ C, Near Y len (100000 + threshold 100000 δ lam' c' p') y x := by
    rintro Ω σ lam' c' p' hloc hσ x (⟨y, hy, h⟩ | hx) ⟨o, ho, hox⟩
    · exact ⟨y, hy, h.mono (by push_cast; linarith [(threshold 100000 δ lam' c' p').cast_nonneg (α := ℚ)])⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      have h1 : 2 * ⌈(σ : ℚ) / 2⌉₊ < σ + 2 := by
        have := Nat.ceil_lt_add_one (a := (σ : ℚ) / 2) (by positivity)
        have h : (2 : ℚ) * ⌈(σ : ℚ) / 2⌉₊ < σ + 2 := by linarith
        exact_mod_cast h
      have h2 := rank_local S.nonneg S.degree hloc (fun _ ht => ht.2) _ S.rank
        (threshold 100000 δ lam c p) ⌈(σ : ℚ) / 2⌉₊ k x hk
        ⟨o, ho, hox.mono (Nat.le_ceil _)⟩ (by omega)
      rw [Nat.sub_self, max_eq_left (Nat.zero_le _)] at h2
      obtain ⟨t, ht, _, h3⟩ := h2.descend S.nonneg k hk
      obtain ⟨y, hy, h4⟩ := ht.2
      exact ⟨y, hy, (h4.trans h3.symm).mono (by push_cast; linarith)⟩
  -- Step 6
  rcases graph_two_paths H (gr S hq) {a | a.1 ∈ D 0 ∪ D 1} {z | z.1 ∈ D 2 ∪ D 3} (1000 * q)
    (by positivity) with ⟨T, hT, hs⟩ | ⟨a, ha, z, hz, a', ha', z', hz', P, Q, hPQ⟩
  · refine (no_separator S hq hd T (fun x hx y hy => ?_) fun a ha z hz w => hs a ha z hz w).elim
    have h1 : ((gr S hq).d x y : ℝ) ≤ 1000 * q + 2 * q := hT x hx y hy
    have h2 : ((gr S hq).d x y : ℝ) ≤ 1002 * q := by linarith
    exact_mod_cast h2
  have far : ∀ x ∈ P.support, ∀ y ∈ Q.support, q < (gr S hq).d x y := by
    intro x hx y hy
    have h1 : (1000 * q : ℝ) / 272 ≤ (gr S hq).d x y + 2 * q := hPQ x hx y hy
    have h2 : (q : ℝ) < (gr S hq).d x y := by linarith
    exact_mod_cast h2
  -- the form of the conclusion that is symmetric in the two paths
  have farPQ : ∀ {a z a' z' : V₁ Y len C} (P : (gr S hq).G.Walk a z) (Q : (gr S hq).G.Walk a' z'),
      (∀ x ∈ P.support, ∀ y ∈ Q.support, q < (gr S hq).d x y) → ∀ {i j : Fin 4},
      a'.1 ∈ D i → z'.1 ∈ D j →
      Far Y len 1 {x | x ∈ (down S hq P).support} {x | x ∈ (down S hq Q).support} ∧
      Far Y len 1 {x | x ∈ (down S hq P).support} (D i ∪ D j) := by
    intro a z a' z' P Q far i j hi hj
    constructor
    · intro x hx y hy h
      obtain ⟨x, hx', rfl⟩ := (mem_down S hq P).1 hx
      obtain ⟨y, hy', rfl⟩ := (mem_down S hq Q).1 hy
      exact absurd (d_le_of_near S hq h) (not_le.2 (far x hx' y hy'))
    · intro x hx y hy h
      obtain ⟨x, hx', rfl⟩ := (mem_down S hq P).1 hx
      have key : ∀ (k : Fin 4) (e : V₁ Y len C), e ∈ Q.support → e.1 ∈ D k → y ∈ D k → False := by
        intro k e he hek hyk
        let y' : V₁ Y len C := ⟨y, .inl (Setup.near_zero (S.sub k hyk))⟩
        have h1 : (gr S hq).d x y' ≤ q := d_le_of_near S hq h
        have h2 : (gr S hq).d y' e = 0 := d_terminal S hq hyk hek
        have h3 : (gr S hq).d x e ≤ (gr S hq).d x y' + (gr S hq).d y' e :=
          gd_triangle _ (gr S hq).conn _ _ _
        have h4 := far x hx' e he
        omega
      rcases hy with hy | hy
      · exact key i a' Q.start_mem_support hi hy
      · exact key j z' Q.end_mem_support hj hy
  have ne : ∀ {x y : V₁ Y len C}, x ∈ P.support → y ∈ Q.support → ∀ i, x.1 ∈ D i →
      y.1 ∈ D i → False := by
    intro x y hx hy i hi hi'
    have h1 := far x hx y hy
    rw [d_terminal S hq hi hi'] at h1
    omega
  have far' : ∀ x ∈ Q.support, ∀ y ∈ P.support, q < (gr S hq).d x y := by
    intro x hx y hy
    rw [(gr S hq).d_comm]
    exact far y hy x hx
  -- assembling, for either order of the two paths
  by_contra hcon
  have fin : ∀ {a z a' z' : V₁ Y len C} (P : (gr S hq).G.Walk a z) (Q : (gr S hq).G.Walk a' z'),
      (∀ x ∈ P.support, ∀ y ∈ Q.support, q < (gr S hq).d x y) →
      (∀ x ∈ Q.support, ∀ y ∈ P.support, q < (gr S hq).d x y) →
      a.1 ∈ D 0 → a'.1 ∈ D 1 → ∀ j j' : Fin 4, ((j = 2 ∧ j' = 3) ∨ (j = 3 ∧ j' = 2)) →
      z.1 ∈ D j → z'.1 ∈ D j' → False := by
    intro a z a' z' P Q far far' ha ha' j j' hj hz hz'
    have h1 := farPQ P Q far ha' hz'
    have h2 := farPQ Q P far' ha hz
    have hV : ∀ x, x ∈ (down S hq P).support ∨ x ∈ (down S hq Q).support → x ∈ V₁ Y len C := by
      rintro x (hx | hx)
      · obtain ⟨y, _, rfl⟩ := (mem_down S hq P).1 hx
        exact y.2
      · obtain ⟨y, _, rfl⟩ := (mem_down S hq Q).1 hx
        exact y.2
    exact hcon ⟨j, j', hj, a.1, ha, z.1, hz, a'.1, ha', z'.1, hz', down S hq P, down S hq Q,
      h1.1, h1.2, h2.2, fun x hx => hM x (hV x hx),
      fun Ω σ lam' c' p' hloc hσ x hx ho => hm Ω σ lam' c' p' hloc hσ x (hV x hx) ho⟩
  have hP := P.start_mem_support
  have hP' := P.end_mem_support
  have hQ := Q.start_mem_support
  have hQ' := Q.end_mem_support
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exact (ne hP hQ 0 ha ha').elim
  · rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact (ne hP' hQ' 2 hz hz').elim
    · exact fin P Q far far' ha ha' 2 3 (.inl ⟨rfl, rfl⟩) hz hz'
    · exact fin P Q far far' ha ha' 3 2 (.inr ⟨rfl, rfl⟩) hz hz'
    · exact (ne hP' hQ' 3 hz hz').elim
  · rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact (ne hP' hQ' 2 hz hz').elim
    · exact fin Q P far' far ha' ha 3 2 (.inr ⟨rfl, rfl⟩) hz' hz
    · exact fin Q P far' far ha' ha 2 3 (.inl ⟨rfl, rfl⟩) hz' hz
    · exact (ne hP' hQ' 3 hz hz').elim
  · exact (ne hP hQ 1 ha ha').elim

theorem goal : Goal := routing

end Et0l.Routing
