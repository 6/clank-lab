import CdTwo.Cover
import CdTwo.General

/-!
The lemmas and propositions of the paper, with one theorem for each lettered part. The main theorem is
in `Main.lean`. Most of the proofs are in the other files.
-/

namespace CdTwo.Paper

open Lab

variable {n : ℕ}

/-! ### The label graph -/

/-- The bipartite graph `Γ`, on two copies of the labels. `(false, x)` is a left label and `(true, y)`
a right one. -/
def labelGraph (n : ℕ) : SimpleGraph (Bool × Lab n) :=
  SimpleGraph.fromRel fun p q => p.1 = false ∧ q.1 = true ∧ Γ p.2 q.2

/-- There is no four-cycle. -/
theorem labels_a (hn : 2 ^ 64 < n) (x x' y y' : Lab n) (h1 : Γ x y) (h2 : Γ x y') (h3 : Γ x' y)
    (h4 : Γ x' y') : x = x' ∨ y = y' := sqFree hn x x' y y' h1 h2 h3 h4

/-- One neighbour with equal first (second) bit and a given third bit, on either side. -/
theorem labels_b (n : ℕ) :
    (∀ (x : Lab n) s, ∃! y, Γ x y ∧ y.a = x.a ∧ y.r = s) ∧
    (∀ (x : Lab n) s, ∃! y, Γ x y ∧ y.b = x.b ∧ y.r = s) ∧
    (∀ (y : Lab n) r, ∃! x, Γ x y ∧ x.a = y.a ∧ x.r = r) ∧
    (∀ (y : Lab n) r, ∃! x, Γ x y ∧ x.b = y.b ∧ x.r = r) := by
  refine ⟨fun x s => ?_, fun x s => ?_, fun y r => ?_, fun y r => ?_⟩
  · have h := (nb₁_iff x (nb₁ x s)).mpr rfl
    refine ⟨nb₁ x s, ⟨h.1, h.2, rfl⟩, ?_⟩
    rintro y ⟨h1, h2, rfl⟩; exact (nb₁_iff x y).mp ⟨h1, h2⟩
  · have h := (nb₂_iff x (nb₂ x s)).mpr rfl
    refine ⟨nb₂ x s, ⟨h.1, h.2, rfl⟩, ?_⟩
    rintro y ⟨h1, h2, rfl⟩; exact (nb₂_iff x y).mp ⟨h1, h2⟩
  · have h := (bn₁_iff (bn₁ y r) y).mpr rfl
    refine ⟨bn₁ y r, ⟨h.1, h.2.symm, rfl⟩, ?_⟩
    rintro x ⟨h1, h2, rfl⟩; exact (bn₁_iff x y).mp ⟨h1, h2.symm⟩
  · have h := (bn₂_iff (bn₂ y r) y).mpr rfl
    refine ⟨bn₂ y r, ⟨h.1, h.2.symm, rfl⟩, ?_⟩
    rintro x ⟨h1, h2, rfl⟩; exact (bn₂_iff x y).mp ⟨h1, h2.symm⟩

/-- A finite graph with a root, a rank and a parent for every other vertex is a tree, if every
neighbour other than the parent has larger rank. -/
lemma isTree_of_rank {V : Type} [Finite V] (G : SimpleGraph V) (ρ : V → ℕ) (par : V → V) (o : V)
    (h1 : ∀ v, v ≠ o → G.Adj v (par v) ∧ ρ (par v) < ρ v)
    (h2 : ∀ v w, G.Adj v w → ρ w ≤ ρ v → v ≠ o ∧ w = par v) : G.IsTree := by
  classical
  have reach : ∀ m v, ρ v = m → G.Reachable v o := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro v rfl
      by_cases h : v = o
      · rw [h]
      · exact (h1 v h).1.reachable.trans (ih _ (h1 v h).2 _ rfl)
  have : Nonempty V := ⟨o⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun v w => (reach _ v rfl).trans (reach _ w rfl).symm⟩, ?_⟩
  let f : {v // v ≠ o} → G.edgeSet := fun v => ⟨s(v.1, par v.1), (h1 v.1 v.2).1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      have h : s(v, par v) = s(w, par w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h with ⟨e, -⟩ | ⟨e1, e2⟩
      · exact Subtype.ext e
      · have a := (h1 v hv).2
        have b := (h1 w hw).2
        rw [e2] at a; rw [← e1] at b; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ v w =>
        have he : G.Adj v w := he
        rcases le_total (ρ w) (ρ v) with h | h
        · obtain ⟨a, b⟩ := h2 v w he h
          exact ⟨⟨v, a⟩, Subtype.ext (congrArg (fun u => s(v, u)) b.symm)⟩
        · obtain ⟨a, b⟩ := h2 w v he.symm h
          exact ⟨⟨w, a⟩, Subtype.ext ((congrArg (fun u => s(w, u)) b.symm).trans Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

/-- The rooted graphs of `Graph.lean` are trees. -/
lemma isTree_of_rooted [NeZero n] {A B : Lab n → Prop} (R : Rooted A B) :
    ((labelGraph n).induce {p | (p.1 = false → A p.2) ∧ (p.1 = true → B p.2)}).IsTree := by
  have : Finite (Lab n) := Finite.of_injective (fun x : Lab n => (x.a, x.b, x.r, x.u)) (by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simpa using h)
  let P : Set (Bool × Lab n) := {p | (p.1 = false → A p.2) ∧ (p.1 = true → B p.2)}
  let mkA : ∀ x, A x → P := fun x h => ⟨(false, x), fun _ => h, nofun⟩
  let mkB : ∀ y, B y → P := fun y h => ⟨(true, y), nofun, fun _ => h⟩
  have adj : ∀ {x y} (hx : A x) (hy : B y),
      ((labelGraph n).induce P).Adj (mkA x hx) (mkB y hy) ↔ Γ x y := by
    intro x y hx hy
    simp [labelGraph, SimpleGraph.fromRel_adj, mkA, mkB]
  classical
  let par : P → P := fun v => match v with
    | ⟨(false, x), h⟩ => if e : x = R.o then ⟨(false, x), h⟩ else mkB _ (R.hA x (h.1 rfl) e).1
    | ⟨(true, y), h⟩ => mkA _ (R.hB y (h.2 rfl)).1
  let ρ : P → ℕ := fun v => if v.1.1 then R.ρB v.1.2 else R.ρA v.1.2
  refine isTree_of_rank _ ρ par (mkA R.o R.oA) ?_ ?_
  · rintro ⟨⟨_ | _, x⟩, h⟩ hv
    · have e : x ≠ R.o := fun e => hv (by subst e; rfl)
      have p : par ⟨(false, x), h⟩ = mkB _ (R.hA x (h.1 rfl) e).1 := dite_eq_right e
      rw [p]
      exact ⟨(adj (h.1 rfl) (R.hA x (h.1 rfl) e).1).mpr (R.hA x (h.1 rfl) e).2.1,
        (R.hA x (h.1 rfl) e).2.2⟩
    · exact ⟨((adj (R.hB x (h.2 rfl)).1 (h.2 rfl)).mpr (R.hB x (h.2 rfl)).2.1).symm,
        (R.hB x (h.2 rfl)).2.2⟩
  · rintro ⟨⟨_ | _, x⟩, h⟩ ⟨⟨_ | _, y⟩, h'⟩ ha hr
    · simp [labelGraph, SimpleGraph.fromRel_adj] at ha
    · have hg := (adj (h.1 rfl) (h'.2 rfl)).mp ha
      have hr : R.ρB y ≤ R.ρA x := hr
      have e : x ≠ R.o := by
        rintro rfl
        have := (R.hB y (h'.2 rfl)).2.2
        rw [R.oρ] at hr; omega
      have p : par ⟨(false, x), h⟩ = mkB _ (R.hA x (h.1 rfl) e).1 := dite_eq_right e
      refine ⟨fun q => e (congrArg (fun v : P => v.1.2) q), ?_⟩
      rw [p]
      exact Subtype.ext (Prod.ext rfl (R.uA x y (h.1 rfl) (h'.2 rfl) hg hr))
    · have hg := (adj (h'.1 rfl) (h.2 rfl)).mp ha.symm
      refine ⟨fun q => ?_, Subtype.ext (Prod.ext rfl (R.uB y x (h'.1 rfl) (h.2 rfl) hg hr))⟩
      have := congrArg (fun v : P => v.1.1) q
      simp [mkA] at this
    · simp [labelGraph, SimpleGraph.fromRel_adj] at ha

/-- The two families of trees. -/
theorem labels_c (hn : Odd n) (hn1 : 1 < n) (β r γ s : Bool) :
    ((labelGraph n).induce {p | (p.1 = false → p.2.b = β ∧ p.2.r = r) ∧
      (p.1 = true → p.2.a = γ ∧ p.2.r = s)}).IsTree ∧
    ((labelGraph n).induce {p | (p.1 = false → p.2.a = β ∧ p.2.r = r) ∧
      (p.1 = true → p.2.b = γ ∧ p.2.r = s)}).IsTree := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R⟩ := tree₁ hn hn1 β r γ s
  obtain ⟨R'⟩ := tree₂ hn hn1 β r γ s
  exact ⟨isTree_of_rooted R, isTree_of_rooted R'⟩

/-! ### Links -/

/-- In a covering of `X`, the links are flag simplicial complexes. -/
theorem links_a {Y : CubeCx (Fin 3)} (p : Y.cx.Cover (X n)) : Flag Y.cx := (flag n).pull p

/-- In a covering of `X` with a height function, the ascending links (`ε = false`) and the descending
links (`ε = true`) have the homology of a point and are simply connected. -/
theorem links_b (hn : Odd n) (hn1 : 1 < n) {Y : CubeCx (Fin 3)} (p : Y.cx.Cover (X n)) (ε : Bool) :
    Y.LinkExact ε ∧ Y.LinkLoopFree ε :=
  ⟨((links hn hn1 ε).pull p).linkExact, ((links hn hn1 ε).pull p).linkLoopFree⟩

/-! ### Flat rectangles -/

/-- A flat rectangle in a covering of `X` has a side of length at most four. -/
theorem rectangles (hn : 2 ^ 64 < n) {Y : CubeCx (Fin 3)} (p : Y.cx.Cover (X n)) {a b : ℕ}
    {f : ℕ → ℕ → Y.Vx} (R : Y.FlatRect a b f) : min a b ≤ 4 := thin p hn R

/-! ### Morse theory -/

/-- Simply connected and acyclic complexes with such links, and free actions that keep heights. -/
theorem morse {Y : CubeCx (Fin 3)} (hY : Y.Acyclic) (hY' : Y.LoopFree Set.univ)
    (hL : ∀ ε, Y.LinkExact ε) (hL' : ∀ ε, Y.LinkLoopFree ε) (hne : ∃ v : Y.Cube, Y.col v = ∅)
    {N : Type} [Group N] [MulAction N Y.Cube] (hN : Y.Acts N)
    (hfin : ∀ a b, (Quotient.mk (MulAction.orbitRel N Y.Cube) '' Y.slab a b).Finite) (t : ℤ) :
    Group.IsFinitelyPresented N ∧
    ∀ x ∈ Y.on (Y.cross t), Y.lbd t x = 0 → Y.laug x = 0 →
      ∃ y ∈ Y.on (Y.cross t), Y.lbd t y = x := CubeCx.morse hY hY' hL hL' hne hN hfin t

/-! ### The count -/

/-- Edges and cubes outweigh vertices and squares. -/
theorem count (hn : Odd n) (hn2 : 2 ^ 64 < n) :
    num (X n) 0 + 2 * num (X n) 2 < num (X n) 1 + 3 * num (X n) 3 := by
  have : NeZero n := ⟨by omega⟩
  have h : ∀ k, num (X n) k = cnt n k := fun k => Nat.card_eq_fintype_card
  rw [h, h, h, h]
  have := CdTwo.count hn hn2
  omega

/-! ### A component and a level

A component of `X` is given by a cube `c` in it. Its base point is the lowest vertex of `c`, the group
`H` is the group of classes of edge loops there, and `N` consists of the loops of signed length zero.
The theorem `deck` identifies `H` with the group of deck transformations of the universal cover, and
`N` with those that keep heights. -/

/-- The loops at a vertex are the deck transformations of a connected and simply connected covering of
its component, and the signed length of a loop is the change of height. The orbits counted by `Cells`
are the orbits of cubes that cross a level, under the deck transformations that keep heights. -/
theorem deck (c : (X n).Cube) : ∃ (Y : CubeCx (Fin 3)) (p : Y.cx.Cover (X n))
    (e : Deck p ≃* loops (X n) (lowest c)),
    (∀ c', (∃ y, p.f y = c') ↔ ∃ w, Reach (X n) (lowest c) (lowest c') w) ∧
    Y.Conn Set.univ ∧ Y.LoopFree Set.univ ∧
    (∀ (f : Deck p) y, Y.ht (f.1 y) = Y.ht y + Multiplicative.toAdd (height _ (e f).1)) ∧
    ∀ t k, Nat.card (Cells n (lowest c) t k) =
      Nat.card (Quot fun x y : {y | y ∈ Y.cross t ∧ (Y.col y).card = k} =>
        ∃ f ∈ Deck p, (∀ z, Y.ht (f z) = Y.ht z) ∧ f x.1 = y.1) := by
  have hb : (X n).col (lowest c) = ∅ := (low n).lv_col c
  let B := based (low n) hb
  let q := incl (low n) (lowest c)
  have hq : Function.Injective q.f := Subtype.val_injective
  let E := Comp.loopEquiv (low n) hb
  refine ⟨B.U, B.proj.comp q, (B.deckEquiv q hq).symm.trans E.symm, ?_, B.conn, B.loopFree,
    fun f y => ?_, fun t k => ?_⟩
  · intro c'
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun h => ⟨(⟨c', h⟩, 1), rfl⟩⟩
  · rw [B.deckEquiv_ht q hq, ← Comp.phi_loop (low n) hb]
    exact congrArg (fun z => _ + Multiplicative.toAdd (B.φ z)) (E.apply_symm_apply _).symm
  · rw [Nat.card_congr (cellsEquiv hb t k), ← Nat.card_congr (B.orbEquiv t k)]
    exact B.deck_orbits q hq t k

/-- Some component and level have alternating sum above one. -/
theorem level (hn : Odd n) (hn2 : 2 ^ 64 < n) :
    ∃ (c : (X n).Cube) (t : ℤ), (∀ k, Finite (Cells n (lowest c) t k)) ∧
      1 + Nat.card (Cells n (lowest c) t 2) <
        Nat.card (Cells n (lowest c) t 1) + Nat.card (Cells n (lowest c) t 3) := by
  have hn1 : 1 < n := lt_trans (by norm_num) hn2
  have : NeZero n := ⟨by omega⟩
  obtain ⟨b, hb, hc⟩ := exists_comp (low n) (by have := count hn hn2; omega)
  have hf : Finite (comp (low n) b).Cube := Subtype.finite
  obtain ⟨t, h1, h2⟩ :=
    (based (low n) hb).exists_level ((links hn hn1 false).pull (incl (low n) b)) hc
  have e : lowest b = b := (low n).lv_v b hb
  refine ⟨b, t, ?_⟩
  rw [e]
  refine ⟨fun k => ?_, ?_⟩
  · have := h1 k
    exact Finite.of_equiv _ (cellsEquiv hb t k).symm
  · rwa [Nat.card_congr (cellsEquiv hb t 1), Nat.card_congr (cellsEquiv hb t 2),
      Nat.card_congr (cellsEquiv hb t 3)]

/-! ### The two groups -/

section groups

variable (c : (X n).Cube)

/-- The group `H` is hyperbolic. -/
theorem group_a (I2 : FlatInput) (hn2 : 2 ^ 64 < n) : HypGroup (loops (X n) (lowest c)) :=
  have : NeZero n := ⟨by omega⟩
  have hb : (X n).col (lowest c) = ∅ := (low n).lv_col c
  have : Finite (comp (low n) (lowest c)).Cube := Subtype.finite
  (General.group_a (based (low n) hb) (incl (low n) _) I2 hn2).congr (Comp.loopEquiv (low n) hb)

/-- The group `N` is finitely presented. -/
theorem group_b (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n) :
    Group.IsFinitelyPresented (levelLoops (X n) (lowest c)) :=
  have : NeZero n := ⟨by omega⟩
  have hb : (X n).col (lowest c) = ∅ := (low n).lv_col c
  have : Finite (comp (low n) (lowest c)).Cube := Subtype.finite
  have := General.group_b (based (low n) hb) (incl (low n) _) I1 hn hn1
  Group.IsFinitelyPresented.equiv (Comp.levelEquiv (low n) hb).symm

/-- The finite free resolution, at every level `t`. -/
theorem group_c (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n) (t : ℤ) :
    FinRes (levelLoops (X n) (lowest c)) (Nat.card (Cells n (lowest c) t 3))
      (Nat.card (Cells n (lowest c) t 2)) (Nat.card (Cells n (lowest c) t 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hb : (X n).col (lowest c) = ∅ := (low n).lv_col c
  have : Finite (comp (low n) (lowest c)).Cube := Subtype.finite
  rw [Nat.card_congr (cellsEquiv hb t 1), Nat.card_congr (cellsEquiv hb t 2),
    Nat.card_congr (cellsEquiv hb t 3)]
  exact (based (low n) hb).finRes_congr I1 ((flag n).pull (incl (low n) _))
    (fun ε => (links hn hn1 ε).pull (incl (low n) _)) t (Comp.levelEquiv (low n) hb)

/-- The group `H` is torsion-free: the identity is its only element of finite order. -/
theorem group_d (I1 : CAT0Input) (hn : Odd n) (hn1 : 1 < n) :
    {x : loops (X n) (lowest c) | IsOfFinOrder x} = {1} := by
  have : NeZero n := ⟨by omega⟩
  have hb : (X n).col (lowest c) = ∅ := (low n).lv_col c
  have : Finite (comp (low n) (lowest c)).Cube := Subtype.finite
  let D : ∀ ε, ConeData (comp (low n) (lowest c)) ε := fun ε =>
    (links hn hn1 ε).pull (incl (low n) _)
  let E := Comp.loopEquiv (low n) hb
  have elementwise : ∀ x : loops (X n) (lowest c), IsOfFinOrder x → x = 1 := fun x hx => by
    have h := (based (low n) hb).torsionFree
      ((based (low n) hb).fibre I1 ((flag n).pull (incl (low n) _)) D 0).2
      ((based (low n) hb).cross_nonempty (D false) 0) (E x) (E.toMonoidHom.isOfFinOrder hx)
    exact (MulEquiv.map_eq_one_iff E).mp h
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨IsOfFinOrder.one, elementwise⟩

end groups

/-! ### Ranks -/

/-- Cohomological dimension at most one bounds the alternating sum. -/
theorem ranks_a {K : Type} [Group K] {r₂ r₁ r₀ : ℕ} (h : FinRes K r₂ r₁ r₀) (h1 : CdLeOne K) :
    r₂ + r₀ ≤ r₁ + 1 := by
  by_contra hc
  exact h.not_cdLeOne (by omega) h1

/-- So does being a free product of closed surface groups and free groups. -/
theorem ranks_b {K : Type} [Group K] {r₂ r₁ r₀ : ℕ} (h : FinRes K r₂ r₁ r₀) {I : Type}
    {A : I → Type} [∀ i, Group (A i)] (hA : ∀ i, IsSurf (A i) ∨ IsFree (A i))
    (e : K ≃* Monoid.CoprodI A) (hK : Group.FG K) : r₂ + r₀ ≤ r₁ + 1 := by
  obtain ⟨α, β, _, ⟨j⟩, ⟨P⟩⟩ := exists_pres e hA
  exact h.le_of_pres j P

/-! ### Baumslag–Solitar groups -/

/-- The base has infinite order. -/
theorem bs_a {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℤ) (h : (BS.x : BS p q) ^ k = 1) : k = 0 :=
  BS.x_inf hp hq k h

/-- With equal absolute exponents there is a free abelian subgroup of rank two. -/
theorem bs_b {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (h : |p| = |q|) : HasZ2 (BS p q) :=
  BS.hasZ2 hp hq h

end CdTwo.Paper
