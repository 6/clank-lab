import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open scoped BigOperators

open SimpleGraph SimpleGraph.Walk

namespace HomTree

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- In a forest, a neighbor other than a path's second vertex is absent from that path. -/
theorem neighbor_not_mem_support (hG : G.IsAcyclic) {x : V}
    (h : G.Adj u v) (q : G.Walk v w) (hq : (q.cons h).IsPath)
    (hx : G.Adj u x) (hne : x ≠ v) : x ∉ (q.cons h).support := by
  classical
  intro hs
  have hxs : x ∈ q.support := by
    simpa only [SimpleGraph.Walk.support_cons, List.mem_cons, hx.ne.symm, false_or] using hs
  have hp := hG.path_unique ⟨_, hq.takeUntil hs⟩ (SimpleGraph.Path.singleton hx)
  have he := congrArg (fun p : G.Path u x => (p.val).getVert 1) hp
  change ((q.cons h).takeUntil x hs).getVert 1 = hx.toWalk.getVert 1 at he
  rw [SimpleGraph.Walk.takeUntil_cons hxs hx.ne] at he
  simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.getVert_cons] at he
  exact hne he.symm

theorem extend_left_isPath (hG : G.IsAcyclic) {x : V}
    (h : G.Adj u v) (q : G.Walk v w) (hq : (q.cons h).IsPath)
    (hx : G.Adj x u) (hne : x ≠ v) : ((q.cons h).cons hx).IsPath :=
  hq.cons (neighbor_not_mem_support hG h q hq hx.symm hne)

theorem length_geodesic (hG : G.IsAcyclic) (q : G.Walk u v) (hq : q.IsPath) :
    q.length = G.dist u v := by
  obtain ⟨p, hp, hl⟩ := (show G.Reachable u v from ⟨q⟩).exists_path_of_dist
  have he := hG.path_unique ⟨q, hq⟩ ⟨p, hp⟩
  exact (congrArg (fun r : G.Path u v => r.val.length) he).trans hl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem walk_count_lt_geodesic (R : Type*) [Semiring R] (hG : G.IsAcyclic)
    (q : G.Walk u v) (hq : q.IsPath) (n : ℕ) (hn : n < q.length) :
    (G.adjMatrix R ^ n) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  haveI : IsEmpty {p : G.Walk u v // p.length = n} := ⟨fun ⟨p, hp⟩ => by
    rw [length_geodesic hG q hq, ← hp] at hn
    exact (not_lt_of_ge (SimpleGraph.dist_le p)) hn⟩
  simp

theorem walk_count_geodesic (R : Type*) [Semiring R] (hG : G.IsAcyclic)
    (q : G.Walk u v) (hq : q.IsPath) :
    (G.adjMatrix R ^ q.length) u v = 1 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  haveI : Unique {p : G.Walk u v // p.length = q.length} :=
    ⟨⟨⟨q, rfl⟩⟩, fun ⟨p, hp⟩ => by
      have hpath := p.isPath_of_length_eq_dist (hp.trans (length_geodesic hG q hq))
      apply Subtype.ext
      exact congrArg (fun r : G.Path u v => r.val) (hG.path_unique ⟨p, hpath⟩ ⟨q, hq⟩)⟩
  simp

/-- Two steps above the geodesic, one can start along the geodesic or
take a different first edge. In the latter case the unique geodesic completion
makes the walk return immediately, using the two extra steps. -/
theorem walk_count_geodesic_add_two (R : Type*) [Ring R] (hG : G.IsAcyclic)
    (q : G.Walk u v) (hq : q.IsPath) :
    (G.adjMatrix R ^ (q.length + 2)) u v =
      1 + (q.support.map fun x => (G.degree x : R) - 1).sum := by
  induction q with
  | nil =>
    rw [show SimpleGraph.Walk.nil.length + 2 = 2 from rfl, pow_two,
      SimpleGraph.adjMatrix_mul_self_apply_self]
    simp
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.length_cons, show q.length + 1 + 2 = q.length + 2 + 1 by omega,
      pow_succ', SimpleGraph.adjMatrix_mul_apply]
    have hb : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr h
    have hsum : ∑ x ∈ (G.neighborFinset a).erase b, (G.adjMatrix R ^ (q.length + 2)) x c =
        ∑ _x ∈ (G.neighborFinset a).erase b, (1 : R) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hne, ha⟩ := Finset.mem_erase.mp hx
      have hxa := ((G.mem_neighborFinset a x).mp ha).symm
      exact walk_count_geodesic R hG ((q.cons h).cons hxa) (extend_left_isPath hG h q hq hxa hne)
    rw [← Finset.sum_erase_add _ _ hb, hsum, ih hq.of_cons]
    have hcard := Finset.card_erase_add_one hb
    have hcard' : (((G.neighborFinset a).erase b).card : R) + 1 = G.degree a := by
      simpa only [Nat.cast_add, Nat.cast_one, SimpleGraph.card_neighborFinset_eq_degree]
        using congrArg (fun n : ℕ => (n : R)) hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.Walk.support_cons,
      List.map_cons, List.sum_cons]
    have he : (((G.neighborFinset a).erase b).card : R) = G.degree a - 1 :=
      eq_sub_of_add_eq hcard'
    rw [he]
    ac_rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem extend_right_isPath (hG : G.IsAcyclic) {x : V}
    (q : G.Walk u v) (h : G.Adj v w) (hq : (q.concat h).IsPath)
    (hx : G.Adj w x) (hne : x ≠ v) : ((q.concat h).concat hx).IsPath := by
  have hr := hq.reverse
  rw [reverse_concat] at hr
  have he := (extend_left_isPath hG h.symm q.reverse hr hx.symm hne).reverse
  simpa only [reverse_cons, reverse_reverse, ← reverse_concat] using he

/-- The three cases where at least one endpoint takes a color different from the
neighbor along the target path. Each entry is an actual walk count via
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`. -/
theorem endpoint_walk_count_off_marks (R : Type*) [Semiring R] (hG : G.IsAcyclic)
    {a b c d : V} (hL : G.Adj a b) (hR : G.Adj c d)
    (q : G.Walk b d) (r : G.Walk a c)
    (he : q.cons hL = r.concat hR) (hp : (q.cons hL).IsPath)
    (x : G.neighborSet a) (y : G.neighborSet d)
    (hxy : (x : V) ≠ b ∨ (y : V) ≠ c) :
    (G.adjMatrix R ^ (q.cons hL).length) x y =
      if (x : V) ≠ b ∧ (y : V) ≠ c then 0 else 1 := by
  have hx : G.Adj (x : V) a := x.property.symm
  have hy : G.Adj d (y : V) := y.property
  by_cases hl : (x : V) = b
  · have hr : (y : V) ≠ c := hxy.resolve_left (not_not.mpr hl)
    have hpath := extend_right_isPath hG r hR (he ▸ hp) hy hr
    rw [← he, concat_cons] at hpath
    simpa [hl, length_cons, length_concat] using
      walk_count_geodesic R hG (q.concat hy) hpath.of_cons
  · by_cases hr : (y : V) = c
    · have hpath := extend_left_isPath hG hL q hp hx hl
      rw [he, ← concat_cons] at hpath
      have hn : (r.cons hx).length = (q.cons hL).length := by
        rw [he, length_concat, length_cons]
      rw [← hn]
      simpa [hr] using walk_count_geodesic R hG (r.cons hx) hpath.of_append_left
    · have hright := extend_right_isPath hG r hR (he ▸ hp) hy hr
      rw [← he, concat_cons] at hright
      have hpath := extend_left_isPath hG hL (q.concat hy) hright hx hl
      simpa [hl, hr] using walk_count_lt_geodesic R hG _ hpath (q.cons hL).length
        (by simp [length_cons, length_concat])

/-- The exact endpoint matrix for the direct-edge gadget. -/
theorem endpoint_walk_count_one (R : Type*) [Semiring R] (hG : G.IsAcyclic)
    {a d : V} (h : G.Adj a d) (x : G.neighborSet a) (y : G.neighborSet d) :
    (G.adjMatrix R ^ 1) x y =
      if (x : V) ≠ d ∧ (y : V) ≠ a then 0 else 1 := by
  by_cases hxy : (x : V) ≠ d ∨ (y : V) ≠ a
  · have hp := (SimpleGraph.Path.singleton h).property
    exact endpoint_walk_count_off_marks R hG h h nil nil rfl hp x y hxy
  · have hl : (x : V) = d := not_not.mp (fun hx => hxy (.inl hx))
    have hr : (y : V) = a := not_not.mp (fun hy => hxy (.inr hy))
    have hp := (SimpleGraph.Path.singleton h.symm).property
    simpa [hl, hr, SimpleGraph.Path.singleton, SimpleGraph.Adj.toWalk] using
      walk_count_geodesic R hG h.symm.toWalk hp

/-- The exact endpoint matrix for a gadget with at least two edges, using the
path between its marked colors as the middle walk. -/
theorem endpoint_walk_count_add_two (R : Type*) [Ring R] (hG : G.IsAcyclic)
    {a b c d : V} (hL : G.Adj a b) (hR : G.Adj c d) (q : G.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath) (x : G.neighborSet a) (y : G.neighborSet d) :
    (G.adjMatrix R ^ (q.length + 2)) x y =
      if (x : V) = b ∧ (y : V) = c then
        1 + (q.support.map fun z => (G.degree z : R) - 1).sum
      else if (x : V) ≠ b ∧ (y : V) ≠ c then 0 else 1 := by
  by_cases hxy : (x : V) ≠ b ∨ (y : V) ≠ c
  · have heq : ¬ ((x : V) = b ∧ (y : V) = c) := by
      exact fun h => hxy.elim (fun hx => hx h.1) (fun hy => hy h.2)
    rw [if_neg heq]
    have he := concat_cons hL q hR
    have hn : ((q.concat hR).cons hL).length = q.length + 2 := by
      rw [length_cons, length_concat]
    rw [← hn]
    exact endpoint_walk_count_off_marks R hG hL hR (q.concat hR) (q.cons hL) he.symm
      (he ▸ hp) x y hxy
  · have hl : (x : V) = b := not_not.mp (fun hx => hxy (.inl hx))
    have hr : (y : V) = c := not_not.mp (fun hy => hxy (.inr hy))
    have hpath : q.IsPath := (hp.of_append_left : (q.cons hL).IsPath).of_cons
    simpa [hl, hr] using walk_count_geodesic_add_two R hG q hpath


/-- When every internal degree is 1 in the coefficient ring, all three
independent-set pairs have entry 1. -/
theorem endpoint_walk_count_add_two_of_degree_one (R : Type*) [Ring R] (hG : G.IsAcyclic)
    {a b c d : V} (hL : G.Adj a b) (hR : G.Adj c d) (q : G.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (G.degree z : R) = 1)
    (x : G.neighborSet a) (y : G.neighborSet d) :
    (G.adjMatrix R ^ (q.length + 2)) x y =
      if (x : V) ≠ b ∧ (y : V) ≠ c then 0 else 1 := by
  have hz : (q.support.map fun z => (G.degree z : R) - 1).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    rw [hdeg z hz, sub_self]
  rw [endpoint_walk_count_add_two R hG hL hR q hp, hz, add_zero]
  split
  · rename_i h
    simp [h.1]
  · rfl

/-- The number of available colors at a vertex other than its marked neighbor is
the vertex degree less one. -/
theorem card_chosen_colors (R : Type*) [Ring R] {a b : V} (h : G.Adj a b) :
    (Fintype.card {x : G.neighborSet a // x ≠ ⟨b, h⟩} : R) = G.degree a - 1 := by
  have hc := Fintype.card_subtype_compl (fun x : G.neighborSet a => x = ⟨b, h⟩)
  rw [Fintype.card_subtype_eq, G.card_neighborSet_eq_degree] at hc
  rw [hc, Nat.cast_sub, Nat.cast_one]
  exact (G.degree_pos_iff_exists_adj a).mpr ⟨b, h⟩


section ColorFibers

variable {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]

/-- The Boolean choice made by a color relative to its marked color. -/
def colorChoice (mark x : A) : Bool := decide (x ≠ mark)

private theorem card_color_choice (mark : A) (b : Bool) :
    Fintype.card {x : A // colorChoice mark x = b} =
      if b = true then Fintype.card {x : A // x ≠ mark} else 1 := by
  cases b
  · rw [if_neg Bool.false_ne_true, ← Fintype.card_subtype_eq mark]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [colorChoice]))
  · rw [if_pos rfl]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [colorChoice]))

private theorem card_color_choices (mark : A) (s : L → Bool) :
    Fintype.card {x : L → A // (fun i => colorChoice mark (x i)) = s} =
      Fintype.card {x : A // x ≠ mark} ^ (Finset.univ.filter fun i => s i = true).card := by
  classical
  let e : {x : L → A // (fun i => colorChoice mark (x i)) = s} ≃
      (∀ i, {x : A // colorChoice mark x = s i}) :=
    (Equiv.subtypeEquivRight (fun _ => ⟨fun h i => congrFun h i, funext⟩)).trans
      (@Equiv.subtypePiEquivPi L (fun _ => A) (fun i x => colorChoice mark x = s i))
  rw [Fintype.card_congr e]
  simp_rw [Fintype.card_pi, card_color_choice]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Sum over Boolean choices. Each chosen vertex has one factor for the number
of its nonmarked colors, and each unchosen vertex has one color. -/
theorem sum_colors_by_choice {R : Type*} [Semiring R] (mark : A) (f : (L → Bool) → R) :
    (∑ x : L → A, f (fun i => colorChoice mark (x i))) =
      ∑ s : L → Bool, (Fintype.card {x : A // x ≠ mark} : R) ^
        (Finset.univ.filter fun i => s i = true).card * f s := by
  classical
  let choose : (L → A) → (L → Bool) := fun x i => colorChoice mark (x i)
  change (∑ x, f (choose x)) = _
  rw [← Finset.sum_fiberwise Finset.univ choose]
  apply Finset.sum_congr rfl
  intro s _
  rw [show (∑ x ∈ Finset.univ.filter (fun x => choose x = s), f (choose x)) =
      ∑ _x ∈ Finset.univ.filter (fun x => choose x = s), f s from
        Finset.sum_congr rfl (fun x hx => congrArg f (Finset.mem_filter.mp hx).2)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_pow]
  congr 2
  have hc : Fintype.card {x : L → A // choose x = s} =
      (Finset.univ.filter (fun x => choose x = s)).card :=
    Fintype.card_ofFinset _ (fun x => by
      change x ∈ Finset.univ.filter (fun z => choose z = s) ↔ choose x = s
      simp)
  exact hc.symm.trans (card_color_choices mark s)

end ColorFibers


section Bipartite

variable {L M : Type*} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

/-- One for an independent set in the given bipartite graph, and zero otherwise. -/
noncomputable def independentIndicator (R : Type*) [Zero R] [One R]
    (edges : Finset (L × M)) (s : L → Bool) (t : M → Bool) : R := by
  classical
  exact if ∃ e ∈ edges, s e.1 = true ∧ t e.2 = true then 0 else 1

/-- Sum over bipartite independent sets, with a weight for each chosen vertex
from its designated side. -/
noncomputable def weightedBIS {R : Type*} [Semiring R]
    (edges : Finset (L × M)) (leftWeight rightWeight : R) : R :=
  ∑ s : L → Bool, ∑ t : M → Bool,
    leftWeight ^ (Finset.univ.filter fun i => s i = true).card *
      (rightWeight ^ (Finset.univ.filter fun j => t j = true).card *
        independentIndicator R edges s t)

theorem sum_edge_walk_products (R : Type*) [CommRing R] {a b c d : V}
    (hL : G.Adj a b) (hR : G.Adj d c) (n : ℕ) (edges : Finset (L × M))
    (hM : ∀ (x : G.neighborSet a) (y : G.neighborSet d),
      (G.adjMatrix R ^ n) x y = if (x : V) ≠ b ∧ (y : V) ≠ c then 0 else 1) :
    (∑ f : L → G.neighborSet a, ∑ g : M → G.neighborSet d,
      ∏ e ∈ edges, (G.adjMatrix R ^ n) (f e.1) (g e.2)) =
      weightedBIS edges ((G.degree a : R) - 1) ((G.degree d : R) - 1) := by
  classical
  let markL : G.neighborSet a := ⟨b, hL⟩
  let markR : G.neighborSet d := ⟨c, hR⟩
  have hEntry (x : G.neighborSet a) (y : G.neighborSet d) :
      (G.adjMatrix R ^ n) x y =
        if colorChoice markL x = true ∧ colorChoice markR y = true then 0 else 1 := by
    simpa only [markL, markR, colorChoice, decide_eq_true_eq, ne_eq, Subtype.ext_iff] using
      hM x y
  have hProduct (f : L → G.neighborSet a) (g : M → G.neighborSet d) :
      (∏ e ∈ edges, (G.adjMatrix R ^ n) (f e.1) (g e.2)) =
        independentIndicator R edges (fun i => colorChoice markL (f i))
          (fun j => colorChoice markR (g j)) := by
    simp only [independentIndicator]
    split
    · rename_i h
      obtain ⟨e, he, hs⟩ := h
      exact Finset.prod_eq_zero he (by rw [hEntry, if_pos hs])
    · rename_i h
      apply Finset.prod_eq_one
      intro e he
      rw [hEntry, if_neg (fun hs => h ⟨e, he, hs⟩)]
  simp_rw [hProduct]
  rw [sum_colors_by_choice markL (fun s => ∑ g : M → G.neighborSet d,
    independentIndicator R edges s (fun j => colorChoice markR (g j))),
    card_chosen_colors R hL]
  unfold weightedBIS
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_colors_by_choice markR (independentIndicator R edges s),
    card_chosen_colors R hR, Finset.mul_sum]

/-- A coloring of the terminal vertices and a separate length-`n` walk for each
edge of the bipartite input. The neighbor types restrict each terminal to the
colors permitted by its pinned leaf. -/
def EdgeWalkColorings (G : SimpleGraph V) (n : ℕ) (a d : V) (edges : Finset (L × M)) :=
  Σ f : L → G.neighborSet a, Σ g : M → G.neighborSet d,
    ∀ e : edges, {p : G.Walk (f e.val.1) (g e.val.2) // p.length = n}

instance (n : ℕ) (a d : V) (edges : Finset (L × M)) :
    Fintype (EdgeWalkColorings G n a d edges) := by
  unfold EdgeWalkColorings
  infer_instance

/-- The edge extension counts multiply because their walks can be chosen
independently after the terminal colors are fixed. -/
theorem card_edge_walk_colorings (R : Type*) [CommSemiring R] (n : ℕ) (a d : V)
    (edges : Finset (L × M)) :
    (Fintype.card (EdgeWalkColorings G n a d edges) : R) =
      ∑ f : L → G.neighborSet a, ∑ g : M → G.neighborSet d,
        ∏ e ∈ edges, (G.adjMatrix R ^ n) (f e.1) (g e.2) := by
  simp only [EdgeWalkColorings, Fintype.card_sigma, Fintype.card_pi,
    Nat.cast_sum, Nat.cast_prod, G.adjMatrix_pow_apply_eq_card_walk]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  exact (Finset.prod_subtype edges (fun _ => Iff.rfl)
    (fun e => (Fintype.card {p : G.Walk (f e.1) (g e.2) // p.length = n} : R))).symm

end Bipartite


section BipartiteResidues

variable {L M : Type*} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

/-- The direct-edge gadget gives the weighted independent-set sum. -/
theorem card_edge_walk_colorings_one (R : Type*) [CommRing R] (hG : G.IsAcyclic)
    {a d : V} (h : G.Adj a d) (edges : Finset (L × M)) :
    (Fintype.card (EdgeWalkColorings G 1 a d edges) : R) =
      weightedBIS edges ((G.degree a : R) - 1) ((G.degree d : R) - 1) := by
  rw [card_edge_walk_colorings]
  exact sum_edge_walk_products R h h.symm 1 edges (endpoint_walk_count_one R hG h)

/-- Internal degree residues equal to one give the weighted independent-set
sum, with the two endpoint degrees less one as activities. -/
theorem card_edge_walk_colorings_add_two (R : Type*) [CommRing R] (hG : G.IsAcyclic)
    {a b c d : V} (hL : G.Adj a b) (hR : G.Adj c d) (q : G.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (G.degree z : R) = 1) (edges : Finset (L × M)) :
    (Fintype.card (EdgeWalkColorings G (q.length + 2) a d edges) : R) =
      weightedBIS edges ((G.degree a : R) - 1) ((G.degree d : R) - 1) := by
  rw [card_edge_walk_colorings]
  exact sum_edge_walk_products R hL hR.symm (q.length + 2) edges
    (endpoint_walk_count_add_two_of_degree_one R hG hL hR q hp hdeg)

omit [DecidableEq V] in
/-- Degree residues different from one give nonzero activities in the
prime-modulus application. The implication holds for every modulus. -/
theorem activity_ne_zero (p : ℕ) (a : V) (hdeg : (G.degree a : ZMod p) ≠ 1) :
    (G.degree a : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr hdeg

end BipartiteResidues

end HomTree

#print axioms HomTree.walk_count_geodesic_add_two
#print axioms HomTree.endpoint_walk_count_one
#print axioms HomTree.endpoint_walk_count_add_two
#print axioms HomTree.card_edge_walk_colorings_one
#print axioms HomTree.card_edge_walk_colorings_add_two
#print axioms HomTree.activity_ne_zero
