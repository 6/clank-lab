-- The main theorem, from the cited density theorem.
import SubcubicPacking.Final
import SubcubicPacking.Density

namespace SubcubicPacking
open Classical
set_option autoImplicit false

theorem good_packing {V : Type*} {G : SimpleGraph V} {c : V → Fin 6} (g : (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ u v w, u ≠ w → G.Adj u v → G.Adj v w → c u ≠ 0 → c u ≠ c w) :
    IsPackingColoring G ![1,2,2,2,2,2] c := by
  intro u v ne eq
  by_contra no
  push Not at no
  have val : ∀ x : Fin 6, x ≠ 0 → (![1,2,2,2,2,2] : Fin 6 → ℕ) x = 2 := by decide
  have reach : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) no
  have two : G.edist u v ≤ 2 := no.trans (by
    by_cases z : c u = 0
    · rw [z]; exact_mod_cast (by decide : (![1,2,2,2,2,2] : Fin 6 → ℕ) 0 ≤ 2)
    · rw [val _ z]; exact le_rfl)
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top reach
  rw [← hp] at no two
  have two : p.length ≤ 2 := by exact_mod_cast two
  cases p with
  | nil => exact ne rfl
  | cons a p =>
    cases p with
    | nil => exact g.1 _ _ a eq
    | cons b p =>
      cases p with
      | nil =>
        by_cases z : c u = 0
        · rw [z] at no
          simp at no
        · exact g.2 _ _ _ ne a b z eq
      | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at two; omega

universe u

/-- Every finite connected graph of maximum degree at most three other than the Petersen graph has a
`(1,2,2,2,2,2)`-packing coloring, given the published theorem of Kostochka and Yancey. -/
theorem packing_coloring (kostochka_yancey : KostochkaYanceyStatement) : MainStatement.{u} := by
  intro V _ G _ conn deg ne
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let f : G ≃g H := SimpleGraph.Iso.map e G
  have sub : Subcubic H := by
    intro x a b c d xa xb xc xd ab ac bc
    by_contra no
    push Not at no
    have g : ∀ {y}, H.Adj x y → f.symm y ∈ G.neighborFinset (f.symm x) := fun h =>
      (G.mem_neighborFinset _ _).mpr (f.symm.map_adj_iff.mpr h)
    have s : ({a,b,c,d} : Finset _).image f.symm ⊆ G.neighborFinset (f.symm x) := by
      intro y m
      simp only [Finset.mem_image,Finset.mem_insert,Finset.mem_singleton] at m
      obtain ⟨z,rfl|rfl|rfl|rfl,rfl⟩ := m <;> apply g <;> assumption
    have l := Finset.card_le_card s
    rw [Finset.card_image_of_injective _ f.symm.injective,
      Finset.card_insert_of_notMem (by simp [ab,ac,no.1.symm]),Finset.card_insert_of_notMem (by simp [bc,no.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [no.2.2.symm]),Finset.card_singleton,G.card_neighborFinset_eq_degree] at l
    have := (G.degree_le_maxDegree (f.symm x)).trans deg
    omega
  obtain ⟨c,g1,g2⟩ := below (density kostochka_yancey) _ _ H (Nat.lt_succ_self _) (f.connected_iff.mp conn) sub
    fun ⟨q⟩ => ne ⟨f.trans q⟩
  exact ⟨fun v => c (f v),good_packing ⟨fun u v a => g1 _ _ (f.map_adj_iff.mpr a),
    fun u v w n a b => g2 _ _ _ (fun q => n (f.injective q)) (f.map_adj_iff.mpr a) (f.map_adj_iff.mpr b)⟩⟩

/-- The Petersen graph splits into two five-cycles, each with at most two independent vertices. -/
theorem independent_card (S : Finset (Fin 10)) (h : ∀ i ∈ S, ∀ j ∈ S, pet i j = false) : S.card ≤ 4 := by
  let z : Fin 10 → ℕ := fun i => if i ∈ S then 1 else 0
  have e : ∀ i j, pet i j = true → z i + z j ≤ 1 := by
    intro i j a
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [z,hi,hj,ite_true,ite_false] <;> try omega
    rw [h i hi j hj] at a; cases a
  have c : S.card = ∑ i, z i := by simp [z]
  rw [c]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  have h1 := e 0 1 (by decide); have h2 := e 1 6 (by decide); have h3 := e 6 4 (by decide); have h4 := e 4 9 (by decide); have h5 := e 9 0 (by decide)
  have k1 := e 2 5 (by decide); have k2 := e 5 8 (by decide); have k3 := e 8 3 (by decide); have k4 := e 3 7 (by decide); have k5 := e 7 2 (by decide)
  change z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + (z 7 + (z 8 + (z 9 + 0))))))))) ≤ 4
  omega
theorem within_two : ∀ i j, i ≠ j → pet i j = true ∨ ∃ k, pet i k = true ∧ pet k j = true := by decide +kernel

/-- The Petersen graph has no such coloring. -/
theorem petersen_not_packing : ¬ ∃ c, IsPackingColoring petersen ![1,2,2,2,2,2] c := by
  rintro ⟨c,h⟩
  let k : Fin 10 → Fin 6 := fun i => c (pairs i)
  have one : ∀ {u v}, petersen.Adj u v → petersen.edist u v ≤ 1 := fun a => (SimpleGraph.edist_eq_one_iff_adj.mpr a).le
  have pos : ∀ i j, k i = k j → k i ≠ 0 → i = j := by
    intro i j e z
    by_contra ne
    have q := h (pairs i) (pairs j) (fun q => ne (pairs_bij.1 q)) e
    rw [show (![1,2,2,2,2,2] : Fin 6 → ℕ) (c (pairs i)) = 2 from (by decide : ∀ x : Fin 6, x ≠ 0 → (![1,2,2,2,2,2] : Fin 6 → ℕ) x = 2) _ z] at q
    refine absurd q (not_lt.mpr ?_)
    rcases within_two i j ne with a|⟨m,a,b⟩
    · exact (one ((pairs_adj i j).mpr a)).trans (by norm_num)
    · refine (SimpleGraph.edist_triangle (v := pairs m)).trans ((add_le_add (one ((pairs_adj i m).mpr a)) (one ((pairs_adj m j).mpr b))).trans ?_)
      norm_num
  let S := Finset.univ.filter fun i => k i = 0
  have small := independent_card S (by
    intro i hi j hj
    have hi := (Finset.mem_filter.mp hi).2; have hj := (Finset.mem_filter.mp hj).2
    by_contra a
    have a := (pairs_adj i j).mpr (by simpa using a)
    have q := h (pairs i) (pairs j) a.ne (hi.trans hj.symm)
    rw [show c (pairs i) = 0 from hi] at q
    exact absurd q (not_lt.mpr (by simpa using one a)))
  have rest : (Finset.univ.filter fun i => k i ≠ 0).card ≤ (Finset.univ.erase (0 : Fin 6)).card :=
    Finset.card_le_card_of_injOn k (fun i m => by simpa using m) fun i hi j _ e => pos i j e (by simpa using hi)
  have all := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (fun i => k i = 0)
  have five : (Finset.univ.erase (0 : Fin 6)).card = 5 := by decide
  rw [five] at rest
  have ten : (Finset.univ : Finset (Fin 10)).card = 10 := rfl
  rw [ten] at all
  change S.card + _ = _ at all
  change (Finset.univ.filter fun i => ¬ k i = 0).card ≤ 5 at rest
  omega

/-- Among connected graphs of maximum degree at most three, the Petersen graph is the exception, given the
published theorem of Kostochka and Yancey. -/
theorem packing_coloring_iff (kostochka_yancey : KostochkaYanceyStatement) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : G.maxDegree ≤ 3) : (∃ c : V → Fin 6, IsPackingColoring G ![1,2,2,2,2,2] c) ↔ ¬ Nonempty (G ≃g petersen) := by
  refine ⟨?_,packing_coloring kostochka_yancey V G conn deg⟩
  rintro ⟨c,h⟩ ⟨f⟩
  refine petersen_not_packing ⟨fun x => c (f.symm x),fun u v ne e => ?_⟩
  have := h _ _ (fun q => ne (f.symm.injective q)) e
  refine this.trans_le ?_
  unfold SimpleGraph.edist
  exact le_iInf fun p => (iInf_le _ (p.map f.symm.toHom)).trans (by rw [SimpleGraph.Walk.length_map])

end SubcubicPacking
