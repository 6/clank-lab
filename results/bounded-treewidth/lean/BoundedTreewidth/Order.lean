import BoundedTreewidth.Basic

/-!
# Tree decompositions and elimination orders

A graph has tree-width at most `t` iff it is a subgraph of a graph with an elimination order in
which the later neighbours of every vertex form a clique with at most `t` vertices. The last
vertex of the order can be prescribed.
-/

namespace BTW

/-- `f` is an elimination order of `H` of width at most `t`. -/
structure Elim {V : Type} (H : SimpleGraph V) (t : ℕ) (f : V → ℕ) : Prop where
  inj : Function.Injective f
  clique : ∀ v a b, H.Adj v a → H.Adj v b → f v < f a → f v < f b → a ≠ b → H.Adj a b
  card : ∀ v, {a | H.Adj v a ∧ f v < f a}.ncard ≤ t

/-- A rooted tree decomposition, with parent map `par`, and for every vertex `v` the bag `top v`
nearest to the root that contains it. -/
structure RD (V : Type) (t : ℕ) where
  ι : Type
  fin : Finite ι
  par : ι → ι
  rk : ι → ℕ
  bag : ι → Finset V
  top : V → ι
  top_mem : ∀ v, v ∈ bag (top v)
  up : ∀ v j, v ∈ bag j → j ≠ top v → v ∈ bag (par j) ∧ rk (par j) < rk j
  card : ∀ i, (bag i).card ≤ t + 1

namespace RD
variable {V : Type} {t : ℕ} (d : RD V t)

/-- Two vertices are adjacent if they share a bag. -/
def sat : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, u ∈ d.bag i ∧ v ∈ d.bag i
  symm := ⟨fun _ _ ⟨h, i, h1, h2⟩ => ⟨h.symm, i, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem rk_top_le (v : V) : ∀ (n : ℕ) (j : d.ι), d.rk j = n → v ∈ d.bag j →
    d.rk (d.top v) ≤ d.rk j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn hj
    by_cases h : j = d.top v
    · rw [h]
    · obtain ⟨h1, h2⟩ := d.up v j hj h
      exact (ih _ (hn ▸ h2) _ rfl h1).trans h2.le

/-- If the top bag of `v` is at least as deep as those of all other vertices, then all vertices
that share a bag with `v` are in the top bag of `v`. -/
theorem simplicial {v : V} (hv : ∀ u, d.rk (d.top u) ≤ d.rk (d.top v)) (u : V) :
    ∀ (n : ℕ) (j : d.ι), d.rk j = n → v ∈ d.bag j → u ∈ d.bag j → u ∈ d.bag (d.top v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hn hj hu
    by_cases h : j = d.top v
    · rwa [← h]
    · obtain ⟨h1, h2⟩ := d.up v j hj h
      have h3 := d.rk_top_le v _ _ rfl h1
      have h4 : j ≠ d.top u := fun he => by
        have := hv u
        rw [← he] at this
        omega
      exact ih _ (hn ▸ h2) _ rfl h1 (d.up u j hu h4).1

/-- Delete a vertex. -/
noncomputable def del (v : V) : RD {u : V // u ≠ v} t where
  ι := d.ι
  fin := d.fin
  par := d.par
  rk := d.rk
  bag i := by classical exact (d.bag i).subtype _
  top u := d.top u
  top_mem u := by simpa using d.top_mem u
  up u j hj h := by
    simp only [Finset.mem_subtype] at hj ⊢
    exact d.up u j hj h
  card i := by
    classical
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (d.card i)

theorem exists_elim : ∀ (n : ℕ) (V : Type) [Finite V] (d : RD V t) (x : V), Nat.card V = n →
    (∀ u, d.rk (d.top x) ≤ d.rk (d.top u)) → ∃ f : V → ℕ, Elim d.sat t f ∧ ∀ u, f u ≤ f x := by
  intro n
  induction n with
  | zero =>
    intro V _ d x hn
    have := Finite.card_pos (α := V) (h := ⟨x⟩)
    omega
  | succ n ih =>
    intro V _ d x hn hx
    by_cases hV : ∀ u, u = x
    · refine ⟨fun _ => 0, ⟨fun a b _ => (hV a).trans (hV b).symm, ?_, fun v => by simp⟩,
        fun _ => le_rfl⟩
      intro v a b _ _ h
      exact (lt_irrefl _ h).elim
    · push Not at hV
      obtain ⟨u₀, hu₀⟩ := hV
      obtain ⟨v, hvx, hv⟩ : ∃ v, v ≠ x ∧ ∀ u, u ≠ x → d.rk (d.top u) ≤ d.rk (d.top v) := by
        have : Finite {u : V // u ≠ x} := inferInstance
        have : Nonempty {u : V // u ≠ x} := ⟨⟨u₀, hu₀⟩⟩
        obtain ⟨v, hv⟩ := Finite.exists_max fun u : {u : V // u ≠ x} => d.rk (d.top u)
        exact ⟨v, v.2, fun u hu => hv ⟨u, hu⟩⟩
      have hv' : ∀ u, d.rk (d.top u) ≤ d.rk (d.top v) := fun u => by
        by_cases h : u = x
        · rw [h]; exact hx v
        · exact hv u h
      have hcard : Nat.card {u : V // u ≠ v} = n := by
        have : Fintype V := Fintype.ofFinite V
        classical
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          ← Nat.card_eq_fintype_card, hn]
        rfl
      obtain ⟨f, hf, hfx⟩ := ih {u : V // u ≠ v} (d.del v) ⟨x, hvx.symm⟩ hcard (fun u => hx u)
      classical
      let g : V → ℕ := fun u => if h : u ≠ v then f ⟨u, h⟩ + 1 else 0
      have gv : g v = 0 := by simp [g]
      have gu : ∀ u (h : u ≠ v), g u = f ⟨u, h⟩ + 1 := fun u h => by simp [g, h]
      have hsat : ∀ u w (hu : u ≠ v) (hw : w ≠ v), d.sat.Adj u w ↔
          (d.del v).sat.Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
        intro u w hu hw
        simp [sat, del]
      have hbag : ∀ u, d.sat.Adj v u → u ∈ d.bag (d.top v) := by
        rintro u ⟨-, i, h1, h2⟩
        exact d.simplicial hv' u _ i rfl h1 h2
      have hlater : ∀ u w, g u < g w → w ≠ v := fun u w h hw => by
        rw [hw, gv] at h; omega
      refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · rw [ha, hb]
        · rw [ha, gv, gu b hb] at hab; omega
        · rw [hb, gv, gu a ha] at hab; omega
        · rw [gu a ha, gu b hb] at hab
          exact congrArg Subtype.val (hf.inj (Nat.succ_injective hab))
      · intro u a b h1 h2 h3 h4 hab
        by_cases hu : u = v
        · subst hu
          exact ⟨hab, _, hbag a h1, hbag b h2⟩
        · have ha := hlater _ _ h3
          have hb := hlater _ _ h4
          rw [hsat _ _ ha hb]
          rw [gu u hu, gu a ha] at h3
          rw [gu u hu, gu b hb] at h4
          exact hf.clique ⟨u, hu⟩ _ _ ((hsat _ _ hu ha).1 h1) ((hsat _ _ hu hb).1 h2) (by omega)
            (by omega) (fun h => hab (congrArg Subtype.val h))
      · intro u
        by_cases hu : u = v
        · subst hu
          have hsub : {a | d.sat.Adj u a ∧ g u < g a} ⊆ ((d.bag (d.top u)).erase u : Finset V) := by
            rintro a ⟨h1, -⟩
            simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
            exact ⟨hbag a h1, h1.1.symm⟩
          refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (d.top_mem u)]
          have := d.card (d.top u)
          omega
        · refine le_trans ?_ (hf.card ⟨u, hu⟩)
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro a ⟨h1, h2⟩
          have ha := hlater _ _ h2
          rw [gu u hu, gu a ha] at h2
          exact ⟨⟨a, ha⟩, ⟨(hsat _ _ hu ha).1 h1, by omega⟩, rfl⟩
      · intro u
        rw [gu x hvx.symm]
        by_cases hu : u = v
        · rw [hu, gv]; omega
        · rw [gu u hu]
          have := hfx ⟨u, hu⟩
          omega

end RD

/-! ### From a tree to a rooted tree -/

section tree
variable {ι : Type} {T : SimpleGraph ι} (hT : T.IsTree) (r : ι)
include hT

theorem exists_path (k : ι) : ∃ p : T.Walk k r, p.IsPath := by
  classical
  obtain ⟨p⟩ := hT.1.preconnected k r
  exact ⟨p.toPath, p.toPath.2⟩

/-- Rooting a tree: every edge joins a vertex to its parent, whose rank is smaller. -/
theorem exists_parent : ∃ (par : ι → ι) (rk : ι → ℕ), rk r = 0 ∧ (∀ k, k ≠ r → rk (par k) < rk k) ∧
    ∀ a b, T.Adj a b → (a ≠ r ∧ par a = b) ∨ (b ≠ r ∧ par b = a) := by
  classical
  choose p hp using exists_path hT r
  have huniq : ∀ k (q : T.Walk k r), q.IsPath → q = p k := fun k q hq =>
    congrArg Subtype.val (hT.2.path_unique ⟨q, hq⟩ ⟨p k, hp k⟩)
  have hsnd : ∀ a b (h : T.Adj a b) (q : T.Walk b r), (SimpleGraph.Walk.cons h q).IsPath →
      (p a).snd = b ∧ (p a).length = (p b).length + 1 := by
    intro a b h q hq
    rw [← huniq a _ hq, ← huniq b q hq.of_cons]
    simp
  refine ⟨fun k => (p k).snd, fun k => (p k).length, ?_, ?_, ?_⟩
  · change (p r).length = 0
    rw [← huniq r .nil .nil]; rfl
  · intro k hk
    cases hpk : p k with
    | nil => exact (hk rfl).elim
    | cons h q =>
      have hq : (SimpleGraph.Walk.cons h q).IsPath := hpk ▸ hp k
      obtain ⟨h1, h2⟩ := hsnd k _ h q hq
      change (p (p k).snd).length < (p k).length
      rw [h1]
      omega
  · intro a b hab
    by_cases ha : a ∈ (p b).support
    · right
      have hbr : b ≠ r := by
        rintro rfl
        rw [← huniq b .nil .nil] at ha
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
        exact T.ne_of_adj hab ha
      refine ⟨hbr, ?_⟩
      have hd : ((p b).dropUntil a ha).IsPath := (hp b).dropUntil ha
      have hb : b ∉ ((p b).dropUntil a ha).support := by
        intro hb
        have h1 := (hp b).takeUntil ha
        have hspec := (p b).take_spec ha
        have h2 := hp b
        rw [← hspec, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append] at h2
        have hb' : b ∈ ((p b).dropUntil a ha).support.tail := by
          rcases SimpleGraph.Walk.mem_support_iff _ |>.1 hb with h | h
          · exact (T.ne_of_adj hab h.symm).elim
          · exact h
        exact (List.nodup_append.1 h2).2.2 b (SimpleGraph.Walk.start_mem_support _) b hb' rfl
      exact (hsnd b a hab.symm _ (hd.cons hb)).1
    · left
      have har : a ≠ r := by
        rintro rfl
        exact ha (SimpleGraph.Walk.end_mem_support _)
      exact ⟨har, (hsnd a b hab _ ((hp b).cons ha)).1⟩

end tree

/-- A tree decomposition can be rooted at a bag that contains a given vertex. -/
theorem WidthLE.exists_RD {V : Type} {G : SimpleGraph V} {t : ℕ} (h : WidthLE G t) (x : V) :
    ∃ d : RD V t, G ≤ d.sat ∧ ∀ u, d.rk (d.top x) ≤ d.rk (d.top u) := by
  classical
  obtain ⟨n, T, bag, hT, hcov, hedge, hconn, hcard⟩ := h
  obtain ⟨r, hr⟩ := hcov x
  obtain ⟨par, rk, h0, hlt, hadj⟩ := exists_parent hT r
  have hmin : ∀ v, ∃ i, v ∈ bag i ∧ ∀ j, v ∈ bag j → rk i ≤ rk j := by
    intro v
    obtain ⟨i, hi, hi'⟩ := Set.exists_min_image {i | v ∈ bag i} rk (Set.toFinite _) (hcov v)
    exact ⟨i, hi, hi'⟩
  choose top htop htopmin using hmin
  -- descendants of `j`
  let desc : Fin n → Fin n → Prop := fun j k => ∃ m, par^[m] k = j ∧ ∀ l < m, par^[l] k ≠ r
  have hrk : ∀ j k, desc j k → k = j ∨ rk j < rk k := by
    rintro j k ⟨m, hm, hl⟩
    have : ∀ m, (∀ l < m, par^[l] k ≠ r) → m = 0 ∨ rk (par^[m] k) < rk k := by
      intro m
      induction m with
      | zero => exact fun _ => .inl rfl
      | succ m ih =>
        intro hl
        right
        have h1 := hlt _ (hl m (by omega))
        rw [Function.iterate_succ_apply']
        rcases ih (fun l h => hl l (by omega)) with rfl | h2
        · exact h1
        · omega
    rcases this m hl with rfl | h
    · exact .inl hm
    · exact .inr (hm ▸ h)
  have hup : ∀ v j, v ∈ bag j → j ≠ top v → v ∈ bag (par j) ∧ rk (par j) < rk j := by
    intro v j hj hne
    have hjr : j ≠ r := by
      intro hjr
      have h1 := htopmin v j hj
      rw [hjr, h0] at h1
      by_cases h2 : top v = r
      · exact hne (hjr.trans h2.symm)
      · have := hlt _ h2
        omega
    refine ⟨?_, hlt j hjr⟩
    obtain ⟨p⟩ := hconn v ⟨j, hj⟩ ⟨top v, htop v⟩
    have key : ∀ (a b : {i | v ∈ bag i}) (_ : (T.induce {i | v ∈ bag i}).Walk a b),
        desc j a.1 → ¬ desc j b.1 → v ∈ bag (par j) := by
      intro a b p
      induction p with
      | nil => exact fun h1 h2 => (h2 h1).elim
      | cons h _ ih =>
        rename_i a b c _
        intro h1 h2
        by_cases h3 : desc j b.1
        · exact ih h3 h2
        · have h' : T.Adj a.1 b.1 := h
          rcases hadj _ _ h' with ⟨har, hab⟩ | ⟨hbr, hba⟩
          · obtain ⟨m, hm, hl⟩ := h1
            cases m with
            | zero =>
              have : a.1 = j := hm
              rw [← this, hab]
              exact b.2
            | succ m =>
              refine (h3 ⟨m, ?_, fun l hlm => ?_⟩).elim
              · rw [← hab, ← Function.iterate_succ_apply]; exact hm
              · rw [← hab, ← Function.iterate_succ_apply]; exact hl _ (by omega)
          · obtain ⟨m, hm, hl⟩ := h1
            refine (h3 ⟨m + 1, ?_, fun l hlm => ?_⟩).elim
            · rw [Function.iterate_succ_apply, hba]; exact hm
            · cases l with
              | zero => exact hbr
              | succ l => rw [Function.iterate_succ_apply, hba]; exact hl _ (by omega)
    refine key _ _ p ⟨0, rfl, fun l h => by omega⟩ fun hd => ?_
    rcases hrk _ _ hd with h1 | h1
    · exact hne h1.symm
    · have := htopmin v j hj
      change rk j < rk (top v) at h1
      omega
  refine ⟨⟨Fin n, inferInstance, par, rk, bag, top, htop, hup, hcard⟩, ?_, ?_⟩
  · intro u v huv
    exact ⟨G.ne_of_adj huv, hedge u v huv⟩
  · intro u
    have : rk (top x) ≤ rk r := htopmin x r hr
    change rk (top x) ≤ rk (top u)
    omega

/-- **Elimination orders from tree decompositions**, with a prescribed last vertex. -/
theorem WidthLE.exists_elim {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ} (h : WidthLE G t)
    (x : V) : ∃ (H : SimpleGraph V) (f : V → ℕ), G ≤ H ∧ Elim H t f ∧ ∀ u, f u ≤ f x := by
  obtain ⟨d, hd, hx⟩ := h.exists_RD x
  obtain ⟨f, hf, hfx⟩ := RD.exists_elim _ V d x rfl hx
  exact ⟨d.sat, f, hd, hf, hfx⟩

end BTW
