import BoundedTreewidth.Order

/-!
# The class of graphs of tree-width at most `t`
-/

namespace BTW

/-- The tree given by a parent map. -/
theorem parent_tree {ι : Type} [Finite ι] (par : ι → ι) (rk : ι → ℕ) (r : ι)
    (h : ∀ k, k ≠ r → rk (par k) < rk k) :
    (SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b).IsTree := by
  classical
  set T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b with hTdef
  have hadj : ∀ k, k ≠ r → T.Adj k (par k) := fun k hk => by
    rw [hTdef, SimpleGraph.fromRel_adj]
    exact ⟨fun he => by have := h k hk; rw [← he] at this; omega, .inl ⟨hk, rfl⟩⟩
  have hr : ∀ (n : ℕ) (k : ι), rk k = n → T.Reachable k r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      by_cases hkr : k = r
      · rw [hkr]
      · exact (hadj k hkr).reachable.trans (ih _ (hk ▸ h k hkr) _ rfl)
  have hconn : T.Connected :=
    { preconnected := fun a b => (hr _ a rfl).trans (hr _ b rfl).symm
      nonempty := ⟨r⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hsub : T.edgeSet ⊆ (fun k => s(k, par k)) '' {k | k ≠ r} := by
    intro e
    induction e with
    | _ a b =>
      intro hab
      rw [SimpleGraph.mem_edgeSet, hTdef, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, h1, by simp only [h2]⟩
      · exact ⟨b, h1, by simp only [h2]; exact Sym2.eq_swap⟩
  have h1 : T.edgeSet.ncard ≤ {k : ι | k ≠ r}.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h2 : {k : ι | k ≠ r}.ncard + 1 = Nat.card ι := by
    have := Set.ncard_add_ncard_compl {k : ι | k ≠ r}
    have h3 : {k : ι | k ≠ r}ᶜ = {r} := by ext; simp
    rwa [h3, Set.ncard_singleton] at this
  change T.edgeSet.ncard + 1 ≤ _
  omega

/-- A tree decomposition indexed by any finite type gives one indexed by `Fin n`. -/
theorem widthLE_of_tree {V ι : Type} [Finite ι] {G : SimpleGraph V} {t : ℕ} (T : SimpleGraph ι)
    (bag : ι → Finset V) (hT : T.IsTree) (hcov : ∀ v, ∃ i, v ∈ bag i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (hconn : ∀ v, (T.induce {i | v ∈ bag i}).Preconnected) (hcard : ∀ i, (bag i).card ≤ t + 1) :
    WidthLE G t := by
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let T' : SimpleGraph (Fin (Nat.card ι)) := T.comap e.symm
  let φ : T' ≃g T := SimpleGraph.Iso.comap e.symm T
  refine ⟨Nat.card ι, T', fun i => bag (e.symm i), φ.isTree_iff.2 hT, fun v => ?_, fun u v h => ?_,
    fun v => ?_, fun i => hcard _⟩
  · obtain ⟨i, hi⟩ := hcov v
    exact ⟨e i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := hedge u v h
    exact ⟨e i, by simpa using hi⟩
  · let ψ : (T.induce {i | v ∈ bag i}) →g (T'.induce {i | v ∈ bag (e.symm i)}) :=
      ⟨fun i => ⟨e i.1, by have h : v ∈ bag i.1 := i.2; simpa using h⟩, fun {a b} h => by
        change T.Adj (e.symm (e a.1)) (e.symm (e b.1))
        simpa using h⟩
    intro a b
    have := (hconn v ⟨e.symm a.1, a.2⟩ ⟨e.symm b.1, b.2⟩).map ψ
    have h1 : ∀ c : {i | v ∈ bag (e.symm i)}, ψ ⟨e.symm c.1, c.2⟩ = c := fun c =>
      Subtype.ext (e.apply_symm_apply c.1)
    rwa [h1, h1] at this

theorem widthLE_of_isEmpty {V : Type} [IsEmpty V] (G : SimpleGraph V) (t : ℕ) : WidthLE G t := by
  refine widthLE_of_tree (ι := Unit) ⊥ (fun _ => ∅) ?_ (fun v => isEmptyElim v)
    (fun v => isEmptyElim v) (fun v => isEmptyElim v) (fun _ => by simp)
  have := parent_tree (ι := Unit) id (fun _ => 0) () (fun k hk => (hk rfl).elim)
  convert this
  ext a b
  simp

theorem WidthLE.of_embed {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (f : V ↪ W) (h : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) (hH : WidthLE H t) : WidthLE G t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨n, T, bag, hT, hcov, hedge, hconn, hcard⟩ := hH
  have hmem : ∀ v i, v ∈ Finset.univ.filter (fun v => f v ∈ bag i) ↔ f v ∈ bag i := by simp
  refine ⟨n, T, fun i => Finset.univ.filter fun v => f v ∈ bag i, hT, fun v => ?_, fun u v huv => ?_,
    fun v => ?_, fun i => ?_⟩
  · simpa using hcov (f v)
  · simpa using hedge _ _ (h u v huv)
  · have : {i | v ∈ Finset.univ.filter fun v => f v ∈ bag i} = {i | f v ∈ bag i} := by
      ext i; exact hmem v i
    rw [this]
    exact hconn (f v)
  · refine le_trans ?_ (hcard i)
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) f.injective.injOn
    simpa using hv

/-! ### Elimination orders and their trees -/

namespace Elim
variable {V : Type} [Finite V] {H : SimpleGraph V} {t : ℕ} {f : V → ℕ}

/-- The later neighbours of `v`. -/
def later (H : SimpleGraph V) (f : V → ℕ) (v : V) : Set V := {a | H.Adj v a ∧ f v < f a}

/-- Every elimination order has a last vertex `r` and a parent map: the parent of `v` is its first
later neighbour, or `r` if there is none. -/
theorem exists_par [Nonempty V] (h : Elim H t f) : ∃ (r : V) (par : V → V), (∀ v, f v ≤ f r) ∧
    (∀ v, v ≠ r → f v < f (par v)) ∧
    ∀ v w, w ∈ later H f v → w = par v ∨ w ∈ later H f (par v) := by
  classical
  obtain ⟨r, hr⟩ := Finite.exists_max f
  have key : ∀ v, ∃ p, (v ≠ r → f v < f p) ∧
      ∀ w, w ∈ later H f v → w = p ∨ w ∈ later H f p := by
    intro v
    by_cases hv : (later H f v).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image (later H f v) f (Set.toFinite _) hv
      refine ⟨p, fun _ => hp.2, fun w hw => ?_⟩
      by_cases hwp : w = p
      · exact .inl hwp
      · refine .inr ⟨h.clique v p w hp.1 hw.1 hp.2 hw.2 (Ne.symm hwp), ?_⟩
        exact lt_of_le_of_ne (hmin w hw) fun he => hwp (h.inj he).symm
    · refine ⟨r, fun hvr => lt_of_le_of_ne (hr v) fun he => hvr (h.inj he), fun w hw => ?_⟩
      exact (hv ⟨w, hw⟩).elim
  choose par h1 h2 using key
  exact ⟨r, par, hr, h1, h2⟩

/-- The bag of `v`: `v` and its later neighbours. -/
noncomputable def bag (H : SimpleGraph V) (f : V → ℕ) (v : V) : Finset V := by
  classical exact insert v (Set.toFinite (later H f v)).toFinset

theorem mem_bag {v w : V} : w ∈ bag H f v ↔ w = v ∨ w ∈ later H f v := by
  classical simp [bag]

theorem card_bag (h : Elim H t f) (v : V) : (bag H f v).card ≤ t + 1 := by
  classical
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  rw [← Set.ncard_eq_toFinset_card]
  exact h.card v

theorem bag_clique (h : Elim H t f) {v a b : V} (ha : a ∈ bag H f v) (hb : b ∈ bag H f v)
    (hab : a ≠ b) : H.Adj a b := by
  rw [mem_bag] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hb.1
  · exact ha.1.symm
  · exact h.clique v a b ha.1 hb.1 ha.2 hb.2 hab

/-- **Tree decompositions from elimination orders.** -/
theorem widthLE (h : Elim H t f) : WidthLE H t := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact widthLE_of_isEmpty H t
  obtain ⟨r, par, hr, hpar, hlater⟩ := h.exists_par
  have hrk : ∀ k, k ≠ r → f r - f (par k) < f r - f k := fun k hk => by
    have := hpar k hk
    have := hr (par k)
    omega
  have hT := parent_tree par (fun k => f r - f k) r hrk
  refine widthLE_of_tree _ (bag H f) hT (fun v => ⟨v, mem_bag.2 (.inl rfl)⟩) ?_ ?_ h.card_bag
  · intro u v huv
    rcases lt_or_gt_of_ne (h.inj.ne (H.ne_of_adj huv)) with hlt | hlt
    · exact ⟨u, mem_bag.2 (.inl rfl), mem_bag.2 (.inr ⟨huv, hlt⟩)⟩
    · exact ⟨v, mem_bag.2 (.inr ⟨huv.symm, hlt⟩), mem_bag.2 (.inl rfl)⟩
  · intro w
    set T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b with hTdef
    have hw : w ∈ {i | w ∈ bag H f i} := mem_bag.2 (.inl rfl)
    have key : ∀ (n : ℕ) (i : {i | w ∈ bag H f i}), f r - f i = n →
        (T.induce {i | w ∈ bag H f i}).Reachable i ⟨w, hw⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro ⟨i, hi⟩ hn
        rcases mem_bag.1 hi with rfl | hl
        · exact .refl _
        · have hir : i ≠ r := by
            rintro rfl
            exact absurd hl.2 (not_lt.2 (hr w))
          have hp : w ∈ bag H f (par i) := mem_bag.2 (hlater i w hl)
          have hadj : (T.induce {i | w ∈ bag H f i}).Adj ⟨i, hi⟩ ⟨par i, hp⟩ := by
            change T.Adj i (par i)
            rw [hTdef, SimpleGraph.fromRel_adj]
            exact ⟨fun he => by have := hpar i hir; rw [← he] at this; omega, .inl ⟨hir, rfl⟩⟩
          exact hadj.reachable.trans (ih _ (hn ▸ hrk i hir) ⟨par i, hp⟩ rfl)
    exact fun a b => (key _ a rfl).trans (key _ b rfl).symm

end Elim

/-! ### Attaching graphs at vertices -/

theorem elim_attach {A : Type} [Finite A] {J : SimpleGraph A} {s : A → ℕ}
    {c : ∀ a, SimpleGraph (Fin (s a + 1))} {t : ℕ} {f : A → ℕ} {g : ∀ a, Fin (s a + 1) → ℕ}
    (hJ : Elim J t f) (hc : ∀ a, Elim (c a) t (g a)) (hg : ∀ a i, g a i ≤ g a 0) :
    ∃ k, Elim (attach J s c) t k := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨K, hK⟩ : ∃ K, ∀ a, f a < K :=
    ⟨Finset.univ.sup f + 1, fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  let p : (Σ a, Fin (s a + 1)) → ℕ := fun x => g x.1 x.2 * K + f x.1
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, p x < M :=
    ⟨Finset.univ.sup p + 1, fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  let k : (Σ a, Fin (s a + 1)) → ℕ := fun x => if x.2 = 0 then M + f x.1 else p x
  have k0 : ∀ a, k ⟨a, 0⟩ = M + f a := fun a => by simp [k]
  have k1 : ∀ a i, i ≠ 0 → k ⟨a, i⟩ = g a i * K + f a := fun a i hi => by simp [k, hi, p]
  have k1' : ∀ a i, i ≠ 0 → k ⟨a, i⟩ < M := fun a i hi => by
    rw [k1 a i hi]; exact hM ⟨a, i⟩
  -- inside a fibre, `k` is ordered as `g`
  have hfib : ∀ a i j, k ⟨a, i⟩ < k ⟨a, j⟩ → i ≠ 0 → g a i < g a j := by
    intro a i j h hi
    by_cases hj : j = 0
    · subst hj
      exact lt_of_le_of_ne (hg a i) fun he => hi ((hc a).inj he)
    · rw [k1 a i hi, k1 a j hj] at h
      by_contra hcon
      have := Nat.mul_le_mul_right K (not_lt.1 hcon)
      omega
  -- later neighbours of a pendant vertex, and of a vertex of `J`
  have hpend : ∀ a i y, i ≠ 0 → (attach J s c).Adj ⟨a, i⟩ y → k ⟨a, i⟩ < k y →
      ∃ j, y = ⟨a, j⟩ ∧ (c a).Adj i j ∧ g a i < g a j := by
    intro a i y hi h hlt
    generalize hx : (⟨a, i⟩ : Σ a, Fin (s a + 1)) = x at h
    change AttachAdj J s c x y at h
    cases h with
    | color h => cases hx; exact ⟨_, rfl, h, hfib _ _ _ hlt hi⟩
    | base h => cases hx; exact (hi rfl).elim
  have hbase : ∀ a y, (attach J s c).Adj ⟨a, 0⟩ y → k ⟨a, 0⟩ < k y →
      ∃ b, y = ⟨b, 0⟩ ∧ J.Adj a b ∧ f a < f b := by
    intro a y h hlt
    generalize hx : (⟨a, 0⟩ : Σ a, Fin (s a + 1)) = x at h
    change AttachAdj J s c x y at h
    cases h with
    | @color _ i j h =>
      cases hx
      by_cases hj : j = 0
      · subst hj; exact ((c _).loopless.irrefl _ h).elim
      · have := k1' _ _ hj
        rw [k0] at hlt
        omega
    | @base _ b h =>
      cases hx
      rw [k0, k0] at hlt
      exact ⟨b, rfl, h, by omega⟩
  refine ⟨k, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj
      rw [k0, k0] at h
      have : a = b := hJ.inj (by omega)
      subst this; rfl
    · subst hi
      have := k1' b j hj
      rw [k0] at h; omega
    · subst hj
      have := k1' a i hi
      rw [k0] at h; omega
    · rw [k1 a i hi, k1 b j hj] at h
      have h1 : f a = f b := by
        have := congrArg (· % K) h
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (hK a), Nat.mod_eq_of_lt (hK b)] using this
      have hab : a = b := hJ.inj h1
      subst hab
      have hKpos : 0 < K := (Nat.zero_le _).trans_lt (hK a)
      have h2 : g a i = g a j := Nat.eq_of_mul_eq_mul_right hKpos (by omega)
      rw [(hc a).inj h2]
  · rintro ⟨a, i⟩ y z hy hz hly hlz hyz
    by_cases hi : i = 0
    · subst hi
      obtain ⟨b, rfl, h1, h2⟩ := hbase a y hy hly
      obtain ⟨b', rfl, h1', h2'⟩ := hbase a z hz hlz
      exact .base (hJ.clique a b b' h1 h1' h2 h2' fun h => hyz (by rw [h]))
    · obtain ⟨j, rfl, h1, h2⟩ := hpend a i y hi hy hly
      obtain ⟨j', rfl, h1', h2'⟩ := hpend a i z hi hz hlz
      exact .color ((hc a).clique i j j' h1 h1' h2 h2' fun h => hyz (by rw [h]))
  · rintro ⟨a, i⟩
    by_cases hi : i = 0
    · subst hi
      have hsub : {y | (attach J s c).Adj ⟨a, 0⟩ y ∧ k ⟨a, 0⟩ < k y} ⊆
          (fun b => (⟨b, 0⟩ : Σ a, Fin (s a + 1))) '' {b | J.Adj a b ∧ f a < f b} := by
        rintro y ⟨h1, h2⟩
        obtain ⟨b, rfl, h3⟩ := hbase a y h1 h2
        exact ⟨b, h3, rfl⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans (hJ.card a))
    · have hsub : {y | (attach J s c).Adj ⟨a, i⟩ y ∧ k ⟨a, i⟩ < k y} ⊆
          (fun j => (⟨a, j⟩ : Σ a, Fin (s a + 1))) '' {j | (c a).Adj i j ∧ g a i < g a j} := by
        rintro y ⟨h1, h2⟩
        obtain ⟨j, rfl, h3⟩ := hpend a i y hi h1 h2
        exact ⟨j, h3, rfl⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans ((hc a).card i))

theorem WidthLE.attach {A : Type} [Finite A] {J : SimpleGraph A} {s : A → ℕ}
    {c : ∀ a, SimpleGraph (Fin (s a + 1))} {t : ℕ} (hJ : WidthLE J t)
    (hc : ∀ a, WidthLE (c a) t) : WidthLE (attach J s c) t := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨x⟩⟩
  · exact widthLE_of_isEmpty _ t
  obtain ⟨H, f, hle, hf, -⟩ := hJ.exists_elim x
  choose H' g hle' hg hmax using fun a => (hc a).exists_elim 0
  obtain ⟨k, hk⟩ := elim_attach hf hg hmax
  refine hk.widthLE.of_embed (Function.Embedding.refl _) ?_
  intro a b hab
  change AttachAdj J s c a b at hab
  cases hab with
  | color h => exact .color (hle' _ h)
  | base h => exact .base (hle h)

/-- Graphs of tree-width at most `t`. -/
def widthClass (t : ℕ) : GClass where
  mem G := WidthLE G t
  of_embed f h hH := hH.of_embed f h
  attach_mem _ _ _ hJ hc := hJ.attach hc

end BTW
