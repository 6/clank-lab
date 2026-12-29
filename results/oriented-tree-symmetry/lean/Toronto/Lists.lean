import Toronto.Base
namespace Toronto.Tree
variable {V I : Type} (T : Tree V)

/-- Subdirect list constraints, ordered by pointwise inclusion of lists. -/
structure System (E : I → I → Prop) (L : I → Set V) : Prop where
  ne : ∀ i, (L i).Nonempty
  closed : ∀ i, T.Closed (L i)
  sd : ∀ {i j}, E i j → SD T.arc (L i) (L j)

variable {T} {E : I → I → Prop} {L : I → Set V}

private def Absorbs (T : Tree V) (A S : Set V) : Prop :=
  S.Nonempty ∧ S ⊆ A ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ A → T.f x y ∈ S

private theorem least_absorbs [Finite V] {A : Set V} (ne : A.Nonempty) (cl : T.Closed A) :
    ∃ S, T.Absorbs A S ∧ ∀ D, T.Absorbs A D → S ⊆ D := by
  obtain ⟨S, hs, hm⟩ := exists_minimal_of_wellFoundedLT (T.Absorbs A)
    ⟨A, ne, Set.Subset.rfl, cl⟩
  refine ⟨S, hs, fun D hd => ?_⟩
  have h : T.Absorbs A (S ∩ D) := by
    obtain ⟨x,hx⟩ := hs.1
    obtain ⟨y,hy⟩ := hd.1
    refine ⟨⟨T.f x y, hs.2.2 hx (hd.2.1 hy), ?_⟩, fun _ e => hs.2.1 e.1,
      fun _ _ e k => ⟨hs.2.2 e.1 k, hd.2.2 e.2 k⟩⟩
    rw [T.comm]
    exact hd.2.2 hy (hs.2.1 hx)
  exact Set.Subset.trans (hm h Set.inter_subset_left) Set.inter_subset_right

/-- The least absorbing subsets still support each other.
Project the arc relation restricted to one such subset. -/
private theorem minimal_strong [Finite V] (m : Minimal (T.System E) L) (i : I) : T.Strong (L i) := by
  choose S hs least using fun j => least_absorbs (m.1.ne j) (m.1.closed j)
  have sub : S ≤ L := fun j => (hs j).2.1
  have sys : T.System E S := by
    refine ⟨fun j => (hs j).1, fun j _ _ hx hy => (hs j).2.2 hx (sub j hy), ?_⟩
    intro j k e
    have sd := m.1.sd e
    constructor
    · have hot : T.Absorbs (L j) {x ∈ L j | ∃ y ∈ S k, T.arc x y} := by
        obtain ⟨y,hy⟩ := (hs k).1
        obtain ⟨x,hx,ep⟩ := sd.2 (sub k hy)
        refine ⟨⟨x,hx,y,hy,ep⟩, fun _ p => p.1, ?_⟩
        rintro u v ⟨hu,z,hz,a⟩ hv
        obtain ⟨w,hw,b⟩ := sd.1 hv
        exact ⟨m.1.closed j hu hv, _, (hs k).2.2 hz hw, T.poly a b⟩
      exact fun _ hx => (least j _ hot hx).2
    · have hot : T.Absorbs (L k) {y ∈ L k | ∃ x ∈ S j, T.arc x y} := by
        obtain ⟨x,hx⟩ := (hs j).1
        obtain ⟨y,hy,ep⟩ := sd.1 (sub j hx)
        refine ⟨⟨y,hy,x,hx,ep⟩, fun _ p => p.1, ?_⟩
        rintro u v ⟨hu,z,hz,a⟩ hv
        obtain ⟨w,hw,b⟩ := sd.2 hv
        exact ⟨m.1.closed k hu hv, _, (hs j).2.2 hz hw, T.poly a b⟩
      exact fun _ hx => (least k _ hot hx).2
  exact ⟨m.1.closed i, fun D hd hsub hmov =>
    Set.Subset.trans (m.2 sys sub i) (least i D ⟨hd,hsub,hmov⟩)⟩

private def Edge (E : I → I → Prop) (L : I → Set V) (i j : I) :=
  (L i).Nontrivial ∧ (L j).Nontrivial ∧ (E i j ∨ E j i)
private theorem Edge.rev {i j : I} (e : Edge E L i j) : Edge E L j i :=
  ⟨e.2.1,e.1,e.2.2.symm⟩

private abbrev Reach (E : I → I → Prop) (L : I → Set V) (i : I) :=
  Relation.ReflTransGen (Edge E L) i

private theorem Edge.info {i j : I} (e : Edge E L i j) (sys : T.System E L) :
    ∃ R, SD R (L i) (L j) ∧ (∀ ⦃x y⦄, R x y → (E i j ∧ T.arc x y ∨ E j i ∧ T.arc y x)) ∧
      (∀ ⦃x y u v⦄, R x y → R u v → R (T.f x u) (T.f y v)) := by
  rcases e.2.2 with p|p
  · exact ⟨T.arc, sys.sd p, fun _ _ a => .inl ⟨p,a⟩, fun _ _ _ _ a b => T.poly a b⟩
  · exact ⟨fun x y => T.arc y x, ⟨(sys.sd p).2,(sys.sd p).1⟩, fun _ _ a => .inr ⟨p,a⟩,
      fun _ _ _ _ a b => T.poly a b⟩

/-- If membership in a subset is invariant on supported pairs, minimality
forces it throughout the component. Edges to singleton lists are automatic. -/
private theorem propagate (m : Minimal (T.System E) L) (i : I) (P : I → V → Prop)
    (ne : ∃ x ∈ L i, P i x)
    (cl : T.Closed {x ∈ L i | P i x})
    (move : ∀ ⦃j k : I⦄, Reach E L i j → Edge E L j k →
      ∀ ⦃x y⦄, x ∈ L j → y ∈ L k → (E j k ∧ T.arc x y ∨ E k j ∧ T.arc y x) → (P j x ↔ P k y)) :
    ∀ ⦃j⦄, Reach E L i j → ∀ ⦃x⦄, x ∈ L j → P j x := by
  have aux : ∀ j, Reach E L i j →
      (∃ x ∈ L j, P j x) ∧ T.Closed {x ∈ L j | P j x} := by
    intro j r
    induction r with
    | refl => exact ⟨ne,cl⟩
    | @tail j k r e ih =>
      obtain ⟨R,sd,adj,poly⟩ := e.info m.1
      constructor
      · obtain ⟨x,hx,p⟩ := ih.1
        obtain ⟨y,hy,a⟩ := sd.1 hx
        exact ⟨y,hy,(move r e hx hy (adj a)).mp p⟩
      rintro y z ⟨hy,py⟩ ⟨hz,pz⟩
      obtain ⟨u,hu,a⟩ := sd.2 hy
      obtain ⟨v,hv,b⟩ := sd.2 hz
      have g := ih.2 ⟨hu,(move r e hu hy (adj a)).mpr py⟩
        ⟨hv,(move r e hv hz (adj b)).mpr pz⟩
      exact ⟨m.1.closed k hy hz,(move r e g.1 (m.1.closed k hy hz) (adj (poly a b))).mp g.2⟩
  let D (j : I) := {x ∈ L j | Reach E L i j → P j x}
  have sub : D ≤ L := fun _ _ x => x.1
  have singleton {j x} (hj : x ∈ L j) (s : ¬(L j).Nontrivial) : x ∈ D j := by
    refine ⟨hj,fun r => ?_⟩
    obtain ⟨y,hy,py⟩ := (aux j r).1
    exact (Set.not_nontrivial_iff.mp s hy hj) ▸ py
  have sys : T.System E D := by
    constructor
    · intro j
      by_cases h : Reach E L i j
      · obtain ⟨x,hx,p⟩ := (aux j h).1
        exact ⟨x,hx,fun _ => p⟩
      obtain ⟨x,hx⟩ := m.1.ne j
      exact ⟨x,hx,fun r => (h r).elim⟩
    · intro j x y hx hy
      exact ⟨m.1.closed j hx.1 hy.1,fun r => ((aux j r).2 ⟨hx.1,hx.2 r⟩ ⟨hy.1,hy.2 r⟩).2⟩
    intro j k e
    have sd := m.1.sd e
    constructor
    · intro x hx
      obtain ⟨y,hy,a⟩ := sd.1 hx.1
      by_cases sj : (L j).Nontrivial
      · by_cases sk : (L k).Nontrivial
        · have f : Edge E L k j := ⟨sk,sj,.inr e⟩
          exact ⟨y, ⟨hy,fun r => (move r f hy hx.1 (.inr ⟨e,a⟩)).mpr (hx.2 (r.tail f))⟩,a⟩
        exact ⟨y,singleton hy sk,a⟩
      by_cases rk : Reach E L i k
      · obtain ⟨z,hz,p⟩ := (aux k rk).1
        obtain ⟨v,hv,b⟩ := sd.2 hz
        exact ⟨z,⟨hz,fun _ => p⟩,(Set.not_nontrivial_iff.mp sj hv hx.1) ▸ b⟩
      exact ⟨y,⟨hy,fun r => (rk r).elim⟩,a⟩
    · intro y hy
      obtain ⟨x,hx,a⟩ := sd.2 hy.1
      by_cases sk : (L k).Nontrivial
      · by_cases sj : (L j).Nontrivial
        · have f : Edge E L j k := ⟨sj,sk,.inl e⟩
          exact ⟨x, ⟨hx,fun r => (move r f hx hy.1 (.inl ⟨e,a⟩)).mpr (hy.2 (r.tail f))⟩,a⟩
        exact ⟨x,singleton hx sj,a⟩
      by_cases rj : Reach E L i j
      · obtain ⟨z,hz,p⟩ := (aux j rj).1
        obtain ⟨v,hv,b⟩ := sd.1 hz
        exact ⟨z,⟨hz,fun _ => p⟩,(Set.not_nontrivial_iff.mp sk hv hy.1) ▸ b⟩
      exact ⟨x,⟨hx,fun r => (rj r).elim⟩,a⟩
  exact fun _ r _ hx => (m.2 sys sub _ hx).2 r

private theorem minimal_levels [Finite V] [Finite I] (m : Minimal (T.System E) L)
    (bot : ∀ (l h : ℤ) (x y : V), l < h → T.z x = l → T.z y = h →
      T.Conn l h x y → T.Closed {z | T.Conn l h x z ∧ T.z z = l})
    (active : ∃ i, (L i).Nontrivial) :
    ∃ i, ∀ j, Reach E L i j → T.Good (L j) := by
  choose s low using fun j => Set.Finite.exists_minimalFor T.z (L j)
    (Set.toFinite _) (m.1.ne j)
  let d (j : I) := T.z (s j)
  have inc : ∀ ⦃j k⦄, E j k → d k = d j + 1 := by
    intro j k e
    obtain ⟨y,hy,a⟩ := (m.1.sd e).1 (low j).1
    obtain ⟨x,hx,b⟩ := (m.1.sd e).2 (low k).1
    have h₁ := (low j).le hx
    have h₂ := (low k).le hy
    have := T.rise a
    have := T.rise b
    unfold d
    omega
  obtain ⟨i,hmin⟩ := Set.Finite.exists_minimalFor d {j | (L j).Nontrivial}
    (Set.toFinite _) active
  have many : ∀ j, Reach E L i j → (L j).Nontrivial := by
    intro j r
    cases r with
    | refl => exact hmin.1
    | tail _ e => exact e.2.1
  obtain ⟨t,hmax⟩ := Set.Finite.exists_maximalFor d {j | Reach E L i j}
    (Set.toFinite _) ⟨i,.refl⟩
  have band : ∀ j, Reach E L i j → d i ≤ d j ∧ d j ≤ d t :=
    fun j r => ⟨hmin.le (many j r), (le_total (d j) (d t)).elim id (hmax.2 r)⟩
  let P (j : I) (x : V) := T.Conn (d i) (d t) (s i) x ∧ T.z x = d j
  have pin : P i (s i) := ⟨.refl (band i .refl),rfl⟩
  have move : ∀ ⦃j k⦄, Reach E L i j → Edge E L j k →
      ∀ ⦃x y⦄, (E j k ∧ T.arc x y ∨ E k j ∧ T.arc y x) → (P j x ↔ P k y) := by
    intro j k r e x y a
    have adj : T.Adj x y := a.imp And.right And.right
    have eq : T.z x = d j ↔ T.z y = d k := by
      rcases a with ⟨g,u⟩|⟨g,u⟩
      · have := inc g
        have := T.rise u
        omega
      have := inc g
      have := T.rise u
      omega
    constructor
    · rintro ⟨p,hx⟩
      have hy := eq.mp hx
      exact ⟨p.step adj (by unfold InBand; rw [hy]; exact band k (r.tail e)),hy⟩
    · rintro ⟨p,hy⟩
      have hx := eq.mpr hy
      exact ⟨p.step adj.symm (by unfold InBand; rw [hx]; exact band j r),hx⟩
  have path : ∀ j, Reach E L i j → ∃ x ∈ L j, P j x := by
    intro j r
    induction r with
    | refl => exact ⟨s i,(low i).1,pin⟩
    | @tail j k r e ih =>
      obtain ⟨R,sd,adj,_⟩ := e.info m.1
      obtain ⟨x,hx,p⟩ := ih
      obtain ⟨y,hy,a⟩ := sd.1 hx
      exact ⟨y,hy,(move r e (adj a)).mp p⟩
  have cl : T.Closed {x ∈ L i | P i x} := by
    intro x y hx hy
    refine ⟨m.1.closed i hx.1 hy.1,?_⟩
    by_cases lt : d i < d t
    · obtain ⟨z,_,p,hz⟩ := path t hmax.1
      exact bot _ _ _ _ lt rfl hz p hx.2 hy.2
    have uniq : ∀ {v}, T.Conn (d i) (d t) (s i) v → v = s i := by
      intro v q
      cases q with
      | refl => rfl
      | step p e hb =>
        obtain ⟨_,_⟩ := p.right
        obtain ⟨_,_⟩ := hb
        rcases e with a|a <;> have := T.rise a <;> omega
    rw [uniq hx.2.1,uniq hy.2.1,T.idem]
    exact pin
  have allP := propagate m i P (path i .refl) cl (fun _ _ r e _ _ _ _ a => move r e a)
  exact ⟨i,fun j r => ⟨minimal_strong m j, many j r, d j, fun _ hx => (allP r hx).2⟩⟩

/-- A family of subdirect nonempty closed lists has a simultaneous choice. -/
theorem solve [Finite V] [Finite I] (T : Tree V)
    (ret : ∀ A, T.Good A → ∃ S : Set V, S.Nonempty ∧ S ⊂ A ∧ T.Closed S ∧
      ∀ ⦃x y⦄, x ∈ S → T.Run A x A y → y ∈ S)
    (bot : ∀ (l h : ℤ) (x y : V), l < h → T.z x = l → T.z y = h →
      T.Conn l h x y → T.Closed {z | T.Conn l h x z ∧ T.z z = l})
    (sys : T.System E L) :
    ∃ s : I → V, (∀ i, s i ∈ L i) ∧ ∀ ⦃i j⦄, E i j → T.arc (s i) (s j) := by
  obtain ⟨A,sub,m⟩ := exists_minimal_le_of_wellFoundedLT (T.System E) L sys
  have small : ∀ i, (A i).Subsingleton := by
    intro a
    rw [← Set.not_nontrivial_iff]
    intro ha
    obtain ⟨i,g⟩ := minimal_levels m bot ⟨a,ha⟩
    obtain ⟨S,⟨x,hx⟩,ss,cl,inv⟩ := ret _ (g i .refl)
    let P (j : I) (z : V) := ∃ y ∈ S, T.Run (A i) y (A j) z
    have seed : ∀ z ∈ S, P i z := fun z hz => ⟨z,hz,.refl (g i .refl) (ss.1 hz)⟩
    have back : ∀ z, P i z → z ∈ S := by
      rintro z ⟨_,hw,p⟩
      exact inv hw p
    have c : T.Closed {v ∈ A i | P i v} := by
      intro u v hu hv
      exact ⟨m.1.closed i hu.1 hv.1,seed _ (cl (back _ hu.2) (back _ hv.2))⟩
    have lift : ∀ ⦃j k⦄, Reach E A i j → Edge E A j k →
        ∀ ⦃u v⦄, v ∈ A k → T.Adj u v → P j u → P k v := by
      rintro j k r e u v hv adj ⟨y,hy,p⟩
      obtain ⟨R,sd,dir,_⟩ := e.info m.1
      refine ⟨y,hy,p.step (g k (r.tail e)) ?_ hv adj⟩
      constructor
      · intro w hw
        obtain ⟨z,hz,b⟩ := sd.1 hw
        exact ⟨z,hz,(dir b).imp And.right And.right⟩
      intro z hz
      obtain ⟨w,hw,b⟩ := sd.2 hz
      exact ⟨w,hw,(dir b).imp And.right And.right⟩
    apply ss.2
    have pass := propagate m i P ⟨x,ss.1 hx,seed _ hx⟩ c (by
      intro j k r e u v hu hv b
      have adj : T.Adj u v := b.imp And.right And.right
      exact ⟨lift r e hv adj,lift (r.tail e) e.rev hu adj.symm⟩)
    exact fun z hz => back z (pass .refl hz)
  choose s hs using m.1.ne
  refine ⟨s,fun i => sub i (hs i),?_⟩
  intro i j e
  obtain ⟨y,hy,a⟩ := (m.1.sd e).1 (hs i)
  exact (small j hy (hs j)) ▸ a

/-- Intersection of all closed supersets. -/
private def hull (T : Tree V) (A : Set V) : Set V :=
  {x | ∀ D, A ⊆ D → T.Closed D → x ∈ D}

private theorem in_hull (T : Tree V) {A : Set V} : A ⊆ T.hull A :=
  fun _ hx _ hd _ => hd hx

private theorem closed_hull (T : Tree V) (A : Set V) : T.Closed (T.hull A) :=
  fun _ _ hx hy D hd cl => cl (hx D hd cl) (hy D hd cl)

private theorem sd_hull {A B : Set V} (sd : SD T.arc A B) :
    SD T.arc (T.hull A) (T.hull B) := by
  constructor
  · intro x hx
    apply hx {v | ∃ u ∈ T.hull B, T.arc v u}
    · intro y hy
      obtain ⟨u,hu,a⟩ := sd.1 hy
      exact ⟨u,T.in_hull hu,a⟩
    rintro y z ⟨u,hu,a⟩ ⟨v,hv,b⟩
    exact ⟨_,T.closed_hull B hu hv,T.poly a b⟩
  intro y hy
  apply hy {v | ∃ u ∈ T.hull A, T.arc u v}
  · intro x hx
    obtain ⟨u,hu,a⟩ := sd.2 hx
    exact ⟨u,T.in_hull hu,a⟩
  rintro v w ⟨x,hx,a⟩ ⟨z,hz,b⟩
  exact ⟨_,T.closed_hull A hx hz,T.poly a b⟩

end Toronto.Tree

namespace Toronto

variable {V : Type}

def BinaryPolymorphism (arc : V → V → Prop) (f : V → V → V) :=
  ∀ ⦃a b c d⦄, arc a b → arc c d → arc (f a c) (f b d)

def Polymorphism (arc : V → V → Prop) {n : ℕ} (p : (Fin n → V) → V) :=
  ∀ x y, (∀ i, arc (x i) (y i)) → arc (p x) (p y)

def IdempotentOp {n : ℕ} (p : (Fin n → V) → V) := ∀ v, p (fun _ => v) = v

def TotallySymmetric {n : ℕ} (p : (Fin n → V) → V) :=
  ∀ x y, Set.range x = Set.range y → p x = p y

abbrev Supports (V : Type) := {S : Set V // S.Nonempty}

def support {n : ℕ} (h : 0 < n) (x : Fin n → V) : Supports V :=
  ⟨Set.range x, x ⟨0,h⟩, ⟨0,h⟩, rfl⟩

private noncomputable def height (arc : V → V → Prop) {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) : ℤ := by
  classical
  exact match p with
    | .nil => 0
    | .cons (u := a) (v := b) _ q => (if arc a b then 1 else -1) + height arc q

private theorem height_concat (arc : V → V → Prop) {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (e : G.Adj v w) :
    height arc (p.concat e) = height arc p + (by classical exact if arc v w then (1:ℤ) else -1) := by
  classical
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil,height]
  | cons a p ih => rw [SimpleGraph.Walk.concat_cons,height,height,ih,add_assoc]

/-- The unique paths from a root give an integer grading, irrespective of the
direction chosen on each edge. -/
theorem levels (G : SimpleGraph V) (tree : G.IsTree) (arc : V → V → Prop)
    (orient : ∀ x y, G.Adj x y ↔ arc x y ∨ arc y x)
    (asym : ∀ x y, arc x y → ¬ arc y x) :
    ∃ z : V → ℤ, ∀ ⦃x y⦄, arc x y → z y = z x + 1 := by
  classical
  obtain ⟨r⟩ := tree.connected.nonempty
  choose p hp using fun v => (tree.existsUnique_path r v).exists
  refine ⟨fun v => height arc (p v), ?_⟩
  intro x y a
  change height arc (p y) = height arc (p x) + 1
  have e := (orient x y).mpr (.inl a)
  by_cases hx : x ∈ (p y).support
  · rw [tree.isAcyclic.path_concat (hp x) (hp y) e hx,height_concat,ite_eq_left a]
  have hy := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) e hx
  rw [tree.isAcyclic.path_concat (hp y) (hp x) e.symm hy,height_concat,ite_eq_right (asym x y a)]
  omega

theorem main_of_return [Finite V] (G : SimpleGraph V) (tree : G.IsTree)
    (arc : V → V → Prop) (orient : ∀ x y, G.Adj x y ↔ arc x y ∨ arc y x)
    (asym : ∀ x y, arc x y → ¬ arc y x)
    (f : V → V → V) (comm : ∀ x y, f x y = f y x) (idem : ∀ x, f x x = x)
    (poly : BinaryPolymorphism arc f)
    (ret : ∀ (T : Tree V) A, T.Good A → ∃ S : Set V, S.Nonempty ∧ S ⊂ A ∧ T.Closed S ∧
      ∀ ⦃x y⦄, x ∈ S → T.Run A x A y → y ∈ S)
    (bot : ∀ (T : Tree V) (l h : ℤ) (x y : V), l < h → T.z x = l → T.z y = h →
      T.Conn l h x y → T.Closed {z | T.Conn l h x z ∧ T.z z = l}) :
    ∃ g : Supports V → V, (∀ x, g ⟨{x},Set.singleton_nonempty x⟩ = x) ∧
      ∀ n : ℕ, ∀ hn : 0 < n, Polymorphism arc (fun x => g (support hn x)) ∧
        IdempotentOp (fun x => g (support hn x)) ∧ TotallySymmetric (fun x => g (support hn x)) := by
  obtain ⟨z,rise⟩ := levels G tree arc orient asym
  let T : Tree V := {
    arc := arc
    z := z
    rise := fun e => rise e
    tree := by
      intro H adj
      have : H = G := SimpleGraph.ext (by
        funext x y
        exact propext ((adj x y).trans (orient x y).symm))
      exact this.symm ▸ tree
    f := f
    comm := comm
    idem := idem
    poly := fun a b => poly a b }
  let E (A B : Supports V) := Tree.SD T.arc A.val B.val
  let L (A : Supports V) := T.hull A.val
  have sys : T.System E L := ⟨fun A => A.property.mono T.in_hull,
    fun _ => T.closed_hull _,fun a => Tree.sd_hull a⟩
  obtain ⟨g,hg,hom⟩ := T.solve (ret T) (bot T) sys
  have fix : ∀ x, g ⟨{x},Set.singleton_nonempty x⟩ = x := by
    intro x
    apply (hg ⟨{x},Set.singleton_nonempty x⟩) {x} Set.Subset.rfl
    intro u v hu hv
    rw [Set.mem_singleton_iff] at hu hv ⊢
    rw [hu,hv,T.idem]
  refine ⟨g,fix,fun n hn => ⟨?_,?_,?_⟩⟩
  · intro x y a
    apply hom
    constructor
    · rintro _ ⟨i,rfl⟩
      exact ⟨y i,⟨i,rfl⟩,a i⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,⟨i,rfl⟩,a i⟩
  · intro v
    refine Eq.trans (congrArg g (Subtype.ext ?_)) (fix v)
    ext u
    constructor
    · rintro ⟨i,rfl⟩
      rfl
    intro hu
    exact ⟨⟨0,hn⟩,(Set.mem_singleton_iff.mp hu).symm⟩
  exact fun x y e => congrArg g (Subtype.ext e)

end Toronto
