-- The edges of a state and their mates.
import SubcubicPacking.Compare

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical

/-- `mP u s t`: the `P`-vertex owned by `u` is adjacent to the `E`-vertex between `s` and `t`.
`mE s t a b`: the two `E`-vertices are adjacent. -/
structure Mates (W : World) where
  /-- The number of `E`-vertices. -/
  m : ℕ
  all : ∃ l : List (Sym2 W.S), l.length = m ∧ ∀ s t, W.r true s t → s(s,t) ∈ l
  mP : W.S → W.S → W.S → Prop
  symP : ∀ u s t, mP u s t → mP u t s
  edge : ∀ u s t, mP u s t → W.r true s t
  ex : ∀ u, W.ty u = T ∨ W.ty u = L → ∃ s t, mP u s t
  src : ∀ u s t, mP u s t → W.ty u = T ∨ W.ty u = L
  one : ∀ u v s t, mP u s t → mP v s t → u = v
  uniq : ∀ u s t a b, mP u s t → mP u a b → (a = s ∧ b = t) ∨ (a = t ∧ b = s)
  side : ∀ u s t, mP u s t → s ≠ u ∧ ¬ W.r false u s ∧ (W.ty s = B → W.ty t = F) ∧
    (W.ty s = T ∨ W.ty s = X → (W.ty t).isP = false → W.ty t = F) ∧
    (W.ty u = T → W.ty s = X → ∃ v, W.ty v = X ∧ W.r false s v ∧ W.r false u v)
  both : ∀ u s t, mP u s t → (W.ty s).isP = true → (W.ty t).isP = true → ¬ (W.ty s = L ∧ W.ty t = L) →
    W.r false s t ∧ W.ty s ≠ T ∧ W.ty t ≠ T
  cap : ∀ s, W.ty s = T ∨ W.ty s = X → ∀ l : List W.S, l.Nodup → (∀ t ∈ l, ∃ u, mP u s t) →
    ∃ l' : List W.S, l'.Nodup ∧ l.length ≤ l'.length ∧ ∀ v ∈ l', W.ty v = X ∧ W.r false s v
  mE : W.S → W.S → W.S → W.S → Prop
  symE : ∀ s t a b, mE s t a b → mE a b s t ∧ mE t s a b ∧ mE s t b a
  exE : ∀ s t, W.r true s t → (∀ u, ¬ mP u s t) →
    ∃ a b, mE s t a b ∧ W.r true a b ∧ (∀ u, ¬ mP u a b) ∧ s ≠ a ∧ s ≠ b ∧ t ≠ a ∧ t ≠ b
  uniqE : ∀ s t a b c d, mE s t a b → mE s t c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)
  notE : ∀ s t a b, mE s t a b → ∀ u, ¬ mP u s t

variable {W : World} {M : Mates W}

/-- The state records actual edges, and knows everything about the mates of its edges. -/
structure Good (M : Mates W) (s : St) (φ : ℕ → W.S) : Prop where
  emb : Emb W s φ
  full : Done W s φ false s.len
  named : ∀ t, t.isP = true → Named W s φ t
  tmS : ∀ x ∈ s.tm, x.1 < s.len ∧ x.2 ∈ s.es ∧ M.mP (φ x.1) (φ x.2.1) (φ x.2.2)
  tmC : ∀ e ∈ s.es, ∀ u, M.mP u (φ e.1) (φ e.2) → ∃ x ∈ s.tm, x.2 = e ∧ φ x.1 = u
  tmN : (s.tm.map Prod.snd).Nodup
  emS : ∀ x ∈ s.em, x.1 ∈ s.es ∧ x.2 ∈ s.es ∧ M.mE (φ x.1.1) (φ x.1.2) (φ x.2.1) (φ x.2.2)
  emC : ∀ e ∈ s.es, ∀ f ∈ s.es, M.mE (φ e.1) (φ e.2) (φ f.1) (φ f.2) → (e,f) ∈ s.em ∨ (f,e) ∈ s.em

/-- Recorded pairs with the same two sites are equal. -/
theorem Emb.same {s : St} {φ : ℕ → W.S} (E : Emb W s φ) {e f : ℕ × ℕ} (he : e ∈ s.es) (hf : f ∈ s.es)
    (h : (φ f.1 = φ e.1 ∧ φ f.2 = φ e.2) ∨ (φ f.1 = φ e.2 ∧ φ f.2 = φ e.1)) : f = e := by
  have a := E.rel true e he; have b := E.rel true f hf
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Prod.ext (E.inj _ (by omega) _ (by omega) h1) (E.inj _ (by omega) _ (by omega) h2)
  · have := E.inj _ (by omega) _ (by omega) h1
    have := E.inj _ (by omega) _ (by omega) h2
    omega

variable {s : St} {φ : ℕ → W.S}

theorem Good.has (P : Good M s φ) {i j : ℕ} (hi : i < s.len) (hj : j < s.len) :
    St.has s.pa i j = true ↔ W.r false (φ i) (φ j) := by
  constructor
  · exact fun h => (P.emb.has (b := false) h).2.2
  · intro h
    obtain ⟨k,hk,e,hh⟩ := P.full i hi hi _ h
    exact P.emb.inj k hk j hj e ▸ hh

theorem Good.common (P : Good M s φ) {i j : ℕ} (hi : i < s.len) (hj : j < s.len)
    (h : ∃ v, W.ty v = X ∧ W.r false (φ i) v ∧ W.r false (φ j) v) : s.common i j = true := by
  obtain ⟨v,vx,iv,jv⟩ := h
  obtain ⟨k,hk,rfl,hh⟩ := P.full i hi hi v iv
  unfold St.common
  rw [List.any_eq_true]
  refine ⟨k,(mem_nbrs _ _ _).mpr hh,?_⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,(P.has hj hk).mpr jv⟩
  unfold St.isX
  rw [beq_iff_eq,← P.emb.ty k hk,vx]

theorem Good.side (P : Good M s φ) {u i j : ℕ} (hu : u < s.len) (hi : i < s.len) (hj : j < s.len)
    (m : M.mP (φ u) (φ i) (φ j)) : s.sideOK u i j = true := by
  obtain ⟨a,b,c,d,e⟩ := M.side _ _ _ m
  have com := fun (h : W.ty (φ u) = T ∧ W.ty (φ i) = X) => P.common hi hu (e h.1 h.2)
  rw [P.emb.ty i hi,P.emb.ty j hj] at c d
  rw [P.emb.ty i hi,P.emb.ty u hu] at com
  have ne : Nat.beq i u = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact fun h => a (congrArg φ h)
  have nh : St.has s.pa u i = false := by
    rw [← Bool.not_eq_true]; exact fun h => b ((P.has hu hi).mp h)
  unfold St.sideOK
  rw [adj_eq,St.mid_eq,St.typ_eq,St.typ_eq,St.typ_eq,ne,nh]
  revert c d com
  generalize s.t i = x
  generalize s.t j = y
  generalize s.t u = z
  generalize s.common i u = w
  intro c d com
  cases x <;> cases y <;> simp_all [Ty.isP,Ty.isT,Ty.isX,Ty.isB,Ty.isF] <;> cases z <;> simp_all

theorem Good.mate (P : Good M s φ) {u : ℕ} {e : ℕ × ℕ} (hu : u < s.len) (h1 : e.1 < s.len) (h2 : e.2 < s.len)
    (m : M.mP (φ u) (φ e.1) (φ e.2)) : s.mateOK u e = true := by
  unfold St.mateOK
  rw [P.side hu h1 h2 m,P.side hu h2 h1 (M.symP _ _ _ m),adj_eq,St.typ_eq,St.typ_eq]
  have q := M.both _ _ _ m
  rw [P.emb.ty _ h1,P.emb.ty _ h2,← P.has h1 h2] at q
  revert q
  generalize St.has s.pa e.1 e.2 = w
  generalize s.t e.1 = x
  generalize s.t e.2 = y
  intro q
  cases x <;> cases y <;> cases w <;> simp_all [Ty.isP,Ty.isT,Ty.isL]

theorem Good.edge (P : Good M s φ) {i j : ℕ} (hi : i < s.len) (hj : j < s.len) (w : W.r true (φ i) (φ j)) :
    s.edgeOK i j = true := by
  have h := okE_of P.emb P.full hi hj w
  revert h
  unfold St.edgeOK St.okE
  rw [adj_eq,St.mid_eq,St.typ_eq,St.typ_eq]
  generalize s.t i = a
  generalize s.t j = b
  generalize St.has s.pa i j = p
  generalize s.common i j = c
  cases a <;> cases b <;> cases p <;> cases c <;> decide

/-- The number of mated edges at an exchangeable site is at most the number of its neighbors of type `X`. -/
theorem Good.room (P : Good M s φ) {i : ℕ} (hi : i < s.len) (h : s.t i = T ∨ s.t i = X) :
    (s.tm.filter fun x => x.2.1 == i || x.2.2 == i).length ≤ ((St.nbrs s.pa i).filter s.isX).length := by
  let o : ℕ × ℕ × ℕ → ℕ := fun x => if x.2.1 = i then x.2.2 else x.2.1
  let k := s.tm.filter fun x => x.2.1 == i || x.2.2 == i
  have km : ∀ x ∈ k, x ∈ s.tm ∧ (x.2 = (i,o x) ∨ x.2 = (o x,i)) := by
    intro x m
    obtain ⟨m1,m2⟩ := List.mem_filter.mp m
    refine ⟨m1,?_⟩
    simp only [Bool.or_eq_true,beq_iff_eq] at m2
    simp only [o]
    by_cases e : x.2.1 = i
    · rw [if_pos e]; exact .inl (Prod.ext e rfl)
    · rw [if_neg e]; exact .inr (Prod.ext rfl (m2.resolve_left e))
  have kes : ∀ x ∈ k, x.2.1 < x.2.2 ∧ x.2.2 < s.len := fun x m => by
    have := P.emb.rel true _ (P.tmS x (km x m).1).2.1; exact ⟨this.1,this.2.1⟩
  have kn : (k.map fun x => φ (o x)).Nodup := by
    have tn : s.tm.Nodup := List.Nodup.of_map _ P.tmN
    refine List.Nodup.map_on (fun x hx y hy e => ?_) (tn.filter _)
    have lx := kes x hx; have ly := kes y hy
    have ox : o x < s.len := by simp only [o]; split <;> omega
    have oy : o y < s.len := by simp only [o]; split <;> omega
    have e' := P.emb.inj _ ox _ oy e
    have : x.2 = y.2 := by
      rcases (km x hx).2 with a|a <;> rcases (km y hy).2 with b|b <;> rw [a] at lx ⊢ <;> rw [b] at ly ⊢ <;>
        dsimp only at lx ly <;> first | omega | rw [e']
    exact List.inj_on_of_nodup_map P.tmN (km x hx).1 (km y hy).1 this
  obtain ⟨l',ln,ll,lm⟩ := M.cap (φ i) (by rwa [P.emb.ty i hi]) _ kn (by
    intro t m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have := (P.tmS x (km x hx).1).2.2
    refine ⟨φ x.1,?_⟩
    rcases (km x hx).2 with a|a
    · rw [a] at this; exact this
    · rw [a] at this; exact M.symP _ _ _ this)
  have a : k.length = (k.map fun x => φ (o x)).length := (List.length_map ..).symm
  change k.length ≤ _
  rw [a]
  refine ll.trans ?_
  rw [← List.length_map φ]
  refine (List.subperm_of_subset ln fun v m => ?_).length_le
  obtain ⟨vx,vr⟩ := lm v m
  obtain ⟨j,hj,rfl,hh⟩ := P.full i hi hi v vr
  refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨(mem_nbrs _ _ _).mpr hh,?_⟩,rfl⟩
  unfold St.isX
  rw [beq_iff_eq,← P.emb.ty j hj,vx]

/-- The states have room for the mates of all their edges. -/
theorem Good.need (P : Good M s φ) : s.need ≤ M.m := by
  obtain ⟨l,ll,lm⟩ := M.all
  let v : ℕ × ℕ → Sym2 W.S := fun e => s(φ e.1,φ e.2)
  have er : ∀ e ∈ s.es, W.r true (φ e.1) (φ e.2) := fun e m => (P.emb.rel true e m).2.2
  have vinj : ∀ e ∈ s.es, ∀ f ∈ s.es, v e = v f → e = f := by
    intro e he f hf q
    rw [Sym2.eq_iff] at q
    exact P.emb.same hf he q
  have h1 : ∀ e, ∃ z : W.S × W.S, e ∈ s.es → s.openE e = true → M.mE (φ e.1) (φ e.2) z.1 z.2 ∧ W.r true z.1 z.2 ∧ (∀ u, ¬ M.mP u z.1 z.2) ∧
      ∀ f ∈ s.es, s(z.1,z.2) ≠ v f := by
    intro e
    by_cases h : e ∈ s.es ∧ s.openE e = true
    · obtain ⟨he,o⟩ := h
      rw [St.openE_iff] at o
      obtain ⟨a,b,m,w,no,_⟩ := M.exE _ _ (er e he) (fun u m => by
        obtain ⟨x,hx,q,_⟩ := P.tmC e he u m; exact o.1 x hx q)
      refine ⟨(a,b),fun _ _ => ⟨m,w,no,fun f hf q => ?_⟩⟩
      have m' : M.mE (φ e.1) (φ e.2) (φ f.1) (φ f.2) := by
        rcases Sym2.eq_iff.mp q with ⟨h1,h2⟩|⟨h1,h2⟩ <;> dsimp only at h1 h2 <;> rw [← h1,← h2]
        · exact m
        · exact (M.symE _ _ _ _ m).2.2
      rcases P.emC e he f hf m' with q|q
      · exact (o.2 _ q).1 rfl
      · exact (o.2 _ q).2 rfl
    · exact ⟨(φ 0,φ 0),fun a b => absurd ⟨a,b⟩ h⟩
  choose p hp using h1
  have h2 : ∀ i, ∃ z : W.S × W.S, i < s.len → s.openP i = true → M.mP (φ i) z.1 z.2 ∧ W.r true z.1 z.2 ∧ ∀ f ∈ s.es, s(z.1,z.2) ≠ v f := by
    intro i
    by_cases h : i < s.len ∧ s.openP i = true
    · obtain ⟨hi,o⟩ := h
      rw [St.openP_iff] at o
      obtain ⟨a,b,m⟩ := M.ex (φ i) (by rw [P.emb.ty i hi]; exact o.1)
      refine ⟨(a,b),fun _ _ => ⟨m,M.edge _ _ _ m,fun f hf q => ?_⟩⟩
      have m' : M.mP (φ i) (φ f.1) (φ f.2) := by
        rcases Sym2.eq_iff.mp q with ⟨h1,h2⟩|⟨h1,h2⟩ <;> dsimp only at h1 h2 <;> rw [← h1,← h2]
        · exact m
        · exact M.symP _ _ _ m
      obtain ⟨x,hx,_,e⟩ := P.tmC f hf _ m'
      exact o.2 x hx (P.emb.inj _ (P.tmS x hx).1 _ hi e)
    · exact ⟨(φ 0,φ 0),fun a b => absurd ⟨a,b⟩ h⟩
  choose q hq using h2
  let L1 := s.es.map v
  let L2 := (s.es.filter s.openE).map fun e => s((p e).1,(p e).2)
  let L3 := ((List.range s.len).filter s.openP).map fun i => s((q i).1,(q i).2)
  have n1 : L1.Nodup := List.Nodup.map_on vinj (P.emb.nd true)
  have n2 : L2.Nodup := by
    refine List.Nodup.map_on (fun e he f hf g => ?_) (List.Nodup.filter _ (P.emb.nd true))
    rw [List.mem_filter] at he hf
    have a := (M.symE _ _ _ _ (hp e he.1 he.2).1).1
    have b := (M.symE _ _ _ _ (hp f hf.1 hf.2).1).1
    have b' : M.mE (p e).1 (p e).2 (φ f.1) (φ f.2) := by
      rcases Sym2.eq_iff.mp g with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
      · exact b
      · exact (M.symE _ _ _ _ b).2.1
    exact (P.emb.same he.1 hf.1 (M.uniqE _ _ _ _ _ _ a b')).symm
  have n3 : L3.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj g => ?_) (List.Nodup.filter _ List.nodup_range)
    rw [List.mem_filter,List.mem_range] at hi hj
    have a := (hq i hi.1 hi.2).1; have b := (hq j hj.1 hj.2).1
    have b' : M.mP (φ j) (q i).1 (q i).2 := by
      rcases Sym2.eq_iff.mp g with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
      · exact b
      · exact M.symP _ _ _ b
    exact P.emb.inj _ hi.1 _ hj.1 (M.one _ _ _ _ a b')
  have nd : (L1 ++ (L2 ++ L3)).Nodup := by
    refine List.nodup_append.mpr ⟨n1,List.nodup_append.mpr ⟨n2,n3,?_⟩,?_⟩
    · intro x hx y hy g
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      rw [List.mem_filter] at he
      rw [List.mem_filter,List.mem_range] at hi
      refine (hp e he.1 he.2).2.2.1 (φ i) ?_
      have b := (hq i hi.1 hi.2).1
      rcases Sym2.eq_iff.mp g with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
      · exact b
      · exact M.symP _ _ _ b
    · intro x hx y hy g
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
        rw [List.mem_filter] at he
        exact (hp e he.1 he.2).2.2.2 f hf g.symm
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
        rw [List.mem_filter,List.mem_range] at hi
        exact (hq i hi.1 hi.2).2.2 f hf g.symm
  have := (List.subperm_of_subset (l₂ := l) nd (by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx; exact lm _ _ (er f hf)
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      rw [List.mem_filter] at he; exact lm _ _ (hp e he.1 he.2).2.1
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      rw [List.mem_filter,List.mem_range] at hi; exact lm _ _ (hq i hi.1 hi.2).2.1)).length_le
  simp only [L1,L2,L3,List.length_append,List.length_map,ll] at this
  unfold St.need
  rw [cnt_eq,cnt_eq]
  omega

end SubcubicPacking.Search
