-- Search states inside an actual configuration, and one search step.
import SubcubicPacking.AlonTarsi

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical

/-- White owners (`S`), their types, and the two relations between them:
`r false` joins owners of adjacent `P`-vertices, `r true` joins the two white neighbors of an `E`-vertex. -/
structure World where
  S : Type
  ty : S → Ty
  n : Ty → Nat
  r : Bool → S → S → Prop
  sym : ∀ b s t, r b s t → r b t s
  irr : ∀ b s, ¬ r b s s
  nb : ∀ b s, ∃ l : List S, l.Nodup ∧ l.length = (ty s).deg b ∧ ∀ u, u ∈ l ↔ r b s u
  cnt : ∀ t, ∃ l : List S, l.Nodup ∧ l.length = n t ∧ ∀ s, s ∈ l ↔ ty s = t
  tri : ∀ s t u, r false s t → r false t u → r false s u → False
  sq : ∀ s a t b, r false s a → r false a t → r false s b → r false b t → s ≠ t → a = b
  /-- Two owners that share a target. -/
  own : ∀ s t, r true s t → (ty s).isP = true → (ty t).isP = true → ¬ (ty s = L ∧ ty t = L) →
    (r false s t ∧ (ty s = X ∨ ty t = X)) ∨
    (¬ r false s t ∧ (ty s = L ∨ ty t = L) ∧ ∃ u, ty u = X ∧ r false s u ∧ r false t u)
  notB : ∀ s t, r true s t → ty t = B → ty s ≠ T ∧ ty s ≠ X ∧ ty s ≠ B

theorem has_iff (l : List (ℕ × ℕ)) (i j : ℕ) : St.has l i j = true ↔ (i,j) ∈ l ∨ (j,i) ∈ l := by
  unfold St.has
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,m,h⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl m
    · exact .inr m
  · rintro (m|m)
    · exact ⟨_,m,by simp⟩
    · exact ⟨_,m,by simp⟩

theorem has_comm (l : List (ℕ × ℕ)) (i j : ℕ) : St.has l i j = true ↔ St.has l j i = true := by
  rw [has_iff,has_iff]; exact or_comm

theorem mem_nbrs (l : List (ℕ × ℕ)) (i j : ℕ) : j ∈ St.nbrs l i ↔ St.has l i j = true := by
  rw [has_iff]
  unfold St.nbrs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b⟩,m,h⟩
    dsimp only at h
    split at h
    · rename_i q
      rw [beq_iff_eq] at q
      obtain rfl := Option.some.inj h
      exact .inl (q ▸ m)
    · split at h
      · rename_i q
        rw [beq_iff_eq] at q
        obtain rfl := Option.some.inj h
        exact .inr (q ▸ m)
      · exact absurd h (by simp)
  · rintro (m|m)
    · exact ⟨_,m,by simp⟩
    · refine ⟨_,m,?_⟩
      by_cases e : j = i
      · simp [e]
      · simp [e]

theorem nbrs_nodup {l : List (ℕ × ℕ)} (nd : l.Nodup) (lt : ∀ e ∈ l, e.1 < e.2) (i : ℕ) : (St.nbrs l i).Nodup := by
  unfold St.nbrs
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    have ih' := ih nd.2 (fun e m => lt e (List.mem_cons_of_mem _ m))
    obtain ⟨a,b⟩ := x
    have ab := lt _ List.mem_cons_self
    have key : ∀ j, j ∈ St.nbrs l i → St.has l i j = true := fun j => (mem_nbrs l i j).mp
    rw [List.filterMap_cons]
    dsimp only at ab ⊢
    split
    · exact ih'
    · rename_i c h
      refine List.nodup_cons.mpr ⟨fun m => ?_,ih'⟩
      have := (has_iff _ _ _).mp (key c m)
      split at h
      · rename_i q
        rw [beq_iff_eq] at q
        obtain rfl := Option.some.inj h
        rw [← q] at this
        rcases this with t|t
        · exact nd.1 t
        · have := lt _ (List.mem_cons_of_mem _ t); dsimp only at this; omega
      · split at h
        · rename_i q
          rw [beq_iff_eq] at q
          obtain rfl := Option.some.inj h
          rw [← q] at this
          rcases this with t|t
          · have := lt _ (List.mem_cons_of_mem _ t); dsimp only at this; omega
          · exact nd.1 t
        · exact absurd h (by simp)

variable (W : World)

/-- The numbering `φ` places the named sites of a search state in the configuration. -/
structure Emb (s : St) (φ : ℕ → W.S) : Prop where
  inj : ∀ i < s.len, ∀ j < s.len, φ i = φ j → i = j
  ty : ∀ i < s.len, W.ty (φ i) = s.t i
  rel : ∀ b, ∀ e ∈ s.rel b, e.1 < e.2 ∧ e.2 < s.len ∧ W.r b (φ e.1) (φ e.2)
  nd : ∀ b, (s.rel b).Nodup

/-- The sites before `q` have all their neighbors. -/
def Done (s : St) (φ : ℕ → W.S) (b : Bool) (q : ℕ) : Prop :=
  ∀ i < q, i < s.len → ∀ u, W.r b (φ i) u → ∃ j < s.len, φ j = u ∧ St.has (s.rel b) i j = true

variable {W}

theorem Emb.has {s : St} {φ : ℕ → W.S} (E : Emb W s φ) {b : Bool} {i j : ℕ} (h : St.has (s.rel b) i j = true) :
    i < s.len ∧ j < s.len ∧ W.r b (φ i) (φ j) := by
  rcases (has_iff _ _ _).mp h with m|m
  · have := E.rel b _ m; exact ⟨this.1.trans this.2.1,this.2.1,this.2.2⟩
  · have := E.rel b _ m; exact ⟨this.2.1,this.1.trans this.2.1,W.sym _ _ _ this.2.2⟩

theorem Emb.nbrs {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (b : Bool) (i : ℕ) : (St.nbrs (s.rel b) i).Nodup :=
  nbrs_nodup (E.nd b) (fun e m => (E.rel b e m).1) i

/-- The recorded neighbors are distinct actual neighbors. -/
theorem Emb.map_nbrs {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (b : Bool) (i : ℕ) :
    ((St.nbrs (s.rel b) i).map φ).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy e => ?_) (E.nbrs b i)
  exact E.inj x (E.has ((mem_nbrs _ _ _).mp hx)).2.1 y (E.has ((mem_nbrs _ _ _).mp hy)).2.1 e

theorem mem_subs {l l' : List ℕ} (h : l'.Sublist l) : l' ∈ subs l'.length l := by
  induction h with
  | slnil => simp [subs]
  | cons a h ih =>
    rename_i l₁ l₂
    cases l₁ with
    | nil => simp [subs]
    | cons x l₁ => simp only [List.length_cons,subs,List.mem_append]; exact .inr ih
  | cons_cons a h ih => simp only [List.length_cons,subs,List.mem_append]; exact .inl (List.mem_map_of_mem ih)

theorem mem_multi (r : Bool) (a : Ty) (l : List Ty) (m : ℕ) (hl : ∀ t ∈ l, t ∈ newTypes r ∧ St.okNew r a t = true ∧ m ≤ t.ix)
    (srt : l.Pairwise fun s t => s.ix ≤ t.ix) : l ∈ multi r a l.length m := by
  induction l generalizing m with
  | nil => simp [multi]
  | cons t l ih =>
    have h := hl t List.mem_cons_self
    rw [List.pairwise_cons] at srt
    simp only [List.length_cons,multi,List.mem_flatMap]
    refine ⟨t,h.1,?_⟩
    rw [if_pos (by simp [h.2.1,h.2.2])]
    exact List.mem_map_of_mem (ih t.ix (fun u m => ⟨(hl u (List.mem_cons_of_mem _ m)).1,(hl u (List.mem_cons_of_mem _ m)).2.1,srt.1 u m⟩) srt.2)

theorem t_append (s : St) (ts : List Ty) (s' : St) (h : s'.ty = s.ty ++ ts) :
    (∀ i < s.len, s'.t i = s.t i) ∧ (∀ i, s'.t (s.len+i) = ts.getD i C) ∧ s'.len = s.len + ts.length := by
  unfold St.t St.len
  rw [h]
  refine ⟨fun i hi => List.getD_append _ _ _ _ hi,fun i => ?_,by simp⟩
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem add_ty (s : St) (r : Bool) (q : ℕ) (J : List ℕ) (ts : List Ty) : (add s r q J ts).ty = s.ty ++ ts := by
  unfold add; cases r <;> rfl
theorem add_rel (s : St) (r : Bool) (q : ℕ) (J : List ℕ) (ts : List Ty) (b : Bool) : (add s r q J ts).rel b =
    s.rel b ++ if b = r then (J ++ List.range' s.len ts.length).map fun j => (q,j) else [] := by
  unfold add St.rel; cases r <;> cases b <;> simp

theorem deg_new {r : Bool} {t : Ty} (h : 0 < t.deg r) (hp : r = true → t.isP = false) : t ∈ newTypes r := by
  cases r <;> cases t <;> simp_all [Ty.deg,Ty.p,Ty.e,newTypes,Ty.isP]

/-- One step of the search follows the actual configuration. -/
theorem step {s : St} {φ : ℕ → W.S} (E : Emb W s φ) {r : Bool} {q : ℕ} (hq : q < s.len) (D : Done W s φ r q)
    (okC : r = true → ∀ i < s.len, ∀ j < s.len, W.r true (φ i) (φ j) → St.okE s i j = true)
    (okN : r = true → ∀ u, (∀ j < s.len, φ j ≠ u) → (W.ty u).isP = false)
    {f : St → Bool} (h : allKids s r q f = true) :
    ∃ J ts φ', Emb W (add s r q J ts) φ' ∧ Done W (add s r q J ts) φ' r (q+1) ∧ (∀ i < s.len, φ' i = φ i) ∧
      (∀ t ∈ ts, t ∈ newTypes r) ∧ f (add s r q J ts) = true := by
  obtain ⟨l,ln,ll,lm⟩ := W.nb r (φ q)
  let old := (St.nbrs (s.rel r) q).map φ
  have oldn : old.Nodup := E.map_nbrs r q
  have oldl : ∀ u ∈ old, u ∈ l := by
    intro u m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    exact (lm _).mpr (E.has ((mem_nbrs _ _ _).mp hj)).2.2
  have degT : (W.ty (φ q)).deg r = (s.t q).deg r := by rw [E.ty q hq]
  let rest := l.filter fun u => decide (u ∉ old)
  have restl : rest.length = (s.t q).deg r - (St.nbrs (s.rel r) q).length := by
    have a : (l.filter fun u => decide (u ∈ old)).length = old.length := by
      apply List.Perm.length_eq
      rw [List.perm_ext_iff_of_nodup (ln.filter _) oldn]
      intro u; rw [List.mem_filter,decide_eq_true_iff]; exact ⟨And.right,fun m => ⟨oldl u m,m⟩⟩
    have b := List.length_eq_length_filter_add (l := l) (fun u => decide (u ∈ old))
    have c : old.length = (St.nbrs (s.rel r) q).length := List.length_map ..
    have d : (l.filter fun u => !decide (u ∈ old)) = rest := by
      apply List.filter_congr; intro u _; simp
    rw [d] at b
    omega
  let isN := fun u => ∃ j < s.len, φ j = u
  let l1 := rest.filter fun u => decide (isN u)
  let l2 := rest.filter fun u => !decide (isN u)
  have len12 : rest.length = l1.length + l2.length := List.length_eq_length_filter_add _
  have restn : rest.Nodup := ln.filter _
  let J := (cand s r q).filter fun j => decide (φ j ∈ l1)
  have jcand : ∀ j < s.len, φ j ∈ l1 → j ∈ cand s r q := by
    intro j hj m
    obtain ⟨m1,m2⟩ := List.mem_filter.mp m
    obtain ⟨m3,m4⟩ := List.mem_filter.mp m1
    have w := (lm _).mp m3
    rw [decide_eq_true_iff] at m4
    have nh : ¬ (St.has (s.rel r) q j = true) := fun e => m4 (List.mem_map_of_mem ((mem_nbrs _ _ _).mpr e))
    have gt : q < j := by
      rcases Nat.lt_trichotomy q j with g|g|g
      · exact g
      · subst g; exact absurd w (W.irr _ _)
      · obtain ⟨i,hi,e,hh⟩ := D j g hj _ (W.sym _ _ _ w)
        have := E.inj i hi q hq e
        subst this
        exact absurd ((has_comm _ _ _).mp hh) nh
    unfold cand
    rw [List.mem_filter,List.mem_range'_1]
    refine ⟨by omega,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Nat.blt_eq]
    refine ⟨⟨?_,nh⟩,?_⟩
    · obtain ⟨k,kn,kl,km⟩ := W.nb r (φ j)
      rw [← E.ty j hj,← kl]
      have sub : (φ q :: (St.nbrs (s.rel r) j).map φ).Subperm k := by
        apply List.subperm_of_subset
        · refine List.nodup_cons.mpr ⟨fun m => ?_,E.map_nbrs r j⟩
          obtain ⟨i,hi,e⟩ := List.mem_map.mp m
          have hh := (mem_nbrs _ _ _).mp hi
          have := E.inj i (E.has hh).2.1 q hq e
          subst this
          exact nh ((has_comm _ _ _).mp hh)
        · intro u m
          rcases List.mem_cons.mp m with rfl|m
          · exact (km _).mpr (W.sym _ _ _ w)
          · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
            exact (km _).mpr (E.has ((mem_nbrs _ _ _).mp hi)).2.2
      have := sub.length_le
      simp only [List.length_cons,List.length_map] at this
      omega
    · cases r
      · exact .inl (by simp)
      · exact .inr (okC rfl q hq j hj w)
  have candlt : ∀ j ∈ cand s r q, q < j ∧ j < s.len ∧ ¬ (St.has (s.rel r) q j = true) := by
    intro j m
    unfold cand at m
    rw [List.mem_filter,List.mem_range'_1] at m
    simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at m
    exact ⟨by omega,by omega,m.2.1.2⟩
  have candn : (cand s r q).Nodup := (List.nodup_range' (step := 1)).filter _
  have Jn : J.Nodup := candn.filter _
  have Jm : ∀ j ∈ J, j ∈ cand s r q ∧ φ j ∈ l1 := fun j m => by
    have := List.mem_filter.mp m; exact ⟨this.1,by simpa using this.2⟩
  have Jl : J.length = l1.length := by
    rw [← List.length_map φ]
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun x hx y hy e =>
      E.inj x (candlt x (Jm x hx).1).2.1 y (candlt y (Jm y hy).1).2.1 e) Jn) (restn.filter _)]
    intro u
    constructor
    · intro m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      exact (Jm j hj).2
    · intro m
      have := (List.mem_filter.mp m).2
      rw [decide_eq_true_iff] at this
      obtain ⟨j,hj,rfl⟩ := this
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨jcand j hj m,decide_eq_true m⟩)
  let le : W.S → W.S → Bool := fun u v => decide ((W.ty u).ix ≤ (W.ty v).ix)
  let o := l2.mergeSort le
  have op : o.Perm l2 := List.mergeSort_perm _ _
  have on : o.Nodup := op.nodup_iff.mpr (restn.filter _)
  have os : o.Pairwise fun u v => (W.ty u).ix ≤ (W.ty v).ix := by
    have := List.pairwise_mergeSort (le := le) (fun a b c => by simp only [le,decide_eq_true_iff]; omega)
      (fun a b => by simp only [le,Bool.or_eq_true,decide_eq_true_iff]; omega) l2
    exact this.imp fun h => by simpa [le] using h
  have om : ∀ u ∈ o, u ∈ rest ∧ ∀ j < s.len, φ j ≠ u := by
    intro u m
    have := List.mem_filter.mp (op.mem_iff.mp m)
    refine ⟨this.1,fun j hj e => ?_⟩
    have h2 := this.2
    rw [Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_iff] at h2
    exact h2 ⟨j,hj,e⟩
  have restr : ∀ u ∈ rest, W.r r (φ q) u ∧ u ∉ old := fun u m => by
    have := List.mem_filter.mp m; exact ⟨(lm _).mp this.1,by simpa using this.2⟩
  let ts := o.map W.ty
  have tl : ts.length = o.length := List.length_map ..
  have newT : ∀ t ∈ ts, t ∈ newTypes r ∧ St.okNew r (s.t q) t = true := by
    intro t m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    have w := (restr u (om u hu).1).1
    have pos : 0 < (W.ty u).deg r := by
      obtain ⟨k,_,kl,km⟩ := W.nb r u
      rw [← kl]
      exact List.length_pos_of_mem ((km _).mpr (W.sym _ _ _ w))
    refine ⟨deg_new pos (fun e => okN e u (om u hu).2),?_⟩
    cases r
    · rfl
    · have a := W.notB (φ q) u w
      have b := W.notB u (φ q) (W.sym _ _ _ w)
      rw [E.ty q hq] at a b
      revert a b
      unfold St.okNew
      generalize W.ty u = x
      generalize s.t q = y
      cases x <;> cases y <;> simp
  have call : f (add s r q J ts) = true := by
    unfold allKids at h
    have a := List.all_eq_true.mp h J.length (List.mem_range.mpr (by omega))
    have b := List.all_eq_true.mp a J (mem_subs List.filter_sublist)
    refine List.all_eq_true.mp b ts ?_
    have : (s.t q).deg r - (St.nbrs (s.rel r) q).length - J.length = ts.length := by
      rw [tl,op.length_eq]; omega
    rw [this]
    refine mem_multi r _ ts 0 (fun t m => ⟨(newT t m).1,(newT t m).2,Nat.zero_le _⟩) ?_
    exact List.pairwise_map.mpr os
  let φ' : ℕ → W.S := fun i => if i < s.len then φ i else o.getD (i - s.len) (φ q)
  have φo : ∀ i < s.len, φ' i = φ i := fun i hi => if_pos hi
  have φn : ∀ i (hi : i < o.length), φ' (s.len+i) = o[i] := by
    intro i hi
    simp only [φ']
    rw [if_neg (by omega),Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ hi]
  obtain ⟨t1,t2,t3⟩ := t_append s ts (add s r q J ts) (add_ty s r q J ts)
  rw [tl] at t3
  have cases' : ∀ i < (add s r q J ts).len, i < s.len ∨ ∃ k, ∃ hk : k < o.length, i = s.len + k := by
    intro i hi
    by_cases g : i < s.len
    · exact .inl g
    · exact .inr ⟨i - s.len,by omega,by omega⟩
  have relN : ∀ b, ∀ e ∈ (add s r q J ts).rel b, e ∈ s.rel b ∨ (b = r ∧ ∃ j, e = (q,j) ∧ (j ∈ J ∨ ∃ k, ∃ hk : k < o.length, j = s.len+k)) := by
    intro b e m
    rw [add_rel,List.mem_append] at m
    rcases m with m|m
    · exact .inl m
    · split at m
      · rename_i eb
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
        refine .inr ⟨eb,j,rfl,?_⟩
        rcases List.mem_append.mp hj with hj|hj
        · exact .inl hj
        · rw [List.mem_range'_1,tl] at hj
          exact .inr ⟨j - s.len,by omega,by omega⟩
      · simp at m
  refine ⟨J,ts,φ',⟨?_,?_,?_,?_⟩,?_,φo,fun t m => (newT t m).1,call⟩
  · intro i hi j hj e
    rcases cases' i hi with gi|⟨a,ha,rfl⟩ <;> rcases cases' j hj with gj|⟨b,hb,rfl⟩
    · rw [φo i gi,φo j gj] at e; exact E.inj i gi j gj e
    · rw [φo i gi,φn b hb] at e; exact absurd e ((om _ (List.getElem_mem hb)).2 i gi)
    · rw [φo j gj,φn a ha] at e; exact absurd e.symm ((om _ (List.getElem_mem ha)).2 j gj)
    · rw [φn a ha,φn b hb] at e
      rw [on.getElem_inj_iff.mp e]
  · intro i hi
    rcases cases' i hi with gi|⟨a,ha,rfl⟩
    · rw [φo i gi,t1 i gi]; exact E.ty i gi
    · rw [φn a ha,t2 a,List.getD_eq_getElem _ _ (by omega)]
      simp [ts]
  · intro b e m
    rcases relN b e m with m|⟨rfl,j,rfl,hj⟩
    · obtain ⟨a,c,w⟩ := E.rel b e m
      refine ⟨a,by omega,?_⟩
      rw [φo _ (by omega),φo _ c]; exact w
    · rcases hj with hj|⟨k,hk,rfl⟩
      · have := candlt j (Jm j hj).1
        refine ⟨this.1,by dsimp only; omega,?_⟩
        dsimp only
        rw [φo q hq,φo j this.2.1]
        exact (restr _ (List.mem_filter.mp (Jm j hj).2).1).1
      · refine ⟨by dsimp only; omega,by dsimp only; omega,?_⟩
        dsimp only
        rw [φo q hq,φn k hk]
        exact (restr _ (om _ (List.getElem_mem hk)).1).1
  · intro b
    rw [add_rel]
    split
    · rename_i eb
      subst eb
      refine List.nodup_append.mpr ⟨E.nd b,?_,?_⟩
      · refine List.Nodup.map (fun x y e => (Prod.mk.inj e).2) (List.nodup_append.mpr ⟨Jn,List.nodup_range',?_⟩)
        intro x hx y hy e
        subst e
        have := (candlt x (Jm x hx).1).2.1
        rw [List.mem_range'_1] at hy; omega
      · intro x hx y hy e
        subst e
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        rcases List.mem_append.mp hj with hj|hj
        · exact (candlt j (Jm j hj).1).2.2 ((has_iff _ _ _).mpr (.inl hx))
        · rw [List.mem_range'_1] at hj
          have := (E.rel b _ hx).2.1; dsimp only at this; omega
    · simpa using E.nd b
  · intro i hi hl u w
    have mono : ∀ x y, St.has (s.rel r) x y = true → St.has ((add s r q J ts).rel r) x y = true := by
      intro x y h
      rw [has_iff] at h ⊢
      rw [add_rel]
      exact h.imp (List.mem_append_left _) (List.mem_append_left _)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g|rfl
    · have il : i < s.len := by omega
      rw [φo i il] at w
      obtain ⟨j,hj,e,hh⟩ := D i g il u w
      exact ⟨j,by omega,(φo j hj).trans e,mono _ _ hh⟩
    · rw [φo i hq] at w
      by_cases io : u ∈ old
      · obtain ⟨j,hj,e⟩ := List.mem_map.mp io
        have hh := (mem_nbrs _ _ _).mp hj
        have := (E.has hh).2.1
        exact ⟨j,by omega,(φo j this).trans e,mono _ _ hh⟩
      · have ir : u ∈ rest := List.mem_filter.mpr ⟨(lm _).mpr w,by simpa using io⟩
        by_cases nm : isN u
        · obtain ⟨j,hj,rfl⟩ := nm
          have m1 : φ j ∈ l1 := List.mem_filter.mpr ⟨ir,by simpa using ⟨j,hj,rfl⟩⟩
          refine ⟨j,by omega,φo j hj,(has_iff _ _ _).mpr (.inl ?_)⟩
          rw [add_rel,if_pos rfl]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_append_left _
            (List.mem_filter.mpr ⟨jcand j hj m1,decide_eq_true m1⟩),rfl⟩)
        · have : u ∈ o := op.mem_iff.mpr (List.mem_filter.mpr ⟨ir,by simpa using nm⟩)
          obtain ⟨k,hk,e⟩ := List.getElem_of_mem this
          refine ⟨s.len+k,by omega,(φn k hk).trans e,(has_iff _ _ _).mpr (.inl ?_)⟩
          rw [add_rel,if_pos rfl]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨s.len+k,List.mem_append_right _
            (by rw [List.mem_range'_1,tl]; omega),rfl⟩)

end SubcubicPacking.Search
