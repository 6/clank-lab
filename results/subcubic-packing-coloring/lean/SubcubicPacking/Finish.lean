-- A checked record refutes every configuration with the given counts.
import SubcubicPacking.Leaf

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical

variable {W : World} {M : Mates W} {K : Colors M}

theorem inZ_iff (z : ℕ × ℕ × ℕ) (i : ℕ) : St.inZ z i = true ↔ z.1 = i ∨ z.2.1 = i ∨ z.2.2 = i := by
  unfold St.inZ
  cases h : Nat.beq z.1 i
  · cases h' : Nat.beq z.2.1 i <;> simp_all [← Bool.not_eq_true]
  · simp_all
theorem inZ_eq (s : St) (i : ℕ) : (s.zs.filter fun z => St.inZ z i) = s.zs.filter fun z => z.1 == i || z.2.1 == i || z.2.2 == i := by
  apply List.filter_congr
  intro z _
  rw [Bool.eq_iff_iff,inZ_iff]; simp [or_assoc]

theorem typesZ_of (x y z : Ty) : (x = C ∧ y = C → False) → (x = C ∧ z = C → False) → (y = C ∧ z = C → False) →
    (x = C ∨ y = C ∨ z = C → (x = A ∨ x = T) ∨ (y = A ∨ y = T) ∨ (z = A ∨ z = T)) → St.typesZ x y z = true := by
  cases x <;> cases y <;> cases z <;> decide

theorem ZNamed.room {s : St} {φ : ℕ → W.S} {zl : List K.Z} (P : Good M s φ) (Q : ZNamed K s φ zl) {i : ℕ} (hi : i < s.len)
    {z : K.Z} (h : K.I z (φ i)) (n : z ∉ zl) : s.roomZ i = true := by
  obtain ⟨l,l1,l2⟩ := Q.unnamed P hi
  have := List.length_pos_of_mem ((l2 z).mpr ⟨h,n⟩)
  unfold St.roomZ
  rw [Nat.blt_eq,cnt_eq,St.typ_eq,inZ_eq]
  omega

theorem ZNamed.free {s : St} {φ : ℕ → W.S} {zl : List K.Z} (P : Good M s φ) (Q : ZNamed K s φ zl) {i j : ℕ} (hi : i < s.len)
    (hj : j < s.len) (ij : i ≠ j) {z : K.Z} (h : K.I z (φ i)) (h' : K.I z (φ j)) (n : z ∉ zl) : s.freeZ i j = true := by
  unfold St.freeZ
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',← Bool.not_eq_true,any_false,adj_eq]
  refine ⟨fun q => K.noE _ _ _ h h' (P.emb.has (b := true) q).2.2,fun t ht => ?_⟩
  rw [← Bool.not_eq_true,Bool.and_eq_true,inZ_iff,inZ_iff]
  rintro ⟨a,b⟩
  obtain ⟨len,g⟩ := List.forall₂_iff_get.mp Q.at_
  obtain ⟨k,hk,e⟩ := List.getElem_of_mem ht
  have g' := g k hk (len ▸ hk)
  simp only [List.get_eq_getElem,e] at g'
  have zm : zl[k]'(len ▸ hk) ∈ zl := List.getElem_mem _
  generalize zl[k]'(len ▸ hk) = z' at g' zm
  exact n (K.two _ _ _ _ h h' ((g'.1 i hi).mpr a) ((g'.1 j hj).mpr b) (fun q => ij (P.emb.inj _ hi _ hj q)) ▸ zm)

/-- When every site is named, a vertex of type `Z` without a name is one of those listed. -/
theorem Ready.cut {s : St} {φ : ℕ → W.S} (Y : Ready K s φ) (all : ∀ u, ∃ j < s.len, φ j = u) {k : ℕ} (hk : k < s.len)
    (rk : s.roomZ k = true) : ∃ s' ∈ s.cut k, Ready K s' φ := by
  have P := Y.good
  have inj := P.emb.inj
  obtain ⟨zl,Q⟩ := Y.zs
  obtain ⟨l,l1,l2⟩ := Q.unnamed P hk
  unfold St.roomZ at rk
  rw [Nat.blt_eq,cnt_eq,St.typ_eq,inZ_eq] at rk
  obtain ⟨z,hz⟩ : ∃ z, z ∈ l := List.exists_mem_of_length_pos (by omega)
  obtain ⟨zk,zn⟩ := (l2 z).mp hz
  have other : ∃ i < s.len, ∃ j < s.len, i < j ∧ i ≠ k ∧ j ≠ k ∧ ∀ m < s.len, K.I z (φ m) ↔ (i = m ∨ j = m ∨ k = m) := by
    obtain ⟨a,b,c,ab,ac,bc,tri⟩ := K.tri z
    obtain ⟨a',ha,rfl⟩ := all a
    obtain ⟨b',hb,rfl⟩ := all b
    obtain ⟨c',hc,rfl⟩ := all c
    have all' : ∀ m < s.len, K.I z (φ m) ↔ (a' = m ∨ b' = m ∨ c' = m) := by
      intro m hm
      rw [tri]
      constructor
      · rintro (q|q|q)
        · exact .inl (inj _ hm _ ha q).symm
        · exact .inr (.inl (inj _ hm _ hb q).symm)
        · exact .inr (.inr (inj _ hm _ hc q).symm)
      · rintro (q|q|q) <;> subst q <;> simp
    have nab : a' ≠ b' := fun q => ab (congrArg φ q)
    have nac : a' ≠ c' := fun q => ac (congrArg φ q)
    have nbc : b' ≠ c' := fun q => bc (congrArg φ q)
    have fin : ∀ x y, x < s.len → y < s.len → x ≠ y → x ≠ k → y ≠ k → (∀ m < s.len, K.I z (φ m) ↔ (x = m ∨ y = m ∨ k = m)) →
        ∃ i < s.len, ∃ j < s.len, i < j ∧ i ≠ k ∧ j ≠ k ∧ ∀ m < s.len, K.I z (φ m) ↔ (i = m ∨ j = m ∨ k = m) := by
      intro x y hx hy xy xk yk g
      rcases Nat.lt_or_gt_of_ne xy with q|q
      · exact ⟨x,hx,y,hy,q,xk,yk,g⟩
      · exact ⟨y,hy,x,hx,q,yk,xk,fun m hm => (g m hm).trans (by tauto)⟩
    rcases (all' k hk).mp zk with q|q|q
    · subst q; exact fin b' c' hb hc nbc nab.symm nac.symm fun m hm => (all' m hm).trans (by tauto)
    · subst q; exact fin a' c' ha hc nac nab nbc.symm fun m hm => (all' m hm).trans (by tauto)
    · subst q; exact fin a' b' ha hb nab nac nbc all'
  obtain ⟨i,hi,j,hj,ij,ik,jk,at_⟩ := other
  have zi := (at_ i hi).mpr (.inl rfl)
  have zj := (at_ j hj).mpr (.inr (.inl rfl))
  have ok : St.typesZ (s.typ i) (s.typ j) (s.typ k) = true := by
    have c1 := fun (q : s.t i = C ∧ s.t j = C) => (by omega : i ≠ j) (inj _ hi _ hj (K.oneC _ _ _ zi zj ((P.emb.ty i hi).trans q.1) ((P.emb.ty j hj).trans q.2)))
    have c2 := fun (q : s.t i = C ∧ s.t k = C) => ik (inj _ hi _ hk (K.oneC _ _ _ zi zk ((P.emb.ty i hi).trans q.1) ((P.emb.ty k hk).trans q.2)))
    have c3 := fun (q : s.t j = C ∧ s.t k = C) => jk (inj _ hj _ hk (K.oneC _ _ _ zj zk ((P.emb.ty j hj).trans q.1) ((P.emb.ty k hk).trans q.2)))
    have c4 : s.t i = C ∨ s.t j = C ∨ s.t k = C → (s.t i = A ∨ s.t i = T) ∨ (s.t j = A ∨ s.t j = T) ∨ (s.t k = A ∨ s.t k = T) := by
      intro q
      have : ∃ m < s.len, K.I z (φ m) ∧ s.t m = C := by
        rcases q with q|q|q
        · exact ⟨i,hi,zi,q⟩
        · exact ⟨j,hj,zj,q⟩
        · exact ⟨k,hk,zk,q⟩
      obtain ⟨m,hm,zm,tm⟩ := this
      obtain ⟨t,zt,ht⟩ := K.withC z _ zm ((P.emb.ty m hm).trans tm)
      obtain ⟨m',hm',rfl⟩ := all t
      rw [P.emb.ty m' hm'] at ht
      rcases (at_ m' hm').mp zt with q|q|q <;> subst q <;> tauto
    rw [St.typ_eq,St.typ_eq,St.typ_eq]
    exact typesZ_of _ _ _ c1 c2 c3 c4
  refine ⟨{ s with zs := (i,j,k) :: s.zs },?_,⟨⟨P.emb.inj,P.emb.ty,fun b e m => P.emb.rel b e (by cases b <;> exact m),fun b => by cases b <;> exact P.emb.nd _⟩,
      P.full,P.named,P.tmS,P.tmC,P.tmN,P.emS,P.emC⟩,z::zl,List.nodup_cons.mpr ⟨zn,Q.nd⟩,
      List.Forall₂.cons ⟨at_,hi,hj,hk,Nat.ne_of_lt ij,ik,jk⟩ Q.at_⟩
  unfold St.cut
  rw [List.mem_flatMap]
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  have b1 : Nat.beq j k = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact jk
  have b2 : Nat.beq i k = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact ik
  rw [b1,Q.room P hj zj zn,Q.free P hj hk jk zj zk zn]
  refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr ij,?_⟩,rfl⟩
  rw [b2,Q.room P hi zi zn,Q.free P hi hk ik zi zk zn,Q.free P hi hj (by omega) zi zj zn,ok]
  rfl

/-- A checked record refutes the states it treats. -/
theorem check_sound {T : Tree} (gT : T.good = true) {D : List St} (hD : ∀ d ∈ D, ∀ φ, Ready K d φ → False) (c : Cert) (l : List St)
    (h : check W.n M.m T D c l = true) : ∀ s ∈ l, ∀ φ, Ready K s φ → False := by
  induction c generalizing l with
  | nil => cases l with
    | nil => intro s m; cases m
    | cons s l => simp [check] at h
  | red R c ih => cases l with
    | nil => simp [check] at h
    | cons s l =>
      rw [check,Bool.and_eq_true] at h
      intro t m φ Y
      rcases List.mem_cons.mp m with rfl|m
      · exact Y.reducible gT h.1
      · exact ih l h.2 t m φ Y
  | cite i c ih => cases l with
    | nil => simp [check] at h
    | cons s l =>
      rw [check,Bool.and_eq_true,decide_eq_true_iff] at h
      intro t m φ Y
      rcases List.mem_cons.mp m with rfl|m
      · exact hD t (List.mem_of_getElem? h.1) φ Y
      · exact ih l h.2 t m φ Y
  | grow q k c ik ih => cases l with
    | nil => simp [check] at h
    | cons s l =>
      rw [check] at h
      simp only [Bool.and_eq_true,Nat.blt_eq,List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
      intro t m φ Y
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨s',m',φ',G,z⟩ := Y.good.grow h1 h2
        exact ik _ h4 s' m' φ' ⟨G,[],.nil,by rw [z,h3]; exact .nil⟩
      · exact ih l h5 t m φ Y
  | site t k c ik ih => cases l with
    | nil => simp [check] at h
    | cons s l =>
      rw [check] at h
      simp only [Bool.and_eq_true,List.isEmpty_iff] at h
      obtain ⟨⟨⟨h1,h3⟩,h4⟩,h5⟩ := h
      intro t' m φ Y
      rcases List.mem_cons.mp m with rfl|m
      · unfold St.fresh at h1
        rw [Nat.blt_eq,St.count_eq'] at h1
        obtain ⟨u,hu,hn⟩ := Y.good.emb.fresh t h1
        have np : t.isP = false := by
          rw [← Bool.not_eq_true]
          intro p
          obtain ⟨j,hj,e⟩ := Y.good.named t p u hu
          exact hn j hj e
        exact ik _ h4 _ List.mem_cons_self _ ⟨Y.good.push np hu hn,[],.nil,by rw [h3]; exact .nil⟩
      · exact ih l h5 t' m φ Y
  | cut q k c ik ih => cases l with
    | nil => simp [check] at h
    | cons s l =>
      rw [check] at h
      simp only [Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
      intro t m φ Y
      rcases List.mem_cons.mp m with rfl|m
      · have all : ∀ u, ∃ j < t.len, φ j = u := by
          intro u
          cases p : (W.ty u).isP with
          | true => exact Y.good.named _ p u rfl
          | false =>
            refine Y.good.emb.named (W.ty u) ?_ u rfl
            have := List.all_eq_true.mp h3 (W.ty u) (by revert p; generalize W.ty u = x; cases x <;> simp [Ty.isP])
            rwa [Nat.ble_eq,St.count_eq'] at this
        obtain ⟨s',m',Y'⟩ := Y.cut all h1 h2
        exact ik _ h4 s' m' φ Y'
      · exact ih l h5 t m φ Y

/-- When every starting state is refuted, there is no configuration. -/
theorem refuted (K : Colors M) (ne : Nonempty W.S) {D : List St} (h : starts W.n D = true)
    (hD : ∀ d ∈ D, ∀ φ, Ready K d φ → False) : False := by
  obtain ⟨s,m,φ,S⟩ := starts_sound ne h
  refine hD s m φ ⟨⟨S.emb,S.full,S.named,?_,?_,?_,?_,?_⟩,[],.nil,by rw [S.zs]; exact .nil⟩
  all_goals simp [S.tm,S.em,S.es]

end SubcubicPacking.Search
