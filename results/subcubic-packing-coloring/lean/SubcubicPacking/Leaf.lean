-- A reducible pattern does not occur in a critical configuration.
import SubcubicPacking.Grow
import SubcubicPacking.AlonTarsi

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical

def Ob.map {S S' : Type} (f : S → S') : Ob S → Ob S'
  | .P s => .P (f s) | .E s t => .E (f s) (f t) | .Z s t u => .Z (f s) (f t) (f u)

/-- Adjacency that does not come from a common owner. -/
def Link {W : World} (M : Mates W) : Ob W.S → Ob W.S → Prop
  | .P s,.P t => W.r false s t ∨ ∃ u, W.r false s u ∧ W.r false u t
  | .P s,.E a b => M.mP s a b ∨ ∃ u, W.r false s u ∧ M.mP u a b
  | .E a b,.E c d => M.mE a b c d
  | _,_ => False

/-- The names that stand for vertices. -/
def Form {W : World} {Z : Type} (I : Z → W.S → Prop) : Ob W.S → Prop
  | .P s => (W.ty s).isP = true
  | .E s t => W.r true s t
  | .Z a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ z, I z a ∧ I z b ∧ I z c

/-- The object has degree at most five. -/
def Low {W : World} (M : Mates W) : Ob W.S → Prop
  | .P s => W.ty s ≠ X
  | .E s t => ∀ u, ¬ M.mP u s t
  | .Z _ _ _ => False

/-- The vertices of the critical graph, named by their owners. -/
structure Colors {W : World} (M : Mates W) where
  Z : Type
  I : Z → W.S → Prop
  cnt : ∀ s, ∃ l : List Z, l.Nodup ∧ l.length = (W.ty s).z ∧ ∀ z, z ∈ l ↔ I z s
  tri : ∀ z, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ s, I z s ↔ s = a ∨ s = b ∨ s = c
  two : ∀ z z' s t, I z s → I z t → I z' s → I z' t → s ≠ t → z = z'
  noE : ∀ z s t, I z s → I z t → ¬ W.r true s t
  oneC : ∀ z s t, I z s → I z t → W.ty s = C → W.ty t = C → s = t
  withC : ∀ z s, I z s → W.ty s = C → ∃ t, I z t ∧ (W.ty t = A ∨ W.ty t = T)
  V : Type
  v : Ob W.S → V
  adj : V → V → Prop
  irr : ∀ x, ¬ adj x x
  inj : ∀ o o', Form I o → Form I o' → v o = v o' → ∀ s, s ∈ o.sites → s ∈ o'.sites
  near : ∀ o o', Form I o → Form I o' → adj (v o) (v o') → (∃ s ∈ o.sites, s ∈ o'.sites) ∨ Link M o o' ∨ Link M o' o
  adjOf : ∀ o o', Form I o → Form I o' → v o ≠ v o' → (∃ s ∈ o.sites, s ∈ o'.sites) ∨ Link M o o' ∨ Link M o' o → adj (v o) (v o')
  /-- The degrees are at most six, and at most five at the low vertices. -/
  deg : ∀ o, Form I o → ∃ N : List V, (∀ x, adj (v o) x → x ∈ N) ∧ N.length ≤ 6 ∧ (Low M o → N.length ≤ 5)
  /-- A nonempty set of vertices that can be colored from every list system of the right sizes contradicts criticality. -/
  kill : ∀ R : List (Ob W.S), R ≠ [] → (∀ o ∈ R, Form I o) →
    (∀ L : Ob W.S → Finset (Fin 5),
      (∀ o ∈ R, ∀ N : List V, (∀ x, adj (v o) x → x ∈ R.map v ∨ x ∈ N) → 5 ≤ (L o).card + N.length) →
      ∃ f : Ob W.S → Fin 5, ∀ o ∈ R, f o ∈ L o ∧ ∀ o' ∈ R, adj (v o) (v o') → f o ≠ f o') → False

variable {W : World} {M : Mates W} {K : Colors M}

/-! ### Patterns -/

theorem Pat.colors {p : Pat} (g : p.good = true) (L : ℕ → Finset (Fin 5))
    (hL : ∀ v < p.length, ((List.range p.length).filter (p.adj v)).length ≤ (L v).card + if (p.getD v default).1 then 1 else 0) :
    p.length ≠ 0 ∧ ∃ f : ℕ → Fin 5, (∀ v < p.length, f v ∈ L v) ∧ ∀ u < p.length, ∀ v < p.length, u ≠ v → p.adj u v = true → f u ≠ f v := by
  unfold Pat.good at g
  dsimp only at g
  generalize hc : (fun v => ((List.range p.length).map p.cap).getD v 0) = cap at g
  generalize order p.adj cap p.length (List.range p.length) = o at g
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at g
  obtain ⟨⟨o0,o1⟩,o2⟩ := g
  refine ⟨o0,?_⟩
  have capv : ∀ v, v < p.length → cap v = p.cap v := by
    intro v hv
    rw [← hc]
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp only [List.getElem_map,List.getElem_range]
  have inR : ∀ v ∈ o, v < p.length := by
    intro v m
    have o2' := o2
    unfold alonTarsi at o2'
    rw [Bool.and_eq_true,Bool.and_eq_true] at o2'
    have := List.all_eq_true.mp o2'.1.2 v m
    rw [Bool.and_eq_true,Nat.blt_eq] at this
    by_contra q
    rw [← hc] at this
    dsimp only at this
    rw [List.getD_eq_default _ _ (by simpa using q)] at this
    omega
  have ino : ∀ v < p.length, v ∈ o := by
    intro v m
    have := List.all_eq_true.mp o1 v (List.mem_range.mpr m)
    rwa [List.contains_iff_mem] at this
  obtain ⟨f,f1,f2⟩ := alonTarsi_sound o2 L (by
    intro v m
    have hv := inR v m
    rw [capv v hv]
    have := hL v hv
    unfold Pat.cap
    revert this
    cases (p.getD v default).1 <;> simp <;> omega)
  have sym : ∀ u v, p.adj u v = p.adj v u := by
    intro u v
    unfold Pat.adj
    rcases Nat.lt_trichotomy u v with h|h|h
    · have h1 : Nat.blt u v = true := Nat.blt_eq.mpr h
      have h2 : Nat.blt v u = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
      rw [h1,h2]; rfl
    · rw [h]
    · have h1 : Nat.blt v u = true := Nat.blt_eq.mpr h
      have h2 : Nat.blt u v = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
      rw [h1,h2]; rfl
  refine ⟨f,fun v m => f1 v (ino v m),fun u hu v hv ne a => ?_⟩
  haveI : Std.Symm (fun u v => u ≠ v → p.adj u v = true → f u ≠ f v) := ⟨fun x y g n a e => g n.symm (by rwa [sym]) e.symm⟩
  exact List.Pairwise.forall_of_forall (R := fun u v => u ≠ v → p.adj u v = true → f u ≠ f v)
    (fun x _ n => absurd rfl n) (List.Pairwise.imp (S := fun u v => u ≠ v → p.adj u v = true → f u ≠ f v)
      (fun g _ => g) f2) (ino u hu) (ino v hv) ne a

theorem pattern_get (s : St) (O : List (Ob ℕ)) : (s.pattern O).length = O.length ∧ ∀ u (hu : u < O.length),
    ((s.pattern O).getD u default).1 = s.high O[u] ∧
    ∀ v (hv : v < O.length), u < v → ((s.pattern O).getD u default).2.getD (v-u-1) false = s.near O[u] O[v] := by
  induction O with
  | nil => exact ⟨rfl,fun u hu => by simp at hu⟩
  | cons a O ih =>
    refine ⟨by simp [St.pattern,ih.1],fun u hu => ?_⟩
    cases u with
    | zero =>
      refine ⟨by simp [St.pattern],fun v hv uv => ?_⟩
      obtain ⟨w,rfl⟩ : ∃ w, v = w+1 := ⟨v-1,by omega⟩
      have hw : w < O.length := by simpa using hv
      simp only [St.pattern,List.getD_cons_zero,Nat.sub_zero,Nat.add_sub_cancel,List.getElem_cons_zero,List.getElem_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simpa using hw),List.getElem_map]
    | succ u =>
      have hu' : u < O.length := by simpa using hu
      obtain ⟨h1,h2⟩ := ih.2 u hu'
      simp only [St.pattern,List.getD_cons_succ,List.getElem_cons_succ]
      refine ⟨h1,fun v hv uv => ?_⟩
      obtain ⟨w,rfl⟩ : ∃ w, v = w+1 := ⟨v-1,by omega⟩
      have hw : w < O.length := by simpa using hv
      have e : w+1-(u+1)-1 = w-u-1 := by omega
      rw [e,h2 w hw (by omega),List.getElem_cons_succ]

/-! ### Vertices of type `Z` -/

/-- The named vertices of type `Z`. -/
structure ZNamed (K : Colors M) (s : St) (φ : ℕ → W.S) (zl : List K.Z) : Prop where
  nd : zl.Nodup
  at_ : List.Forall₂ (fun (t : ℕ × ℕ × ℕ) z => (∀ m < s.len, K.I z (φ m) ↔ (t.1 = m ∨ t.2.1 = m ∨ t.2.2 = m)) ∧
    t.1 < s.len ∧ t.2.1 < s.len ∧ t.2.2 < s.len ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) s.zs zl

theorem ZNamed.count {s : St} {φ : ℕ → W.S} {zl : List K.Z} (Q : ZNamed K s φ zl) {i : ℕ} (hi : i < s.len) :
    (s.zs.filter fun z => z.1 == i || z.2.1 == i || z.2.2 == i).length = (zl.filter fun z => decide (K.I z (φ i))).length := by
  have := Q.at_
  generalize s.zs = l at this
  clear Q
  induction this with
  | nil => rfl
  | @cons t z _ _ a b ih =>
    have e := a.1 i hi
    rw [List.filter_cons,List.filter_cons]
    by_cases g : K.I z (φ i)
    · rw [if_pos (by simpa [or_assoc] using e.mp g),if_pos (by simpa using g),List.length_cons,List.length_cons,ih]
    · rw [if_neg (by have := mt e.mpr g; simpa [or_assoc] using this),if_neg (by simpa using g),ih]

/-- The vertices of type `Z` at a site that have no name. -/
theorem ZNamed.unnamed {s : St} {φ : ℕ → W.S} {zl : List K.Z} (P : Good M s φ) (Q : ZNamed K s φ zl) {i : ℕ} (hi : i < s.len) :
    ∃ l : List K.Z, l.length = (s.t i).z - (s.zs.filter fun z => z.1 == i || z.2.1 == i || z.2.2 == i).length ∧
      (∀ z, z ∈ l ↔ K.I z (φ i) ∧ z ∉ zl) := by
  obtain ⟨l,ln,ll,lm⟩ := K.cnt (φ i)
  refine ⟨l.filter fun z => !decide (z ∈ zl),?_,fun z => by simp [lm]⟩
  rw [Q.count hi,← P.emb.ty i hi,← ll]
  have a := List.length_eq_length_filter_add (l := l) (fun z => decide (z ∈ zl))
  have b : (l.filter fun z => decide (z ∈ zl)).length = (zl.filter fun z => decide (K.I z (φ i))).length := by
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (ln.filter _) (Q.nd.filter _)]
    intro z; simp [lm,and_comm]
  omega

/-- A state with named vertices of type `Z`. -/
structure Ready (K : Colors M) (s : St) (φ : ℕ → W.S) : Prop where
  good : Good M s φ
  zs : ∃ zl, ZNamed K s φ zl

variable {s : St} {φ : ℕ → W.S}

/-- What a numbered object of the state is. -/
def Is (s : St) (c : ℕ) : Ob ℕ → Prop
  | .P i => c < 32 ∧ i = c ∧ i < s.len ∧ (s.t i).isP = true
  | .E a b => 32 ≤ c ∧ c < 64 ∧ ∃ h : c - 32 < s.es.length, s.es[c-32] = (a,b)
  | .Z a b d => 64 ≤ c ∧ ∃ h : c - 64 < s.zs.length, s.zs[c-64] = (a,b,d)

theorem obj_is {c : ℕ} (h : s.okOb (s.obj c) = true) : Is s c (s.obj c) := by
  unfold St.obj at h ⊢
  cases h1 : Nat.blt c 32
  · rw [h1,cond_false] at h
    rw [cond_false]
    rw [← Bool.not_eq_true,Nat.blt_eq] at h1
    cases h2 : Nat.blt c 64
    · rw [h2,cond_false] at h
      rw [cond_false]
      rw [← Bool.not_eq_true,Nat.blt_eq] at h2
      rw [nth_eq] at h ⊢
      by_cases l : c - 64 < s.zs.length
      · rw [List.getD_eq_getElem _ _ l]
        exact ⟨by omega,l,rfl⟩
      · rw [List.getD_eq_default _ _ (by omega)] at h
        simp [St.okOb] at h
    · rw [h2,cond_true] at h
      rw [cond_true]
      rw [Nat.blt_eq] at h2
      dsimp only at h ⊢
      rw [nth_eq] at h ⊢
      by_cases l : c - 32 < s.es.length
      · rw [List.getD_eq_getElem _ _ l]
        exact ⟨by omega,h2,l,rfl⟩
      · rw [List.getD_eq_default _ _ (by omega)] at h
        simp [St.okOb] at h
  · rw [h1,cond_true] at h
    rw [cond_true]
    rw [Nat.blt_eq] at h1
    unfold St.okOb at h
    dsimp only at h
    rw [St.typ_eq] at h
    refine ⟨h1,rfl,?_,h⟩
    by_contra l
    unfold St.t at h
    rw [List.getD_eq_default _ _ (by unfold St.len at l; omega)] at h
    cases h

theorem map_sites (o : Ob ℕ) : (o.map φ).sites = o.sites.map φ := by cases o <;> rfl

theorem Ready.valid (Y : Ready K s φ) {c : ℕ} {o : Ob ℕ} (h : Is s c o) : Form K.I (o.map φ) ∧ ∀ i ∈ o.sites, i < s.len := by
  have P := Y.good
  cases o with
  | P i =>
    refine ⟨show (W.ty (φ i)).isP = true by rw [P.emb.ty i h.2.2.1]; exact h.2.2.2,?_⟩
    intro j hj; simp only [Ob.sites,List.mem_singleton] at hj; have := h.2.2.1; omega
  | E a b =>
    obtain ⟨_,_,l,e⟩ := h
    have := P.emb.rel true (a,b) (e ▸ List.getElem_mem l)
    refine ⟨this.2.2,?_⟩
    dsimp only at this
    intro j hj; simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false] at hj; omega
  | Z a b d =>
    obtain ⟨_,l,e⟩ := h
    obtain ⟨zl,Q⟩ := Y.zs
    obtain ⟨len,g⟩ := List.forall₂_iff_get.mp Q.at_
    have h := g _ l (len ▸ l)
    simp only [List.get_eq_getElem,e] at h
    generalize zl[c-64]'(len ▸ l) = z at h
    obtain ⟨q,b',c',d',n1,n2,n3⟩ := h
    have inj := P.emb.inj
    refine ⟨⟨fun q => n1 (inj _ b' _ c' q),fun q => n2 (inj _ b' _ d' q),fun q => n3 (inj _ c' _ d' q),z,
      (q _ b').mpr (.inl rfl),(q _ c').mpr (.inr (.inl rfl)),(q _ d').mpr (.inr (.inr rfl))⟩,?_⟩
    intro j hj; simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> assumption

/-- Different numbers name different vertices. -/
theorem Ready.inj (Y : Ready K s φ) {c c' : ℕ} {o o' : Ob ℕ} (h : Is s c o) (h' : Is s c' o')
    (e : K.v (o.map φ) = K.v (o'.map φ)) : c = c' := by
  have P := Y.good
  obtain ⟨f,l⟩ := Y.valid h; obtain ⟨f',l'⟩ := Y.valid h'
  have sub : ∀ i ∈ o.sites, i ∈ o'.sites := by
    intro i hi
    have := K.inj _ _ f f' e (φ i) (by rw [map_sites]; exact List.mem_map_of_mem hi)
    rw [map_sites] at this
    obtain ⟨j,hj,q⟩ := List.mem_map.mp this
    exact P.emb.inj j (l' j hj) i (l i hi) q ▸ hj
  have sub' : ∀ i ∈ o'.sites, i ∈ o.sites := by
    intro i hi
    have := K.inj _ _ f' f e.symm (φ i) (by rw [map_sites]; exact List.mem_map_of_mem hi)
    rw [map_sites] at this
    obtain ⟨j,hj,q⟩ := List.mem_map.mp this
    exact P.emb.inj j (l j hj) i (l' i hi) q ▸ hj
  have eE : ∀ {c a b}, Is s c (.E a b) → a < b := fun {c a b} h => by
    obtain ⟨_,_,l,e⟩ := h; exact (P.emb.rel true (a,b) (e ▸ List.getElem_mem l)).1
  have zD : ∀ {c a b d}, Is s c (.Z a b d) → a ≠ b ∧ a ≠ d ∧ b ≠ d := fun {c a b d} h => by
    have := (Y.valid h).1
    exact ⟨fun q => this.1 (congrArg φ q),fun q => this.2.1 (congrArg φ q),fun q => this.2.2.1 (congrArg φ q)⟩
  cases o with
  | P i =>
    cases o' with
    | P j => simp only [Ob.sites,List.mem_singleton,forall_eq] at sub; exact h.2.1.symm.trans (sub.trans h'.2.1)
    | E a b =>
      have := eE h'
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub'; omega
    | Z a b d =>
      have := zD h'
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub'; omega
  | E a b =>
    cases o' with
    | P j =>
      have := eE h
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub; omega
    | E a' b' =>
      have q := eE h; have q' := eE h'
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub sub'
      have e1 : a = a' := by omega
      have e2 : b = b' := by omega
      subst e1; subst e2
      obtain ⟨h1,h2,l1,g1⟩ := h; obtain ⟨h1',h2',l1',g1'⟩ := h'
      have := (P.emb.nd true).getElem_inj_iff.mp (g1.trans g1'.symm)
      omega
    | Z a' b' d =>
      have := zD h'
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub'; omega
  | Z a b d =>
    have dd := zD h
    cases o' with
    | P j => simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub; omega
    | E a' b' => simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub; omega
    | Z a' b' d' =>
      obtain ⟨h1,l1,g1⟩ := h; obtain ⟨h1',l1',g1'⟩ := h'
      obtain ⟨zl,Q⟩ := Y.zs
      obtain ⟨len,g⟩ := List.forall₂_iff_get.mp Q.at_
      have q := (g _ l1 (len ▸ l1)); have q' := (g _ l1' (len ▸ l1'))
      simp only [List.get_eq_getElem,g1] at q
      simp only [List.get_eq_getElem,g1'] at q'
      simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] at sub
      have m : ∀ i, i < s.len → (i = a ∨ i = b) → K.I (zl[c'-64]'(len ▸ l1')) (φ i) := by
        intro i hi hh
        rw [q'.1 i hi]
        rcases hh with rfl|rfl
        · exact sub.1.imp Eq.symm (Or.imp Eq.symm Eq.symm)
        · exact sub.2.1.imp Eq.symm (Or.imp Eq.symm Eq.symm)
      have z := K.two _ _ (φ a) (φ b) ((q.1 a q.2.1).mpr (.inl rfl)) ((q.1 b q.2.2.1).mpr (.inr (.inl rfl)))
        (m a q.2.1 (.inl rfl)) (m b q.2.2.1 (.inr rfl)) (fun r => dd.1 (P.emb.inj _ q.2.1 _ q.2.2.1 r))
      have := Q.nd.getElem_inj_iff.mp z
      omega

/-- The two sides of adjacency in the configuration. -/
def Near (M : Mates W) (a b : Ob W.S) : Prop := (∃ s ∈ a.sites, s ∈ b.sites) ∨ Link M a b ∨ Link M b a

theorem Good.nearPE (P : Good M s φ) {i a b : ℕ} (hi : i < s.len) (he : (a,b) ∈ s.es) :
    s.nearPE i a b = true ↔ Near M ((Ob.P i).map φ) ((Ob.E a b).map φ) := by
  have be := P.emb.rel true _ he
  dsimp only at be
  have st : (∃ s ∈ ((Ob.P i).map φ).sites, s ∈ ((Ob.E a b).map φ).sites) ↔ a = i ∨ b = i := by
    simp only [Ob.map,Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,exists_eq_left]
    constructor
    · rintro (q|q)
      · exact .inl (P.emb.inj _ hi _ (by omega) q).symm
      · exact .inr (P.emb.inj _ hi _ (by omega) q).symm
    · rintro (rfl|rfl) <;> simp
  have li : Link M ((Ob.P i).map φ) ((Ob.E a b).map φ) ↔ ∃ x ∈ s.tm, x.2 = (a,b) ∧ (x.1 = i ∨ St.has s.pa i x.1 = true) := by
    change (M.mP (φ i) (φ a) (φ b) ∨ ∃ u, W.r false (φ i) u ∧ M.mP u (φ a) (φ b)) ↔ _
    constructor
    · rintro (h|⟨u,h1,h2⟩)
      · obtain ⟨x,hx,q,e⟩ := P.tmC _ he _ h
        exact ⟨x,hx,q,.inl (P.emb.inj _ (P.tmS x hx).1 _ hi e)⟩
      · obtain ⟨x,hx,q,rfl⟩ := P.tmC _ he _ h2
        exact ⟨x,hx,q,.inr ((P.has hi (P.tmS x hx).1).mpr h1)⟩
    · rintro ⟨x,hx,q,h⟩
      obtain ⟨x1,x2,x3⟩ := P.tmS x hx
      rw [q] at x3
      rcases h with rfl|h
      · exact .inl x3
      · exact .inr ⟨_,(P.has hi x1).mp h,x3⟩
  have no : ¬ Link M ((Ob.E a b).map φ) ((Ob.P i).map φ) := fun h => h
  unfold Near
  rw [st,li,or_iff_left no]
  unfold St.nearPE
  cases h1 : Nat.beq a i
  · rw [cond_false]
    have h1' : a ≠ i := by rw [← Bool.not_eq_true,Nat.beq_eq] at h1; exact h1
    cases h2 : Nat.beq b i
    · have h2' : b ≠ i := by rw [← Bool.not_eq_true,Nat.beq_eq] at h2; exact h2
      rw [cond_false,any_iff]
      simp only [h1',h2',false_or,Bool.and_eq_true,same_iff]
      refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [adj_eq]
      cases h3 : Nat.beq x.1 i
      · have : x.1 ≠ i := by rw [← Bool.not_eq_true,Nat.beq_eq] at h3; exact h3
        simp [this]
      · rw [Nat.beq_eq] at h3; simp [h3]
    · rw [Nat.beq_eq] at h2; simp [h2]
  · rw [Nat.beq_eq] at h1; simp [h1]

theorem Near.symm {a b : Ob W.S} (h : Near M a b) : Near M b a :=
  h.imp (fun ⟨s,x,y⟩ => ⟨s,y,x⟩) Or.symm

/-- The state knows which of its objects are adjacent. -/
theorem Ready.near (Y : Ready K s φ) {c c' : ℕ} {a b : Ob ℕ} (ha : Is s c a) (hb : Is s c' b) (ne : c ≠ c') :
    s.near a b = true ↔ Near M (a.map φ) (b.map φ) := by
  have P := Y.good
  have em : ∀ {c x y}, Is s c (.E x y) → (x,y) ∈ s.es := fun ⟨_,_,l,e⟩ => e ▸ List.getElem_mem l
  have share : ∀ {c c' : ℕ} {a b : Ob ℕ}, Is s c a → Is s c' b → ((any (fun i => any (Nat.beq i) b.sites) a.sites = true) ↔
      ∃ s ∈ (a.map φ).sites, s ∈ (b.map φ).sites) := by
    intro c c' a b ha hb
    have la := (Y.valid ha).2; have lb := (Y.valid hb).2
    rw [any_iff,map_sites,map_sites]
    simp only [any_iff,Nat.beq_eq,List.mem_map]
    constructor
    · rintro ⟨i,hi,j,hj,rfl⟩; exact ⟨_,⟨i,hi,rfl⟩,i,hj,rfl⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,j,hj,e⟩
      exact ⟨i,hi,j,hj,(P.emb.inj _ (lb j hj) _ (la i hi) e).symm⟩
  have onlyShare : ∀ {c c' : ℕ} {a b : Ob ℕ}, Is s c a → Is s c' b → s.near a b = any (fun i => any (Nat.beq i) b.sites) a.sites →
      ¬ Link M (a.map φ) (b.map φ) → ¬ Link M (b.map φ) (a.map φ) → (s.near a b = true ↔ Near M (a.map φ) (b.map φ)) := by
    intro c c' a b ha hb e n1 n2
    rw [e,share ha hb]
    unfold Near
    rw [or_iff_left]
    rintro (h|h)
    · exact n1 h
    · exact n2 h
  cases a with
  | Z x y z => exact onlyShare ha hb (by cases b <;> rfl) (fun h => by cases b <;> exact h) (fun h => by cases b <;> exact h)
  | P i =>
    cases b with
    | Z x y z => exact onlyShare ha hb rfl (fun h => h) (fun h => h)
    | E x y => exact P.nearPE ha.2.2.1 (em hb)
    | P j =>
      have hi := ha.2.2.1; have hj := hb.2.2.1
      have ij : i ≠ j := fun q => ne (ha.2.1.symm.trans (q.trans hb.2.1))
      have l1 : ∀ {i j}, i < s.len → j < s.len → (Link M ((Ob.P i).map φ) ((Ob.P j).map φ) ↔
          St.has s.pa i j = true ∨ ∃ u ∈ St.nbrs s.pa i, St.has s.pa j u = true) := by
        intro i j hi hj
        change (W.r false (φ i) (φ j) ∨ ∃ u, W.r false (φ i) u ∧ W.r false u (φ j)) ↔ _
        rw [P.has hi hj]
        refine or_congr Iff.rfl ⟨?_,?_⟩
        · rintro ⟨u,h1,h2⟩
          obtain ⟨k,hk,rfl,hh⟩ := P.full i hi hi u h1
          exact ⟨k,(mem_nbrs _ _ _).mpr hh,(P.has hj hk).mpr (W.sym _ _ _ h2)⟩
        · rintro ⟨u,h1,h2⟩
          have g := P.emb.has (b := false) ((mem_nbrs _ _ _).mp h1)
          exact ⟨φ u,g.2.2,W.sym _ _ _ ((P.has hj g.2.1).mp h2)⟩
      have sy : Link M ((Ob.P j).map φ) ((Ob.P i).map φ) → Link M ((Ob.P i).map φ) ((Ob.P j).map φ) := by
        rintro (h|⟨u,h1,h2⟩)
        · exact .inl (W.sym _ _ _ h)
        · exact .inr ⟨u,W.sym _ _ _ h2,W.sym _ _ _ h1⟩
      have nsh : ¬ ∃ s ∈ ((Ob.P i).map φ).sites, s ∈ ((Ob.P j).map φ).sites := by
        rintro ⟨u,h1,h2⟩
        simp only [Ob.map,Ob.sites,List.mem_singleton] at h1 h2
        exact ij (P.emb.inj _ hi _ hj (h1.symm.trans h2))
      unfold Near
      rw [or_iff_right nsh,or_iff_left_of_imp sy,l1 hi hj]
      change (bif adj s.pa i j then true else any (adj s.pa j) (nbs s.pa i)) = true ↔ _
      rw [adj_eq]
      cases St.has s.pa i j
      · rw [cond_false,any_iff,nbs_eq]; simp only [adj_eq,Bool.false_eq_true,false_or]
      · simp
  | E x y =>
    have he := em ha
    cases b with
    | Z x y z => exact onlyShare ha hb rfl (fun h => h) (fun h => h)
    | P j =>
      change s.nearPE j x y = true ↔ _
      rw [P.nearPE hb.2.2.1 he]
      exact ⟨Near.symm,Near.symm⟩
    | E x' y' =>
      have hf := em hb
      have b1 := P.emb.rel true _ he; have b2 := P.emb.rel true _ hf
      dsimp only at b1 b2
      have l1 : Link M ((Ob.E x y).map φ) ((Ob.E x' y').map φ) ↔ ((x,y),(x',y')) ∈ s.em ∨ ((x',y'),(x,y)) ∈ s.em := by
        change M.mE (φ x) (φ y) (φ x') (φ y') ↔ _
        constructor
        · exact P.emC _ he _ hf
        · rintro (h|h)
          · exact (P.emS _ h).2.2
          · exact (M.symE _ _ _ _ (P.emS _ h).2.2).1
      have sy : Link M ((Ob.E x' y').map φ) ((Ob.E x y).map φ) → Link M ((Ob.E x y).map φ) ((Ob.E x' y').map φ) :=
        fun h => (M.symE _ _ _ _ h).1
      unfold Near
      rw [or_iff_left_of_imp sy,l1,← share ha hb]
      have sh : any (fun i => any (Nat.beq i) (Ob.E x' y').sites) (Ob.E x y).sites = true ↔
          ends (x',y') x = true ∨ ends (x',y') y = true := by
        rw [any_iff]
        simp only [any_iff,Nat.beq_eq,ends_iff,Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,exists_eq_or_imp,exists_eq_left]
        constructor <;> rintro ((h|h)|(h|h)) <;> simp [h]
      rw [sh]
      change (bif ends (x',y') x then true else bif ends (x',y') y then true else any _ s.em) = true ↔ _
      cases ends (x',y') x
      · cases ends (x',y') y
        · simp only [cond_false,Bool.false_eq_true,false_or,any_iff]
          constructor
          · rintro ⟨q,hq,h⟩
            cases h3 : same q.1 (x,y)
            · rw [h3,cond_false,Bool.and_eq_true,same_iff,same_iff] at h
              exact .inr (by rw [← h.1,← h.2]; exact hq)
            · rw [h3,cond_true,same_iff] at h
              rw [same_iff] at h3
              exact .inl (by rw [← h3,← h]; exact hq)
          · have r : ∀ e, same e e = true := fun e => (same_iff e e).mpr rfl
            rintro (h|h)
            · exact ⟨_,h,by simp [r]⟩
            · refine ⟨_,h,?_⟩
              cases h3 : same (x',y') (x,y)
              · simp [r]
              · rw [same_iff] at h3; simp [h3,r]
        · simp
      · simp

/-- A state with a reducible pattern does not occur. -/
theorem Ready.reducible (Y : Ready K s φ) {P : Tree} (gP : P.good = true) {R : List ℕ} (h : s.reducible P R = true) : False := by
  have G := Y.good
  unfold St.reducible at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true,distinct_iff,List.all_eq_true] at h
  obtain ⟨⟨nd,ok⟩,h⟩ := h
  have pg := Tree.has_good gP h
  clear h
  generalize hO : R.map s.obj = O at ok pg
  have Ol : O.length = R.length := by rw [← hO,List.length_map]
  have ois : ∀ v (hv : v < O.length), Is s (R[v]'(Ol ▸ hv)) O[v] := by
    intro v hv
    have e : O[v] = s.obj (R[v]'(Ol ▸ hv)) := by simp [← hO]
    have := ok O[v] (List.getElem_mem hv)
    rw [e] at this ⊢
    exact obj_is this
  obtain ⟨pl,pt⟩ := pattern_get s O
  generalize s.pattern O = p at pg pl pt
  let o' : ℕ → Ob W.S := fun v => (O.getD v default).map φ
  have oe : ∀ v (hv : v < O.length), o' v = O[v].map φ := fun v hv => by simp only [o']; rw [List.getD_eq_getElem _ _ hv]
  have fm : ∀ v < O.length, Form K.I (o' v) := fun v hv => by rw [oe v hv]; exact (Y.valid (ois v hv)).1
  have inj : ∀ u < O.length, ∀ v < O.length, K.v (o' u) = K.v (o' v) → u = v := by
    intro u hu v hv e
    rw [oe u hu,oe v hv] at e
    exact nd.getElem_inj_iff.mp (Y.inj (ois u hu) (ois v hv) e)
  have padj : ∀ u < O.length, ∀ v < O.length, u ≠ v → (p.adj u v = true ↔ K.adj (K.v (o' u)) (K.v (o' v))) := by
    have key : ∀ u (hu : u < O.length) v (hv : v < O.length), u ≠ v →
        (Near M (O[u].map φ) (O[v].map φ) ↔ K.adj (K.v (o' u)) (K.v (o' v))) := by
      intro u hu v hv ne
      rw [← oe u hu,← oe v hv]
      exact ⟨K.adjOf _ _ (fm u hu) (fm v hv) fun e => ne (inj u hu v hv e),K.near _ _ (fm u hu) (fm v hv)⟩
    intro u hu v hv ne
    have rn : R[u]'(Ol ▸ hu) ≠ R[v]'(Ol ▸ hv) := fun e => ne (nd.getElem_inj_iff.mp e)
    unfold Pat.adj
    rcases Nat.lt_or_gt_of_ne ne with g|g
    · rw [Nat.blt_eq.mpr g,cond_true,(pt u hu).2 v hv g,Y.near (ois u hu) (ois v hv) rn]
      exact key u hu v hv ne
    · have h2 : Nat.blt u v = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
      rw [h2,cond_false,Nat.blt_eq.mpr g,cond_true,(pt v hv).2 u hu g,Y.near (ois v hv) (ois u hu) rn.symm]
      exact ⟨fun h => (key u hu v hv ne).mp h.symm,fun h => ((key u hu v hv ne).mpr h).symm⟩
  have pself : ∀ u, p.adj u u = false := by
    intro u; unfold Pat.adj
    have h2 : Nat.blt u u = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; omega
    rw [h2]; rfl
  have low : ∀ v (hv : v < O.length), s.high O[v] = false → Low M (o' v) := by
    intro v hv h
    rw [oe v hv]
    have i := ois v hv
    revert i h
    generalize O[v] = o
    intro h i
    cases o with
    | P j =>
      change W.ty (φ j) ≠ X
      rw [G.emb.ty j i.2.2.1]
      change (s.typ j).isX = false at h
      rw [St.typ_eq] at h
      intro e; rw [e] at h; cases h
    | E a b =>
      intro u m
      obtain ⟨_,_,l,e⟩ := i
      obtain ⟨x,hx,q,_⟩ := G.tmC (a,b) (e ▸ List.getElem_mem l) u m
      change s.mated (a,b) = false at h
      rw [← Bool.not_eq_true,St.mated_iff] at h
      exact h ⟨x,hx,q⟩
    | Z a b d => cases h
  have pn : O.length ≠ 0 := by
    intro e
    unfold Pat.good at pg
    dsimp only at pg
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq,pl] at pg
    exact pg.1.1 e
  let R' := (List.range O.length).map o'
  have mR : ∀ o ∈ R', ∃ v < O.length, o' v = o := fun o m => by
    obtain ⟨v,hv,e⟩ := List.mem_map.mp m; exact ⟨v,List.mem_range.mp hv,e⟩
  refine K.kill R' (fun e => pn (by simpa [R'] using e)) (fun o m => by obtain ⟨v,hv,rfl⟩ := mR o m; exact fm v hv) fun L hL => ?_
  obtain ⟨_,f,f1,f2⟩ := Pat.colors pg (fun v => L (o' v)) (fun v hv => by
    have hv' : v < O.length := pl ▸ hv
    obtain ⟨N,n1,n2,n3⟩ := K.deg _ (fm v hv')
    have c := hL (o' v) (List.mem_map_of_mem (List.mem_range.mpr hv')) (N.filter fun x => decide (x ∉ R'.map K.v)) (fun x a => by
      by_cases m : x ∈ R'.map K.v
      · exact .inl m
      · exact .inr (List.mem_filter.mpr ⟨n1 x a,decide_eq_true m⟩))
    have i : ((List.range p.length).filter (p.adj v)).length ≤ (N.filter fun x => decide (x ∈ R'.map K.v)).length := by
      rw [← List.length_map fun w => K.v (o' w)]
      refine (List.subperm_of_subset (List.Nodup.map_on (fun x hx y hy e => ?_) (List.nodup_range.filter _)) fun x m => ?_).length_le
      · rw [List.mem_filter,List.mem_range,pl] at hx hy
        exact inj x hx.1 y hy.1 e
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
        rw [List.mem_filter,List.mem_range,pl] at hw
        have ne : v ≠ w := by rintro rfl; rw [pself] at hw; exact absurd hw.2 (by simp)
        exact List.mem_filter.mpr ⟨n1 _ ((padj v hv' w hw.1 ne).mp hw.2),
          decide_eq_true (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr hw.1)))⟩
    have t := List.length_eq_length_filter_add (l := N) (fun x => decide (x ∈ R'.map K.v))
    have t' : (N.filter fun x => !decide (x ∈ R'.map K.v)) = N.filter fun x => decide (x ∉ R'.map K.v) := by
      apply List.filter_congr; intro x _; exact (decide_not ..).symm
    rw [t'] at t
    rw [(pt v hv').1]
    have := n3
    cases h : s.high O[v]
    · have := n3 (low v hv' h)
      rw [if_neg (by simp)]; omega
    · rw [if_pos rfl]; omega)
  have ch : ∀ o : Ob W.S, ∃ v, o ∈ R' → v < O.length ∧ o' v = o := by
    intro o
    by_cases m : o ∈ R'
    · obtain ⟨v,h⟩ := mR o m; exact ⟨v,fun _ => h⟩
    · exact ⟨0,fun h => absurd h m⟩
  choose g hg using ch
  refine ⟨fun o => f (g o),fun o m => ?_⟩
  obtain ⟨hv,e⟩ := hg o m
  refine ⟨by have := f1 (g o) (pl ▸ hv); rwa [e] at this,fun o2 m2 a => ?_⟩
  obtain ⟨hw,e2⟩ := hg o2 m2
  have ne : g o ≠ g o2 := by
    intro q
    rw [q,e2] at e
    subst e
    exact K.irr _ a
  refine f2 _ (pl ▸ hv) _ (pl ▸ hw) ne ((padj _ hv _ hw ne).mpr ?_)
  rw [e,e2]; exact a

end SubcubicPacking.Search
