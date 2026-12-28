-- Adding one edge to a state, with its mate.
import SubcubicPacking.Mates

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical
variable {W : World} {M : Mates W} {s : St} {φ : ℕ → W.S}

theorem foldr_map {α β : Type} (g : α → β) (l : List α) (t : List β) :
    l.foldr (fun a t => g a :: t) t = l.map g ++ t := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem mem_withMate (s : St) (e : ℕ × ℕ) (o : Bool) (fs : List (ℕ × ℕ)) (us : List ℕ) (l : List St) (x : St) :
    x ∈ s.withMate e o fs us l ↔ (o = true ∧ x = { s with es := e :: s.es }) ∨
      (∃ f ∈ fs, (ends e f.1 = false ∧ ends e f.2 = false) ∧ x = { s with es := e :: s.es, em := (e,f) :: s.em }) ∨
      ((s.roomM e.1 = true ∧ s.roomM e.2 = true) ∧ ∃ u ∈ us, s.mateOK u e = true ∧ x = { s with es := e :: s.es, tm := (u,e.1,e.2) :: s.tm }) ∨
      x ∈ l := by
  unfold St.withMate
  dsimp only
  rw [foldr_map,foldr_map]
  have key : ∀ (b c : Bool) (A B : List St), (x ∈ (bif b && c then A ++ B else B)) ↔ ((b = true ∧ c = true) ∧ x ∈ A) ∨ x ∈ B := by
    intro b c A B; cases b <;> cases c <;> simp
  have fin : x ∈ ((fs.filter fun f => !ends e f.1 && !ends e f.2).map fun f => { s with es := e :: s.es, em := (e,f) :: s.em }) ++
      (bif s.roomM e.1 && s.roomM e.2 then
        ((us.filter fun u => s.mateOK u e).map fun u => { s with es := e :: s.es, tm := (u,e.1,e.2) :: s.tm }) ++ l else l) ↔
      (∃ f ∈ fs, (ends e f.1 = false ∧ ends e f.2 = false) ∧ x = { s with es := e :: s.es, em := (e,f) :: s.em }) ∨
      ((s.roomM e.1 = true ∧ s.roomM e.2 = true) ∧ ∃ u ∈ us, s.mateOK u e = true ∧ x = { s with es := e :: s.es, tm := (u,e.1,e.2) :: s.tm }) ∨
      x ∈ l := by
    rw [List.mem_append,key,List.mem_map,List.mem_map]
    refine or_congr (exists_congr fun f => ?_) (or_congr (and_congr Iff.rfl (exists_congr fun u => ?_)) Iff.rfl)
    · rw [List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',and_assoc]
      exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)
    · rw [List.mem_filter,and_assoc]
      exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)
  cases o
  · rw [cond_false,fin]; simp
  · rw [cond_true,List.mem_cons,fin]; simp

theorem Emb.addE (E : Emb W s φ) {e : ℕ × ℕ} (lt : e.1 < e.2) (h2 : e.2 < s.len) (r : W.r true (φ e.1) (φ e.2)) (new : e ∉ s.es)
    (s' : St) (h : s'.ty = s.ty) (h' : s'.pa = s.pa) (h'' : s'.es = e :: s.es) : Emb W s' φ := by
  have l : s'.len = s.len := by unfold St.len; rw [h]
  refine ⟨fun i hi j hj => E.inj i (l ▸ hi) j (l ▸ hj),fun i hi => ?_,fun b f m => ?_,fun b => ?_⟩
  · unfold St.t; rw [h]; exact E.ty i (l ▸ hi)
  · rw [l]
    cases b
    · exact E.rel false f (by rw [St.rel] at m ⊢; exact h' ▸ m)
    · change f ∈ s'.es at m
      rw [h''] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨lt,h2,r⟩
      · exact E.rel true f m
  · cases b
    · have := E.nd false; unfold St.rel at this ⊢; exact h' ▸ this
    · change s'.es.Nodup
      rw [h'']; exact List.nodup_cons.mpr ⟨new,E.nd true⟩

/-- The mate of a new edge is one of those listed. -/
theorem Good.withMate (P : Good M s φ) {e : ℕ × ℕ} (lt : e.1 < e.2) (h2 : e.2 < s.len) (r : W.r true (φ e.1) (φ e.2)) (new : e ∉ s.es)
    {o : Bool} {fs : List (ℕ × ℕ)} {us : List ℕ} (l : List St) (ho : Good M { s with es := e :: s.es } φ → o = true)
    (hf : ∀ f ∈ s.es, s.openE f = true → f ∈ fs) (hu : ∀ u < s.len, s.openP u = true → u ∈ us) :
    ∃ s' ∈ s.withMate e o fs us l, Good M s' φ ∧ s'.zs = s.zs := by
  have h1 : e.1 < s.len := by omega
  -- an edge of the state is not the new one
  have ne : ∀ f ∈ s.es, ¬ ((φ f.1 = φ e.1 ∧ φ f.2 = φ e.2) ∨ (φ f.1 = φ e.2 ∧ φ f.2 = φ e.1)) := by
    intro f hf q
    have b := P.emb.rel true f hf
    rcases q with ⟨q1,q2⟩|⟨q1,q2⟩
    · exact new (Prod.ext (P.emb.inj _ (by omega) _ (by omega) q1) (P.emb.inj _ (by omega) _ (by omega) q2) ▸ hf)
    · have := P.emb.inj _ (by omega) _ (by omega) q1
      have := P.emb.inj _ (by omega) _ (by omega) q2
      omega
  have tmO : ∀ u, ∀ f ∈ s.es, M.mP u (φ f.1) (φ f.2) → ¬ M.mP u (φ e.1) (φ e.2) := fun u f hf a b => ne f hf (M.uniq _ _ _ _ _ b a)
  have wf : ∀ w, W.r false w w → False := fun w => W.irr _ _
  by_cases hm : ∃ u, M.mP u (φ e.1) (φ e.2)
  · obtain ⟨w,m⟩ := hm
    have wt := M.src _ _ _ m
    obtain ⟨u,hu',rfl⟩ := P.named (W.ty w) (by rcases wt with q|q <;> rw [q] <;> rfl) w rfl
    have op : s.openP u = true := by
      rw [St.openP_iff]
      refine ⟨by rw [← P.emb.ty u hu']; exact wt,?_⟩
      rintro x hx rfl
      obtain ⟨_,x2,x3⟩ := P.tmS x hx
      exact tmO _ _ x2 x3 m
    let s' : St := { s with es := e :: s.es, tm := (u,e.1,e.2) :: s.tm }
    have G : Good M s' φ := by
      refine ⟨P.emb.addE lt h2 r new s' rfl rfl rfl,P.full,P.named,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨hu',List.mem_cons_self,m⟩
        · obtain ⟨a,b,c⟩ := P.tmS x hx
          exact ⟨a,List.mem_cons_of_mem _ b,c⟩
      · intro f hf v mv
        rcases List.mem_cons.mp hf with rfl|hf
        · exact ⟨_,List.mem_cons_self,rfl,M.one _ _ _ _ m mv⟩
        · obtain ⟨x,a,b⟩ := P.tmC f hf v mv
          exact ⟨x,List.mem_cons_of_mem _ a,b⟩
      · refine List.nodup_cons.mpr ⟨fun q => ?_,P.tmN⟩
        obtain ⟨x,hx,q⟩ := List.mem_map.mp q
        have q : x.2 = e := q
        exact new (q ▸ (P.tmS x hx).2.1)
      · intro x hx
        obtain ⟨a,b,c⟩ := P.emS x hx
        exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩
      · intro f hf g hg mm
        rcases List.mem_cons.mp hf with rfl|hf
        · exact absurd m (M.notE _ _ _ _ mm _)
        rcases List.mem_cons.mp hg with rfl|hg
        · exact absurd m (M.notE _ _ _ _ (M.symE _ _ _ _ mm).1 _)
        · exact P.emC f hf g hg mm
    refine ⟨s',(mem_withMate ..).mpr (.inr (.inr (.inl ⟨?_,u,hu u hu' op,P.mate hu' h1 h2 m,rfl⟩))),G,rfl⟩
    have key : ∀ i < s.len, ends e i = true → s.roomM i = true := by
      intro i hi ei
      unfold St.roomM
      rw [Bool.or_eq_true]
      by_cases tx : s.t i = T ∨ s.t i = X
      · right
        have := G.room (i := i) hi tx
        rw [ends_iff] at ei
        rw [Nat.blt_eq,cnt_eq,cnt_eq,nbs_eq]
        have e1 : (s'.tm.filter fun x => x.2.1 == i || x.2.2 == i).length = (s.tm.filter fun x => ends x.2 i).length + 1 := by
          change (((u,e.1,e.2) :: s.tm).filter _).length = _
          rw [List.filter_cons,if_pos (by simpa using ei),List.length_cons]
          congr 2
          apply List.filter_congr
          intro x _
          rw [Bool.eq_iff_iff,ends_iff]; simp
        have e2 : ((St.nbrs s'.pa i).filter s'.isX).length = ((St.nbrs s.pa i).filter fun u => (s.typ u).isX).length := by
          congr 1
          apply List.filter_congr
          intro v _
          rw [St.typ_eq]
          change (s.t v == X) = _
          cases s.t v <;> rfl
        rw [e1,e2] at this
        omega
      · left
        rw [St.typ_eq]
        revert tx
        cases s.t i <;> simp [Ty.isT,Ty.isX]
    exact ⟨key _ h1 ((ends_iff _ _).mpr (.inl rfl)),key _ h2 ((ends_iff _ _).mpr (.inr rfl))⟩
  · push Not at hm
    obtain ⟨a,b,m,w,no,d1,d2,d3,d4⟩ := M.exE _ _ r hm
    by_cases hf' : ∃ f ∈ s.es, M.mE (φ e.1) (φ e.2) (φ f.1) (φ f.2)
    · obtain ⟨f,hfe,mf⟩ := hf'
      have mf' := (M.symE _ _ _ _ mf).1
      have dis : ∀ x y, (x = e.1 ∨ x = e.2) → (y = f.1 ∨ y = f.2) → x ≠ y := by
        have q := M.uniqE _ _ _ _ _ _ m mf
        have ea : ∀ x, (x = e.1 ∨ x = e.2) → φ x ≠ a ∧ φ x ≠ b := by
          rintro x (rfl|rfl)
          exacts [⟨d1,d2⟩,⟨d3,d4⟩]
        have fa : ∀ y, (y = f.1 ∨ y = f.2) → φ y = a ∨ φ y = b := by
          rintro y (rfl|rfl) <;> tauto
        rintro x y hx hy rfl
        have := ea x hx; have := fa x hy; tauto
      have op : s.openE f = true := by
        rw [St.openE_iff]
        refine ⟨?_,fun x hx => ?_⟩
        · rintro x hx rfl
          exact M.notE _ _ _ _ mf' _ (P.tmS x hx).2.2
        · obtain ⟨x1,x2,x3⟩ := P.emS x hx
          constructor
          · rintro rfl
            exact ne _ x2 (M.uniqE _ _ _ _ _ _ mf' x3)
          · rintro rfl
            exact ne _ x1 (M.uniqE _ _ _ _ _ _ mf' (M.symE _ _ _ _ x3).1)
      refine ⟨{ s with es := e :: s.es, em := (e,f) :: s.em },(mem_withMate ..).mpr (.inr (.inl ⟨f,hf f hfe op,?_,rfl⟩)),?_,rfl⟩
      · constructor
        · rw [← Bool.not_eq_true,ends_iff]
          rintro (q|q)
          · exact dis _ _ (.inl rfl) (.inl rfl) q
          · exact dis _ _ (.inr rfl) (.inl rfl) q
        · rw [← Bool.not_eq_true,ends_iff]
          rintro (q|q)
          · exact dis _ _ (.inl rfl) (.inr rfl) q
          · exact dis _ _ (.inr rfl) (.inr rfl) q
      · refine ⟨P.emb.addE lt h2 r new _ rfl rfl rfl,P.full,P.named,?_,?_,P.tmN,?_,?_⟩
        · intro x hx
          obtain ⟨a,b,c⟩ := P.tmS x hx
          exact ⟨a,List.mem_cons_of_mem _ b,c⟩
        · intro g hg v mv
          rcases List.mem_cons.mp hg with rfl|hg
          · exact absurd mv (hm v)
          · exact P.tmC g hg v mv
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hfe,mf⟩
          · obtain ⟨a,b,c⟩ := P.emS x hx
            exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩
        · have self : ∀ g ∈ e :: s.es, M.mE (φ e.1) (φ e.2) (φ g.1) (φ g.2) → g = f := by
            intro g hg mg
            have q := M.uniqE _ _ _ _ _ _ mf mg
            rcases List.mem_cons.mp hg with rfl|hg
            · exact absurd (by tauto) (ne f hfe)
            · exact P.emb.same hfe hg q
          intro g hg g' hg' mm
          rcases List.mem_cons.mp hg with rfl|hg1
          · exact .inl (self g' hg' mm ▸ List.mem_cons_self)
          rcases List.mem_cons.mp hg' with rfl|hg2
          · exact .inr (self g hg (M.symE _ _ _ _ mm).1 ▸ List.mem_cons_self)
          · exact (P.emC g hg1 g' hg2 mm).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · push Not at hf'
      have G : Good M { s with es := e :: s.es } φ := by
        refine ⟨P.emb.addE lt h2 r new _ rfl rfl rfl,P.full,P.named,?_,?_,P.tmN,?_,?_⟩
        · intro x hx
          obtain ⟨a,b,c⟩ := P.tmS x hx
          exact ⟨a,List.mem_cons_of_mem _ b,c⟩
        · intro g hg v mv
          rcases List.mem_cons.mp hg with rfl|hg
          · exact absurd mv (hm v)
          · exact P.tmC g hg v mv
        · intro x hx
          obtain ⟨a,b,c⟩ := P.emS x hx
          exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩
        · intro g hg g' hg' mm
          rcases List.mem_cons.mp hg with rfl|hg1 <;> rcases List.mem_cons.mp hg' with rfl|hg2
          · exfalso
            rcases M.uniqE _ _ _ _ _ _ m mm with q|q
            · exact d1 q.1
            · exact d2 q.1
          · exact absurd mm (hf' _ hg2)
          · exact absurd (M.symE _ _ _ _ mm).1 (hf' _ hg1)
          · exact P.emC g hg1 g' hg2 mm
      exact ⟨_,(mem_withMate ..).mpr (.inl ⟨ho G,rfl⟩),G,rfl⟩

/-- Adding a site. -/
theorem Good.push (P : Good M s φ) {t : Ty} (np : t.isP = false) {u : W.S} (hu : W.ty u = t) (hn : ∀ j < s.len, φ j ≠ u) :
    Good M { s with ty := s.ty ++ [t] } (fun i => if i < s.len then φ i else u) := by
  obtain ⟨t1,t2,t3⟩ := t_append s [t] { s with ty := s.ty ++ [t] } rfl
  simp only [List.length_singleton] at t3
  have ag : ∀ i < s.len, (fun i => if i < s.len then φ i else u) i = φ i := fun i hi => if_pos hi
  have E' := P.emb.push hu hn
  have es : ∀ e ∈ s.es, e.1 < s.len ∧ e.2 < s.len := fun e m => by have := P.emb.rel true e m; omega
  have nn : ∀ i, ¬ i < s.len → (fun i => if i < s.len then φ i else u) i = u := fun i hi => if_neg hi
  generalize (fun i => if i < s.len then φ i else u) = ψ at ag nn E' ⊢
  refine ⟨E',?_,?_,?_,?_,P.tmN,?_,?_⟩
  · intro i hi _ v w
    by_cases g : i < s.len
    · rw [ag i g] at w
      obtain ⟨j,hj,ej,hh⟩ := P.full i g g v w
      exact ⟨j,by omega,(ag j hj).trans ej,hh⟩
    · refine absurd w (deg0 ?_ v)
      rw [nn i g,hu,np]
  · intro t' ht v hv
    obtain ⟨j,hj,ej⟩ := P.named t' ht v hv
    exact ⟨j,by omega,(ag j hj).trans ej⟩
  · intro x hx
    obtain ⟨a,b,c⟩ := P.tmS x hx
    refine ⟨by omega,b,?_⟩
    rw [ag _ a,ag _ (es _ b).1,ag _ (es _ b).2]; exact c
  · intro e he v m
    rw [ag _ (es _ he).1,ag _ (es _ he).2] at m
    obtain ⟨x,hx,a,b⟩ := P.tmC e he v m
    exact ⟨x,hx,a,(ag _ (P.tmS x hx).1).trans b⟩
  · intro x hx
    obtain ⟨a,b,c⟩ := P.emS x hx
    refine ⟨a,b,?_⟩
    rw [ag _ (es _ a).1,ag _ (es _ a).2,ag _ (es _ b).1,ag _ (es _ b).2]; exact c
  · intro e he f hf m
    rw [ag _ (es _ he).1,ag _ (es _ he).2,ag _ (es _ hf).1,ag _ (es _ hf).2] at m
    exact P.emC e he f hf m

theorem cnt_ends (l : List (ℕ × ℕ)) (i : ℕ) : cnt (ends · i) l = (St.nbrs l i).length := by
  rw [cnt_eq,← nbs_eq]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons,nbs,show ends e i = (bif Nat.beq e.1 i then true else Nat.beq e.2 i) from rfl]
    cases h : Nat.beq e.1 i
    · rw [cond_false,cond_false]
      cases h' : Nat.beq e.2 i
      · simpa using ih
      · simpa using ih
    · rw [cond_true,cond_true]; simpa using ih

/-- A mate that comes later needs two more edges. -/
theorem need_open {s s1 : St} {e : ℕ × ℕ} (he : s1.es = e :: s.es) (ht : s1.tm = s.tm) (hm : s1.em = s.em) (ty : ∃ l, s1.ty = s.ty ++ l)
    (o : s1.openE e = true) : s.need + 2 ≤ s1.need := by
  have oE : s1.openE = s.openE := by funext x; unfold St.openE St.mated; rw [ht,hm]
  obtain ⟨l,ty⟩ := ty
  obtain ⟨t1,_,t3⟩ := t_append s l s1 ty
  have oP : cnt s.openP (List.range s.len) ≤ cnt s1.openP (List.range s1.len) := by
    rw [cnt_eq,cnt_eq]
    refine (List.subperm_of_subset (List.nodup_range.filter _) fun i m => ?_).length_le
    rw [List.mem_filter,List.mem_range,St.openP_iff] at m ⊢
    rw [ht,t1 i m.1]
    exact ⟨by omega,m.2⟩
  unfold St.need
  rw [he,cnt,o,cond_true,oE,List.length_cons]
  omega

/-- The configuration follows one of the ways to add an edge at a site. -/
theorem Good.grow (P : Good M s φ) {q : ℕ} (hq : q < s.len) (sl : s.slot q = true) :
    ∃ s' ∈ s.grow W.n M.m q, ∃ φ', Good M s' φ' ∧ s'.zs = s.zs := by
  have slot : ∀ j < s.len, s.slot j = true ↔ (St.nbrs s.es j).length < (W.ty (φ j)).deg true := by
    intro j hj
    unfold St.slot
    rw [Nat.blt_eq,cnt_ends,St.typ_eq,P.emb.ty j hj]; rfl
  -- a neighbor that is not recorded
  obtain ⟨u,qu,un⟩ : ∃ u, W.r true (φ q) u ∧ u ∉ (St.nbrs s.es q).map φ := by
    obtain ⟨l,ln,ll,lm⟩ := W.nb true (φ q)
    by_contra no
    push Not at no
    have := (List.subperm_of_subset ln fun u m => no u ((lm u).mp m)).length_le
    rw [List.length_map] at this
    have := (slot q hq).mp sl
    omega
  have opl : ∀ {s1 : St} {φ1 : ℕ → W.S} {e : ℕ × ℕ}, Good M { s1 with es := e :: s1.es } φ1 → e ∉ s1.es → Good M s1 φ1 →
      s1.es = s.es → s1.tm = s.tm → s1.em = s.em → (∃ l, s1.ty = s.ty ++ l) → Nat.ble (s.need + 2) M.m = true := by
    intro s1 φ1 e G ne G1 h1 h2 h3 h4
    rw [Nat.ble_eq]
    refine le_trans (need_open (s := s) (s1 := { s1 with es := e :: s1.es }) (e := e) (by rw [← h1]) h2 h3 h4 ?_) G.need
    rw [St.openE_iff]
    refine ⟨fun x hx q => ne (q ▸ (G1.tmS x hx).2.1),fun x hx => ⟨fun q => ne (q ▸ (G1.emS x hx).1),fun q => ne (q ▸ (G1.emS x hx).2.1)⟩⟩
  unfold St.grow
  dsimp only
  have fsm : ∀ f ∈ s.es, s.openE f = true → f ∈ s.es.filter s.openE := fun f hf o => List.mem_filter.mpr ⟨hf,o⟩
  have usm : ∀ u < s.len, s.openP u = true → u ∈ (List.range s.len).filter s.openP := fun u hu o =>
    List.mem_filter.mpr ⟨List.mem_range.mpr hu,o⟩
  generalize s.es.filter s.openE = fs at fsm ⊢
  generalize (List.range s.len).filter s.openP = us at usm ⊢
  generalize ho : Nat.ble (s.need + 2) M.m = o at opl ⊢
  let new := s.withSite W.n q o fs us
  change ∃ s' ∈ List.foldr _ (new A (new B (new F []))) _, _
  have mono : ∀ (s1 : St) e o fs us l x, x ∈ l → x ∈ St.withMate s1 e o fs us l := fun s1 e o fs us l x h =>
    (mem_withMate ..).mpr (.inr (.inr (.inr h)))
  have newMono : ∀ t l x, x ∈ l → x ∈ new t l := by
    intro t l x h
    change x ∈ s.withSite W.n q o fs us t l
    unfold St.withSite
    generalize (_ && _ : Bool) = b
    cases b
    · exact h
    · exact mono _ _ _ _ _ _ _ h
  by_cases old : ∃ j < s.len, φ j = u
  · obtain ⟨j,hj,rfl⟩ := old
    have jq : j ≠ q := by rintro rfl; exact W.irr _ _ qu
    have nh : ¬ St.has s.es q j = true := fun h => un (List.mem_map_of_mem ((mem_nbrs _ _ _).mpr h))
    have sj : s.slot j = true := by
      rw [slot j hj]
      obtain ⟨k,kn,kl,km⟩ := W.nb true (φ j)
      rw [← kl]
      have sub : (φ q :: (St.nbrs s.es j).map φ).Subperm k := by
        apply List.subperm_of_subset
        · refine List.nodup_cons.mpr ⟨fun m => ?_,P.emb.map_nbrs true j⟩
          obtain ⟨i,hi,e⟩ := List.mem_map.mp m
          have hh := (mem_nbrs _ _ _).mp hi
          have := P.emb.inj i (P.emb.has (b := true) hh).2.1 q hq e
          subst this
          exact nh ((has_comm _ _ _).mp hh)
        · intro u m
          rcases List.mem_cons.mp m with rfl|m
          · exact (km _).mpr (W.sym _ _ _ qu)
          · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
            exact (km _).mpr (P.emb.has (b := true) ((mem_nbrs _ _ _).mp hi)).2.2
      have := sub.length_le
      simp only [List.length_cons,List.length_map] at this
      omega
    have mem : j ∈ (List.range s.len).filter fun j => !Nat.beq j q && s.slot j && !adj s.es q j && s.edgeOK q j := by
      rw [List.mem_filter,List.mem_range,sj,P.edge hq hj qu,adj_eq]
      have h1 : Nat.beq j q = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact jq
      have h2 := Bool.eq_false_iff.mpr nh
      rw [h1,h2]
      exact ⟨hj,rfl⟩
    obtain ⟨e,he,lt,h2,re,ne⟩ : ∃ e, e = (bif Nat.blt q j then (q,j) else (j,q)) ∧ e.1 < e.2 ∧ e.2 < s.len ∧ W.r true (φ e.1) (φ e.2) ∧ e ∉ s.es := by
      refine ⟨_,rfl,?_⟩
      rw [has_iff] at nh
      push Not at nh
      cases h : Nat.blt q j
      · rw [← Bool.not_eq_true,Nat.blt_eq] at h
        exact ⟨by simp only [cond_false]; omega,by simpa using hq,by simpa using W.sym _ _ _ qu,by simpa using nh.2⟩
      · rw [Nat.blt_eq] at h
        exact ⟨by simpa using h,by simpa using hj,by simpa using qu,by simpa using nh.1⟩
    generalize List.filter _ (List.range s.len) = J at mem
    generalize new A (new B (new F [])) = tl
    revert mem
    induction J with
    | nil => intro m; cases m
    | cons a J ih =>
      intro m
      rw [List.foldr_cons]
      rcases List.mem_cons.mp m with rfl|m
      · rw [← he]
        obtain ⟨s',m',G,z⟩ := P.withMate lt h2 re ne _ (fun G => opl G ne P rfl rfl rfl ⟨[],by simp⟩) fsm usm
        exact ⟨s',m',φ,G,z⟩
      · obtain ⟨s',m',h⟩ := ih m
        exact ⟨s',mono _ _ _ _ _ _ _ m',h⟩
  · push Not at old
    have tn : (W.ty u).isP = false := by
      rw [← Bool.not_eq_true]
      intro h
      obtain ⟨j,hj,e⟩ := P.named _ h u rfl
      exact old j hj e
    have P1 := P.push tn rfl old
    obtain ⟨t1,t2,t3⟩ := t_append s [W.ty u] { s with ty := s.ty ++ [W.ty u] } rfl
    simp only [List.length_singleton] at t3
    have ne : (q,s.len) ∉ s.es := fun h => by have := (P.emb.rel true _ h).2.1; simp at this
    have main : ∀ l, ∃ s' ∈ new (W.ty u) l, ∃ φ', Good M s' φ' ∧ s'.zs = s.zs := by
      intro l
      obtain ⟨s',m',G,z⟩ := P1.withMate (e := (q,s.len)) hq (by omega) (by simpa [hq] using qu) ne l (fun G => opl G ne P1 rfl rfl rfl ⟨_,rfl⟩) fsm (fun v hv o => by
          have o' := o
          rw [St.openP_iff] at o'
          have hv' : v < s.len := by
            by_contra g
            have e : v = s.len + 0 := by omega
            rw [e,t2 0] at o'
            change (W.ty u = T ∨ W.ty u = L) ∧ _ at o'
            rcases o'.1 with q|q <;> rw [q] at tn <;> cases tn
          rw [t1 v hv'] at o'
          exact usm v hv' ((St.openP_iff _ _).mpr o'))
      refine ⟨s',?_,_,G,z⟩
      change s' ∈ s.withSite W.n q o fs us _ l
      unfold St.withSite
      rw [St.count_eq',St.typ_eq,← P.emb.ty q hq]
      have c : Nat.blt (s.ty.count (W.ty u)) (W.n (W.ty u)) = true := by
        rw [Nat.blt_eq]
        have := P1.emb.count_le (W.ty u)
        rw [show St.ty { s with ty := s.ty ++ [W.ty u] } = s.ty ++ [W.ty u] from rfl,List.count_append] at this
        simp at this
        omega
      rw [c]
      have b1 := W.notB _ _ qu
      have b2 := W.notB _ _ (W.sym _ _ _ qu)
      have cond : (true && !((W.ty u).isB && ((W.ty (φ q)).isT || (W.ty (φ q)).isX || (W.ty (φ q)).isB)) &&
          !((W.ty (φ q)).isB && ((W.ty u).isT || (W.ty u).isX))) = true := by
        revert b1 b2
        generalize W.ty u = x
        generalize W.ty (φ q) = y
        cases x <;> cases y <;> simp [Ty.isB,Ty.isT,Ty.isX]
      rw [cond]
      exact m'
    have ex : ∃ s' ∈ new A (new B (new F [])), ∃ φ', Good M s' φ' ∧ s'.zs = s.zs := by
      have pos : 0 < (W.ty u).e := by
        obtain ⟨k,_,kl,km⟩ := W.nb true u
        have := List.length_pos_of_mem ((km _).mpr (W.sym _ _ _ qu))
        rw [kl] at this; exact this
      have tt : W.ty u = A ∨ W.ty u = B ∨ W.ty u = F := by
        revert pos tn
        generalize W.ty u = x
        cases x <;> simp [Ty.isP,Ty.e]
      rcases tt with h|h|h <;> rw [h] at main
      · exact main _
      · obtain ⟨s',m,r⟩ := main (new F []); exact ⟨s',newMono _ _ _ m,r⟩
      · obtain ⟨s',m,r⟩ := main []; exact ⟨s',newMono _ _ _ (newMono _ _ _ m),r⟩
    obtain ⟨s',m,r⟩ := ex
    refine ⟨s',?_,r⟩
    generalize new A (new B (new F [])) = tl at m
    generalize List.filter _ (List.range s.len) = J
    induction J with
    | nil => exact m
    | cons a J ih => rw [List.foldr_cons]; exact mono _ _ _ _ _ _ _ ih

end SubcubicPacking.Search
