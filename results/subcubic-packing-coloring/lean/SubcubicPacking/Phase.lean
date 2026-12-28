-- Both enumeration phases reach the actual configuration.
import SubcubicPacking.Embed

namespace SubcubicPacking.Search
set_option autoImplicit false
set_option linter.all false
open Ty Classical
variable {W : World}

def Named (W : World) (s : St) (φ : ℕ → W.S) (t : Ty) : Prop := ∀ u, W.ty u = t → ∃ j < s.len, φ j = u

theorem count_eq (s : St) (t : Ty) : s.ty.count t = ((List.range s.len).filter fun i => decide (s.t i = t)).length := by
  have e : s.ty = (List.range s.len).map s.t := by
    apply List.ext_getElem (by simp [St.len])
    intro i h1 h2
    simp only [List.getElem_map,List.getElem_range]
    unfold St.t
    rw [List.getD_eq_getElem _ _ h1]
  conv_lhs => rw [e]
  rw [List.count,List.countP_map,List.countP_eq_length_filter]
  congr 1

theorem Emb.sites {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (t : Ty) :
    (((List.range s.len).filter fun i => decide (s.t i = t)).map φ).Nodup ∧
    ∀ u ∈ ((List.range s.len).filter fun i => decide (s.t i = t)).map φ, W.ty u = t := by
  constructor
  · refine List.Nodup.map_on (fun x hx y hy e => ?_) (List.nodup_range.filter _)
    exact E.inj x (List.mem_range.mp (List.mem_of_mem_filter hx)) y (List.mem_range.mp (List.mem_of_mem_filter hy)) e
  · intro u m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    rw [List.mem_filter,decide_eq_true_iff,List.mem_range] at hi
    rw [E.ty i hi.1,hi.2]

theorem Emb.count_le {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (t : Ty) : s.ty.count t ≤ W.n t := by
  obtain ⟨l,ln,ll,lm⟩ := W.cnt t
  obtain ⟨a,b⟩ := E.sites t
  rw [count_eq,← ll,← List.length_map φ]
  exact (List.subperm_of_subset a fun u m => (lm u).mpr (b u m)).length_le

theorem Emb.named {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (t : Ty) (h : W.n t ≤ s.ty.count t) : Named W s φ t := by
  intro u hu
  obtain ⟨l,ln,ll,lm⟩ := W.cnt t
  obtain ⟨a,b⟩ := E.sites t
  rw [count_eq,← ll,← List.length_map φ] at h
  have p := (List.subperm_of_subset a fun u m => (lm u).mpr (b u m)).perm_of_length_le h
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (p.mem_iff.mpr ((lm u).mpr hu))
  exact ⟨i,List.mem_range.mp (List.mem_of_mem_filter hi),e⟩

theorem Emb.fresh {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (t : Ty) (h : s.ty.count t < W.n t) :
    ∃ u, W.ty u = t ∧ ∀ j < s.len, φ j ≠ u := by
  obtain ⟨l,ln,ll,lm⟩ := W.cnt t
  by_contra q
  push Not at q
  have := (List.subperm_of_subset (l₂ := ((List.range s.len).filter fun i => decide (s.t i = t)).map φ) ln (by
    intro u m
    have hu := (lm u).mp m
    obtain ⟨j,hj,e⟩ := q u hu
    refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,?_⟩,e⟩
    rw [decide_eq_true_iff,← E.ty j hj,e]; exact hu)).length_le
  rw [List.length_map,← count_eq] at this
  omega

theorem Emb.push {s : St} {φ : ℕ → W.S} (E : Emb W s φ) {t : Ty} {u : W.S} (hu : W.ty u = t) (hn : ∀ j < s.len, φ j ≠ u) :
    Emb W { s with ty := s.ty ++ [t] } (fun i => if i < s.len then φ i else u) := by
  obtain ⟨t1,t2,t3⟩ := t_append s [t] { s with ty := s.ty ++ [t] } rfl
  have rl : ∀ b, St.rel { s with ty := s.ty ++ [t] } b = s.rel b := fun b => by cases b <;> rfl
  simp only [List.length_singleton] at t3
  refine ⟨?_,?_,?_,fun b => by rw [rl]; exact E.nd b⟩
  · intro i hi j hj e
    split at e <;> split at e
    · exact E.inj i (by assumption) j (by assumption) e
    · exact absurd e (hn i (by assumption))
    · exact absurd e.symm (hn j (by assumption))
    · omega
  · intro i hi
    split
    · rename_i g; rw [t1 i g]; exact E.ty i g
    · have : i = s.len + 0 := by omega
      rw [this,t2 0,hu]; rfl
  · intro b e m
    rw [rl] at m
    obtain ⟨x,y,z⟩ := E.rel b e m
    refine ⟨x,by omega,?_⟩
    rw [if_pos (by omega),if_pos y]; exact z

/-- A state of the first phase. -/
structure Known (W : World) (s : St) (φ : ℕ → W.S) : Prop where
  emb : Emb W s φ
  es : s.es = []
  tm : s.tm = []
  em : s.em = []
  zs : s.zs = []

theorem deg0 {u : W.S} (h : (W.ty u).isP = false) (v : W.S) : ¬ W.r false u v := by
  intro w
  obtain ⟨l,_,ll,lm⟩ := W.nb false u
  have : 0 < l.length := List.length_pos_of_mem ((lm v).mpr w)
  rw [ll] at this
  revert this h
  generalize W.ty u = t
  cases t <;> simp [Ty.deg,Ty.p,Ty.isP]

theorem okE_of {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (D : Done W s φ false s.len) {i j : ℕ} (hi : i < s.len) (hj : j < s.len)
    (w : W.r true (φ i) (φ j)) : St.okE s i j = true := by
  have own := W.own _ _ w
  have b1 := W.notB _ _ w
  have b2 := W.notB _ _ (W.sym _ _ _ w)
  rw [E.ty i hi,E.ty j hj] at own b1 b2
  have hp : St.has s.pa i j = true ↔ W.r false (φ i) (φ j) := by
    constructor
    · exact fun h => (E.has (b := false) h).2.2
    · intro h
      obtain ⟨k,hk,e,hh⟩ := D i hi hi _ h
      have := E.inj k hk j hj e
      exact this ▸ hh
  have hc : (∃ u, W.ty u = X ∧ W.r false (φ i) u ∧ W.r false (φ j) u) → s.common i j = true := by
    rintro ⟨u,ux,iu,ju⟩
    obtain ⟨k,hk,rfl,hh⟩ := D i hi hi _ iu
    obtain ⟨k',hk',e,hh'⟩ := D j hj hj _ ju
    have := E.inj k' hk' k hk e
    subst this
    unfold St.common
    rw [List.any_eq_true]
    refine ⟨k',(mem_nbrs _ _ _).mpr hh,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_,hh'⟩
    unfold St.isX
    rw [beq_iff_eq,← E.ty k' hk',ux]
  rw [← hp] at own
  revert own b1 b2 hc
  unfold St.okE
  generalize s.t i = a
  generalize s.t j = b
  generalize St.has s.pa i j = p
  generalize s.common i j = c
  generalize (∃ u, W.ty u = X ∧ W.r false (φ i) u ∧ W.r false (φ j) u) = z
  intro own b1 b2 hc
  cases a <;> cases b <;> cases p <;> simp_all [Ty.isP]

theorem okP_of {s : St} {φ : ℕ → W.S} (E : Emb W s φ) (q : ℕ) : St.okP s q = true := by
  unfold St.okP
  dsimp only
  have rl : ∀ {i j}, j ∈ St.nbrs s.pa i → i < s.len ∧ j < s.len ∧ W.r false (φ i) (φ j) :=
    fun h => E.has (b := false) ((mem_nbrs _ _ _).mp h)
  rw [List.all_eq_true]; intro j hj
  rw [List.all_eq_true]; intro u hu
  rw [Bool.or_eq_true,beq_iff_eq]
  by_cases e : u = q
  · exact .inl e
  right
  have qj := rl hj; have ju := rl hu
  rw [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,List.all_eq_true]
  refine ⟨fun m => W.tri _ _ _ qj.2.2 ju.2.2 (rl m).2.2,fun k hk => ?_⟩
  rw [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  by_cases m : k ∈ St.nbrs s.pa q
  · left
    have uk := rl hk; have qk := rl m
    exact E.inj k uk.2.1 j qj.2.1 (W.sq _ _ _ _ qk.2.2 (W.sym _ _ _ uk.2.2) qj.2.2 ju.2.2
      (fun f => e (E.inj q qj.1 u ju.2.1 f).symm))
  · exact .inr m

theorem phase_sound (next : St → Bool)
    (H : ∀ s φ, Known W s φ → Done W s φ false s.len → (∀ t ∈ [T,L,X], Named W s φ t) → next s = true → False)
    (f : ℕ) (s : St) (q : ℕ) (φ : ℕ → W.S) (K : Known W s φ) (D : Done W s φ false q) (le : q ≤ s.len)
    (h : phase W.n false next f s q = true) : False := by
  induction f generalizing s q φ with
  | zero => simp [phase] at h
  | succ f ih =>
    unfold phase at h
    split at h
    · rename_i g
      rw [Nat.blt_eq] at g
      obtain ⟨J,ts,φ',E',D',ag,nt,hf⟩ := step K.emb g D (fun e => by cases e) (fun e => by cases e) h
      obtain ⟨t1,t2,t3⟩ := t_append s ts (add s false q J ts) (add_ty s false q J ts)
      have K' : Known W (add s false q J ts) φ' := ⟨E',K.es,K.tm,K.em,K.zs⟩
      simp only [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true] at hf
      rcases hf with (hf|hf)|hf
      · apply hf
        unfold St.counts
        rw [List.all_eq_true]
        intro t _
        exact Nat.ble_eq.mpr (E'.count_le t)
      · exact hf.2 (okP_of E' q)
      · exact ih _ _ φ' K' D' (by omega) hf
    · rename_i g
      rw [Nat.blt_eq] at g
      have eq : q = s.len := by omega
      subst eq
      simp only [Bool.false_eq_true,if_false] at h
      split at h
      · rename_i t ft
        have lt := List.find?_some ft
        rw [Nat.blt_eq] at lt
        obtain ⟨u,hu,hn⟩ := K.emb.fresh t lt
        obtain ⟨t1,t2,t3⟩ := t_append s [t] { s with ty := s.ty ++ [t] } rfl
        simp only [List.length_singleton] at t3
        have ag : ∀ i < s.len, (fun i => if i < s.len then φ i else u) i = φ i := fun i hi => if_pos hi
        refine ih _ _ _ ⟨K.emb.push hu hn,K.es,K.tm,K.em,K.zs⟩ (fun i hi _ v w => ?_) (by omega) h
        rw [if_pos hi] at w
        obtain ⟨j,hj,ej,hh⟩ := D i hi hi v w
        exact ⟨j,by omega,(ag j hj).trans ej,hh⟩
      · rename_i no
        rw [List.find?_eq_none] at no
        refine H s φ K D (fun t m => K.emb.named t ?_) h
        have := no t m
        rw [Nat.blt_eq] at this
        omega

/-- A state with every `P`-vertex and no `E`-vertex. -/
structure Start (W : World) (s : St) (φ : ℕ → W.S) : Prop where
  emb : Emb W s φ
  es : s.es = []
  tm : s.tm = []
  em : s.em = []
  zs : s.zs = []
  full : Done W s φ false s.len
  named : ∀ t, t.isP = true → Named W s φ t

/-- One of the listed states occurs. -/
theorem starts_sound (ne : Nonempty W.S) {D : List St} (h : starts W.n D = true) : ∃ s ∈ D, ∃ φ, Start W s φ := by
  by_contra no
  push Not at no
  obtain ⟨a⟩ := ne
  have t0 : ∀ b, St.rel {} b = [] := fun b => by cases b <;> rfl
  refine phase_sound (W := W) _ ?_ _ {} 0 (fun _ => a)
    ⟨⟨fun i hi => by simp [St.len] at hi,fun i hi => by simp [St.len] at hi,fun b e m => by simp [t0] at m,
      fun b => by rw [t0]; exact .nil⟩,rfl,rfl,rfl,rfl⟩ (fun i hi => by omega) (Nat.zero_le _) h
  intro s φ K D N g
  obtain ⟨d,hd,e⟩ := List.any_eq_true.mp g
  obtain rfl := of_decide_eq_true e
  exact no d hd φ ⟨K.emb,K.es,K.tm,K.em,K.zs,D,fun t ht => N t (by revert ht; cases t <;> simp [Ty.isP])⟩

end SubcubicPacking.Search
