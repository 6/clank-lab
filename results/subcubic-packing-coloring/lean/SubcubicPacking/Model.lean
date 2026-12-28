-- The configuration of an exactly counted critical set.
import SubcubicPacking.Config

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty Ob)
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Exact G i K)
include H

/-- The other owner at an `E`-vertex. -/
theorem other_ (s : Own H) (x : V) : ∃ t : Own H, EC G i K x → G.A s.1 x = 1 →
    t ≠ s ∧ G.A t.1 x = 1 ∧ ∀ u : Own H, G.A u.1 x = 1 → u = s ∨ u = t := by
  by_cases e : EC G i K x ∧ G.A s.1 x = 1
  · obtain ⟨f,a,b,t,jf,ab⟩ := ends H e.1
    have all : ∀ u : Own H, G.A u.1 x = 1 → u = a ∨ u = b := by
      intro u ux
      rcases t.casesOf (rev ux) with q|q|q
      · have := u.2.1; rw [q] at this; omega
      · exact .inl (Subtype.ext q)
      · exact .inr (Subtype.ext q)
    rcases all s e.2 with q|q
    · exact ⟨b,fun _ _ => ⟨fun q' => ab (q.symm.trans q'.symm),rev t.xc,by rw [q]; exact all⟩⟩
    · exact ⟨a,fun _ _ => ⟨fun q' => ab (q'.trans q),rev t.xb,by rw [q]; exact fun u hu => (all u hu).symm⟩⟩
  · exact ⟨s,fun a b => absurd ⟨a,b⟩ e⟩

noncomputable def oth (s : Own H) (x : V) : Own H := (other_ H s x).choose
theorem oth_spec {s : Own H} {x : V} (e : EC G i K x) (sx : G.A s.1 x = 1) :
    oth H s x ≠ s ∧ G.A (oth H s x).1 x = 1 ∧ ∀ u : Own H, G.A u.1 x = 1 → u = s ∨ u = oth H s x :=
  (other_ H s x).choose_spec e sx

/-- Adjacent owners through a `P`-edge (`false`) or an `E`-vertex (`true`). -/
def Rel (b : Bool) (s t : Own H) : Prop :=
  if b then s ≠ t ∧ ∃ x, EC G i K x ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1
  else (ty H s).isP = true ∧ (ty H t).isP = true ∧ G.A (pv H s) (pv H t) = 1

theorem relT {s t : Own H} : Rel H true s t ↔ s ≠ t ∧ ∃ x, EC G i K x ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1 := by simp [Rel]
theorem relF {s t : Own H} : Rel H false s t ↔ (ty H s).isP = true ∧ (ty H t).isP = true ∧ G.A (pv H s) (pv H t) = 1 := by simp [Rel]

/-- Two owners have at most one common neighbor. -/
theorem meet {s t : Own H} {x y : V} (st : s ≠ t) (sx : G.A s.1 x = 1) (tx : G.A t.1 x = 1) (sy : G.A s.1 y = 1) (ty' : G.A t.1 y = 1) : x = y :=
  H.geo.square s.1 t.1 x y (fun q => st (Subtype.ext q)) sx sy tx ty'

noncomputable def owns (v : V) (s0 : Own H) : Own H := if p : PC G i K v then (owner H p).choose else s0
theorem owns_spec {v : V} {s0 : Own H} (p : PC G i K v) :
    Nor G i K v (owns H v s0).1 ∧ (ty H (owns H v s0)).isP = true ∧ pv H (owns H v s0) = v := by
  unfold owns; rw [dif_pos p]; exact (owner H p).choose_spec

theorem pv_inj {s t : Own H} (ps : (ty H s).isP = true) (pt : (ty H t).isP = true) (e : pv H s = pv H t) : s = t := by
  have a := isP_nor H ps; have b := isP_nor H pt
  rw [e] at a
  exact Subtype.ext (H.same b a.white a.own)

theorem relNb (b : Bool) (s : Own H) : ∃ l : List (Own H), l.Nodup ∧ l.length = (ty H s).deg b ∧ ∀ u, u ∈ l ↔ Rel H b s u := by
  cases b with
  | true =>
    obtain ⟨l,ln,ll,lm⟩ := listOf H (EC G i K) s.1
    refine ⟨l.map (oth H s),List.Nodup.map_on (fun x hx y hy e => ?_) ln,?_,fun u => ?_⟩
    · have hx' := (lm x).mp hx; have hy' := (lm y).mp hy
      have a := oth_spec H hx'.1 hx'.2; have b := oth_spec H hy'.1 hy'.2
      rw [← e] at b
      exact meet H a.1.symm hx'.2 a.2.1 hy'.2 b.2.1
    · rw [List.length_map]
      have := (sums H s).1
      rw [← ll] at this
      exact_mod_cast this
    · rw [relT,List.mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hx' := (lm x).mp hx
        have a := oth_spec H hx'.1 hx'.2
        exact ⟨a.1.symm,x,hx'.1,hx'.2,a.2.1⟩
      · rintro ⟨n,x,e,sx,ux⟩
        exact ⟨x,(lm x).mpr ⟨e,sx⟩,(((oth_spec H e sx).2.2 u ux).resolve_left (Ne.symm n)).symm⟩
  | false =>
    by_cases p : (ty H s).isP = true
    · have n := isP_nor H p
      obtain ⟨l,ln,ll,lm⟩ := listOf H (fun y => G.paint i y = 2) (pv H s)
      have pc : ∀ y ∈ l, PC G i K y := fun y hy => by
        have := (lm y).mp hy
        exact ⟨H.pKeep ⟨n.k,n.p⟩ this.2 (H.toCrit.zero (by omega)),this.1⟩
      refine ⟨l.map fun y => owns H y s,List.Nodup.map_on (fun x hx y hy e => ?_) ln,?_,fun u => ?_⟩
      · rw [← (owns_spec H (s0 := s) (pc x hx)).2.2,← (owns_spec H (s0 := s) (pc y hy)).2.2]
        exact congrArg _ e
      · rw [List.length_map]
        have e : G.N (ind fun y => G.paint i y = 2) (pv H s) = G.nP i (pv H s) := rfl
        rw [e,nPval H p] at ll
        have : (ty H s).deg false = (ty H s).p := rfl
        rw [this]; exact_mod_cast ll
      · rw [relF,List.mem_map]
        constructor
        · rintro ⟨y,hy,rfl⟩
          have q := owns_spec H (s0 := s) (pc y hy)
          exact ⟨p,q.2.1,by rw [q.2.2]; exact ((lm y).mp hy).2⟩
        · rintro ⟨_,pu,a⟩
          have nu := isP_nor H pu
          have m := (lm (pv H u)).mpr ⟨nu.p,a⟩
          have q := owns_spec H (s0 := s) (pc _ m)
          exact ⟨_,m,pv_inj H q.2.1 pu q.2.2⟩
    · refine ⟨[],.nil,?_,fun u => ?_⟩
      · revert p; generalize ty H s = y; cases y <;> simp [Ty.isP,Ty.deg,Ty.p]
      · rw [relF]; simp [p]

noncomputable def sites_ : List (Own H) := (G.vs.filter fun w => decide (Site G i K w)).attach.map fun w =>
  ⟨w.1,by have := (List.mem_filter.mp w.2).2; simpa using this⟩
theorem sites_nd : (sites_ H).Nodup := by
  refine List.Nodup.map_on (fun x _ y _ e => Subtype.ext (by exact Subtype.mk.inj e)) (List.nodup_attach.mpr (H.nd.filter _))
theorem sites_mem (s : Own H) : s ∈ sites_ H := by
  unfold sites_
  rw [List.mem_map]
  exact ⟨⟨s.1,List.mem_filter.mpr ⟨inVs G s.1,by simpa using s.2⟩⟩,List.mem_attach _ _,rfl⟩

noncomputable def num (t : Ty) : ℕ := ((sites_ H).filter fun s => decide (ty H s = t)).length

/-- Two exchangeable owners, or one and a loose one, at a common target. -/
theorem shared {s t : Own H} (st : s ≠ t) {x : V} (e : EC G i K x) (sx : G.A s.1 x = 1) (tx : G.A t.1 x = 1)
    (ps : (ty H s).isP = true) (pt : (ty H t).isP = true) (es : ty H s = .T ∨ ty H s = .X) :
    (G.A (pv H s) (pv H t) = 1 ∧ (ty H s = .X ∨ (ty H t = .X ∧ G.nP i x = 0))) ∨
    (G.A (pv H s) (pv H t) = 0 ∧ ty H t = .L ∧ G.nP i x = 0 ∧ ∃ u, ty H u = .X ∧ Rel H false s u ∧ Rel H false t u) := by
  have ns := isP_nor H ps; have nt := isP_nor H pt
  have cs := class_ H s; have ct := class_ H t
  have ev : Exch G i K (pv H s) := es.elim (fun q => .inr (cs.1.mp q).2) (fun q => .inl (cs.2.2.mp q).2)
  have ne : s.1 ≠ t.1 := fun q => st (Subtype.ext q)
  rcases G.binary (pv H s) (pv H t) with a|a
  · right
    obtain ⟨a1,a2,a3,y,cy,xy⟩ := H.apart ev ns nt ne sx tx e.2 a
    refine ⟨a,?_,a3,?_⟩
    · rcases H.split ⟨nt.k,nt.p⟩ nt.clear with q|q|q
      · omega
      · have := H.tight_b q.1 nt; omega
      · exact ct.2.1.mpr ⟨pt,q.1⟩
    · obtain ⟨u,nu,pu,eu⟩ := owner H xy.1
      refine ⟨u,(class_ H u).2.2.mpr ⟨pu,by rw [eu]; exact xy⟩,(relF H).mpr ⟨ps,pu,?_⟩,(relF H).mpr ⟨pt,pu,?_⟩⟩
      · rw [eu]; exact cy.1
      · rw [eu]; exact cy.2.1
  · left
    refine ⟨a,?_⟩
    rcases es with q|q
    · right
      have xb : x ≠ pv H t := by rintro rfl; have := nt.p; have := e.2; omega
      obtain ⟨z,tz⟩ := two H.geo tx nt.own xb
      have := H.beside (cs.1.mp q).2 ns nt a ne (Deficits.flip (Deficits.rotate tz)) sx e.2 e.1 (by
        rcases H.split ⟨nt.k,nt.p⟩ nt.clear with q|q|q
        · exact .inl (.inl q.1)
        · exact .inl (.inr q.1)
        · exact .inr q.2.2.2.2)
      exact ⟨ct.2.2.mpr ⟨pt,this.2.1⟩,this.1⟩
    · exact .inl q

theorem exchType {t : Ty} (p : t.isP = true) (n : t ≠ .L) : t = .T ∨ t = .X := by
  cases t <;> simp_all [Ty.isP]

theorem noB {s t : Own H} (st : s ≠ t) {x : V} (e : EC G i K x) (sx : G.A s.1 x = 1) (tx : G.A t.1 x = 1)
    (tB : ty H t = .B) : ty H s ≠ .T ∧ ty H s ≠ .X ∧ ty H s ≠ .B ∧ (G.nP i x = 1 → ty H s = .F) := by
  have ne : t.1 ≠ s.1 := fun q => st (Subtype.ext q.symm)
  obtain ⟨a,b,t',k',_⟩ := atE H e tx
  obtain ⟨c,d,q,ks,_⟩ := atE H e sx
  rw [tB] at k'
  cases k' with
  | B za zb =>
  have B1 := H.besideB e.2 e.1 t.2.1 s.2.1 ne t' za.2 zb.2 q (H.clearS s)
  have B2 := H.besideB e.2 e.1 t.2.1 s.2.1 ne t' za.2 zb.2 (Deficits.flip q) (H.clearS s)
  revert ks
  generalize ty H s = y
  intro ks
  cases ks with
  | T n p zd => exact absurd ⟨n.p,p.1.2,zd.2⟩ B1.2.1
  | L n p ed => exact ⟨by simp,by simp,by simp,fun h1 => absurd ⟨n.p,p.1.2,ed.2⟩ (B1.2.2.2 h1).2⟩
  | X n p ed => exact absurd ⟨n.p,p.2.1,ed.2⟩ B1.2.2.1
  | A zc ed => exact ⟨by simp,by simp,by simp,fun h1 => absurd ⟨zc.2,ed.2⟩ (B1.2.2.2 h1).1⟩
  | B zc zd => exact absurd ⟨zc.2,zd.2⟩ B1.1
  | F ec ed => exact ⟨by simp,by simp,by simp,fun _ => rfl⟩

theorem isP_of {b : Bool} {t : Ty} (h : 0 < t.deg false) : t.isP = true := by cases t <;> simp_all [Ty.deg,Ty.p,Ty.isP]

/-- The configuration read by the search. -/
noncomputable def world : Search.World where
  S := Own H
  ty := ty H
  n := num H
  r := Rel H
  sym b s t h := by
    cases b
    · rw [relF] at h ⊢; exact ⟨h.2.1,h.1,rev h.2.2⟩
    · rw [relT] at h ⊢; obtain ⟨n,x,e,a,b⟩ := h; exact ⟨n.symm,x,e,b,a⟩
  irr b s h := by
    cases b
    · rw [relF] at h; exact adjNe h.2.2 rfl
    · rw [relT] at h; exact h.1 rfl
  nb := relNb H
  cnt t := ⟨_,(sites_nd H).filter _,rfl,fun s => by simp [sites_mem H s]⟩
  tri s t u h1 h2 h3 := by
    rw [relF] at h1 h2 h3
    have := H.clear (isP_nor H h1.1).k _ _ h1.2.2 h3.2.2
    have := h2.2.2; omega
  sq s a t b h1 h2 h3 h4 ne := by
    rw [relF] at h1 h2 h3 h4
    exact pv_inj H h1.2.1 h3.2.1 (H.geo.square _ _ _ _ (fun q => ne (pv_inj H h1.1 h2.2.1 q)) h1.2.2 h3.2.2 (rev h2.2.2) (rev h4.2.2))
  own s t h ps pt nl := by
    rw [relT] at h
    obtain ⟨ne,x,e,sx,tx⟩ := h
    by_cases sl : ty H s = .L
    · have tt := exchType H pt fun q => nl ⟨sl,q⟩
      rcases shared H ne.symm e tx sx pt ps tt with ⟨a,b⟩|⟨a,b,_,u,ux,tu,su⟩
      · refine .inl ⟨(relF H).mpr ⟨ps,pt,rev a⟩,?_⟩
        rcases b with b|b
        · exact .inr b
        · exact .inl b.1
      · refine .inr ⟨fun q => ?_,.inl sl,u,ux,su,tu⟩
        have := rev ((relF H).mp q).2.2; omega
    · rcases shared H ne e sx tx ps pt (exchType H ps sl) with ⟨a,b⟩|⟨a,b,_,u,ux,su,tu⟩
      · refine .inl ⟨(relF H).mpr ⟨ps,pt,a⟩,?_⟩
        rcases b with b|b
        · exact .inl b
        · exact .inr b.1
      · refine .inr ⟨fun q => ?_,.inr b,u,ux,su,tu⟩
        have := ((relF H).mp q).2.2; omega
  notB s t h tB := by
    rw [relT] at h
    obtain ⟨ne,x,e,sx,tx⟩ := h
    have := noB H ne e sx tx tB
    exact ⟨this.1,this.2.1,this.2.2.1⟩

end SubcubicPacking.Crit
