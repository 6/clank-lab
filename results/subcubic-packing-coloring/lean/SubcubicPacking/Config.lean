-- The owners in an exactly counted critical set, and their types.
import SubcubicPacking.ZSums
import SubcubicPacking.Finish

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty)
set_option linter.all false
set_option autoImplicit false
variable {V : Type}

/-- The counts have no slack: nothing is mixed, no exceptional triangle, and the deficit is the number of `E`s. -/
structure Exact (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) : Prop extends Crit G i K where
  mix : count G (mixed G i K) = 0
  exc : count G (R G i K) = 0
  eq : d G K = count G (EC G i K)
  nd : G.vs.Nodup

variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}

theorem Exact.none {P : V → Prop} (e : count G P = 0) (x : V) : ¬ P x := by
  intro p
  have := oneLe G (ib P) x
  unfold count at e
  rw [e,ind_true p] at this; omega

variable (H : Exact G i K)
include H

theorem Exact.clear {x : V} (k : K x) : G.Clear x := by
  by_contra n
  have := exPairs H.core
  rw [H.exc] at this
  exact Exact.none (G := G) (P := J G K) (by omega) x ⟨k,n⟩

theorem Exact.zero : cross G i K = 0 ∧ far G i K = 0 := by
  have a := lowerD H.core
  have b : 0 ≤ far G i K := wtNN G K (vnn H.core (fnn H.val))
  have c : 0 ≤ cross G i K := tNN H.geo _ (ob i K)
  have := H.mix; have := H.exc; have := H.eq
  omega

theorem Exact.pKeep {x y : V} (p : PC G i K x) (xy : G.A x y = 1) (iy : i y = 0) : K y :=
  pRetain H.core H.zero.1 p xy iy

/-- Every neighbor of an owner is in the critical set. -/
def Site (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop := i w = 1 ∧ ∃ x, G.A w x = 1 ∧ K x

omit H in
theorem site {w x : V} (iw : i w = 1) (wx : G.A w x = 1) (k : K x) : Site G i K w := ⟨iw,x,wx,k⟩

theorem Exact.all {w y : V} (s : Site G i K w) (wy : G.A w y = 1) : K y := by
  by_contra k
  exact Exact.none H.mix w ⟨s.1,s.2,y,wy,k⟩

/-- The three neighbors of an owner of each type. -/
inductive Kind (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Ty → V → V → V → Prop
  | T {a b c : V} : Nor G i K a w → tight G i K a → EC G i K b → ZC G i K c → Kind G i K w .T a b c
  | L {a b c : V} : Nor G i K a w → loose G i K a → EC G i K b → EC G i K c → Kind G i K w .L a b c
  | X {a b c : V} : Nor G i K a w → XC G i K a → EC G i K b → EC G i K c → Kind G i K w .X a b c
  | A {a b c : V} : EC G i K a → EC G i K b → ZC G i K c → Kind G i K w .A a b c
  | B {a b c : V} : EC G i K a → ZC G i K b → ZC G i K c → Kind G i K w .B a b c
  | C {a b c : V} : ZC G i K a → ZC G i K b → ZC G i K c → Kind G i K w .C a b c
  | F {a b c : V} : EC G i K a → EC G i K b → EC G i K c → Kind G i K w .F a b c

theorem Exact.kind {w : V} (s : Site G i K w) : ∃ t a b c, G.Triple w a b c ∧ Kind G i K w t a b c := by
  have cls : ∀ y, G.A w y = 1 → EC G i K y ∨ ZC G i K y ∨ PC G i K y := by
    intro y wy
    have k := H.all s wy
    have := whiteLeaf H.geo H.val s.1 wy
    by_cases p1 : G.paint i y = 1
    · exact .inl ⟨k,p1⟩
    by_cases p0 : G.paint i y = 0
    · exact .inr (.inl ⟨k,p0⟩)
    · exact .inr (.inr ⟨k,by omega⟩)
  have ownP : ∀ v, G.A w v = 1 → PC G i K v → ∃ t a b c, G.Triple w a b c ∧ Kind G i K w t a b c := by
    intro v wv p
    have n : Nor G i K v w := ⟨p.1,p.2,H.clear p.1,s.1,wv⟩
    obtain ⟨a,b,t⟩ := first H.geo wv
    have sl := H.slots n t
    have ka := H.all s t.xb; have kb := H.all s t.xc
    rcases H.split p n.clear with c|c|c
    · have f := H.facts n
      exact ⟨_,v,a,b,t,.X n c.1 ⟨ka,by omega⟩ ⟨kb,by omega⟩⟩
    · have q := H.tight_b c.1 n
      by_cases p1 : G.paint i a = 1
      · exact ⟨_,v,a,b,t,.T n c.1 ⟨ka,p1⟩ ⟨kb,by omega⟩⟩
      · exact ⟨_,v,b,a,Deficits.flip t,.T n c.1 ⟨kb,by omega⟩ ⟨ka,by omega⟩⟩
    · have q := H.loose_b c.1 n
      exact ⟨_,v,a,b,t,.L n c.1 ⟨ka,by omega⟩ ⟨kb,by omega⟩⟩
  obtain ⟨a,b,c,t⟩ := H.geo.three w
  rcases cls a t.xa with ea|za|pa
  · rcases cls b t.xb with eb|zb|pb
    · rcases cls c t.xc with ec|zc|pc
      · exact ⟨_,a,b,c,t,.F ea eb ec⟩
      · exact ⟨_,a,b,c,t,.A ea eb zc⟩
      · exact ownP c t.xc pc
    · rcases cls c t.xc with ec|zc|pc
      · exact ⟨_,a,c,b,Deficits.flip t,.A ea ec zb⟩
      · exact ⟨_,a,b,c,t,.B ea zb zc⟩
      · exact ownP c t.xc pc
    · exact ownP b t.xb pb
  · rcases cls b t.xb with eb|zb|pb
    · rcases cls c t.xc with ec|zc|pc
      · exact ⟨_,b,c,a,rotate t,.A eb ec za⟩
      · exact ⟨_,b,c,a,rotate t,.B eb zc za⟩
      · exact ownP c t.xc pc
    · rcases cls c t.xc with ec|zc|pc
      · exact ⟨_,c,a,b,rotate (rotate t),.B ec za zb⟩
      · exact ⟨_,a,b,c,t,.C za zb zc⟩
      · exact ownP c t.xc pc
    · exact ownP b t.xb pb
  · exact ownP a t.xa pa

/-- Owners. -/
abbrev Own (_ : Exact G i K) : Type := {w : V // Site G i K w}

noncomputable def ty (s : Own H) : Ty := (H.kind s.2).choose
noncomputable def pv (s : Own H) : V := (H.kind s.2).choose_spec.choose
theorem spec (s : Own H) : ∃ b c, G.Triple s.1 (pv H s) b c ∧ Kind G i K s.1 (ty H s) (pv H s) b c :=
  (H.kind s.2).choose_spec.choose_spec

/-- The number of neighbors of each kind at an owner. -/
theorem sums (s : Own H) :
    G.N (ind (EC G i K)) s.1 = (ty H s).e ∧ G.N (ind (ZC G i K)) s.1 = (ty H s).z ∧
    G.N (ind (tight G i K)) s.1 = (if ty H s = .T then 1 else 0) ∧
    G.N (ind (loose G i K)) s.1 = (if ty H s = .L then 1 else 0) ∧
    G.N (ind (XC G i K)) s.1 = (if ty H s = .X then 1 else 0) := by
  obtain ⟨b,c,t,k⟩ := spec H s
  have ie : ∀ {x}, EC G i K x → ind (EC G i K) x = 1 ∧ ind (ZC G i K) x = 0 ∧ ind (tight G i K) x = 0 ∧
      ind (loose G i K) x = 0 ∧ ind (XC G i K) x = 0 := fun {x} e => by
    have p := H.notP (a := x) (by have := e.2; omega)
    exact ⟨ind_true e,ind_false fun z => by have := e.2; have := z.2; omega,p.2.1,p.2.2,p.1⟩
  have iz : ∀ {x}, ZC G i K x → ind (EC G i K) x = 0 ∧ ind (ZC G i K) x = 1 ∧ ind (tight G i K) x = 0 ∧
      ind (loose G i K) x = 0 ∧ ind (XC G i K) x = 0 := fun {x} e => by
    have p := H.notP (a := x) (by have := e.2; omega)
    exact ⟨ind_false fun z => by have := e.2; have := z.2; omega,ind_true e,p.2.1,p.2.2,p.1⟩
  have ip : ∀ {x}, PC G i K x → ind (EC G i K) x = 0 ∧ ind (ZC G i K) x = 0 := fun {x} e =>
    ⟨ind_false fun z => by have := e.2; have := z.2; omega,ind_false fun z => by have := e.2; have := z.2; omega⟩
  have s1 := t.eval (ind (EC G i K)); have s2 := t.eval (ind (ZC G i K)); have s3 := t.eval (ind (tight G i K))
  have s4 := t.eval (ind (loose G i K)); have s5 := t.eval (ind (XC G i K))
  revert k
  generalize ty H s = y
  intro k
  cases k with
  | T n p eb zc =>
    have a := H.split ⟨n.k,n.p⟩ n.clear; have a' := ip ⟨n.k,n.p⟩; have b' := ie eb; have c' := iz zc
    have := ind_true p
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | L n p eb zc =>
    have a := H.split ⟨n.k,n.p⟩ n.clear; have a' := ip ⟨n.k,n.p⟩; have b' := ie eb; have c' := ie zc
    have := ind_true p
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | X n p eb zc =>
    have a := H.split ⟨n.k,n.p⟩ n.clear; have a' := ip ⟨n.k,n.p⟩; have b' := ie eb; have c' := ie zc
    have := ind_true p
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | A ea eb zc =>
    have a' := ie ea; have b' := ie eb; have c' := iz zc
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | B ea eb zc =>
    have a' := ie ea; have b' := iz eb; have c' := iz zc
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | C ea eb zc =>
    have a' := iz ea; have b' := iz eb; have c' := iz zc
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega
  | F ea eb zc =>
    have a' := ie ea; have b' := ie eb; have c' := ie zc
    simp only [Search.Ty.e,Search.Ty.z]; norm_num; omega

/-- The neighbors of a vertex with a given property, as a list. -/
theorem listOf (Q : V → Prop) (w : V) : ∃ l : List V, l.Nodup ∧ (l.length : Int) = G.N (ind Q) w ∧ ∀ x, x ∈ l ↔ Q x ∧ G.A w x = 1 := by
  obtain ⟨a,b,c,t⟩ := H.geo.three w
  refine ⟨[a,b,c].filter fun x => decide (Q x),List.Nodup.filter _ (by simp [t.ab,t.ac,t.bc]),?_,fun x => ?_⟩
  · rw [t.eval]
    by_cases qa : Q a <;> by_cases qb : Q b <;> by_cases qc : Q c <;>
      simp [List.filter_cons,qa,qb,qc,ind,bit]
  · rw [List.mem_filter,decide_eq_true_iff]
    constructor
    · rintro ⟨m,q⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨q,t.xa⟩
      · exact ⟨q,t.xb⟩
      · exact ⟨q,t.xc⟩
    · rintro ⟨q,m⟩
      refine ⟨?_,q⟩
      rcases t.casesOf m with rfl|rfl|rfl <;> simp

theorem isP_nor {s : Own H} (p : (ty H s).isP = true) : Nor G i K (pv H s) s.1 := by
  obtain ⟨b,c,t,k⟩ := spec H s
  revert k p
  generalize ty H s = y
  intro p k
  cases k <;> first | assumption | (simp [Search.Ty.isP] at p)

theorem nor_isP {s : Own H} {v : V} (n : Nor G i K v s.1) : (ty H s).isP = true ∧ pv H s = v := by
  obtain ⟨b,c,t,k⟩ := spec H s
  have pv2 := n.p
  revert k
  generalize ty H s = y
  intro k
  cases k with
  | T n' _ eb ec => exact ⟨rfl,by rcases t.casesOf n.own with e|e|e; exacts [e.symm,by have := eb.2; rw [← e] at this; omega,by have := ec.2; rw [← e] at this; omega]⟩
  | L n' _ eb ec => exact ⟨rfl,by rcases t.casesOf n.own with e|e|e; exacts [e.symm,by have := eb.2; rw [← e] at this; omega,by have := ec.2; rw [← e] at this; omega]⟩
  | X n' _ eb ec => exact ⟨rfl,by rcases t.casesOf n.own with e|e|e; exacts [e.symm,by have := eb.2; rw [← e] at this; omega,by have := ec.2; rw [← e] at this; omega]⟩
  | A ea eb ec => rcases t.casesOf n.own with e|e|e <;> [have := ea.2; have := eb.2; have := ec.2] <;> rw [← e] at this <;> omega
  | B ea eb ec => rcases t.casesOf n.own with e|e|e <;> [have := ea.2; have := eb.2; have := ec.2] <;> rw [← e] at this <;> omega
  | C ea eb ec => rcases t.casesOf n.own with e|e|e <;> [have := ea.2; have := eb.2; have := ec.2] <;> rw [← e] at this <;> omega
  | F ea eb ec => rcases t.casesOf n.own with e|e|e <;> [have := ea.2; have := eb.2; have := ec.2] <;> rw [← e] at this <;> omega

/-- The type of an owner records the class of its `P`-vertex. -/
theorem class_ (s : Own H) : (ty H s = .T ↔ (ty H s).isP = true ∧ tight G i K (pv H s)) ∧
    (ty H s = .L ↔ (ty H s).isP = true ∧ loose G i K (pv H s)) ∧ (ty H s = .X ↔ (ty H s).isP = true ∧ XC G i K (pv H s)) := by
  obtain ⟨b,c,t,k⟩ := spec H s
  revert k
  generalize ty H s = y
  intro k
  cases k with
  | T n p _ _ =>
    have a := H.split ⟨n.k,n.p⟩ n.clear
    refine ⟨by simp [Search.Ty.isP,p],by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega,
      by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega⟩
  | L n p _ _ =>
    have a := H.split ⟨n.k,n.p⟩ n.clear
    refine ⟨by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega,by simp [Search.Ty.isP,p],
      by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega⟩
  | X n p _ _ =>
    have a := H.split ⟨n.k,n.p⟩ n.clear
    refine ⟨by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega,
      by simp [Search.Ty.isP]; intro q; have := ind_true p; have := ind_true q; omega,by simp [Search.Ty.isP,p]⟩
  | A _ _ _ => simp [Search.Ty.isP]
  | B _ _ _ => simp [Search.Ty.isP]
  | C _ _ _ => simp [Search.Ty.isP]
  | F _ _ _ => simp [Search.Ty.isP]

theorem nPval {s : Own H} (p : (ty H s).isP = true) : G.nP i (pv H s) = (ty H s).p := by
  have n := isP_nor H p
  have c := class_ H s
  rcases H.split ⟨n.k,n.p⟩ n.clear with q|q|q
  · rw [c.2.2.mpr ⟨p,q.1⟩,q.2.2.2.2]; rfl
  · rw [c.1.mpr ⟨p,q.1⟩,q.2.2.2.2]; rfl
  · rw [c.2.1.mpr ⟨p,q.1⟩,q.2.2.2.2]; rfl

/-- The owner of a `P`-vertex. -/
theorem owner {v : V} (p : PC G i K v) : ∃ s : Own H, Nor G i K v s.1 ∧ (ty H s).isP = true ∧ pv H s = v := by
  obtain ⟨w,n⟩ := H.nor p (H.clear p.1)
  exact ⟨⟨w,site n.white n.own p.1⟩,n,nor_isP H (s := ⟨w,_⟩) n⟩

theorem whiteSite {x w : V} (k : K x) (iw : i w = 1) (xw : G.A x w = 1) : ∃ s : Own H, s.1 = w :=
  ⟨⟨w,site iw (rev xw) k⟩,rfl⟩

/-- The two owners at an `E`-vertex and its one other neighbor. -/
theorem ends {x : V} (e : EC G i K x) : ∃ (f : V) (s t : Own H), G.Triple x f s.1 t.1 ∧ i f = 0 ∧ s ≠ t := by
  obtain ⟨f,w,u,t,jf,iw,iu⟩ := H.frameE e
  exact ⟨f,⟨w,site iw (rev t.xb) e.1⟩,⟨u,site iu (rev t.xc) e.1⟩,t,jf,fun q => t.bc (congrArg Subtype.val q)⟩

theorem Exact.clearS (s : Own H) : G.Clear s.1 := by
  intro a b sa sb
  have := H.clear (H.all s.2 sa) s.1 b (rev sa)
  rcases G.binary a b with q|q
  · exact q
  · have := this q; omega

/-- The other two neighbors of an owner, seen from an `E`-vertex. -/
inductive AtE (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Ty → V → V → Prop
  | T {c d : V} : Nor G i K c w → tight G i K c → ZC G i K d → AtE G i K w .T c d
  | L {c d : V} : Nor G i K c w → loose G i K c → EC G i K d → AtE G i K w .L c d
  | X {c d : V} : Nor G i K c w → XC G i K c → EC G i K d → AtE G i K w .X c d
  | A {c d : V} : ZC G i K c → EC G i K d → AtE G i K w .A c d
  | B {c d : V} : ZC G i K c → ZC G i K d → AtE G i K w .B c d
  | F {c d : V} : EC G i K c → EC G i K d → AtE G i K w .F c d

theorem atE {s : Own H} {x : V} (e : EC G i K x) (sx : G.A s.1 x = 1) :
    ∃ c d, G.Triple s.1 x c d ∧ AtE G i K s.1 (ty H s) c d ∧ ((ty H s).isP = true → c = pv H s) := by
  obtain ⟨b,c,t,k⟩ := spec H s
  have e2 := e.2
  have np : ∀ {v}, Nor G i K v s.1 → x ≠ v := fun n q => by have := n.p; rw [← q] at this; omega
  have nz : ∀ {v}, ZC G i K v → x ≠ v := fun n q => by have := n.2; rw [← q] at this; omega
  revert k
  generalize ty H s = y
  intro k
  cases k with
  | T n p eb zc => rcases t.casesOf sx with q|q|q; exacts [absurd q (np n),⟨_,_,q ▸ Deficits.flip (Deficits.rotate t),.T n p zc,fun _ => rfl⟩,absurd q (nz zc)]
  | L n p eb ec => rcases t.casesOf sx with q|q|q; exacts [absurd q (np n),⟨_,_,q ▸ Deficits.flip (Deficits.rotate t),.L n p ec,fun _ => rfl⟩,⟨_,_,q ▸ Deficits.rotate (Deficits.rotate t),.L n p eb,fun _ => rfl⟩]
  | X n p eb ec => rcases t.casesOf sx with q|q|q; exacts [absurd q (np n),⟨_,_,q ▸ Deficits.flip (Deficits.rotate t),.X n p ec,fun _ => rfl⟩,⟨_,_,q ▸ Deficits.rotate (Deficits.rotate t),.X n p eb,fun _ => rfl⟩]
  | A ea eb zc => rcases t.casesOf sx with q|q|q; exacts [⟨_,_,q ▸ Deficits.flip t,.A zc eb,fun h => by simp [Search.Ty.isP] at h⟩,⟨_,_,q ▸ Deficits.rotate t,.A zc ea,fun h => by simp [Search.Ty.isP] at h⟩,absurd q (nz zc)]
  | B ea zb zc => rcases t.casesOf sx with q|q|q; exacts [⟨_,_,q ▸ t,.B zb zc,fun h => by simp [Search.Ty.isP] at h⟩,absurd q (nz zb),absurd q (nz zc)]
  | C za zb zc => rcases t.casesOf sx with q|q|q; exacts [absurd q (nz za),absurd q (nz zb),absurd q (nz zc)]
  | F ea eb ec => rcases t.casesOf sx with q|q|q; exacts [⟨_,_,q ▸ t,.F eb ec,fun h => by simp [Search.Ty.isP] at h⟩,⟨_,_,q ▸ Deficits.rotate t,.F ec ea,fun h => by simp [Search.Ty.isP] at h⟩,⟨_,_,q ▸ Deficits.rotate (Deficits.rotate t),.F ea eb,fun h => by simp [Search.Ty.isP] at h⟩]

end SubcubicPacking.Crit
