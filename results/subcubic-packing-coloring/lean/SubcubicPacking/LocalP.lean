-- Local inequalities at the vertices of type `P`.
import SubcubicPacking.Local

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
variable {v w b u x a s z d e e' p₁ p₂ : V}
include h

theorem T_P (n : Nor G i K v w) (g : V → Int) : T G i g v = G.N g w := by
  obtain ⟨p,q,t⟩ := first h.geo (rev n.own)
  have e := n.p
  have iv := h.core.sub v n.k
  unfold paint at e
  rw [if_neg (by omega),t.eval i] at e
  have := n.white
  have := flags h.val p; have := flags h.val q
  unfold T
  rw [t.eval,n.white,show i p = 0 by omega,show i q = 0 by omega]
  omega

/-- The owner sees exactly the class of its vertex. -/
theorem ownerSum (n : Nor G i K v w) :
    G.N (ind (XC G i K)) w = ind (XC G i K) v ∧ G.N (ind (tight G i K)) w = ind (tight G i K) v ∧
    G.N (ind (loose G i K)) w = ind (loose G i K) v := by
  obtain ⟨p,q,t⟩ := first h.geo n.own
  have sl := h.slots n t
  have p0 := h.notP (a := p) (by omega)
  have q0 := h.notP (a := q) (by omega)
  rw [t.eval,t.eval,t.eval]
  omega

theorem other (ex : EC G i K e) (iw : i w = 1) (we : G.A w e = 1) :
    ∃ f u, G.Triple e f w u ∧ i f = 0 ∧ i u = 1 := by
  obtain ⟨f,p,q,t,jf,ip,iq⟩ := h.frameE ex
  rcases t.casesOf (rev we) with g|g|g
  · subst g; omega
  · subst g; exact ⟨f,q,t,jf,iq⟩
  · subst g; exact ⟨f,p,Deficits.flip t,jf,ip⟩

omit h in
theorem bitOf {P : V → Prop} (x : V) : ind P x = bit (P x) := rfl
omit h in
theorem ind01 (P : V → Prop) (x : V) : ind P x = 0 ∨ ind P x = 1 := by
  by_cases p : P x <;> simp [ind,bit,p]

/-- What a target of a normal vertex with two `P`-neighbors is. -/
theorem target (xv : XC G i K v) (n : Nor G i K v w) (t : G.Triple w v e e') (ex : EC G i K e) :
    (ind (bd G i K) e = bit (G.nP i e = 1)) ∧
    ((ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0) ∨
    ∃ v' u, Nor G i K v' u ∧ G.A u e = 1 ∧ u ≠ w ∧ G.A v v' = 1 ∧
    ((XC G i K v' ∧ ind (bd G i K) e = 0 ∧ ind (fa G i K) e = 1 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0) ∨
     (XC G i K v' ∧ ind (bd G i K) e = 1 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 1 ∧ ind (fk G i K) e = 0 ∧
        ind (fa G i K) e' = 0 ∧ ind (fb G i K) e' = 0 ∧ ind (fj G i K) e' = 0) ∨
     (tight G i K v' ∧ ind (bd G i K) e = 0 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 1 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0 ∧
        ind (bd G i K) e' = 1) ∨
     (loose G i K v' ∧ ind (bd G i K) e = 1 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 1))) := by
  have sd : ind (bd G i K) e = bit (G.nP i e = 1) := by simp only [ind,bd,ex,true_and]
  refine ⟨sd,?_⟩
  obtain ⟨f,u,te,jf,iu⟩ := h.other ex n.white t.xb
  have o := h.ownerSum n
  rw [ind_true xv] at o
  have wt : ind (tight G i K) v = 0 := ind_false fun q => by have := q.1.2; have := xv.2.1; omega
  have wl : ind (loose G i K) v = 0 := ind_false fun q => by have := q.1.2; have := xv.2.1; omega
  have hq := T_E (ind (XC G i K)) te jf n.white iu
  have ht := T_E (ind (tight G i K)) te jf n.white iu
  have hl := T_E (ind (loose G i K)) te jf n.white iu
  have sa : ind (fa G i K) e = bit (T G i (ind (XC G i K)) e = 2 ∧ G.nP i e = 0) := by simp only [ind,fa,ex,true_and]
  have sj : ind (fj G i K) e = bit (T G i (ind (XC G i K)) e = 2 ∧ G.nP i e = 1) := by simp only [ind,fj,ex,true_and]
  have sb : ind (fb G i K) e = bit (T G i (ind (XC G i K)) e = 1 ∧ T G i (ind (tight G i K)) e = 1) := by simp only [ind,fb,ex,true_and]
  have sk : ind (fk G i K) e = bit (T G i (ind (XC G i K)) e = 1 ∧ T G i (ind (loose G i K)) e = 1 ∧ G.nP i e = 1) := by
    simp only [ind,fk,ex,true_and]
  rw [sd,sa,sj,sb,sk,hq,ht,hl,o.1,o.2.1,o.2.2,wt,wl]
  have ue := rev te.xc
  have uw := te.bc.symm
  have np := h.npE ex.2
  rcases h.code ex iu ue with ⟨a,b,c,_,_⟩|⟨v',n',p,a,b,c,_,_⟩|⟨v',n',p,a,b,c,_,_⟩|⟨v',n',p,a,b,c,_,_⟩|⟨_,_,_,_,_,a,b,c,_,_⟩|⟨_,_,_,_,_,a,b,c,_,_⟩ <;>
    rw [a,b,c]
  · left; simp [bit]
  · right
    have adj : G.A v v' = 1 := (G.binary v v').resolve_left fun q => by
      have := (h.apart (.inl xv) n n' uw.symm t.xb ue ex.2 q).1; have := p.2.1; omega
    refine ⟨v',u,n',ue,uw,adj,?_⟩
    rcases np with q|q
    · left; simp [bit,q,p]
    · right; left
      have none : ∀ {d k}, Exch G i K d → Nor G i K d k → G.A k e' = 1 → k ≠ w → False := by
        intro d k ed nd ke kw
        exact h.jOther (.inl p) n' xv n (rev adj) (Deficits.flip (rotate t)) ue ex.2 q ed nd ke kw.symm
      have zero : ind (fa G i K) e' = 0 ∧ ind (fb G i K) e' = 0 ∧ ind (fj G i K) e' = 0 := by
        by_cases ey : EC G i K e'
        · obtain ⟨f2,u2,t2,jf2,iu2⟩ := h.other ey n.white t.xc
          have hq2 := T_E (ind (XC G i K)) t2 jf2 n.white iu2
          have ht2 := T_E (ind (tight G i K)) t2 jf2 n.white iu2
          rw [o.1] at hq2; rw [o.2.1,wt] at ht2
          have z : G.N (ind (XC G i K)) u2 = 0 ∧ G.N (ind (tight G i K)) u2 = 0 := by
            rcases h.code ey iu2 (rev t2.xc) with ⟨a,b,_,_,_⟩|⟨d,nd,pd,_,_,_,_,_⟩|⟨d,nd,pd,_,_,_,_,_⟩|⟨_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩
            · exact ⟨a,b⟩
            · exact (none (.inl pd) nd (rev t2.xc) t2.bc.symm).elim
            · exact (none (.inr pd) nd (rev t2.xc) t2.bc.symm).elim
            · exact ⟨a,b⟩
            · exact ⟨a,b⟩
            · exact ⟨a,b⟩
          exact ⟨ind_false fun q => by have := q.2.1; omega,ind_false fun q => by have := q.2.2; omega,
            ind_false fun q => by have := q.2.1; omega⟩
        · exact ⟨ind_false fun q => ey q.1,ind_false fun q => ey q.1,ind_false fun q => ey q.1⟩
      simp [bit,q,p,zero]
  · right
    have adj : G.A v v' = 1 := (G.binary v v').resolve_left fun q => by
      have := (h.apart (.inl xv) n n' uw.symm t.xb ue ex.2 q).2.1; have := h.tight_b p n'; omega
    have r := h.beside p n' n (rev adj) uw t ue ex.2 ex.1 (.inl (.inl xv))
    refine ⟨v',u,n',ue,uw,adj,.inr (.inr (.inl ?_))⟩
    have z : ind (bd G i K) e' = 1 := ind_true (⟨⟨r.2.2.1,r.2.2.2.1⟩,r.2.2.2.2⟩ : bd G i K e')
    rw [z]
    simp [bit,r.1,p]
  · rcases np with q|q
    · left; simp [bit,q]
    · right
      have adj : G.A v v' = 1 := (G.binary v v').resolve_left fun q' => by
        have := (h.apart (.inl xv) n n' uw.symm t.xb ue ex.2 q').2.2.1; omega
      exact ⟨v',u,n',ue,uw,adj,.inr (.inr (.inr (by simp [bit,q,p])))⟩
  · left; simp [bit]
  · left; simp [bit]

theorem targetZero (ne : ¬ EC G i K e) : ind (bd G i K) e = 0 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧
    ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0 :=
  ⟨ind_false fun q => ne q.1,ind_false fun q => ne q.1,ind_false fun q => ne q.1,ind_false fun q => ne q.1,
    ind_false fun q => ne q.1⟩

def pp2 (G : Exchange.Graph V) (i : V → Int) (y : V) : Prop := G.paint i y = 2 ∧ G.nP i y = 2

/-- A `P`-neighbor is tight, loose or has two `P`-neighbors, exclusively. -/
theorem excl (y : V) : ind (tight G i K) y + ind (loose G i K) y + ind (pp2 G i) y ≤ 1 ∧
    (ind (tight G i K) y = 0 ∨ ind (tight G i K) y = 1) ∧ (ind (loose G i K) y = 0 ∨ ind (loose G i K) y = 1) ∧
    (ind (pp2 G i) y = 0 ∨ ind (pp2 G i) y = 1) := by
  refine ⟨?_,ind01 _ _,ind01 _ _,ind01 _ _⟩
  have s := tSplit h.core y
  by_cases t : TC G i K y
  · have : ¬ pp2 G i y := fun q => by have := q.2; have := t.2; omega
    rw [ind_true t] at s; rw [ind_false this]; omega
  · rw [ind_false t] at s; have := ind01 (pp2 G i) y; omega

theorem codeAt (n : Nor G i K v w) (t : G.Triple w v e e') (f : V → Prop) (hf : ∀ y, f y → EC G i K y) :
    T G i (ind f) v = ind f e + ind f e' := by
  rw [h.T_P n,t.eval,ind_false (fun q => by have := (hf v q).2; have := n.p; omega : ¬ f v)]; omega

/-- A target using a neighbor with class numbers `t l x`. -/
def Uses (t l x β a b j k β' a' b' j' : Int) : Prop :=
  (x = 1 ∧ β = 0 ∧ a = 1 ∧ b = 0 ∧ j = 0 ∧ k = 0) ∨
  (x = 1 ∧ β = 1 ∧ a = 0 ∧ b = 0 ∧ j = 1 ∧ k = 0 ∧ a' = 0 ∧ b' = 0 ∧ j' = 0) ∨
  (t = 1 ∧ β = 0 ∧ a = 0 ∧ b = 1 ∧ j = 0 ∧ k = 0 ∧ β' = 1) ∨
  (l = 1 ∧ β = 1 ∧ a = 0 ∧ b = 0 ∧ j = 0 ∧ k = 1)

omit h in
theorem xNum {t l x t' l' x' β a b j k β' a' b' j' k' c : Int}
    (e1 : t + l + x ≤ 1) (e2 : (t = 0 ∨ t = 1) ∧ (l = 0 ∨ l = 1) ∧ (x = 0 ∨ x = 1))
    (e1' : t' + l' + x' ≤ 1) (e2' : (t' = 0 ∨ t' = 1) ∧ (l' = 0 ∨ l' = 1) ∧ (x' = 0 ∨ x' = 1))
    (bc : β + β' ≤ x + x') (hc : (t + t' = 2 ∧ c = 1) ∨ (t + t' ≤ 1 ∧ c = 0))
    (b1 : β = 0 ∨ β = 1) (b2 : β' = 0 ∨ β' = 1)
    (h : ((a = 0 ∧ b = 0 ∧ j = 0 ∧ k = 0) ∧ (a' = 0 ∧ b' = 0 ∧ j' = 0 ∧ k' = 0)) ∨
      ((a = 0 ∧ b = 0 ∧ j = 0 ∧ k = 0) ∧ (Uses t l x β' a' b' j' k' β a b j ∨ Uses t' l' x' β' a' b' j' k' β a b j)) ∨
      ((a' = 0 ∧ b' = 0 ∧ j' = 0 ∧ k' = 0) ∧ (Uses t l x β a b j k β' a' b' j' ∨ Uses t' l' x' β a b j k β' a' b' j')) ∨
      (Uses t l x β a b j k β' a' b' j' ∧ Uses t' l' x' β' a' b' j' k' β a b j) ∨
      (Uses t' l' x' β a b j k β' a' b' j' ∧ Uses t l x β' a' b' j' k' β a b j)) :
    (a+a') + (j+j') + (0+t+t') + (0+l+l') ≤ 2 ∧ (β+β') + (0+t+t') + (0+l+l') ≤ 2 ∧ (β+β') + (a+a') + (b+b') ≤ 2 ∧
      (a+a') + 2*(b+b') + 2*(j+j') + 2*c ≤ 2 ∧ (b+b') + (k+k') + (j+j') + c ≤ 1 := by
  unfold Uses at h
  rcases h with ⟨r,r'⟩|⟨r,r'|r'⟩|⟨r,r'|r'⟩|⟨r,r'⟩|⟨r,r'⟩
  · omega
  · rcases r' with r'|r'|r'|r' <;> omega
  · rcases r' with r'|r'|r'|r' <;> omega
  · rcases r' with r'|r'|r'|r' <;> omega
  · rcases r' with r'|r'|r'|r' <;> omega
  · rcases r with r|r|r|r <;> rcases r' with r'|r'|r'|r' <;> omega
  · rcases r with r|r|r|r <;> rcases r' with r'|r'|r'|r' <;> omega

/-- The inequalities at a normal vertex with two `P`-neighbors. -/
theorem xLocal (xv : XC G i K v) :
    let a := T G i (ind (fa G i K)) v
    let b := T G i (ind (fb G i K)) v
    let j := T G i (ind (fj G i K)) v
    let k := T G i (ind (fk G i K)) v
    let β := T G i (ind (bd G i K)) v
    let y := G.N (ind (tight G i K)) v
    let l := G.N (ind (loose G i K)) v
    let c := ind (dbl G i K) v
    a + j + y + l ≤ 2 ∧ β + y + l ≤ 2 ∧ β + a + b ≤ 2 ∧ a + 2*b + 2*j + 2*c ≤ 2 ∧ b + k + j + c ≤ 1 := by
  obtain ⟨w,n⟩ := h.xNor xv
  obtain ⟨e,e',t⟩ := first h.geo n.own
  obtain ⟨p,q,tv⟩ := first h.geo (rev n.own)
  dsimp only
  rw [h.codeAt n t _ (fun y q => q.1),h.codeAt n t _ (fun y q => q.1),h.codeAt n t _ (fun y q => q.1),
    h.codeAt n t _ (fun y q => q.1),h.codeAt n t _ (fun y q => q.1),tv.eval,tv.eval]
  have w0 : ind (tight G i K) w = 0 ∧ ind (loose G i K) w = 0 := by
    have := h.core.sub w
    have := n.white
    exact ⟨ind_false fun q => by have := h.core.sub w q.1.1.1; omega,ind_false fun q => by have := h.core.sub w q.1.1.1; omega⟩
  have c0 : ind (dbl G i K) v = bit (ind (tight G i K) p + ind (tight G i K) q = 2) := by
    simp only [ind,dbl,xv,true_and]
    rw [tv.eval,w0.1]; simp only [ind,Int.zero_add]
  rw [c0,w0.1,w0.2]
  have bs := Bits.bit_dec (ind (tight G i K) p + ind (tight G i K) q = 2)
  have ep := h.excl p; have eq := h.excl q
  have bc := h.badCount (.inl xv) n t tv
  have le : ∀ g, ind (bd G i K) g ≤ bit (G.paint i g = 1 ∧ G.nP i g = 1) := by
    intro g
    by_cases q : bd G i K g
    · rw [ind_true q]; simp [bit,q.1.2,q.2]
    · rw [ind_false q]; exact bnn _
  have le1 := le e; have le2 := le e'
  change _ ≤ ind (pp2 G i) p + ind (pp2 G i) q at bc
  have bcx : ind (bd G i K) e + ind (bd G i K) e' ≤ ind (pp2 G i) p + ind (pp2 G i) q := by omega
  have mem : ∀ {v' u}, Nor G i K v' u → G.A v v' = 1 → v' = p ∨ v' = q := by
    intro v' u n' a
    rcases tv.casesOf a with g|g|g
    · subst g; have := n'.p; have := h.white_paint n.white; omega
    · exact .inl g
    · exact .inr g
  have ppX : ∀ {v'}, XC G i K v' → ind (pp2 G i) v' = 1 := fun x => ind_true ⟨x.1.2,x.2.1⟩
  clear c0
  have bs' : (ind (tight G i K) p + ind (tight G i K) q = 2 ∧ bit (ind (tight G i K) p + ind (tight G i K) q = 2) = 1) ∨
      (ind (tight G i K) p + ind (tight G i K) q ≤ 1 ∧ bit (ind (tight G i K) p + ind (tight G i K) q = 2) = 0) := by
    by_cases q0 : ind (tight G i K) p + ind (tight G i K) q = 2
    · exact .inl ⟨q0,by simp [bit,q0]⟩
    · exact .inr ⟨by omega,by simp [bit,q0]⟩
  -- one target, summarized by the neighbor it uses
  have one : ∀ {e e'}, G.Triple w v e e' → (ind (bd G i K) e = 0 ∨ ind (bd G i K) e = 1) ∧
      ((ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0) ∨
      ∃ v' u, Nor G i K v' u ∧ G.A u e = 1 ∧ u ≠ w ∧ (v' = p ∨ v' = q) ∧
      ((ind (pp2 G i) v' = 1 ∧ ind (bd G i K) e = 0 ∧ ind (fa G i K) e = 1 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0) ∨
       (ind (pp2 G i) v' = 1 ∧ ind (bd G i K) e = 1 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 1 ∧ ind (fk G i K) e = 0 ∧
          ind (fa G i K) e' = 0 ∧ ind (fb G i K) e' = 0 ∧ ind (fj G i K) e' = 0) ∨
       (ind (tight G i K) v' = 1 ∧ ind (bd G i K) e = 0 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 1 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 0 ∧
          ind (bd G i K) e' = 1) ∨
       (ind (loose G i K) v' = 1 ∧ ind (bd G i K) e = 1 ∧ ind (fa G i K) e = 0 ∧ ind (fb G i K) e = 0 ∧ ind (fj G i K) e = 0 ∧ ind (fk G i K) e = 1))) := by
    intro e e' t
    refine ⟨ind01 _ _,?_⟩
    by_cases ex : EC G i K e
    · rcases (h.target xv n t ex).2 with r|⟨v',u,n',ue,uw,adj,r⟩
      · exact .inl r
      · refine .inr ⟨v',u,n',ue,uw,mem n' adj,?_⟩
        rcases r with r|r|r|r
        · exact .inl ⟨ppX r.1,r.2⟩
        · exact .inr (.inl ⟨ppX r.1,r.2⟩)
        · exact .inr (.inr (.inl ⟨ind_true r.1,r.2⟩))
        · exact .inr (.inr (.inr ⟨ind_true r.1,r.2⟩))
    · exact .inl (h.targetZero ex).2
  have o1 := one t
  have o2 := one (Deficits.flip t)
  have dif : ∀ {v1 v2 u1 u2}, Nor G i K v1 u1 → Nor G i K v2 u2 → G.A u1 e = 1 → G.A u2 e' = 1 → u1 ≠ w → v1 ≠ v2 := by
    rintro v1 v2 u1 u2 n1 n2 a1 a2 uw rfl
    have := h.same n2 n1.white n1.own
    subst this
    exact t.bc (h.geo.square w u1 e e' uw.symm t.xb t.xc a1 a2)
  refine xNum ep.1 ep.2 eq.1 eq.2 bcx bs' o1.1 o2.1 ?_
  obtain ⟨_,o1⟩ := o1
  obtain ⟨_,o2⟩ := o2
  rcases o1 with r|⟨v1,u1,n1,a1,uw1,m1,r⟩ <;> rcases o2 with r'|⟨v2,u2,n2,a2,uw2,m2,r'⟩
  · exact .inl ⟨r,r'⟩
  · rcases m2 with rfl|rfl
    · exact .inr (.inl ⟨r,.inl r'⟩)
    · exact .inr (.inl ⟨r,.inr r'⟩)
  · rcases m1 with rfl|rfl
    · exact .inr (.inr (.inl ⟨r',.inl r⟩))
    · exact .inr (.inr (.inl ⟨r',.inr r⟩))
  · have nv := dif n1 n2 a1 a2 uw1
    rcases m1 with rfl|rfl <;> rcases m2 with rfl|rfl
    · exact (nv rfl).elim
    · exact .inr (.inr (.inr (.inl ⟨r,r'⟩)))
    · exact .inr (.inr (.inr (.inr ⟨r,r'⟩)))
    · exact (nv rfl).elim

/-- The inequality at a tight vertex. -/
theorem tLocal (tv : tight G i K v) :
    T G i (ind (bd G i K)) v + T G i (ind (fb G i K)) v ≤ G.N (ind (PP G i K)) v := by
  obtain ⟨w,n⟩ := h.tNor tv.1
  obtain ⟨e,e',t⟩ := first h.geo n.own
  obtain ⟨p,q,tw⟩ := first h.geo (rev n.own)
  rw [h.codeAt n t _ (fun y q => q.1),h.codeAt n t _ (fun y q => q.1),tw.eval]
  have bc := h.badCount (.inr tv) n t tw
  have keep : ∀ y, G.A v y = 1 → bit (G.paint i y = 2 ∧ G.nP i y = 2) ≤ ind (PP G i K) y := by
    intro y vy
    by_cases r : G.paint i y = 2 ∧ G.nP i y = 2
    · rw [ind_true (P := PP G i K) ⟨⟨tKeep h.core n.k n.p tv.1.2 y (h.zero (by omega)) (close vy),r.1⟩,r.2⟩]
      simp [bit,r]
    · simp only [bit,r,if_false]; exact ib _ _
  have k1 := keep p tw.xb; have k2 := keep q tw.xc
  have k0 := ib (PP G i K) w
  have le : ∀ g, ind (bd G i K) g ≤ bit (G.paint i g = 1 ∧ G.nP i g = 1) := by
    intro g
    by_cases q : bd G i K g
    · rw [ind_true q]; simp [bit,q.1.2,q.2]
    · rw [ind_false q]; exact bnn _
  have sl := h.slots n t
  have tb := h.tight_b tv n
  -- a shared target of a tight vertex uses its only `P`-neighbor
  have main : ∀ {e e'}, G.Triple w v e e' → ind (fb G i K) e = 0 ∨
      (ind (fb G i K) e = 1 ∧ ind (bd G i K) e = 0 ∧ 1 ≤ ind (PP G i K) p + ind (PP G i K) q ∧ G.paint i e = 1) := by
    intro e e' t
    by_cases fe : fb G i K e
    · right
      obtain ⟨f,u,te,jf,iu⟩ := h.other fe.1 n.white t.xb
      have hq := T_E (ind (XC G i K)) te jf n.white iu
      have ht := T_E (ind (tight G i K)) te jf n.white iu
      have o := h.ownerSum n
      have nx : ind (XC G i K) v = 0 := ind_false fun q => by have := q.2.1; have := tv.1.2; omega
      rw [nx,ind_true tv] at o
      have q1 := fe.2.1; have q2 := fe.2.2
      rcases h.code fe.1 iu (rev te.xc) with ⟨a,b,_,_,_⟩|⟨v',n',p',a,b,_,_,_⟩|⟨_,_,_,a,b,_,_,_⟩|⟨_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩ <;>
        try omega
      have adj : G.A v v' = 1 := (G.binary v v').resolve_left fun q => by
        have := (h.apart (.inr tv) n n' te.bc t.xb (rev te.xc) fe.1.2 q).1; have := p'.2.1; omega
      obtain ⟨g,t'⟩ := two h.geo n'.own (rev te.xc) (by rintro rfl; have := n'.p; have := fe.1.2; omega)
      have r := h.beside tv n n' adj te.bc t' t.xb fe.1.2 fe.1.1 (.inl (.inl p'))
      have pp : ind (PP G i K) v' = 1 := ind_true ⟨p'.1,p'.2.1⟩
      refine ⟨ind_true fe,ind_false fun q => by have := q.2; omega,?_,fe.1.2⟩
      have := ib (PP G i K) p; have := ib (PP G i K) q
      rcases tw.casesOf adj with g|g|g
      · subst g; have := n'.p; have := h.white_paint n.white; omega
      · subst g; omega
      · subst g; omega
    · exact .inl (ind_false fe)
  have m1 := main t; have m2 := main (Deficits.flip t)
  have l1 := le e; have l2 := le e'
  have b0 : ∀ g, G.paint i g ≠ 1 → ind (bd G i K) g = 0 := fun g ne => ind_false fun q => ne q.1.2
  have f0 : ∀ g, G.paint i g ≠ 1 → ind (fb G i K) g = 0 := fun g ne => ind_false fun q => ne q.1.2
  have r1 := ind01 (bd G i K) e; have r2 := ind01 (bd G i K) e'
  by_cases pe : G.paint i e = 1
  · have := b0 e' (by omega); have := f0 e' (by omega); omega
  · have := b0 e pe; have := f0 e pe; omega

/-- The inequality at a loose vertex. -/
theorem lLocal (lv : loose G i K v) : T G i (ind (fk G i K)) v ≤ G.N (ind (PP G i K)) v := by
  obtain ⟨w,n⟩ := h.tNor lv.1
  obtain ⟨e,e',t⟩ := first h.geo n.own
  obtain ⟨p,q,tw⟩ := first h.geo (rev n.own)
  rw [h.codeAt n t _ (fun y q => q.1)]
  have o := h.ownerSum n
  have nx : ind (XC G i K) v = 0 := ind_false fun q => by have := q.2.1; have := lv.1.2; omega
  have nt : ind (tight G i K) v = 0 := ind_false fun q => by
    have := h.tight_b q n; have := h.loose_b lv n; omega
  rw [nx,nt,ind_true lv] at o
  have main : ∀ {e e'}, G.Triple w v e e' → fk G i K e →
      ∃ v' u, Nor G i K v' u ∧ XC G i K v' ∧ G.A v v' = 1 ∧ G.A u e = 1 ∧ u ≠ w := by
    intro e e' t fe
    obtain ⟨f,u,te,jf,iu⟩ := h.other fe.1 n.white t.xb
    have hq := T_E (ind (XC G i K)) te jf n.white iu
    have hl := T_E (ind (loose G i K)) te jf n.white iu
    have q1 := fe.2.1; have q2 := fe.2.2.1
    rcases h.code fe.1 iu (rev te.xc) with ⟨a,b,_,_,_⟩|⟨v',n',p',a,b,_,_,_⟩|⟨_,_,_,a,b,_,_,_⟩|⟨_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩|⟨_,_,_,_,_,a,b,_,_,_⟩ <;>
      try omega
    refine ⟨v',u,n',p',rev ((G.binary v' v).resolve_left fun q => ?_),rev te.xc,te.bc.symm⟩
    have := (h.apart (.inl p') n' n te.bc.symm (rev te.xc) t.xb fe.1.2 q).2.2.1
    have := fe.2.2.2; omega
  have pos : ∀ {v'}, XC G i K v' → G.A v v' = 1 → 1 ≤ G.N (ind (PP G i K)) v := by
    intro v' x a
    have := nLower h.geo (ib (PP G i K)) a
    rwa [ind_true (P := PP G i K) ⟨x.1,x.2.1⟩] at this
  by_cases a : fk G i K e <;> by_cases b : fk G i K e'
  · obtain ⟨v1,u1,n1,x1,a1,c1,d1⟩ := main t a
    obtain ⟨v2,u2,n2,x2,a2,c2,_⟩ := main (Deficits.flip t) b
    have ne : v1 ≠ v2 := by
      rintro rfl
      have := h.same n2 n1.white n1.own
      subst this
      exact t.bc (h.geo.square w u1 e e' d1.symm t.xb t.xc c1 c2)
    have np := lv.1.2
    obtain ⟨c,t3⟩ := two h.geo a1 a2 ne
    unfold nP at np
    rw [t3.eval] at np
    have := bnn (G.paint i c = 2)
    simp only [P,x1.1.2,x2.1.2,bit] at np this
    norm_num at np
    omega
  · obtain ⟨_,_,_,x1,a1,_,_⟩ := main t a
    rw [ind_true a,ind_false b]; have := pos x1 a1; omega
  · obtain ⟨_,_,_,x1,a1,_,_⟩ := main (Deficits.flip t) b
    rw [ind_true b,ind_false a]; have := pos x1 a1; omega
  · rw [ind_false a,ind_false b]; exact nNN h.geo (ib _) v

end SubcubicPacking.Crit
