-- Local inequalities at the vertices of a critical set.
import SubcubicPacking.Rules
import SubcubicPacking.Bits

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}

section defs
variable (G : Exchange.Graph V) (i : V → Int) (K : V → Prop)
/-- Two steps through a white vertex. -/
def T (f : V → Int) (x : V) : Int := G.N (fun w => i w * G.N f w) x
def tA (w : V) : Prop := i w = 1 ∧ G.N (ind (EC G i K)) w = 2 ∧ G.N (ind (ZC G i K)) w = 1
def tB (w : V) : Prop := i w = 1 ∧ G.N (ind (EC G i K)) w = 1 ∧ G.N (ind (ZC G i K)) w = 2
def tC (w : V) : Prop := i w = 1 ∧ G.N (ind (ZC G i K)) w = 3
def PP (y : V) : Prop := PC G i K y ∧ G.nP i y = 2
def bd (x : V) : Prop := EC G i K x ∧ G.nP i x = 1
def fa (x : V) : Prop := EC G i K x ∧ T G i (ind (XC G i K)) x = 2 ∧ G.nP i x = 0
def fj (x : V) : Prop := EC G i K x ∧ T G i (ind (XC G i K)) x = 2 ∧ G.nP i x = 1
def fb (x : V) : Prop := EC G i K x ∧ T G i (ind (XC G i K)) x = 1 ∧ T G i (ind (tight G i K)) x = 1
def fk (x : V) : Prop := EC G i K x ∧ T G i (ind (XC G i K)) x = 1 ∧ T G i (ind (loose G i K)) x = 1 ∧ G.nP i x = 1
def dbl (y : V) : Prop := XC G i K y ∧ G.N (ind (tight G i K)) y = 2
def com (z : V) : Prop := ZC G i K z ∧ G.N (ind (tC G i K)) z = 1 ∧ G.N (ind (tA G i K)) z = 0 ∧
  G.N (ind (mixed G i K)) z = 0
end defs

theorem ind_true {P : V → Prop} {x : V} (p : P x) : ind P x = 1 := by simp [ind,bit,p]
theorem ind_false {P : V → Prop} {x : V} (p : ¬ P x) : ind P x = 0 := by simp [ind,bit,p]

variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
variable {v w b u x a s z d e : V}
include h

theorem notP (p : G.paint i a ≠ 2) : ind (XC G i K) a = 0 ∧ ind (tight G i K) a = 0 ∧ ind (loose G i K) a = 0 :=
  ⟨ind_false fun q => p q.1.2,ind_false fun q => p q.1.1.2,ind_false fun q => p q.1.1.2⟩

theorem split (p : PC G i K v) (c : G.Clear v) :
    (XC G i K v ∧ ind (XC G i K) v = 1 ∧ ind (tight G i K) v = 0 ∧ ind (loose G i K) v = 0 ∧ G.nP i v = 2) ∨
    (tight G i K v ∧ ind (XC G i K) v = 0 ∧ ind (tight G i K) v = 1 ∧ ind (loose G i K) v = 0 ∧ G.nP i v = 1) ∨
    (loose G i K v ∧ ind (XC G i K) v = 0 ∧ ind (tight G i K) v = 0 ∧ ind (loose G i K) v = 1 ∧ G.nP i v = 1) := by
  have q := pCore h.core p.1 p.2
  by_cases two : G.nP i v = 2
  · have nt : ¬ TC G i K v := fun t => by have := t.2; omega
    exact .inl ⟨⟨p,two,c⟩,ind_true ⟨p,two,c⟩,ind_false fun t => nt t.1,ind_false fun t => nt t.1,two⟩
  · have t : TC G i K v := ⟨p,by omega⟩
    have nx : ¬ XC G i K v := fun x => two x.2.1
    have s := tSplit h.core v
    rw [ind_true t] at s
    by_cases ti : tight G i K v
    · rw [ind_true ti] at s
      exact .inr (.inl ⟨ti,ind_false nx,ind_true ti,by omega,t.2⟩)
    · rw [ind_false ti] at s
      have lo : loose G i K v := by by_contra n; rw [ind_false n] at s; omega
      exact .inr (.inr ⟨lo,ind_false nx,ind_false ti,ind_true lo,t.2⟩)

/-- What a white vertex is to its neighbor of type `E`. -/
inductive Code (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (x w : V) : Prop
  | none (a : G.N (ind (XC G i K)) w = 0) (b : G.N (ind (tight G i K)) w = 0) (c : G.N (ind (loose G i K)) w = 0)
      (d : ind (tA G i K) w = 0) (e : ind (tB G i K) w = 0) : Code G i K x w
  | X (v : V) (n : Nor G i K v w) (p : XC G i K v)
      (a : G.N (ind (XC G i K)) w = 1) (b : G.N (ind (tight G i K)) w = 0) (c : G.N (ind (loose G i K)) w = 0)
      (d : ind (tA G i K) w = 0) (e : ind (tB G i K) w = 0) : Code G i K x w
  | Q (v : V) (n : Nor G i K v w) (p : tight G i K v)
      (a : G.N (ind (XC G i K)) w = 0) (b : G.N (ind (tight G i K)) w = 1) (c : G.N (ind (loose G i K)) w = 0)
      (d : ind (tA G i K) w = 0) (e : ind (tB G i K) w = 0) : Code G i K x w
  | L (v : V) (n : Nor G i K v w) (p : loose G i K v)
      (a : G.N (ind (XC G i K)) w = 0) (b : G.N (ind (tight G i K)) w = 0) (c : G.N (ind (loose G i K)) w = 1)
      (d : ind (tA G i K) w = 0) (e : ind (tB G i K) w = 0) : Code G i K x w
  | A (r s : V) (t : G.Triple w x r s) (zr : G.paint i r = 0) (es : G.paint i s = 1)
      (a : G.N (ind (XC G i K)) w = 0) (b : G.N (ind (tight G i K)) w = 0) (c : G.N (ind (loose G i K)) w = 0)
      (d : ind (tA G i K) w = 1) (e : ind (tB G i K) w = 0) : Code G i K x w
  | B (r s : V) (t : G.Triple w x r s) (zr : G.paint i r = 0) (zs : G.paint i s = 0)
      (a : G.N (ind (XC G i K)) w = 0) (b : G.N (ind (tight G i K)) w = 0) (c : G.N (ind (loose G i K)) w = 0)
      (d : ind (tA G i K) w = 0) (e : ind (tB G i K) w = 1) : Code G i K x w

theorem code (ex : EC G i K x) (iw : i w = 1) (wx : G.A w x = 1) : Code G i K x w := by
  obtain ⟨r,s,t⟩ := first h.geo wx
  have px : G.paint i x ≠ 2 := by have := ex.2; omega
  have x0 := h.notP px
  have ez : ∀ q, ind (EC G i K) q = 1 ∧ ind (ZC G i K) q = 0 ∧ G.paint i q = 1 ∨
      ind (EC G i K) q = 0 ∧ ind (ZC G i K) q = 1 ∧ G.paint i q = 0 ∨
      ind (EC G i K) q = 0 ∧ ind (ZC G i K) q = 0 := by
    intro q
    by_cases a : EC G i K q
    · exact .inl ⟨ind_true a,ind_false fun z => by have := a.2; have := z.2; omega,a.2⟩
    · by_cases b : ZC G i K q
      · exact .inr (.inl ⟨ind_false a,ind_true b,b.2⟩)
      · exact .inr (.inr ⟨ind_false a,ind_false b⟩)
  have e1 := ind_true ex
  have z1 : ind (ZC G i K) x = 0 := ind_false fun z => by have := ex.2; have := z.2; omega
  by_cases nr : ∃ v, Nor G i K v w
  · obtain ⟨v,n⟩ := nr
    have f := h.facts n
    obtain ⟨p,q,tv⟩ := first h.geo n.own
    have sl := h.slots n tv
    have p0 := h.notP (a := p) (by omega)
    have q0 := h.notP (a := q) (by omega)
    have v0 : ind (EC G i K) v = 0 ∧ ind (ZC G i K) v = 0 :=
      ⟨ind_false fun z => by have := n.p; have := z.2; omega,ind_false fun z => by have := n.p; have := z.2; omega⟩
    have sX := tv.eval (ind (XC G i K))
    have sT := tv.eval (ind (tight G i K))
    have sL := tv.eval (ind (loose G i K))
    have sE := tv.eval (ind (EC G i K))
    have sZ := tv.eval (ind (ZC G i K))
    have ep := ez p; have eq := ez q
    have np := h.np n
    have nA : ind (tA G i K) w = 0 := ind_false fun z => by have := z.2.1; have := z.2.2; omega
    have nB : ind (tB G i K) w = 0 := ind_false fun z => by have := z.2.1; have := z.2.2; omega
    rcases h.split ⟨n.k,n.p⟩ n.clear with c|c|c
    · exact .X v n c.1 (by omega) (by omega) (by omega) nA nB
    · exact .Q v n c.1 (by omega) (by omega) (by omega) nA nB
    · exact .L v n c.1 (by omega) (by omega) (by omega) nA nB
  · have zero : ∀ q, G.A w q = 1 → ind (XC G i K) q = 0 ∧ ind (tight G i K) q = 0 ∧ ind (loose G i K) q = 0 := by
      intro q wq
      have none : ∀ {c}, PC G i K q → G.Clear q → c := fun p cl => (nr ⟨q,p.1,p.2,cl,iw,wq⟩).elim
      exact ⟨ind_false fun a => none a.1 a.2.2,ind_false fun a => none a.1.1 (h.tClear a.1),
        ind_false fun a => none a.1.1 (h.tClear a.1)⟩
    have r0 := zero r t.xb; have s0 := zero s t.xc
    have sX := t.eval (ind (XC G i K))
    have sT := t.eval (ind (tight G i K))
    have sL := t.eval (ind (loose G i K))
    have sE := t.eval (ind (EC G i K))
    have sZ := t.eval (ind (ZC G i K))
    rcases ez r with r1|r1|r1 <;> rcases ez s with s1|s1|s1
    all_goals first
      | exact .none (by omega) (by omega) (by omega) (ind_false fun z => by have := z.2.1; have := z.2.2; omega)
          (ind_false fun z => by have := z.2.1; have := z.2.2; omega)
      | exact .A r s t (by omega) (by omega) (by omega) (by omega) (by omega) (ind_true ⟨iw,by omega,by omega⟩)
          (ind_false fun z => by have := z.2.1; have := z.2.2; omega)
      | exact .A s r (Deficits.flip t) (by omega) (by omega) (by omega) (by omega) (by omega) (ind_true ⟨iw,by omega,by omega⟩)
          (ind_false fun z => by have := z.2.1; have := z.2.2; omega)
      | exact .B r s t (by omega) (by omega) (by omega) (by omega) (by omega)
          (ind_false fun z => by have := z.2.1; have := z.2.2; omega) (ind_true ⟨iw,by omega,by omega⟩)

theorem frameE (ex : EC G i K x) : ∃ f w u, G.Triple x f w u ∧ i f = 0 ∧ i w = 1 ∧ i u = 1 := by
  obtain ⟨a,b,c,t⟩ := h.geo.three x
  have ix := h.core.sub x ex.1
  have e := fdeg G i x
  have cnt := palette h.val x
  have := ex.2
  rw [t.eval i] at e
  have fa := flags h.val a; have fb := flags h.val b; have fc := flags h.val c
  rcases fa with ia|ia <;> rcases fb with ib|ib <;> rcases fc with ic|ic <;> try omega
  · exact ⟨a,b,c,t,ia,ib,ic⟩
  · exact ⟨b,c,a,rotate t,ib,ic,ia⟩
  · exact ⟨c,a,b,rotate (rotate t),ic,ia,ib⟩

omit h in
theorem T_E {f : V} (g : V → Int) (t : G.Triple x f w u) (jf : i f = 0) (iw : i w = 1) (iu : i u = 1) :
    T G i g x = G.N g w + G.N g u := by
  unfold T; rw [t.eval,jf,iw,iu]; omega

/-- One ordered pair of owners. -/
theorem pairE (ex : EC G i K x) (iw : i w = 1) (iu : i u = 1) (wx : G.A w x = 1) (ux : G.A u x = 1) (wu : w ≠ u)
    (c : Code G i K x w) (c' : Code G i K x u) :
    let q := G.N (ind (XC G i K)) w
    let t := G.N (ind (tight G i K)) w
    let q' := G.N (ind (XC G i K)) u
    let t' := G.N (ind (tight G i K)) u
    let l' := G.N (ind (loose G i K)) u
    t + t' ≤ 1 ∧ (t = 1 → q' + l' ≥ 1 → G.nP i x = 0) ∧
    (q + t = 1 → ind (tA G i K) u = 1 → G.nP i x = 0) ∧
    (ind (tB G i K) w = 1 → q' + t' + ind (tB G i K) u = 0) ∧
    (ind (tB G i K) w = 1 → ind (tA G i K) u + l' ≥ 1 → G.nP i x = 0) := by
  have np := h.npE ex.2
  have share : ∀ {v v'}, Nor G i K v w → Nor G i K v' u → tight G i K v → (Exch G i K v' ∨ G.nP i v' = 1) →
      G.nP i x = 0 ∧ (loose G i K v' ∨ XC G i K v') := by
    intro v v' n n' tv ev
    rcases G.binary v v' with a|a
    · have r := h.apart (.inr tv) n n' wu wx ux ex.2 a
      refine ⟨r.2.2.1,.inl ⟨⟨⟨n'.k,n'.p⟩,r.1⟩,u,iu,n'.own,r.2.1⟩⟩
    · have xv : v' ≠ x := by rintro rfl; have := n'.p; have := ex.2; omega
      obtain ⟨s,t⟩ := two h.geo n'.own ux xv
      have r := h.beside tv n n' a wu t wx ex.2 ex.1 ev
      exact ⟨r.1,.inr r.2.1⟩
  have cB : ∀ {a b c d : V}, G.Triple w x a b → G.paint i a = 0 → G.paint i b = 0 → G.Triple u x c d → G.Clear u → _ :=
    fun t za zb t' cu => h.besideB ex.2 ex.1 iw iu wu t za zb t' cu
  have nb : ∀ {v'}, Nor G i K v' u → ∃ d, G.Triple u x v' d := fun n' =>
    two h.geo ux n'.own (by rintro rfl; have := n'.p; have := ex.2; omega)
  dsimp only
  cases c <;> cases c' <;> (refine ⟨?_,?_,?_,?_,?_⟩) <;> try omega
  case Q.Q.refine_1 v n p a b c d e v' n' p' a' b' c' d' e' =>
    rcases (share n n' p (.inl (.inr p'))).2 with q|q
    · have := h.tight_b p' n'; have := h.loose_b q n'; omega
    · have := q.2.1; have := p'.1.2; omega
  case Q.X.refine_2 v n p a b c d e v' n' p' a' b' c' d' e' =>
    exact fun _ _ => (share n n' p (.inl (.inl p'))).1
  case Q.L.refine_2 v n p a b c d e v' n' p' a' b' c' d' e' =>
    exact fun _ _ => (share n n' p (.inr p'.1.2)).1
  case X.A.refine_3 v n p a b c d e r s t zr es a' b' c' d' e' =>
    exact fun _ _ => h.besideA (.inl p) n ex.2 ex.1 wx iu wu t zr es
  case Q.A.refine_3 v n p a b c d e r s t zr es a' b' c' d' e' =>
    exact fun _ _ => h.besideA (.inr p) n ex.2 ex.1 wx iu wu t zr es
  case B.X.refine_4 r s t zr zs a b c d e v' n' p' a' b' c' d' e' =>
    obtain ⟨g,t'⟩ := nb n'
    have := h.slots n' (rotate t'); have := h.facts n'; have := p'.2.1; have := n'.p; have := ex.2
    exact absurd ⟨n'.p,p'.2.1,by omega⟩ (cB t zr zs t' (h.facts n').1).2.2.1
  case B.Q.refine_4 r s t zr zs a b c d e v' n' p' a' b' c' d' e' =>
    obtain ⟨g,t'⟩ := nb n'
    have := h.slots n' (rotate t'); have := h.tight_b p' n'; have := n'.p; have := ex.2
    exact absurd ⟨n'.p,p'.1.2,by omega⟩ (cB t zr zs t' (h.facts n').1).2.1
  case B.B.refine_4 r s t zr zs a b c d e r' s' t' zr' zs' a' b' c' d' e' =>
    exact absurd ⟨zr',zs'⟩ (cB t zr zs t' (h.whiteClear iu ux ex.1 t'.xb zr')).1
  case B.A.refine_5 r s t zr zs a b c d e r' s' t' zr' es' a' b' c' d' e' =>
    intro _ _
    exact np.resolve_right fun q => ((cB t zr zs t' (h.whiteClear iu ux ex.1 t'.xb zr')).2.2.2 q).1 ⟨zr',es'⟩
  case B.L.refine_5 r s t zr zs a b c d e v' n' p' a' b' c' d' e' =>
    intro _ _
    obtain ⟨g,t'⟩ := nb n'
    have := h.slots n' (rotate t'); have := h.loose_b p' n'; have := n'.p; have := ex.2
    exact np.resolve_right fun q => ((cB t zr zs t' (h.facts n').1).2.2.2 q).2 ⟨n'.p,p'.1.2,by omega⟩

omit h in
theorem bit_spec (p : Prop) : (p ∧ bit p = 1) ∨ (¬ p ∧ bit p = 0) := by
  by_cases q : p <;> simp [bit,q]

/-- The inequalities at a vertex of type `E`. -/
theorem eLocal (ex : EC G i K x) :
    let q := T G i (ind (XC G i K)) x
    let t := T G i (ind (tight G i K)) x
    let l := T G i (ind (loose G i K)) x
    let cA := G.N (ind (tA G i K)) x
    let cB := G.N (ind (tB G i K)) x
    let m := G.N (ind (TC G i K)) x
    q + t + l + cA + cB ≤ 2 ∧
    m + q + t ≤ 1 + ind (bd G i K) x * (q + t) + ind (fa G i K) x + ind (fb G i K) x ∧
    2*cB + m + 2*(q+t) + l + cA ≤ 3 + 2 * ind (fj G i K) x + ind (fk G i K) x + ind (fa G i K) x + ind (fb G i K) x ∧
    cB + q + t ≤ 1 + ind (fa G i K) x + ind (fj G i K) x + ind (fb G i K) x ∧
    2 * ind (fj G i K) x + ind (fk G i K) x ≤ ind (bd G i K) x * (q + t) := by
  obtain ⟨f,w,u,tr,jf,iw,iu⟩ := h.frameE ex
  have c := h.code ex iw (rev tr.xb)
  have c' := h.code ex iu (rev tr.xc)
  have p := h.pairE ex iw iu (rev tr.xb) (rev tr.xc) tr.bc c c'
  have p' := h.pairE ex iu iw (rev tr.xc) (rev tr.xb) tr.bc.symm c' c
  have np := h.npE ex.2
  have hq := T_E (ind (XC G i K)) tr jf iw iu
  have ht := T_E (ind (tight G i K)) tr jf iw iu
  have hl := T_E (ind (loose G i K)) tr jf iw iu
  have hA := tr.eval (ind (tA G i K))
  have hB := tr.eval (ind (tB G i K))
  have hM := tr.eval (ind (TC G i K))
  have A0 : ind (tA G i K) f = 0 := ind_false fun z => by have := z.1; omega
  have B0 : ind (tB G i K) f = 0 := ind_false fun z => by have := z.1; omega
  have white : ∀ {q}, i q = 1 → ind (TC G i K) q = 0 := fun iq => ind_false fun z => by
    have := h.core.sub _ z.1.1; omega
  have Mw := white iw; have Mu := white iu
  have mate : ind (TC G i K) f = 0 ∨ (ind (TC G i K) f = 1 ∧ G.nP i x = 1) := by
    by_cases q : TC G i K f
    · refine .inr ⟨ind_true q,?_⟩
      have l := nLower h.geo (f := P (G.paint i)) (fun _ => bnn _) tr.xa
      change _ ≤ G.nP i x at l
      simp [P,bit,q.1.2] at l
      omega
    · exact .inl (ind_false q)
  have cases : ∀ {w}, Code G i K x w →
      (G.N (ind (XC G i K)) w = 0 ∨ G.N (ind (XC G i K)) w = 1) ∧
      (G.N (ind (tight G i K)) w = 0 ∨ G.N (ind (tight G i K)) w = 1) ∧
      (G.N (ind (loose G i K)) w = 0 ∨ G.N (ind (loose G i K)) w = 1) ∧
      (ind (tA G i K) w = 0 ∨ ind (tA G i K) w = 1) ∧ (ind (tB G i K) w = 0 ∨ ind (tB G i K) w = 1) ∧
      G.N (ind (XC G i K)) w + G.N (ind (tight G i K)) w + G.N (ind (loose G i K)) w +
        ind (tA G i K) w + ind (tB G i K) w ≤ 1 := by
    intro w c; cases c <;> omega
  have k := cases c; have k' := cases c'
  have sa : ind (fa G i K) x = bit (T G i (ind (XC G i K)) x = 2 ∧ G.nP i x = 0) := by simp only [ind,fa,ex,true_and]
  have sj : ind (fj G i K) x = bit (T G i (ind (XC G i K)) x = 2 ∧ G.nP i x = 1) := by simp only [ind,fj,ex,true_and]
  have sb : ind (fb G i K) x = bit (T G i (ind (XC G i K)) x = 1 ∧ T G i (ind (tight G i K)) x = 1) := by simp only [ind,fb,ex,true_and]
  have sk : ind (fk G i K) x = bit (T G i (ind (XC G i K)) x = 1 ∧ T G i (ind (loose G i K)) x = 1 ∧ G.nP i x = 1) := by
    simp only [ind,fk,ex,true_and]
  have sd : ind (bd G i K) x = bit (G.nP i x = 1) := by simp only [ind,bd,ex,true_and]
  dsimp only at p p' ⊢
  rw [sa,sj,sb,sk,sd,hq,ht,hl,hA,hB,hM,A0,B0,Mw,Mu]
  exact Bits.eNum np k k' p p' mate

end SubcubicPacking.Crit
