-- Counts at the white vertices, and the resulting linear system.
import SubcubicPacking.Sums

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
variable {v w b u x a s z d e e' : V}

def tF (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop :=
  i w = 1 ∧ G.N (ind (EC G i K)) w = 3

include h

/-- The composition of a white vertex. -/
theorem whiteCounts (iw : i w = 1) :
    (mixed G i K w ∧ G.N (ind (ZC G i K)) w ≤ 2) ∨ (R G i K w ∧ G.N (ind (ZC G i K)) w = 0) ∨
    (G.N (ind (EC G i K)) w = 2 * G.N (ind (XC G i K)) w + G.N (ind (tight G i K)) w + 2 * G.N (ind (loose G i K)) w +
        2 * ind (tA G i K) w + ind (tB G i K) w + 3 * ind (tF G i K) w ∧
      G.N (ind (ZC G i K)) w = G.N (ind (tight G i K)) w + ind (tA G i K) w + 2 * ind (tB G i K) w + 3 * ind (tC G i K) w) := by
  have sub : ∀ (P : V → Prop), (∀ x, P x → K x) → G.N (ind P) w ≤ G.N (ind K) w := fun P H =>
    nMono G (fun y => by
      by_cases p : P y
      · rw [ind_true p,ind_true (H y p)]
      · rw [ind_false p]; exact ib _ _) w
  have nn := fun P : V → Prop => nNN h.geo (ib P) w
  rcases mixType h.core iw with q|q|q
  · exact .inl ⟨q.1,(sub (ZC G i K) fun x p => p.1).trans (by omega)⟩
  · right
    have all := q.2.1.2
    obtain ⟨a,b,c,t⟩ := h.geo.three w
    by_cases r : R G i K w
    · left
      refine ⟨r,?_⟩
      obtain ⟨x,y,v,t,_,jx,jy,_,ev⟩ := exceptional h.core r
      have := (jType h.core jx).1; have := (jType h.core jy).1
      rw [t.eval,ind_false fun z : ZC G i K x => by have := z.2; omega,
        ind_false fun z : ZC G i K y => by have := z.2; omega,ind_false fun z : ZC G i K v => by have := z.2; omega]
      rfl
    · right
      have cw : G.Clear w := by by_contra n; exact r ⟨iw,n,a,t.xa,all a t.xa⟩
      have ez : ∀ q, K q → G.paint i q ≠ 2 → (ind (EC G i K) q = 1 ∧ ind (ZC G i K) q = 0) ∨
          (ind (EC G i K) q = 0 ∧ ind (ZC G i K) q = 1) := by
        intro q k p
        have := palette h.val q; have := h.core.sub q k
        by_cases e : G.paint i q = 1
        · exact .inl ⟨ind_true ⟨k,e⟩,ind_false fun z => by have := z.2; omega⟩
        · exact .inr ⟨ind_false fun z => e z.2,ind_true ⟨k,by omega⟩⟩
      have flag : ∀ (P : V → Prop) (c : Prop), (P w ↔ c) → (c ∧ ind P w = 1) ∨ (¬ c ∧ ind P w = 0) := by
        intro P c h; by_cases p : P w
        · exact .inl ⟨h.mp p,ind_true p⟩
        · exact .inr ⟨fun q => p (h.mpr q),ind_false p⟩
      have fA := flag (tA G i K) (G.N (ind (EC G i K)) w = 2 ∧ G.N (ind (ZC G i K)) w = 1) (by simp [tA,iw])
      have fB := flag (tB G i K) (G.N (ind (EC G i K)) w = 1 ∧ G.N (ind (ZC G i K)) w = 2) (by simp [tB,iw])
      have fC := flag (tC G i K) (G.N (ind (ZC G i K)) w = 3) (by simp [tC,iw])
      have fF := flag (tF G i K) (G.N (ind (EC G i K)) w = 3) (by simp [tF,iw])
      by_cases nr : ∃ v, Nor G i K v w
      · obtain ⟨v,n⟩ := nr
        have o := h.ownerSum n
        obtain ⟨r,s,t⟩ := first h.geo n.own
        have sl := h.slots n t
        have f := h.facts n
        have np := h.np n
        have er := ez r (all r t.xb) (by omega)
        have es := ez s (all s t.xc) (by omega)
        have v0 : ind (EC G i K) v = 0 ∧ ind (ZC G i K) v = 0 :=
          ⟨ind_false fun z => by have := n.p; have := z.2; omega,ind_false fun z => by have := n.p; have := z.2; omega⟩
        have sE := t.eval (ind (EC G i K)); have sZ := t.eval (ind (ZC G i K))
        have pr : G.paint i r = ind (EC G i K) r := by
          rcases sl.1 with p|p
          · rw [ind_false fun z : EC G i K r => by have := z.2; omega,p]
          · rw [ind_true (P := EC G i K) ⟨all r t.xb,p⟩,p]
        have ps : G.paint i s = ind (EC G i K) s := by
          rcases sl.2.1 with p|p
          · rw [ind_false fun z : EC G i K s => by have := z.2; omega,p]
          · rw [ind_true (P := EC G i K) ⟨all s t.xc,p⟩,p]
        rcases h.split ⟨n.k,n.p⟩ n.clear with c|c|c
        · omega
        · have := h.tight_b c.1 n; omega
        · have := h.loose_b c.1 n; omega
      · have np : ∀ q, G.A w q = 1 → G.paint i q ≠ 2 := fun q wq p =>
          nr ⟨q,all q wq,p,h.pClear ⟨all q wq,p⟩ iw wq cw,iw,wq⟩
        have za := ez a (all a t.xa) (np a t.xa); have zb := ez b (all b t.xb) (np b t.xb); have zc := ez c (all c t.xc) (np c t.xc)
        have pa := h.notP (np a t.xa); have pb := h.notP (np b t.xb); have pc := h.notP (np c t.xc)
        have sE := t.eval (ind (EC G i K)); have sZ := t.eval (ind (ZC G i K))
        have sX := t.eval (ind (XC G i K)); have sT := t.eval (ind (tight G i K)); have sL := t.eval (ind (loose G i K))
        omega
  · right; right
    have z : ∀ P : V → Prop, (∀ x, P x → K x) → G.N (ind P) w = 0 := fun P H => by have := sub P H; have := nn P; omega
    have e0 := z (EC G i K) fun x p => p.1
    have z0 := z (ZC G i K) fun x p => p.1
    rw [e0,z0,z (XC G i K) fun x p => p.1.1,z (tight G i K) fun x p => p.1.1.1,z (loose G i K) fun x p => p.1.1.1,
      ind_false fun p : tA G i K w => by have := p.2.1; omega,ind_false fun p : tB G i K w => by have := p.2.1; omega,
      ind_false fun p : tC G i K w => by have := p.2; omega,ind_false fun p : tF G i K w => by have := p.2; omega]
    omega

theorem whiteSum (P : V → Prop) (c : Int) (H : ∀ v, P v → G.N i v = c) :
    S G.vs (fun w => i w * G.N (ind P) w) = c * count G P := by
  have := G.symmetric i (ind P)
  unfold dot at this
  rw [this,onEq P H,onConst]

theorem whiteSums :
    S G.vs (fun w => i w * G.N (ind (EC G i K)) w) = 2 * count G (EC G i K) ∧
    S G.vs (fun w => i w * G.N (ind (ZC G i K)) w) = 3 * count G (ZC G i K) ∧
    S G.vs (fun w => i w * G.N (ind (XC G i K)) w) = count G (XC G i K) ∧
    S G.vs (fun w => i w * G.N (ind (tight G i K)) w) = count G (tight G i K) ∧
    S G.vs (fun w => i w * G.N (ind (loose G i K)) w) = count G (loose G i K) := by
  have p : ∀ v, K v → G.N i v = 3 - G.paint i v := fun v k => by
    have := h.core.sub v k; unfold paint; rw [if_neg (by omega)]; omega
  have a := h.whiteSum (EC G i K) 2 fun v q => by have := p v q.1; have := q.2; omega
  have b := h.whiteSum (ZC G i K) 3 fun v q => by have := p v q.1; have := q.2; omega
  have c := h.whiteSum (XC G i K) 1 fun v q => by have := p v q.1.1; have := q.1.2; omega
  have d := h.whiteSum (tight G i K) 1 fun v q => by have := p v q.1.1.1; have := q.1.1.2; omega
  have e := h.whiteSum (loose G i K) 1 fun v q => by have := p v q.1.1.1; have := q.1.1.2; omega
  exact ⟨a,b,by omega,by omega,by omega⟩

theorem onWhite (P : V → Prop) (H : ∀ w, P w → i w = 1) : S G.vs (fun w => i w * ind P w) = count G P := by
  unfold count; congr 1; funext w
  by_cases p : P w
  · rw [ind_true p,H w p]; rfl
  · rw [ind_false p]; omega

theorem zSlots : 3 * count G (ZC G i K) ≤ 2 * count G (mixed G i K) + count G (tight G i K) +
    count G (tA G i K) + 2 * count G (tB G i K) + 3 * count G (tC G i K) := by
  have ws := h.whiteSums
  have le : S G.vs (fun w => i w * G.N (ind (ZC G i K)) w) ≤
      S G.vs (fun w => 2 * (i w * ind (mixed G i K) w) + (i w * G.N (ind (tight G i K)) w) + i w * ind (tA G i K) w +
        2 * (i w * ind (tB G i K) w) + 3 * (i w * ind (tC G i K) w)) := by
    apply mono; intro w
    have a := ib (mixed G i K) w; have b := ib (tA G i K) w; have c := ib (tB G i K) w; have d := ib (tC G i K) w
    have e := nNN h.geo (ib (tight G i K)) w
    rcases flags h.val w with iw|iw
    · rw [iw]; omega
    · rw [iw]
      rcases h.whiteCounts iw with q|q|q
      · have := ind_true q.1; omega
      · omega
      · omega
  simp only [plus,times] at le
  rw [ws.2.1,ws.2.2.2.1,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1,
    h.onWhite _ fun w p => p.1] at le
  exact le

/-- With no mixed white vertex and no exceptional triangle, the slots are counted exactly. -/
theorem exactSlots (m : count G (mixed G i K) = 0) (r : count G (R G i K) = 0) :
    2 * count G (EC G i K) = 2 * count G (XC G i K) + count G (tight G i K) + 2 * count G (loose G i K) +
      2 * count G (tA G i K) + count G (tB G i K) + 3 * count G (tF G i K) ∧
    3 * count G (ZC G i K) = count G (tight G i K) + count G (tA G i K) + 2 * count G (tB G i K) + 3 * count G (tC G i K) := by
  have ws := h.whiteSums
  have none : ∀ P : V → Prop, count G P = 0 → ∀ x, ¬ P x := by
    intro P e x p
    have := oneLe G (ib P) x
    unfold count at e
    rw [e,ind_true p] at this; omega
  have key : ∀ w, i w = 1 → _ := fun w iw => (h.whiteCounts iw).elim (fun q => (none _ m w q.1).elim)
    (fun q => q.elim (fun q => (none _ r w q.1).elim) id)
  have E : S G.vs (fun w => i w * G.N (ind (EC G i K)) w) =
      S G.vs (fun w => 2 * (i w * G.N (ind (XC G i K)) w) + i w * G.N (ind (tight G i K)) w + 2 * (i w * G.N (ind (loose G i K)) w) +
        2 * (i w * ind (tA G i K) w) + i w * ind (tB G i K) w + 3 * (i w * ind (tF G i K) w)) := by
    congr 1; funext w
    rcases flags h.val w with iw|iw
    · rw [iw]; omega
    · have := (key w iw).1; rw [iw]; omega
  have Z : S G.vs (fun w => i w * G.N (ind (ZC G i K)) w) =
      S G.vs (fun w => i w * G.N (ind (tight G i K)) w + i w * ind (tA G i K) w + 2 * (i w * ind (tB G i K) w) +
        3 * (i w * ind (tC G i K) w)) := by
    congr 1; funext w
    rcases flags h.val w with iw|iw
    · rw [iw]; omega
    · have := (key w iw).2; rw [iw]; omega
  simp only [plus,times] at E Z
  rw [ws.1,ws.2.2.1,ws.2.2.2.1,ws.2.2.2.2,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1] at E
  rw [ws.2.1,ws.2.2.2.1,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1,h.onWhite _ fun w p => p.1] at Z
  exact ⟨E,Z⟩

theorem frameZ (zx : ZC G i K x) (xw : G.A x w = 1) : ∃ u m, G.Triple x w u m ∧ i w = 1 ∧ i u = 1 ∧ i m = 1 := by
  obtain ⟨u,m,t⟩ := first h.geo xw
  have p := h.val x
  have := h.core.sub x zx.1
  have z := zx.2
  unfold paint at z
  rw [if_neg (by omega),t.eval] at z
  have := flags h.val w; have := flags h.val u; have := flags h.val m
  exact ⟨u,m,t,by omega,by omega,by omega⟩

theorem tCpaint (c : tC G i K w) (wx : G.A w x = 1) :
    ∃ a b, G.Triple w x a b ∧ G.paint i a = 0 ∧ G.paint i b = 0 := by
  obtain ⟨a,b,t⟩ := first h.geo wx
  have e := c.2
  rw [t.eval] at e
  have z : ∀ q, ind (ZC G i K) q = 1 → G.paint i q = 0 := fun q e => by
    by_contra n; rw [ind_false fun z : ZC G i K q => n z.2] at e; omega
  have := ind01 (ZC G i K) x; have := ind01 (ZC G i K) a; have := ind01 (ZC G i K) b
  exact ⟨a,b,t,z a (by omega),z b (by omega)⟩

/-- At most one `C` owner, and what happens when the other owners are unmixed and not of type `A`. -/
theorem zLocal (zx : ZC G i K x) :
    G.N (ind (tC G i K)) x ≤ 1 ∧
    G.N (ind (tC G i K)) x ≤ G.N (ind (tA G i K)) x + G.N (ind (mixed G i K)) x + ind (com G i K) x ∧
    2 * ind (com G i K) x ≤ T G i (fun v => ind (tight G i K) v * G.N (ind (dbl G i K)) v) x := by
  have nn := fun P : V → Prop => nNN h.geo (ib P) x
  have one : ∀ {w u}, G.A x w = 1 → G.A x u = 1 → tC G i K w → tC G i K u → w = u := by
    intro w u xw xu cw cu
    obtain ⟨a,b,t,za,zb⟩ := h.tCpaint cw (rev xw)
    obtain ⟨c,d,t',zc,zd⟩ := h.tCpaint cu (rev xu)
    exact h.oneC zx cw.1 cu.1 t t' za zb zc zd
  have le1 : G.N (ind (tC G i K)) x ≤ 1 := by
    obtain ⟨a,b,c,t⟩ := h.geo.three x
    rw [t.eval]
    have := ind01 (tC G i K) a; have := ind01 (tC G i K) b; have := ind01 (tC G i K) c
    have p : ∀ {a b}, a ≠ b → G.A x a = 1 → G.A x b = 1 → ind (tC G i K) a = 0 ∨ ind (tC G i K) b = 0 := by
      intro a b n xa xb
      by_cases ca : tC G i K a
      · right; exact ind_false fun cb => n (one xa xb ca cb)
      · left; exact ind_false ca
    have := p t.ab t.xa t.xb; have := p t.ac t.xa t.xc; have := p t.bc t.xb t.xc
    omega
  refine ⟨le1,?_,?_⟩
  · by_cases c : com G i K x
    · rw [ind_true c]; have := nn (tA G i K); have := nn (mixed G i K); omega
    · rw [ind_false c]
      have := nn (tA G i K); have := nn (mixed G i K); have := nn (tC G i K)
      by_contra k
      exact c ⟨zx,by omega,by omega,by omega⟩
  · by_cases c : com G i K x
    swap
    · rw [ind_false c]
      refine nNN h.geo (fun w => Int.mul_nonneg (inn h.val w) (nNN h.geo (fun v => Int.mul_nonneg (ib _ v) (nNN h.geo (ib _) v)) w)) x
    rw [ind_true c]
    have cx := c
    have ex : ∃ w, G.A x w = 1 ∧ tC G i K w := by
      by_contra n
      push Not at n
      obtain ⟨a,b,d,t⟩ := h.geo.three x
      have q := c.2.1
      rw [t.eval,ind_false (n a t.xa),ind_false (n b t.xb),ind_false (n d t.xc)] at q
      omega
    obtain ⟨w,xw,cw⟩ := ex
    obtain ⟨u,m,t,iw,iu,im⟩ := h.frameZ zx xw
    obtain ⟨a,b,tw,za,zb⟩ := h.tCpaint cw (rev xw)
    obtain ⟨c1,d1,tu⟩ := first h.geo (rev t.xb)
    obtain ⟨c2,d2,tm⟩ := first h.geo (rev t.xc)
    have no : ∀ {P : V → Prop} {q}, G.N (ind P) x = 0 → G.A x q = 1 → ¬ P q := by
      intro P q z xq p
      have := nLower h.geo (ib P) xq
      rw [z,ind_true p] at this; omega
    have full : ∀ {q c d}, i q = 1 → G.A x q = 1 → G.Triple q x c d → K c ∧ K d := by
      intro q c d iq xq tq
      have nm := no cx.2.2.2 xq
      constructor <;> by_contra k
      · exact nm ⟨iq,⟨x,tq.xa,zx.1⟩,_,tq.xb,k⟩
      · exact nm ⟨iq,⟨x,tq.xa,zx.1⟩,_,tq.xc,k⟩
    have k1 := full iu t.xb tu; have k2 := full im t.xc tm
    have nA : ∀ {q c d}, i q = 1 → G.A x q = 1 → G.Triple q x c d → K c ∧ K d → ¬ (G.paint i c = 1 ∧ G.paint i d = 1) := by
      rintro q c d iq xq tq ⟨kc,kd⟩ ⟨pc,pd⟩
      refine no cx.2.2.1 xq ⟨iq,?_,?_⟩
      · rw [tq.eval,ind_false fun e : EC G i K x => by have := e.2; have := zx.2; omega,ind_true (P := EC G i K) ⟨kc,pc⟩,
          ind_true (P := EC G i K) ⟨kd,pd⟩]; rfl
      · rw [tq.eval,ind_true zx,ind_false fun e : ZC G i K c => by have := e.2; omega,
          ind_false fun e : ZC G i K d => by have := e.2; omega]; rfl
    obtain ⟨v,z,y,nv,tv,nz,tz,ne,xy,vy,zy⟩ := h.withC zx t iw iu im tw za zb tu tm k1.1 k1.2 k2.1 k2.2
      (nA iu t.xb tu k1) (nA im t.xc tm k2)
    have dy : dbl G i K y := by
      refine ⟨xy,?_⟩
      obtain ⟨g,ty⟩ := two h.geo (rev vy) (rev zy) ne
      have n2 := xy.2.1
      unfold nP at n2
      rw [ty.eval] at n2
      have gp : G.paint i g ≠ 2 := by
        intro p
        simp [P,bit,nv.p,nz.p,p] at n2
      rw [ty.eval,ind_true tv,ind_true tz,(h.notP gp).2.1]; rfl
    have one' : ∀ {v u}, tight G i K v → G.A u v = 1 → G.A v y = 1 →
        1 ≤ G.N (fun v => ind (tight G i K) v * G.N (ind (dbl G i K)) v) u := by
      intro v u tv uv vy
      have a := nLower h.geo (f := fun v => ind (tight G i K) v * G.N (ind (dbl G i K)) v)
        (fun v => Int.mul_nonneg (ib _ v) (nNN h.geo (ib _) v)) uv
      have b := nLower h.geo (ib (dbl G i K)) vy
      rw [ind_true dy] at b
      rw [ind_true tv] at a
      omega
    have p1 := one' tv nv.own vy
    have p2 := one' tz nz.own zy
    have p0 : 0 ≤ G.N (fun v => ind (tight G i K) v * G.N (ind (dbl G i K)) v) w :=
      nNN h.geo (fun v => Int.mul_nonneg (ib _ v) (nNN h.geo (ib _) v)) w
    unfold T
    rw [t.eval,iw,iu,im]
    omega

theorem zSums : ∃ Dc, 3 * count G (tC G i K) ≤ count G (ZC G i K) ∧
    3 * count G (tC G i K) ≤ count G (tA G i K) + 2 * count G (mixed G i K) + Dc ∧ Dc ≤ count G (dbl G i K) := by
  have ts := h.typeSums
  have loc := fun x ex => h.zLocal (x := x) ex
  have l1 := on (G := G) (ZC G i K) (fun x ex => (loc x ex).1)
  have l2 := on (G := G) (ZC G i K) (fun x ex => (loc x ex).2.1)
  have l3 := on (G := G) (ZC G i K) (fun x ex => (loc x ex).2.2)
  have cs := onSub (G := G) (P := ZC G i K) (Q := com G i K) fun x q => q.1
  have pull : ∀ (c : Int) (f : V → Int), S G.vs (fun x => ind (ZC G i K) x * (c * f x)) =
      c * S G.vs (fun x => ind (ZC G i K) x * f x) := by
    intro c f; rw [← times]; congr 1; funext x; rw [Int.mul_left_comm]
  simp only [Int.mul_add,plus,pull,onConst] at l1 l2 l3
  rw [ts.2.2.2] at l1
  rw [ts.2.2.2,ts.2.2.1,cs] at l2
  rw [cs,Tsym] at l3
  have mx : S G.vs (fun x => ind (ZC G i K) x * G.N (ind (mixed G i K)) x) ≤ 2 * count G (mixed G i K) := by
    have := G.symmetric (ind (ZC G i K)) (ind (mixed G i K))
    unfold dot at this
    rw [this,← onConst]
    apply on
    intro w m
    rcases h.whiteCounts m.1 with q|q|q
    · exact q.2
    · omega
    · rcases mixType h.core m.1 with r|r|r
      · have : G.N (ind (ZC G i K)) w ≤ G.N (ind K) w := nMono G (fun y => by
          by_cases p : ZC G i K y
          · rw [ind_true p,ind_true p.1]
          · rw [ind_false p]; exact ib _ _) w
        omega
      · exact (r.1 m).elim
      · exact (r.1 m).elim
  have up : S G.vs (fun x => ind (tight G i K) x * G.N (ind (dbl G i K)) x * T G i (ind (ZC G i K)) x) ≤
      S G.vs (fun x => ind (tight G i K) x * G.N (ind (dbl G i K)) x) := by
    apply mono; intro v
    by_cases tv : tight G i K v
    · rw [ind_true tv]
      obtain ⟨w,n⟩ := h.tNor tv.1
      have b := h.tight_b tv n
      have : T G i (ind (ZC G i K)) v ≤ 1 := by
        rw [h.T_P n]
        obtain ⟨p,q,t⟩ := first h.geo n.own
        have sl := h.slots n t
        have z : ∀ q, G.paint i q = 1 → ind (ZC G i K) q = 0 := fun q e => ind_false fun z => by have := z.2; omega
        have v0 : ind (ZC G i K) v = 0 := ind_false fun z => by have := z.2; have := n.p; omega
        rw [t.eval,v0]
        have := ind01 (ZC G i K) p; have := ind01 (ZC G i K) q
        by_cases e : G.paint i p = 1
        · have := z p e; omega
        · have := z q (by omega); omega
      have := nNN h.geo (ib (dbl G i K)) v
      have := Int.mul_le_mul_of_nonneg_left ‹T G i (ind (ZC G i K)) v ≤ 1› this
      rw [Int.one_mul]
      omega
    · rw [ind_false tv]; omega
  have flip := G.symmetric (ind (tight G i K)) (ind (dbl G i K))
  unfold dot at flip
  rw [flip,onEq (dbl G i K) (g := fun _ => 2) (fun y d => d.2),onConst] at up
  exact ⟨count G (com G i K),by omega,by omega,by omega⟩

end SubcubicPacking.Crit
