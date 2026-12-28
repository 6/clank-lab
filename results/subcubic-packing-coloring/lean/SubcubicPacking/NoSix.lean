-- A minimal counterexample has no six nonwhite vertices pairwise within distance two.
import SubcubicPacking.CliqueFrame
import SubcubicPacking.Patch
import SubcubicPacking.Base

namespace SubcubicPacking
open Classical Exchange Exchange.Graph Deficits Patch
set_option linter.all false
set_option autoImplicit false
variable {V : Type}

def n1 : Fin 10 → Fin 10 := ![4,4,5,5,0,2,0,1,0,1]
def n2 : Fin 10 → Fin 10 := ![6,7,6,7,1,3,2,3,3,2]
def n3 : Fin 10 → Fin 10 := ![8,9,9,8,5,4,7,6,9,8]
def lk : Fin 10 → L := ![0,0,0,0,0,0,1,1,2,2]
def sbd (s : Nat) (i : Fin 10) : Bool := decide (4 ≤ i.val ∧ (lk i).val < s)
theorem inside_iff : ∀ s : Fin 4, ∀ i j, inside s.val i j = true ↔
    j = n1 i ∨ j = n2 i ∨ (sbd s.val i = false ∧ j = n3 i) := by decide +kernel
theorem sub_link : ∀ s : Fin 4, ∀ i, sbd s.val i = true → (lk i).val < s.val ∧ onLink i (lk i) = true := by
  decide +kernel
theorem link_sub : ∀ s : Fin 4, ∀ i l, l.val < s.val → onLink i l = true → sbd s.val i = true ∧ lk i = l := by
  decide +kernel
def lo (l : L) : Fin 10 := ![4,6,8] l
def hi (l : L) : Fin 10 := ![5,7,9] l
theorem lohi : ∀ l, onLink (lo l) l = true ∧ onLink (hi l) l = true := by decide

/-- The patch from complete neighbor lists. -/
theorem isPatch {G : SimpleGraph V} {s : Nat} (hs : s < 4) {m : Fin 10 → V} {port third : L → V}
    (inj : ∀ i j, m i = m j → i = j)
    (nb : ∀ i v, G.Adj (m i) v ↔ v = m (n1 i) ∨ v = m (n2 i) ∨
      v = if sbd s i = true then port (lk i) else m (n3 i))
    (pn : ∀ l : L, l.val < s → ∀ v, G.Adj (port l) v ↔ v = m (lo l) ∨ v = m (hi l) ∨ v = third l)
    (po : ∀ l : L, l.val < s → ∀ i, port l ≠ m i) (tq : ∀ l : L, l.val < s → ∀ i, third l ≠ m i) :
    IsPatch G s m port third where
  inj := inj
  adj i j := by
    rw [nb,inside_iff ⟨s,hs⟩]
    have e : ∀ k, m j = m k ↔ j = k := fun k => ⟨inj _ _,congrArg m⟩
    rw [e,e]
    by_cases q : sbd s i = true
    · have := (sub_link ⟨s,hs⟩ i q).1
      have := (po _ this j).symm
      simp [q,this]
    · simp only [q,if_false,e]
      simp [q,e]
  out i v e := by
    rcases (nb i v).mp e with e|e|e
    · exact .inl ⟨_,e⟩
    · exact .inl ⟨_,e⟩
    · split_ifs at e with q
      · exact .inr ⟨_,(sub_link ⟨s,hs⟩ i q).1,(sub_link ⟨s,hs⟩ i q).2,e⟩
      · exact .inl ⟨_,e⟩
  link l ls i il := by
    obtain ⟨a,b⟩ := link_sub ⟨s,hs⟩ i l ls il
    have a : sbd s i = true := a
    exact (nb i _).mpr (.inr (.inr (by rw [if_pos a,b])))
  portOut := po
  thirdOut := tq
  thirdAdj l ls := (pn l ls _).mpr (.inr (.inr rfl))
  only l ls v e := by
    rcases (pn l ls v).mp e with e|e|e
    · exact .inl ⟨_,(lohi l).1,e⟩
    · exact .inl ⟨_,(lohi l).2,e⟩
    · exact .inr e

def perm : Fin 10 → Fin 10 := ![6,7,8,9,1,0,5,2,4,3]
theorem perm_bij : Function.Bijective perm := by decide +kernel
theorem perm_adj : ∀ i j, inside 0 i j = pet (perm i) (perm j) := by decide +kernel

theorem IsPatch.whole {G : SimpleGraph V} {m : Fin 10 → V} {port third : L → V}
    (P : IsPatch G 0 m port third) (c : G.Connected) : Nonempty (G ≃g petersen) := by
  have all := closed_all c (fun v => ∃ j, v = m j) ⟨m 0,0,rfl⟩ (by
    rintro x y ⟨j,rfl⟩ e
    exact (P.out j y e).resolve_right (fun ⟨_,q,_⟩ => absurd q (Nat.not_lt_zero _)))
  have b : Function.Bijective m := ⟨fun i j => P.inj i j,fun v => (all v).imp fun _ e => e.symm⟩
  let e1 := Equiv.ofBijective m b
  let e2 := Equiv.ofBijective _ (pairs_bij.comp perm_bij)
  refine ⟨⟨e1.symm.trans e2,?_⟩⟩
  intro x y
  obtain ⟨i,rfl⟩ := e1.surjective x
  obtain ⟨j,rfl⟩ := e1.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  have q := P.adj i j
  rw [perm_adj] at q
  exact (pairs_adj _ _).trans q.symm

section
variable [Fintype V] {G : SimpleGraph V}

theorem triple_adj (h : Least G) {x a b c : V} (t : h.X.Triple x a b c) (v : V) :
    G.Adj x v ↔ v = a ∨ v = b ∨ v = c := by
  constructor
  · exact fun e => t.casesOf (h.A_iff.mpr e)
  · rintro (rfl|rfl|rfl)
    · exact h.A_iff.mp t.xa
    · exact h.A_iff.mp t.xb
    · exact h.A_iff.mp t.xc

/-- The link between two opposite members is an edge, or passes through one exterior vertex. -/
def Sublink (h : Least G) (i : V → Int) (K : V → Prop) (x y : V) (p t : V) : Prop :=
  h.X.Triple p x y t ∧ ¬ K p ∧ ¬ K t ∧ (∀ c, i c = 1 → (∀ v, G.Adj c v → K v) → p ≠ c ∧ t ≠ c)

theorem sublink (h : Least G) {i : V → Int} {K : V → Prop} (six : Six h.X i K) {x y : V}
    (kx : K x) (ky : K y) (n : x ≠ y) (l : six.frame.Partial x y ∨ six.frame.Middle x y) :
    ∃ p t, Sublink h i K x y p t := by
  have val := six.core.val
  rcases l with ⟨_,_,u,nu,w,iw,t⟩|⟨_,_,u,nu,pu,xu,uy⟩
  · refine ⟨w,u,t,fun k => by have := six.core.sub w k; omega,nu,?_⟩
    intro c ic all
    have iu := (whiteLeaf six.core.geo val iw t.xc).1
    exact ⟨fun e => nu (all u (e ▸ h.A_iff.mp t.xc)),fun e => by subst c; omega⟩
  · obtain ⟨t,tr⟩ := two six.core.geo (rev xu.1) uy.1 n
    have pu := Six.kP.mp pu
    have it : i t = 1 := by
      have e := six.count xu.2.2
      rw [tr.eval] at e
      have := flags val t
      have := xu.2.1; have := uy.2.2
      unfold F at e
      omega
    refine ⟨u,t,tr,nu,fun k => by have := six.core.sub t k; omega,?_⟩
    intro c ic all
    exact ⟨fun e => by subst c; have := xu.2.2; omega,
      fun e => nu (all u (e ▸ (h.A_iff.mp tr.xc).symm))⟩

theorem choose_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) {A : Prop} {w u v p z : V}
    (k : A ↔ w = u ∨ w = v ∨ w = if Q then p else z) : A ↔ w = u ∨ w = v ∨ w = if P then p else z := by
  by_cases q : Q
  · rw [if_pos q] at k; rw [if_pos (h.mpr q)]; exact k
  · rw [if_neg q] at k; rw [if_neg (fun p => q (h.mp p))]; exact k

theorem ten {c1 c2 c3 c4 a b c d e f : V}
    (h : [c1,c2,c3,c4,a,f,b,e,c,d].Nodup) :
    ∀ i j, ![c1,c2,c3,c4,a,f,b,e,c,d] i = ![c1,c2,c3,c4,a,f,b,e,c,d] j → i = j := by
  have := List.nodup_iff_injective_get.mp h
  intro i j e
  apply this
  revert e
  revert i j
  intro i j
  fin_cases i <;> fin_cases j <;> exact id

theorem Least.noSix (h : Least G) {i : V → Int} {K : V → Prop} (six : Six h.X i K) : False := by
  have geo := six.core.geo
  have val := six.core.val
  obtain ⟨x,kx,_⟩ := six.lower (Classical.choice h.conn.nonempty) (Classical.choice h.conn.nonempty)
    (Classical.choice h.conn.nonempty) (Classical.choice h.conn.nonempty) (Classical.choice h.conn.nonempty)
  obtain ⟨a,b,c,d,e,f,⟨ka,kb,kc,kd,ke,kf,dif,⟨c1,i1,t1⟩,⟨c2,i2,t2⟩,⟨c3,i3,t3⟩,⟨c4,i4,t4⟩⟩,o⟩ := six.frame.classify kx
  have ka : K a := ka
  have kb : K b := kb
  have kc : K c := kc
  have kd : K d := kd
  have ke : K e := ke
  have kf : K f := kf
  obtain ⟨ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef⟩ := dif
  have white : ∀ {c x}, i c = 1 → K x → c ≠ x := fun ic k q => by subst q; have := six.core.sub _ k; omega
  have cen : ∀ {c x y z}, h.X.Triple c x y z → K x → K y → K z → ∀ v, G.Adj c v → K v := by
    intro c x y z t kx ky kz v e
    rcases (triple_adj h t v).mp e with rfl|rfl|rfl <;> assumption
  have a1 := cen t1 ka kb kc
  have a2 := cen t2 ka kd ke
  have a3 := cen t3 kb kd kf
  have a4 := cen t4 kc ke kf
  have cc : ∀ {c c' x y z u}, h.X.Triple c x y z → h.X.A c' u = 1 → u ≠ x → u ≠ y → u ≠ z → c ≠ c' := by
    rintro c c' x y z u t e n1 n2 n3 rfl
    rcases t.casesOf e with q|q|q <;> contradiction
  have c12 : c1 ≠ c2 := cc t1 t2.xb ad.symm bd.symm cd.symm
  have c13 : c1 ≠ c3 := cc t1 t3.xb ad.symm bd.symm cd.symm
  have c14 : c1 ≠ c4 := cc t1 t4.xb ae.symm be.symm ce.symm
  have c23 : c2 ≠ c3 := cc t2 t3.xa ab.symm bd be
  have c24 : c2 ≠ c4 := cc t2 t4.xa ac.symm cd ce
  have c34 : c3 ≠ c4 := cc t3 t4.xa bc.symm cd cf
  have nd : [c1,c2,c3,c4,a,f,b,e,c,d].Nodup := by
    have w := @white
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
    refine ⟨⟨c12,c13,c14,?_,?_,?_,?_,?_,?_⟩,⟨c23,c24,?_,?_,?_,?_,?_,?_⟩,⟨c34,?_,?_,?_,?_,?_,?_⟩,
      ⟨?_,?_,?_,?_,?_,?_⟩,⟨af,ab,ae,ac,ad⟩,⟨bf.symm,ef.symm,cf.symm,df.symm⟩,⟨be,bc,bd⟩,⟨ce.symm,de.symm⟩,cd⟩ <;>
      apply white <;> assumption
  have inj := ten nd
  have cenOut : ∀ {p t x y}, Sublink h i K x y p t → ∀ j, p ≠ ![c1,c2,c3,c4,a,f,b,e,c,d] j ∧
      t ≠ ![c1,c2,c3,c4,a,f,b,e,c,d] j := by
    intro p t x y s j
    have q : ∀ {z}, K z → p ≠ z ∧ t ≠ z := fun kz => ⟨fun q => s.2.1 (q ▸ kz),fun q => s.2.2.1 (q ▸ kz)⟩
    have r := s.2.2.2
    fin_cases j
    · exact r c1 i1 a1
    · exact r c2 i2 a2
    · exact r c3 i3 a3
    · exact r c4 i4 a4
    all_goals (apply q; assumption)
  -- the neighbors of a member
  have mem : ∀ {x u v z}, h.X.A u x = 1 → h.X.A v x = 1 → u ≠ v → h.X.A x z = 1 → z ≠ u → z ≠ v →
      ∀ w, G.Adj x w ↔ w = u ∨ w = v ∨ w = z := by
    intro x u v z ux vx uv xz zu zv
    exact triple_adj h (nbrs3 geo (rev ux) (rev vx) xz uv zu.symm zv.symm)
  have dir : ∀ {x y}, six.frame.Direct x y → h.X.A x y = 1 := fun q => q.2.2.1
  -- a link is direct or subdivided
  have done : ∀ (s : Nat) (hs : s < 4) (port third : L → V),
      (∀ l : L, l.val < s → Sublink h i K (![a,b,c] l) (![f,e,d] l) (port l) (third l)) →
      (∀ l : L, ¬ l.val < s → h.X.A (![a,b,c] l) (![f,e,d] l) = 1) → False := by
    intro s hs port third S D
    have L0 : ∀ l : L, ∃ z z', h.X.A (![a,b,c] l) z = 1 ∧ h.X.A (![f,e,d] l) z' = 1 ∧
        z = (if l.val < s then port l else ![f,e,d] l) ∧ z' = (if l.val < s then port l else ![a,b,c] l) := by
      intro l
      by_cases q : l.val < s
      · exact ⟨_,_,rev (S l q).1.xa,rev (S l q).1.xb,by rw [if_pos q],by rw [if_pos q]⟩
      · exact ⟨_,_,D l q,rev (D l q),by rw [if_neg q],by rw [if_neg q]⟩
    have co : ∀ (l : L) g, i g = 1 → (∀ v, G.Adj g v → K v) →
        (if l.val < s then port l else ![f,e,d] l) ≠ g ∧ (if l.val < s then port l else ![a,b,c] l) ≠ g := by
      intro l g ic all
      split_ifs with q
      · exact ⟨((S l q).2.2.2 g ic all).1,((S l q).2.2.2 g ic all).1⟩
      · constructor
        · fin_cases l
          · exact (white ic kf).symm
          · exact (white ic ke).symm
          · exact (white ic kd).symm
        · fin_cases l
          · exact (white ic ka).symm
          · exact (white ic kb).symm
          · exact (white ic kc).symm
    have P : IsPatch G s ![c1,c2,c3,c4,a,f,b,e,c,d] port third := by
      refine isPatch hs inj ?_ ?_ (fun l q j => (cenOut (S l q) j).1) (fun l q j => (cenOut (S l q) j).2)
      · obtain ⟨z0,z0',e0,e0',r0,r0'⟩ := L0 0
        obtain ⟨z1,z1',e1,e1',r1,r1'⟩ := L0 1
        obtain ⟨z2,z2',e2,e2',r2,r2'⟩ := L0 2
        have ca := mem t1.xa t2.xa c12 e0 (r0 ▸ (co 0 c1 i1 a1).1) (r0 ▸ (co 0 c2 i2 a2).1)
        have cf := mem t3.xc t4.xc c34 e0' (r0' ▸ (co 0 c3 i3 a3).2) (r0' ▸ (co 0 c4 i4 a4).2)
        have cb := mem t1.xb t3.xa c13 e1 (r1 ▸ (co 1 c1 i1 a1).1) (r1 ▸ (co 1 c3 i3 a3).1)
        have ce := mem t2.xc t4.xb c24 e1' (r1' ▸ (co 1 c2 i2 a2).2) (r1' ▸ (co 1 c4 i4 a4).2)
        have cc := mem t1.xc t4.xa c14 e2 (r2 ▸ (co 2 c1 i1 a1).1) (r2 ▸ (co 2 c4 i4 a4).1)
        have cd := mem t2.xb t3.xb c23 e2' (r2' ▸ (co 2 c2 i2 a2).2) (r2' ▸ (co 2 c3 i3 a3).2)
        intro j v
        have sb : ∀ j : Fin 10, 4 ≤ j.val → (sbd s j = true ↔ (lk j).val < s) := by
          intro j q; simp [sbd,q]
        have sb' : ∀ j : Fin 10, ¬ 4 ≤ j.val → ¬ sbd s j = true := by
          intro j q; simp [sbd,q]
        fin_cases j
        · exact (triple_adj h t1 v)
        · refine Iff.trans ?_ (or_congr_right (or_congr_right (iff_of_eq (congrArg (v = ·) (if_neg (sb' 1 (by decide)))).symm)))
          exact (triple_adj h t2 v).trans (by show _ ↔ v = a ∨ v = e ∨ v = d; tauto)
        · refine Iff.trans ?_ (or_congr_right (or_congr_right (iff_of_eq (congrArg (v = ·) (if_neg (sb' 2 (by decide)))).symm)))
          exact (triple_adj h t3 v).trans (by show _ ↔ v = f ∨ v = b ∨ v = d; tauto)
        · refine Iff.trans ?_ (or_congr_right (or_congr_right (iff_of_eq (congrArg (v = ·) (if_neg (sb' 3 (by decide)))).symm)))
          exact (triple_adj h t4 v).trans (by show _ ↔ v = f ∨ v = e ∨ v = c; tauto)
        · rw [r0] at ca; exact choose_congr (sb 4 (by decide)) (ca v)
        · rw [r0'] at cf; exact choose_congr (sb 5 (by decide)) (cf v)
        · rw [r1] at cb; exact choose_congr (sb 6 (by decide)) (cb v)
        · rw [r1'] at ce; exact choose_congr (sb 7 (by decide)) (ce v)
        · rw [r2] at cc; exact choose_congr (sb 8 (by decide)) (cc v)
        · rw [r2'] at cd; exact choose_congr (sb 9 (by decide)) (cd v)
      · intro l q v
        have := triple_adj h (S l q).1 v
        fin_cases l <;> exact this
    by_cases s0 : s = 0
    · subst s
      exact h.other (P.whole h.conn)
    · exact P.false h hs s0
  have sl := @sublink V _ G h i K six
  have low : ∀ l : L, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases o with ⟨d0,d1,d2⟩|⟨s0,⟨d1,d2⟩|⟨s1,d2⟩|⟨s1,s2⟩⟩
  · refine done 0 (by decide) (fun _ => a) (fun _ => a) (fun l q => absurd q (Nat.not_lt_zero _)) ?_
    intro l _
    rcases low l with rfl|rfl|rfl
    · exact dir d0
    · exact dir d1
    · exact dir d2
  · obtain ⟨p,t,S⟩ := sl ka kf af s0
    refine done 1 (by decide) (fun _ => p) (fun _ => t) ?_ ?_ <;> intro l q <;>
      rcases low l with rfl|rfl|rfl
    · exact S
    · exact absurd q (by decide)
    · exact absurd q (by decide)
    · exact absurd (by decide) q
    · exact dir d1
    · exact dir d2
  · obtain ⟨p,t,S⟩ := sl ka kf af s0
    obtain ⟨p1,t1,S1⟩ := sl kb ke be (.inr s1)
    refine done 2 (by decide) ![p,p1,p] ![t,t1,t] ?_ ?_ <;> intro l q <;>
      rcases low l with rfl|rfl|rfl
    · exact S
    · exact S1
    · exact absurd q (by decide)
    · exact absurd (by decide) q
    · exact absurd (by decide) q
    · exact dir d2
  · obtain ⟨p,t,S⟩ := sl ka kf af s0
    obtain ⟨p1,t1,S1⟩ := sl kb ke be (.inr s1)
    obtain ⟨p2,t2,S2⟩ := sl kc kd cd (.inr s2)
    refine done 3 (by decide) ![p,p1,p2] ![t,t1,t2] ?_ ?_ <;> intro l q <;>
      rcases low l with rfl|rfl|rfl
    · exact S
    · exact S1
    · exact S2
    all_goals exact absurd (by decide) q

end
end SubcubicPacking
