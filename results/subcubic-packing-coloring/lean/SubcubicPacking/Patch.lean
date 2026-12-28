-- A minimal counterexample contains no ten-vertex patch.
import SubcubicPacking.Minimal
import SubcubicPacking.PatchTable

namespace SubcubicPacking
open Classical Patch
set_option linter.all false
variable {V : Type} {G : SimpleGraph V}

/-- Four centers and six members. A link `l < s` of two members goes through an exterior port,
whose remaining neighbor is `third l`. -/
structure IsPatch (G : SimpleGraph V) (s : Nat) (m : Fin 10 → V) (port third : L → V) : Prop where
  inj : ∀ i j, m i = m j → i = j
  adj : ∀ i j, G.Adj (m i) (m j) ↔ inside s i j = true
  out : ∀ i v, G.Adj (m i) v → (∃ j, v = m j) ∨ ∃ l : L, l.val < s ∧ onLink i l = true ∧ v = port l
  link : ∀ l : L, l.val < s → ∀ i, onLink i l = true → G.Adj (m i) (port l)
  portOut : ∀ l : L, l.val < s → ∀ i, port l ≠ m i
  thirdOut : ∀ l : L, l.val < s → ∀ i, third l ≠ m i
  thirdAdj : ∀ l : L, l.val < s → G.Adj (port l) (third l)
  only : ∀ l : L, l.val < s → ∀ v, G.Adj (port l) v → (∃ i, onLink i l = true ∧ v = m i) ∨ v = third l

theorem low1 : ∀ l : L, l.val < 1 → l = 0 := by decide
theorem low2 : ∀ l : L, l.val < 2 → l = 0 ∨ l = 1 := by decide
theorem low3 : ∀ l : L, l.val < 3 → l = 0 ∨ l = 1 ∨ l = 2 := by decide
theorem onLink_unique : ∀ i (l k : L), onLink i l = true → onLink i k = true → l = k := by decide
theorem inside_center : ∀ s : Fin 4, ∀ i j : Fin 10, ∀ l : L, l.val < s.val → onLink j l = true →
    inside s.val i j = true → i.val < 4 := by decide +kernel
theorem inside_sym : ∀ s : Fin 4, ∀ i j, inside s.val i j = inside s.val j i := by decide +kernel
theorem ends_ex : ∀ l : L, ∃ i j, onLink i l = true ∧ onLink j l = true ∧ i ≠ j := by decide

namespace IsPatch
variable {s : Nat} {m : Fin 10 → V} {port third : L → V} {sub : Subcubic G}

/-- Glue an exterior coloring to a patch coloring that fits it. -/
theorem glue (P : IsPatch G s m port third) (hs : s < 4) {g : V → Fin 6}
    (ext : TriangleRestriction.Induced (tr G sub) (fun v => ∀ i, v ≠ m i) g) {f : Fin 10 → Fin 6}
    (fit : Fits s (fun l => g (port l)) (fun l => g (third l)) f) : Packable G := by
  let c : V → Fin 6 := fun v => if h : ∃ i, v = m i then f h.choose else g v
  have cm : ∀ i, c (m i) = f i := by
    intro i
    have h : ∃ j, m i = m j := ⟨i,rfl⟩
    simp only [c,dif_pos h]
    exact congrArg f (P.inj _ _ h.choose_spec).symm
  have co : ∀ v, (∀ i, v ≠ m i) → c v = g v := fun v h => dif_neg (by push Not; exact h)
  have split : ∀ v, (∃ i, v = m i) ∨ ∀ i, v ≠ m i := by
    intro v; by_cases h : ∃ i, v = m i
    · exact .inl h
    · right; push Not at h; exact h
  have cross : ∀ i v, (∀ j, v ≠ m j) → G.Adj (m i) v → ∃ l : L, l.val < s ∧ onLink i l = true ∧ v = port l :=
    fun i v hv e => (P.out i v e).resolve_left (by push Not; exact hv)
  have mixed : ∀ i w v, (∀ j, w ≠ m j) → G.Adj (m i) v → G.Adj v w → f i = g w → f i = 0 := by
    intro i w v hw e e' eq
    rcases split v with ⟨k,rfl⟩|hv
    · obtain ⟨l,ls,kl,rfl⟩ := cross k w hw e'
      have ik : inside s k i = true := (P.adj _ _).mp e.symm
      have ik' : inside s i k = true := (P.adj _ _).mp e
      exact fit.center l ls i (inside_center ⟨s,hs⟩ i k l ls kl ik') eq
    · obtain ⟨l,ls,il,rfl⟩ := cross i v hv e
      rcases P.only l ls w e' with ⟨j,_,rfl⟩|rfl
      · exact (hw j rfl).elim
      · exact (fit.port l ls i il).2 eq
  refine ⟨c,?_,?_⟩
  · intro u v e
    rcases split u with ⟨i,rfl⟩|hu <;> rcases split v with ⟨j,rfl⟩|hv
    · rw [cm,cm]; exact fit.edge i j ((P.adj _ _).mp e)
    · rw [cm,co v hv]
      obtain ⟨l,ls,il,rfl⟩ := cross i v hv e
      exact (fit.port l ls i il).1
    · rw [cm,co u hu]
      obtain ⟨l,ls,il,rfl⟩ := cross j u hu e.symm
      exact fun q => (fit.port l ls j il).1 q.symm
    · rw [co u hu,co v hv]; exact ext.edge hu hv e
  · intro u v w n e e' cu eq
    rcases split u with ⟨i,rfl⟩|hu <;> rcases split w with ⟨j,rfl⟩|hw
    · rw [cm,cm] at eq; rw [cm] at cu
      apply cu
      rcases split v with ⟨k,rfl⟩|hv
      · exact fit.walk i k ((P.adj _ _).mp e) j (fun q => n (congrArg m q)) ((P.adj _ _).mp e'.symm) eq
      · obtain ⟨l,ls,il,rfl⟩ := cross i v hv e
        obtain ⟨l',_,jl,q⟩ := cross j _ hv e'.symm
        rcases P.only l ls _ e' with ⟨k,kl,q'⟩|q'
        · cases P.inj _ _ q'
          exact fit.pair l ls i il j kl (fun q => n (congrArg m q)) eq
        · exact (P.thirdOut l ls j q'.symm).elim
    · rw [cm,co w hw] at eq; rw [cm] at cu
      exact cu (mixed i w v hw e e' eq)
    · rw [cm,co u hu] at eq; rw [co u hu] at cu
      exact cu (eq.trans (mixed j u v hu e'.symm e.symm eq.symm))
    · rw [co u hu,co w hw] at eq; rw [co u hu] at cu
      rcases split v with ⟨k,rfl⟩|hv
      · obtain ⟨l,_,kl,rfl⟩ := cross k u hu e.symm
        obtain ⟨l',_,kl',rfl⟩ := cross k w hw e'
        exact n (congrArg port (onLink_unique k l l' kl kl'))
      · exact ext.walk hu hv hw n e e' cu eq

theorem kind : ∀ p t : Fin 6, (p = 0 ∧ t ≠ 0) ∨ (p ≠ 0 ∧ t = 0) → ∃ k : Fin 10, pk k.val = p.val ∧
    tk k.val = t.val ∧ (k.val < 5 → p = 0) := by decide

theorem false [Fintype V] (h : Least G) (P : IsPatch G s m port third) (hs : s < 4) (h0 : s ≠ 0) : False := by
  let D : V → Prop := fun v => ∀ i, v ≠ m i
  obtain ⟨g0,hg0⟩ := h.minimal.color (D := D) ⟨m 0,fun k => k 0 rfl⟩ Finset.univ.toList (by simp)
  have val : TriangleRestriction.Valid (tr G h.sub) D g0 := by
    refine ⟨hg0.edge,?_⟩
    rintro x y dx dy n (e|⟨z,e,e'⟩) px
    · exact hg0.edge dx dy e
    · by_cases dz : D z
      · exact hg0.walk dx dz dy n e e' px
      · unfold D at dz
        push Not at dz
        obtain ⟨k,rfl⟩ := dz
        rcases P.out k x (G.adj_symm e) with ⟨j,rfl⟩|⟨l,_,kl,rfl⟩
        · exact (dx j rfl).elim
        rcases P.out k y e' with ⟨j,rfl⟩|⟨l',_,kl',rfl⟩
        · exact (dy j rfl).elim
        exact (n (congrArg port (onLink_unique k l l' kl kl'))).elim
  obtain ⟨g,mg,_⟩ := TriangleRestriction.maximize val Finset.univ.toList (by simp)
  have ind : TriangleRestriction.Induced (tr G h.sub) D g :=
    ⟨mg.edge,fun dx _ dz n e e' px => mg.two dx dz n (.inr ⟨_,e,e'⟩) px⟩
  have types : ∀ l : L, l.val < s → ∃ k : Fin 10, pk k.val = (g (port l)).val ∧
      tk k.val = (g (third l)).val ∧ (k.val < 5 → g (port l) = 0) := by
    intro l ls
    apply kind
    by_cases p : g (port l) = 0
    · exact .inl ⟨p,fun q => mg.edge (P.portOut l ls) (P.thirdOut l ls) (P.thirdAdj l ls) (p.trans q.symm)⟩
    · obtain ⟨u,du,e,gu⟩ := mg.dom (P.portOut l ls) p
      rcases P.only l ls u e with ⟨i,_,rfl⟩|rfl
      · exact (du i rfl).elim
      · exact .inr ⟨p,gu⟩
  have s3 : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  obtain ⟨l1,l2,l3,l4⟩ := lengths
  rcases s3 with rfl|rfl|rfl
  · obtain ⟨a,ha,ha',_⟩ := types 0 (by decide)
    have q := scan_get scan1 a.val (by omega)
    simp only [Nat.zero_add] at q
    refine h.bad (P.glue (sub := h.sub) hs ind (test_fits hs h0 ?_ ?_ q))
    · intro l hl; obtain rfl := low1 l hl
      exact ha
    · intro l hl; obtain rfl := low1 l hl
      exact ha'
  · obtain ⟨a,ha,ha',_⟩ := types 0 (by decide)
    obtain ⟨b,hb,hb',_⟩ := types 1 (by decide)
    have q := scan_get scan2 (10*a.val+b.val) (by omega)
    simp only [Nat.zero_add,show (10*a.val+b.val)/10 = a.val by omega,show (10*a.val+b.val)%10 = b.val by omega] at q
    refine h.bad (P.glue (sub := h.sub) hs ind (test_fits hs h0 ?_ ?_ q))
    · intro l hl; obtain rfl|rfl : l = 0 ∨ l = 1 := low2 l hl
      · exact ha
      · exact hb
    · intro l hl; obtain rfl|rfl : l = 0 ∨ l = 1 := low2 l hl
      · exact ha'
      · exact hb'
  · obtain ⟨a,ha,ha',za⟩ := types 0 (by decide)
    obtain ⟨b,hb,hb',zb⟩ := types 1 (by decide)
    obtain ⟨c,hc,hc',zc⟩ := types 2 (by decide)
    by_cases sp : a.val < 5 ∧ b.val < 5 ∧ c.val < 5
    · -- all three ports are white; make the first one positive
      have z0 := za sp.1; have z1 := zb sp.2.1; have z2 := zc sp.2.2
      obtain ⟨u,v,huv⟩ := (show ∃ u v, ∀ t, G.Adj (third 0) t → t ≠ port 0 → t = u ∨ t = v from by
          by_cases e : ∃ u, G.Adj (third 0) u ∧ u ≠ port 0
          · obtain ⟨u,yu,ux⟩ := e
            by_cases e : ∃ v, G.Adj (third 0) v ∧ v ≠ port 0 ∧ v ≠ u
            · obtain ⟨v,yv,vx,vu⟩ := e
              exact ⟨u,v,fun t yt tx => (h.sub (P.thirdAdj 0 (by decide)).symm yu yv yt ux.symm vx.symm vu.symm).resolve_left tx⟩
            · push Not at e
              exact ⟨u,u,fun t yt tx => .inl (e t yt tx)⟩
          · push Not at e
            exact ⟨port 0,port 0,fun t yt tx => (tx (e t yt)).elim⟩)
      obtain ⟨x,x0,xt,xu,xv,_⟩ := TriangleRestriction.free (g (third 0)) (g u) (g v) 0
      let g' : V → Fin 6 := fun w => if w = port 0 then x else g w
      have gp : g' (port 0) = x := if_pos rfl
      have go : ∀ w, w ≠ port 0 → g' w = g w := fun w hw => if_neg hw
      have near0 : ∀ w, D w → G.Adj (port 0) w → w = third 0 := fun w dw e =>
        (P.only 0 (by decide) w e).resolve_left (fun ⟨i,_,q⟩ => dw i q)
      have walk0 : ∀ y w, D y → w ≠ port 0 → G.Adj (port 0) y → G.Adj y w → x ≠ g w := by
        intro y w dy n e e'
        cases near0 y dy e
        rcases huv w e' n with rfl|rfl
        · exact xu
        · exact xv
      have ind' : TriangleRestriction.Induced (tr G h.sub) D g' := by
        constructor
        · intro y w dy dw e
          by_cases hy : y = port 0
          · subst y
            rw [gp,go w (G.ne_of_adj e).symm,near0 w dw e]
            exact xt
          by_cases hw : w = port 0
          · subst w
            rw [gp,go y hy,near0 y dy (G.adj_symm e)]
            exact xt.symm
          · rw [go y hy,go w hw]; exact ind.edge dy dw e
        · intro y z w dy dz dw n e e' py
          by_cases hy : y = port 0
          · subst y
            rw [gp,go w n.symm]
            exact walk0 z w dz n.symm e e'
          by_cases hw : w = port 0
          · subst w
            rw [gp,go y hy]
            exact (walk0 z y dz hy (G.adj_symm e') (G.adj_symm e)).symm
          · rw [go y hy] at py ⊢
            rw [go w hw]; exact ind.walk dy dz dw n e e' py
      have t0 : g (third 0) ≠ 0 := by
        intro q; rw [q] at ha'; have := sp.1; simp [tk,this] at ha'
      have t1 : g (third 1) ≠ 0 := by
        intro q; rw [q] at hb'; have := sp.2.1; simp [tk,this] at hb'
      have t2 : g (third 2) ≠ 0 := by
        intro q; rw [q] at hc'; have := sp.2.2; simp [tk,this] at hc'
      have sep : ∀ l : L, l ≠ 0 → port l ≠ port 0 := by
        intro l l0 q
        obtain ⟨i,j,hi,hj,ij⟩ := ends_ex 0
        obtain ⟨k,_,hk,_,_⟩ := ends_ex l
        have e1 := (P.link 0 (by decide) i hi).symm
        have e2 := (P.link 0 (by decide) j hj).symm
        have e3 := (q ▸ (P.link l (by omega) k hk)).symm
        rcases P.only 0 (by decide) _ e3 with ⟨n,hn,q'⟩|q'
        · cases P.inj _ _ q'
          exact l0 (onLink_unique _ _ _ hk hn)
        · exact P.thirdOut 0 (by decide) k q'.symm
      have third' : ∀ l : L, g (third l) ≠ 0 → third l ≠ port 0 := fun l hl q => hl (q ▸ z0)
      have vx : 1 ≤ x.val := Nat.pos_of_ne_zero fun q => x0 (Fin.ext q)
      have vt : ∀ l : L, g (third l) ≠ 0 → 1 ≤ (g (third l)).val :=
        fun l hl => Nat.pos_of_ne_zero fun q => hl (Fin.ext q)
      have v0 := vt 0 t0; have v1 := vt 1 t1; have v2 := vt 2 t2
      have ne : x.val ≠ (g (third 0)).val := fun q => xt (Fin.ext q)
      obtain ⟨X,hX⟩ : ∃ X, x.val = X+1 := ⟨x.val-1,by omega⟩
      obtain ⟨A,hA⟩ : ∃ A, (g (third 0)).val = A+1 := ⟨(g (third 0)).val-1,by omega⟩
      obtain ⟨B,hB⟩ : ∃ B, (g (third 1)).val = B+1 := ⟨(g (third 1)).val-1,by omega⟩
      obtain ⟨C,hC⟩ : ∃ C, (g (third 2)).val = C+1 := ⟨(g (third 2)).val-1,by omega⟩
      have r1 := x.isLt; have r2 := (g (third 0)).isLt; have r3 := (g (third 1)).isLt; have r4 := (g (third 2)).isLt
      have q := scan_get scan4 (125*X+25*A+5*B+C) (by omega)
      simp only [Nat.zero_add,show (125*X+25*A+5*B+C)/125 = X by omega,
        show (125*X+25*A+5*B+C)/25%5 = A by omega,show (125*X+25*A+5*B+C)/5%5 = B by omega,
        show (125*X+25*A+5*B+C)%5 = C by omega,Bool.or_eq_true,beq_iff_eq] at q
      have q := q.resolve_left (by omega)
      refine h.bad (P.glue (sub := h.sub) hs ind' (test_fits hs h0 ?_ ?_ q))
      · intro l hl
        obtain rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 := low3 l hl
        · rw [gp]; exact hX.symm
        · rw [go _ (sep 1 (by decide)),z1]; rfl
        · rw [go _ (sep 2 (by decide)),z2]; rfl
      · intro l hl
        obtain rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 := low3 l hl
        · rw [go _ (third' 0 t0)]; exact hA.symm
        · rw [go _ (third' 1 t1)]; exact hB.symm
        · rw [go _ (third' 2 t2)]; exact hC.symm
    · have q := scan_get scan3 (100*a.val+10*b.val+c.val) (by omega)
      simp only [Nat.zero_add,show (100*a.val+10*b.val+c.val)/100 = a.val by omega,
        show (100*a.val+10*b.val+c.val)/10%10 = b.val by omega,
        show (100*a.val+10*b.val+c.val)%10 = c.val by omega,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at q
      have q := q.resolve_left (fun k => sp ⟨k.1.1,k.1.2,k.2⟩)
      refine h.bad (P.glue (sub := h.sub) hs ind (test_fits hs h0 ?_ ?_ q))
      · intro l hl
        obtain rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 := low3 l hl
        · exact ha
        · exact hb
        · exact hc
      · intro l hl
        obtain rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 := low3 l hl
        · exact ha'
        · exact hb'
        · exact hc'

end IsPatch
end SubcubicPacking
