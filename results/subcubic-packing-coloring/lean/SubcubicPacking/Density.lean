-- The cited density theorem in Mathlib's terms, and the form used here.
import Mathlib
import Challenge
import SubcubicPacking.Critical

namespace SubcubicPacking
open Classical
set_option autoImplicit false

/-- An Ore graph is an Ore graph in the list model. -/
theorem IsOre.list {V : Type} {G : SimpleGraph V} (o : IsOre 6 G) :
    ∀ {α : Type} (H : Critical.Graph α) (K : List α), K.Nodup → ∀ φ : V → α, Function.Injective φ →
      (∀ a, a ∈ K ↔ ∃ v, φ v = a) → (∀ u v, H.adj (φ u) (φ v) = true ↔ G.Adj u v) → Critical.Ore H K := by
  induction o with
  | complete =>
    intro α H K nd φ inj mem adj
    refine .base ?_ ?_
    · have p : ((List.finRange 6).map φ).Perm K :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange 6).map inj) nd).mpr fun a => by simp [mem]
      simpa using p.length_eq.symm
    · intro a ha b hb ne
      obtain ⟨u,rfl⟩ := (mem a).mp ha
      obtain ⟨v,rfl⟩ := (mem b).mp hb
      exact (adj u v).mpr fun q => ne (congrArg φ q)
  | iso e _ ih =>
    intro α H K nd φ inj mem adj
    refine ih H K nd (φ ∘ e) (inj.comp e.injective) (fun a => ?_) fun u v => (adj _ _).trans e.map_adj_iff
    rw [mem]
    exact ⟨fun ⟨v,h⟩ => ⟨e.symm v,by simp [h]⟩,fun ⟨v,h⟩ => ⟨e v,h⟩⟩
  | @compose V W L R x y z S oL oR xy sx sy ihL ihR =>
    intro α H K nd φ inj mem adj
    let model : ∀ {U : Type} (Q : SimpleGraph U) (f : U → α), Function.Injective f → Critical.Graph α := fun Q f hf =>
      { adj := fun a b => decide (∃ u v, f u = a ∧ f v = b ∧ Q.Adj u v)
        sym := fun a b => decide_eq_decide.mpr ⟨fun ⟨u,v,p,q,r⟩ => ⟨v,u,q,p,r.symm⟩,fun ⟨u,v,p,q,r⟩ => ⟨v,u,q,p,r.symm⟩⟩
        irr := fun a => decide_eq_false fun ⟨u,v,p,q,r⟩ => r.ne (hf (p.trans q.symm)) }
    have mAdj : ∀ {U : Type} (Q : SimpleGraph U) (f : U → α) (hf : Function.Injective f) u v,
        (model Q f hf).adj (f u) (f v) = true ↔ Q.Adj u v := by
      intro U Q f hf u v
      simp only [model,decide_eq_true_eq]
      exact ⟨fun ⟨u',v',p,q,r⟩ => hf p ▸ hf q ▸ r,fun r => ⟨u,v,rfl,rfl,r⟩⟩
    let f : V → α := fun v => φ (.inl v)
    have hf : Function.Injective f := inj.comp Sum.inl_injective
    let g : W → α := fun w => if h : w = z then f x else φ (.inr ⟨w,h⟩)
    have gz : g z = f x := dite_eq_left rfl
    have gn : ∀ w (h : w ≠ z), g w = φ (.inr ⟨w,h⟩) := fun w h => dite_eq_right h
    have hg : Function.Injective g := by
      intro a b e
      by_cases ha : a = z <;> by_cases hb : b = z
      · rw [ha,hb]
      · rw [ha,gz,gn b hb] at e; cases inj e
      · rw [hb,gz,gn a ha] at e; cases inj e
      · rw [gn a ha,gn b hb] at e
        exact congrArg Subtype.val (Sum.inr_injective (inj e))
    let A := K.filter fun a => decide (∃ v, v ≠ x ∧ v ≠ y ∧ f v = a)
    let B := K.filter fun a => decide (∃ w, w ≠ z ∧ g w = a)
    have mA : ∀ a, a ∈ A ↔ ∃ v, v ≠ x ∧ v ≠ y ∧ f v = a := fun a => by
      rw [List.mem_filter,decide_eq_true_iff,mem]
      exact ⟨fun h => h.2,fun h => ⟨h.elim fun v q => ⟨_,q.2.2⟩,h⟩⟩
    have mB : ∀ a, a ∈ B ↔ ∃ w, w ≠ z ∧ g w = a := fun a => by
      rw [List.mem_filter,decide_eq_true_iff,mem]
      exact ⟨fun h => h.2,fun h => ⟨h.elim fun w q => ⟨_,(gn w q.1).symm.trans q.2⟩,h⟩⟩
    have fg : ∀ v w, w ≠ z → f v ≠ g w := fun v w h e => by rw [gn w h] at e; cases inj e
    have dA : (f x :: f y :: A).Nodup := by
      rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      refine ⟨?_,?_,nd.filter _⟩
      · rintro (e|e)
        · exact xy.ne (hf e)
        · obtain ⟨v,h,_,e⟩ := (mA _).mp e; exact h (hf e)
      · intro e; obtain ⟨v,_,h,e⟩ := (mA _).mp e; exact h (hf e)
    have dB : (f x :: B).Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun e => by obtain ⟨w,h,e⟩ := (mB _).mp e; exact fg _ _ h e.symm,nd.filter _⟩
    refine .join (x := f x) (y := f y) (A := A) (B := B) (L := model L f hf) (R := model R g hg) ?_ ?_ ?_ ?_
    · refine (List.perm_ext_iff_of_nodup nd ?_).mpr fun a => ?_
      · have : (f x :: f y :: (A ++ B)) = (f x :: f y :: A) ++ B := by simp
        rw [this]
        refine dA.append (nd.filter _) fun a ha hb => ?_
        obtain ⟨w,h,e⟩ := (mB _).mp hb
        simp only [List.mem_cons] at ha
        rcases ha with q|q|q
        · exact fg _ _ h (q.symm.trans e.symm)
        · exact fg _ _ h (q.symm.trans e.symm)
        · obtain ⟨v,_,_,q⟩ := (mA _).mp q; exact fg _ _ h (q.trans e.symm)
      · rw [mem,List.mem_cons,List.mem_cons,List.mem_append,mA,mB]
        constructor
        · rintro ⟨v|w,rfl⟩
          · by_cases vx : v = x
            · exact .inl (by rw [vx])
            by_cases vy : v = y
            · exact .inr (.inl (by rw [vy]))
            exact .inr (.inr (.inl ⟨v,vx,vy,rfl⟩))
          · exact .inr (.inr (.inr ⟨w.1,w.2,gn _ _⟩))
        · rintro (e|e|⟨v,_,_,e⟩|⟨w,h,e⟩)
          · exact ⟨_,e.symm⟩
          · exact ⟨_,e.symm⟩
          · exact ⟨_,e⟩
          · exact ⟨_,(gn w h).symm.trans e⟩
    · refine ihL _ _ dA f hf (fun a => ?_) (mAdj L f hf)
      rw [List.mem_cons,List.mem_cons,mA]
      constructor
      · rintro (e|e|⟨v,_,_,e⟩)
        exacts [⟨_,e.symm⟩,⟨_,e.symm⟩,⟨_,e⟩]
      · rintro ⟨v,rfl⟩
        by_cases vx : v = x
        · exact .inl (by rw [vx])
        by_cases vy : v = y
        · exact .inr (.inl (by rw [vy]))
        exact .inr (.inr ⟨v,vx,vy,rfl⟩)
    · refine ihR _ _ dB g hg (fun a => ?_) (mAdj R g hg)
      rw [List.mem_cons,mB]
      constructor
      · rintro (e|⟨w,_,e⟩)
        exacts [⟨z,gz.trans e.symm⟩,⟨_,e⟩]
      · rintro ⟨w,rfl⟩
        by_cases wz : w = z
        · exact .inl (by rw [wz,gz])
        · exact .inr ⟨w,wz,rfl⟩
    · have hx : ∀ w (h : w ≠ z), H.adj (f x) (g w) = true ↔ R.Adj z w ∧ w ∈ S := fun w h => by
        rw [gn w h]
        refine (adj _ _).trans ?_
        change (R.Adj z w ∧ (x = x ∧ w ∈ S ∨ x = y ∧ w ∉ S)) ↔ _
        simp [xy.ne]
      have hy : ∀ w (h : w ≠ z), H.adj (f y) (g w) = true ↔ R.Adj z w ∧ w ∉ S := fun w h => by
        rw [gn w h]
        refine (adj _ _).trans ?_
        change (R.Adj z w ∧ (y = x ∧ w ∈ S ∨ y = y ∧ w ∉ S)) ↔ _
        simp [xy.ne.symm]
      have hL : ∀ u v, H.adj (f u) (f v) = true ↔ L.Adj u v ∧ s(u,v) ≠ s(x,y) := fun u v => adj _ _
      refine ⟨(mAdj L f hf _ _).mpr xy,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [← Bool.not_eq_true,hL]; exact fun h => h.2 rfl
      · intro a ha b hb
        obtain ⟨u,ux,uy,rfl⟩ := (mA _).mp ha
        obtain ⟨v,rfl⟩ : ∃ v, f v = b := by
          simp only [List.mem_cons] at hb
          rcases hb with q|q|q
          exacts [⟨_,q.symm⟩,⟨_,q.symm⟩,((mA _).mp q).elim fun v h => ⟨v,h.2.2⟩]
        rw [Bool.eq_iff_iff,hL,mAdj L f hf]
        refine and_iff_left ?_
        rw [Ne,Sym2.eq_iff]
        rintro (⟨p,_⟩|⟨p,_⟩)
        exacts [ux p,uy p]
      · intro a ha b hb
        obtain ⟨u,hu,rfl⟩ := (mB _).mp ha
        obtain ⟨v,hv,rfl⟩ := (mB _).mp hb
        rw [Bool.eq_iff_iff,mAdj R g hg,gn u hu,gn v hv]
        exact adj _ _
      · intro a ha b hb
        obtain ⟨u,ux,uy,rfl⟩ := (mA _).mp ha
        obtain ⟨v,hv,rfl⟩ := (mB _).mp hb
        rw [← Bool.not_eq_true,gn v hv]
        intro h
        rcases ((adj _ _).mp h).2 with ⟨p,_⟩|⟨p,_⟩
        exacts [ux p,uy p]
      · intro b hb
        obtain ⟨v,hv,rfl⟩ := (mB _).mp hb
        rw [Bool.eq_iff_iff,Bool.or_eq_true,hx v hv,hy v hv,← gz,mAdj R g hg]
        tauto
      · intro b hb
        obtain ⟨v,hv,rfl⟩ := (mB _).mp hb
        rw [hx v hv,hy v hv]
        tauto
      · obtain ⟨w,h,e⟩ := sx
        exact ⟨g w,(mB _).mpr ⟨w,e.ne.symm,rfl⟩,(hx w e.ne.symm).mpr ⟨e,h⟩⟩
      · obtain ⟨w,h,e⟩ := sy
        exact ⟨g w,(mB _).mpr ⟨w,e.ne.symm,rfl⟩,(hy w e.ne.symm).mpr ⟨e,h⟩⟩

/-- The theorem at `k = 6`, in the list model. -/
theorem density (ky : KostochkaYanceyStatement) (α : Type) : Critical.KostochkaYanceyThm6 α := by
  intro H K nd ⟨bad,good,proper⟩ no
  let G : SimpleGraph {x // x ∈ K} :=
    { Adj := fun u v => H.adj u v = true
      symm := ⟨fun u v h => by rw [H.sym]; exact h⟩
      loopless := ⟨fun u h => by rw [H.irr] at h; cases h⟩ }
  have : Finite {x // x ∈ K} := K.finite_toSet.to_subtype
  let _ := Fintype.ofFinite {x // x ∈ K}
  have col : ∀ {n}, G.Colorable n ↔ Critical.Color H K n := by
    intro n
    constructor
    · rintro ⟨c⟩
      refine ⟨fun x => if h : x ∈ K then (c ⟨x,h⟩).val else 0,fun x h => ?_,fun x hx y hy a => ?_⟩
      · simp only [h,dite_true]; exact (c _).isLt
      · simp only [hx,hy,dite_true]
        exact fun e => c.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) a (Fin.ext e)
    · rintro ⟨f,lt,ne⟩
      exact ⟨SimpleGraph.Coloring.mk (fun x => (⟨f x,lt x x.2⟩ : Fin n)) fun {u v} a e => ne u u.2 v v.2 a (congrArg Fin.val e)⟩
  have crit : IsCritical 6 G := by
    refine ⟨?_,fun F top => ?_⟩
    · exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨col.mpr good,fun q => bad (col.mp q)⟩
    · let W := K.filter fun x => decide (∃ h : x ∈ K, (⟨x,h⟩ : {x // x ∈ K}) ∈ F.verts)
      let Q : Critical.Graph α :=
        { adj := fun a b => decide (∃ (ha : a ∈ K) (hb : b ∈ K), F.Adj ⟨a,ha⟩ ⟨b,hb⟩)
          sym := fun a b => decide_eq_decide.mpr ⟨fun ⟨p,q,r⟩ => ⟨q,p,r.symm⟩,fun ⟨p,q,r⟩ => ⟨q,p,r.symm⟩⟩
          irr := fun a => decide_eq_false fun ⟨p,q,r⟩ => r.ne rfl }
      have mW : ∀ x : {x // x ∈ K}, x.1 ∈ W ↔ x ∈ F.verts := fun x => by simp [W,x.2]
      obtain ⟨f,lt,ne⟩ := proper W (fun x m => List.mem_of_mem_filter m) Q (fun x _ y _ a => by
        obtain ⟨p,q,r⟩ := of_decide_eq_true a
        exact (r.adj_sub : G.Adj _ _)) (by
        by_contra no
        push Not at no
        obtain ⟨n1,n2⟩ := no
        apply top
        have all : ∀ x : {x // x ∈ K}, x ∈ F.verts := fun x => (mW x).mp (n1 x x.2)
        refine SimpleGraph.Subgraph.ext (Set.eq_univ_of_forall all) (funext fun u => funext fun v => propext ⟨fun a => a.adj_sub,fun a => ?_⟩)
        obtain ⟨_,_,r⟩ := of_decide_eq_true (n2 u ((mW u).mpr (all u)) v ((mW v).mpr (all v)) a)
        exact r)
      exact ⟨SimpleGraph.Coloring.mk (fun x => (⟨f x.1.1,lt _ ((mW _).mpr x.2)⟩ : Fin 5)) fun {u v} a e =>
        ne _ ((mW _).mpr u.2) _ ((mW _).mpr v.2) (decide_eq_true ⟨u.1.2,v.1.2,a⟩) (congrArg Fin.val e)⟩
  have q := ky 6 (by decide) _ G crit fun o => no (o.list H K nd Subtype.val Subtype.val_injective
    (fun a => ⟨fun h => ⟨⟨a,h⟩,rfl⟩,fun ⟨v,e⟩ => e ▸ v.2⟩) fun _ _ => Iff.rfl)
  have cV : Nat.card {x // x ∈ K} = K.length := by
    rw [Nat.card_eq_fintype_card,← List.toFinset_card_of_nodup nd]
    exact Fintype.card_of_subtype _ fun x => by simp
  have cE : Critical.edges H K = Nat.card G.edgeSet := by
    have deg : ∀ x : {x // x ∈ K}, G.degree x = Critical.deg H K x := by
      intro x
      unfold Critical.deg
      rw [← SimpleGraph.card_neighborFinset_eq_degree,← List.toFinset_card_of_nodup (nd.filter _),
        ← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext y
      simp only [Finset.mem_map,SimpleGraph.mem_neighborFinset,Function.Embedding.coe_subtype,Subtype.exists,
        exists_and_right,exists_eq_right,List.mem_toFinset,List.mem_filter]
      exact ⟨fun ⟨h,a⟩ => ⟨h,a⟩,fun ⟨h,a⟩ => ⟨h,a⟩⟩
    have s := G.sum_degrees_eq_twice_card_edges
    have v : Critical.vol H K = ∑ x : {x // x ∈ K}, G.degree x := by
      rw [Finset.sum_congr rfl fun x _ => deg x]
      unfold Critical.vol
      rw [← List.sum_toFinset _ nd]
      exact (Finset.sum_subtype _ (fun x => by simp) _)
    unfold Critical.edges
    rw [v,s,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
    omega
  rw [cV,← cE] at q
  norm_num at q
  have : (28 * K.length : ℚ) ≤ 10 * Critical.edges H K + 8 := by linarith
  exact_mod_cast this

end SubcubicPacking
