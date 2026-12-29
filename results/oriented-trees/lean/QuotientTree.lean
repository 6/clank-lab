import Touch

/-! Recover the quotient tree from the two boundary setoids. -/
namespace Triad.Graph.Band
open Tree
variable {V : Type} {G : Graph V} {h : Int} (K : G.Band h)

def atNode {a b : K.Node} (w : G.Walk h a.val b.val) (i : Nat) (l : i ≤ w.t.n) : K.Node :=
  ⟨_,w.inside a.property _ l⟩

theorem passage {x : K.Vertex} {y : K.flip.Vertex} (e : G.Cross h x.val y.val) :
    Passage K.D K.q (decide (h = 1)) (K.place (.inl x)) (K.place (.inr y)) := by
  let X := K.node (.inl x)
  let Y := K.node (.inr y)
  obtain ⟨w,⟨lo,hi⟩,strict⟩ := e
  have ne : K.loc (.inl x) ≠ K.loc (.inr y) := fun g => by cases K.loc_inj g
  have pos := K.pos
  have m : 0 < w.t.n := Nat.pos_of_ne_zero (by intro t; rw [t] at hi; omega)
  have jump := w.t.step 0 m
  change UnitStep (w.t.z 0) (w.t.z 1) at jump
  unfold UnitStep at jump
  by_cases short : w.t.n = 1
  · rw [short] at hi
    have unit : h = 1 := by omega
    have adj := w.adj 0 m
    rw [w.start,show 0+1 = w.t.n by omega,w.finish] at adj
    simp only [Passage,unit,decide_true,ite_true]
    exact .inr ⟨⟨ne,X,Y,adj,rfl,rfl⟩,.inr unit⟩
  have nonunit : h ≠ 1 := by have := strict 1 (by decide) (by omega); omega
  let p := K.atNode (a := X) (b := Y) w
  have inside (i) (l : 0 < i) (u : i < w.t.n) : K.inner (p i (by omega)) := by
    change 0 < G.z (w.v i) ∧ G.z (w.v i) < h
    rw [w.level _ (by omega)]
    exact strict i l u
  let U := K.p (p 1 m)
  have equal (i) (l : 0 < i) (u : i < w.t.n) : K.p (p i (by omega)) = U := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases k : i = 0
      · subst i; rfl
      exact (K.joint (inside (i+1) l u) (inside i (by omega) (by omega))
        (K.esymm (w.adj i (by omega)))).trans (ih (by omega) (by omega))
  have center : K.Center U := K.innerCenter (inside 1 (by decide) (by omega))
  have first : K.C U (K.loc (.inl x)) := by
    have adj := w.adj 0 m
    rw [w.start] at adj
    exact ⟨center _,_,X,K.esymm (a := X) (b := p 1 m) adj,rfl,rfl⟩
  have last : K.C U (K.loc (.inr y)) := by
    have adj := w.adj (w.t.n-1) (by omega)
    rw [show w.t.n-1+1 = w.t.n by omega,w.finish] at adj
    exact ⟨center _,p (w.t.n-1) (by omega),Y,adj,equal _ (by omega) (by omega),rfl⟩
  simp only [Passage,nonunit,decide_false,Bool.false_eq_true,ite_false]
  exact ⟨_,K.port U (.inr y) (.inr ⟨center,last⟩),K.around center first,.inl ⟨rfl,by exact Bool.false_ne_true⟩,
    K.around center last,K.retained first rfl,K.retained last rfl⟩

theorem incEdge {a b} (f : K.F a b) :
    ∃ x y, K.D x y ∧ K.q x = a ∧ K.q y = b := by
  have forward {a b} (e : K.Inc a b) :
      ∃ x y, K.D x y ∧ K.q x = .inl a ∧ K.q y = .inr b := by
    obtain ⟨x,y,rfl,rfl,c⟩ := e
    have p := K.passage c
    unfold Passage at p
    split at p
    · exact ⟨_,_,p,K.q_place _,K.q_place _⟩
    obtain ⟨u,v,_,d,_,l,r⟩ := p
    exact ⟨u,v,d,l.trans (K.q_place _),r.trans (K.q_place _)⟩
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim f
  · exact forward f
  · obtain ⟨x,y,d,l,r⟩ := forward f
    exact ⟨y,x,K.dsymm d,r,l⟩
  exact False.elim f

theorem follow {x y : K.Point} (w : G.Walk h (K.node x).val (K.node y).val)
    (avoid : ∀ i, i ≤ w.t.n → ∀ z : K.Point, w.v i = (K.node z).val →
      z.isRight = x.isRight) :
    Flat K.D K.q (K.place x) (K.place y) := by
  let v := K.atNode (a := K.node x) (b := K.node y) w
  have go (i) (hi : i ≤ w.t.n) :
      ∃ a, Flat K.D K.q (K.place x) a ∧ K.base a = K.p (v i hi) ∧ K.side a = x.isRight := by
    induction i with
    | zero => exact ⟨K.place x,.self,congrArg K.p (Subtype.ext w.start.symm),rfl⟩
    | succ i ih =>
      obtain ⟨a,l,b,s⟩ := ih (by omega)
      let u := K.p (v (i+1) hi)
      by_cases t : K.base a = u
      · exact ⟨a,l,t,s⟩
      have e : K.C (K.base a) u := ⟨t,v i (by omega),v (i+1) hi,w.adj i hi,b.symm,rfl⟩
      have ex : ∃ d, K.base d = u ∧ K.side d = x.isRight := by
        by_cases c : K.Center u
        · obtain ⟨⟨z,g⟩,_⟩ := K.cp c (K.csymm e)
          have f : z.isRight = x.isRight := (congrArg K.side (K.placed g)).symm.trans s
          have near := K.csymm e
          rw [g] at near
          exact ⟨K.port u z (.inr ⟨c,near⟩),rfl,f⟩
        obtain ⟨z,f⟩ := Classical.not_forall.mp c
        have g : u = K.loc z := Classical.byContradiction f
        exact ⟨K.place z,g.symm,avoid _ hi _ (congrArg Subtype.val (K.singleton g))⟩
      obtain ⟨d,f,r⟩ := ex
      have g := s.trans r.symm
      have adj : K.C (K.base a) (K.base d) := f.symm ▸ e
      exact ⟨d,.step l (.inr ⟨adj,.inl g⟩) (K.retained adj g),f,r⟩
  obtain ⟨a,l,b,_⟩ := go _ (Nat.le_refl _)
  rw [K.placed (x := y) (b.trans (congrArg K.p (Subtype.ext w.finish)))] at l
  exact l


theorem flatPoints {x y} (e : K.image x = K.image y) :
    Flat K.D K.q (K.place x) (K.place y) := by
  rcases x with x|x <;> rcases y with y|y
  · have a : G.Avoid h x.val y.val := Quotient.exact (Sum.inl.inj e)
    obtain ⟨w,_,_,b⟩ := a
    apply K.follow (x := .inl x) (y := .inl y) w
    intro i hi z eq
    have f := b i hi
    rw [← w.level _ hi,eq,K.height] at f
    cases z
    · rfl
    · exact (Int.lt_irrefl _ f).elim
  · contradiction
  · contradiction
  · have a : (G.flip h).Avoid h x.val y.val := Quotient.exact (Sum.inr.inj e)
    obtain ⟨w,_,_,b⟩ := a
    apply K.follow (x := .inr x) (y := .inr y) w.unflip
    intro i hi z eq
    have f := b i hi
    rw [← w.level _ hi] at f
    change h - G.z (w.unflip.v i) < h at f
    rw [eq,K.height] at f
    cases z
    · change h - 0 < h at f
      omega
    rfl

theorem reach (a : K.J) : Flat K.D K.q a (K.place a.property.choose) := by
  have n : K.Near (K.base a) a.property.choose := a.property.choose_spec.1
  rcases n with e|⟨_,e⟩
  · exact (K.placed e) ▸ (Flat.self (E := K.D) (q := K.q) (x := a))
  have f : K.side a = K.side (K.place a.property.choose) := a.property.choose_spec.2
  exact .step .self (.inr ⟨e,.inl f⟩) (K.retained e f)

theorem quotientTree : Contract K.D K.F K.q where
  onto := by
    rintro (x|y)
    · obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      exact ⟨K.place (.inl a),K.q_place _⟩
    · obtain ⟨b,rfl⟩ := Quotient.exists_rep y
      exact ⟨K.place (.inr b),K.q_place _⟩
  connected := by
    intro a b e
    exact ((K.reach a).trans (K.flatPoints e)).trans ((K.reach b).symm K.dsymm)
  image := by
    intro u v
    constructor
    · exact fun f => ⟨K.distinct f,K.incEdge f⟩
    rintro ⟨ne,a,b,d,rfl,rfl⟩
    exact K.imageEdge d ne

theorem modeled (tree : Rooted G.Adj) (three : Three G.Adj) : Affine.Modeled K := by
  obtain ⟨t,l⟩ := K.tree tree three
  have s := K.expansion t
  exact ⟨K.J,K.D,K.q,K.place,decide (h = 1),s.rooted (K.first.rooted t),
    s.three (K.first.three t l),K.quotientTree,K.place_inj,K.q_place,fun _ _ => K.passage⟩

#print axioms modeled
end Triad.Graph.Band
