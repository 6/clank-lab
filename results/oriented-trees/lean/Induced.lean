import Bridge
namespace Triad.Graph.Band

variable {V : Type} {G : Graph V} {h : Int} (K : G.Band h) {n : Nat}

abbrev Hue := Sum K.SideClass K.flip.SideClass
abbrev Point := Sum K.Vertex K.flip.Vertex

def value : K.Point → V := Sum.elim Subtype.val Subtype.val
def image : K.Point → K.Hue := Sum.elim (fun x => .inl (K.proj x)) (fun x => .inr (K.flip.proj x))
def F : K.Hue → K.Hue → Prop
  | .inl x,.inr y => K.Inc x y
  | .inr y,.inl x => K.Inc x y
  | _,_ => False

theorem opposite {x y : K.Hue} (e : K.F x y) : x.isRight ≠ y.isRight := by
  cases x <;> cases y <;> simp_all [F]

theorem fsymm {x y : K.Hue} (e : K.F x y) : K.F y x := by
  cases x <;> cases y <;> exact e

def Descends (P : G.Poly n) (g : (Fin n → K.Hue) → K.Hue) :=
  (∀ x, g (fun _ => x) = x) ∧
  (∀ x y, (∀ i, K.F (x i) (y i)) → K.F (g x) (g y)) ∧
  (∀ x : Fin n → K.Vertex,
    g (fun i => .inl (K.proj (x i))) = .inl (K.proj (K.act P x))) ∧
  ∀ x : Fin n → K.flip.Vertex,
    g (fun i => .inr (K.flip.proj (x i))) = .inr (K.flip.proj (K.flip.act (P.flip h) x))

theorem mono {I A B : Type} (x : I → Sum A B) (i : I)
    (m : ∀ j, (x j).isRight = (x i).isRight) :
    (∃ a : I → A, x = fun j => .inl (a j)) ∨ (∃ b : I → B, x = fun j => .inr (b j)) := by
  cases e : (x i).isRight
  · have t (j) : ∃ a, x j = .inl a := by
      have := (m j).trans e
      revert this; cases x j <;> simp
    exact .inl ⟨_,funext (fun j => (t j).choose_spec)⟩
  · have t (j) : ∃ b, x j = .inr b := by
      have := (m j).trans e
      revert this; cases x j <;> simp
    exact .inr ⟨_,funext (fun j => (t j).choose_spec)⟩

theorem descend (P : G.Poly n) : ∃ g, K.Descends P g := by
  obtain ⟨x,hx⟩ := K.low
  obtain ⟨y,hy⟩ := K.flip.low
  let i : Fin n := ⟨0,P.positive⟩
  let f := fun a : Fin n → K.Hue =>
    if (a i).isRight then Sum.inr (K.flip.induced (P.flip h)
      (fun j => Sum.elim (fun _ => K.flip.proj ⟨y,hy⟩) id (a j)))
    else Sum.inl (K.induced P (fun j => Sum.elim id (fun _ => K.proj ⟨x,hx⟩) (a j)))
  have law (a b) (m : ∀ j, (a j : K.Hue).isRight = (a i).isRight)
      (e : ∀ j, K.F (a j) (b j)) : K.F (f a) (f b) := by
    have t (j) : (b j).isRight = (b i).isRight := by
      have u := K.opposite (e j)
      have v := K.opposite (e i)
      rw [m j] at u
      revert u v
      cases (a i).isRight <;> cases (b i).isRight <;> cases (b j).isRight <;> decide
    rcases mono a i m with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases mono b i t with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact False.elim (e i)
    · exact K.mapInc P a b e
    · exact K.mapInc P b a e
    · exact False.elim (e i)
  obtain ⟨g,eq,_,poly⟩ := Tree.extendSides i Sum.isRight K.opposite f law
  have low (a : Fin n → K.Vertex) :
      g (fun j => .inl (K.proj (a j))) = .inl (K.proj (K.act P a)) :=
    (eq _ (fun _ => rfl)).trans (congrArg Sum.inl (K.induced_eq P a))
  have high (a : Fin n → K.flip.Vertex) :
      g (fun j => .inr (K.flip.proj (a j))) = .inr (K.flip.proj (K.flip.act (P.flip h) a)) :=
    (eq _ (fun _ => rfl)).trans (congrArg Sum.inr (K.flip.induced_eq (P.flip h) a))
  refine ⟨g,?_,poly,low,high⟩
  rintro (a|b)
  · conv => lhs; arg 1; ext; rw [← K.proj_rep a]
    rw [low,show K.act P (fun _ => K.rep a) = K.rep a from Subtype.ext (P.idem _),K.proj_rep]
  · conv => lhs; arg 1; ext; rw [← K.flip.proj_rep b]
    rw [high,show K.flip.act (P.flip h) (fun _ => K.flip.rep b) = K.flip.rep b from
      Subtype.ext (P.idem _),K.flip.proj_rep]

end Triad.Graph.Band

namespace Triad.Affine
variable {V M : Type} {n : Nat} {D : Domain V M} {G : Graph V}
  {W : Marks D n} {S : MapN V n → Prop} {u v : Fin n → V} {h : Int}
  {o : Op V} (K : G.Band h) (ho : Poly G.arc o) (w : Special o)

theorem mapPulse {k : Nat} {A B : Type} (p : A → B) (i : Fin k) (x y : A) :
    pulse i (p x) (p y) = fun j => p (pulse i x y j) := by
  funext j
  unfold pulse
  split <;> rfl

include ho w in
theorem liftedTrace : ∃ t : K.Hue → K.Hue → K.Hue, Tree.TraceOp K.F t ∧
    (∀ x y z : K.Vertex, z.val = w.trace x.val y.val →
      K.image (.inl z) = t (K.image (.inl x)) (K.image (.inl y))) ∧
    ∀ x y z : K.flip.Vertex, z.val = w.trace x.val y.val →
      K.image (.inr z) = t (K.image (.inr x)) (K.image (.inr y)) := by
  let P : G.Poly o.n := ⟨o.pos,o.f,o.idem,ho⟩
  obtain ⟨g,idg,poly,low,high⟩ := K.descend P
  let i : Fin o.n := ⟨0,o.pos⟩
  let t := fun x y => g (pulse i x y)
  have l (j : Fin o.n) (x y z : K.Vertex) (eq : z.val = w.trace x.val y.val) :
      K.image (.inl z) = g (pulse j (K.image (.inl x)) (K.image (.inl y))) := by
    rw [mapPulse (fun a : K.Vertex => K.image (.inl a)) j x y]
    refine (congrArg (fun a : K.Vertex => K.image (.inl a)) (show z = K.act P (pulse j x y)
      from Subtype.ext ?_)).trans (low _).symm
    rw [eq,← w.wnu _ _ j,mapPulse Subtype.val]
    rfl
  have r (j : Fin o.n) (x y z : K.flip.Vertex) (eq : z.val = w.trace x.val y.val) :
      K.image (.inr z) = g (pulse j (K.image (.inr x)) (K.image (.inr y))) := by
    rw [mapPulse (fun a : K.flip.Vertex => K.image (.inr a)) j x y]
    refine (congrArg (fun a : K.flip.Vertex => K.image (.inr a))
      (show z = K.flip.act (P.flip h) (pulse j x y) from Subtype.ext ?_)).trans (high _).symm
    rw [eq,← w.wnu _ _ j,mapPulse Subtype.val]
    rfl
  refine ⟨_,Tree.traceOfWNU (h := t) w.arity Sum.isRight K.opposite g idg poly ?_,
    fun x y z e => by rw [ite_eq_left (by rfl)]; exact l i x y z e,
    fun x y z e => by rw [ite_eq_left (by rfl)]; exact r i x y z e⟩
  rintro j (a|a) (b|b) same
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    have e : (K.act P (pulse i x y)).val = w.trace x.val y.val := by
      rw [← w.wnu _ _ i,mapPulse Subtype.val]
      rfl
    exact (l j x y _ e).symm.trans (l i x y _ e)
  · contradiction
  · contradiction
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    have e : (K.flip.act (P.flip h) (pulse i x y)).val = w.trace x.val y.val := by
      rw [← w.wnu _ _ i,mapPulse Subtype.val]
      rfl
    exact (r j x y _ e).symm.trans (r i x y _ e)


def Modeled (K : G.Band h) :=
  ∃ (J : Type) (E : J → J → Prop) (q : J → K.Hue) (place : K.Point → J) (unit : Bool),
    Tree.Rooted E ∧ Tree.Three E ∧ Tree.Contract E K.F q ∧
    (∀ a b, place a = place b → a = b) ∧ (∀ a, q (place a) = K.image a) ∧
    ∀ x : K.Vertex, ∀ y : K.flip.Vertex, G.Cross h x.val y.val →
      Tree.Passage E q unit (place (.inl x)) (place (.inr y))

theorem identityContract {A : Type} (E : A → A → Prop) (irr : ∀ x, ¬ E x x) :
    Tree.Contract E E id where
  onto x := ⟨x,rfl⟩
  connected := by intro x y e; change x = y at e; subst y; exact .self
  image := by
    intro x y
    exact ⟨fun e => ⟨fun eq => irr y (eq ▸ e),x,y,e,rfl,rfl⟩,
      by rintro ⟨_,a,b,e,rfl,rfl⟩; exact e⟩

theorem Modeled.bounds {I : Type} (model : Modeled K) (i : I) (x : I → K.Vertex)
    (y : I → K.flip.Vertex) (cross : ∀ j, G.Cross h (x j).val (y j).val)
    {t} (op : Tree.TraceOp K.F t)
    (l : Tree.Saturated K.F t (fun j => K.image (.inl (x j))))
    (r : Tree.Saturated K.F t (fun j => K.image (.inr (y j)))) :
    Tree.Bounds (fun j => (x j).val) (fun j => (y j).val) ∨
    Tree.Bounds (fun j => (y j).val) (fun j => (x j).val) := by
  obtain ⟨J,E,q,p,unit,tree,three,c,inj,eq,pass⟩ := model
  have irr (a) : ¬ E a a := by
    obtain ⟨T⟩ := tree a
    intro e
    have := T.step e
    omega
  have idc := identityContract E irr
  have symm : ∀ {a b}, E a b → E b a := by
    intro a b e
    obtain ⟨T⟩ := tree a
    exact T.symm e
  have kept (a) : ∃ b, E a b ∧ id a ≠ id b := by
    obtain ⟨T⟩ := tree a
    have ex : ∃ b, b ≠ a := by
      by_cases e : p (.inl (x i)) = a
      · exact ⟨p (.inr (y i)),fun f => by cases inj _ _ (e.trans f.symm)⟩
      exact ⟨_,e⟩
    obtain ⟨b,ne⟩ := ex
    obtain ⟨z,f,_⟩ := (T.all b).first ne.symm
    exact ⟨z,f.1,fun g => irr a ((show z = a from g.symm) ▸ f.1)⟩
  have expand : Tree.Expansion E E id :=
    ⟨idc,idc.fold tree,symm,irr,fun e g => (g e).elim,fun e _ g => (g e).elim,kept⟩
  have result := Tree.geometry tree three idc expand c op Sum.isRight K.opposite unit i
    (fun j => Sum.inl (x j)) (fun j => Sum.inr (y j)) p inj
    (fun j => pass _ _ (cross j)) (fun j => by
      rw [eq,eq]
      exact ⟨x j,y j,rfl,rfl,cross j⟩)
    (fun j k => by rw [eq,eq]; rfl) (by simpa only [eq]) (by simpa only [eq])
  simpa only [Tree.Bounds,ne_eq,Sum.inl.injEq,Sum.inr.injEq,Subtype.ext_iff] using result

include ho w in
theorem Marks.Lifted.bounds (L : W.Lifted G.arc S) (d : D.Divisor (Poly G.arc))
    (model : Modeled K) (all : ∀ s : Subtype S, K.Side (s.val u) ∧ K.flip.Side (s.val v) ∧
        G.Cross h (s.val u) (s.val v)) :
    Tree.Bounds (fun s : Subtype S => s.val u) (fun s => s.val v) ∨
    Tree.Bounds (fun s : Subtype S => s.val v) (fun s => s.val u) := by
  obtain ⟨s,hs,_⟩ := L.onto (D.g.zero,D.g.zero)
  obtain ⟨t,op,l,r⟩ := liftedTrace K ho w
  let x := fun s : Subtype S => (⟨s.val u,(all s).1⟩ : K.Vertex)
  let y := fun s : Subtype S => (⟨s.val v,(all s).2.1⟩ : K.flip.Vertex)
  refine Modeled.bounds K model ⟨s,hs⟩ x y (fun j => (all j).2.2) op
    (L.saturated d ho w _ ?_ (fun _ _ => l _ _ _ rfl))
    (L.saturated d ho w _ ?_ (fun _ _ => r _ _ _ rfl))
  · intro k f
    obtain ⟨g,idg,poly,a,_⟩ := K.descend f
    exact ⟨g,idg,poly,fun b => (a (fun i => x (b i))).symm⟩
  · intro k f
    obtain ⟨g,idg,poly,_,a⟩ := K.descend f
    exact ⟨g,idg,poly,fun b => (a (fun i => y (b i))).symm⟩

#print axioms Marks.Lifted.bounds
end Triad.Affine
