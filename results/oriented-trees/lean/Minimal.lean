import Affine

/-! Finite carriers, inclusion-minimal subalgebras, and the three marks
of the power. The indexing list may repeat labels. Surjectivity suffices. -/
namespace Triad.Affine
variable {V M α β : Type} {n : Nat}

def Listed (α : Type) := ∃ xs : List α, ∀ x, x ∈ xs

theorem Listed.fin (n : Nat) : Listed (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

theorem Listed.prod (a : Listed α) (b : Listed β) : Listed (α × β) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨m,v⟩ := b
  exact ⟨l.flatMap (fun x => m.map (fun y => (x,y))), fun p =>
    List.mem_flatMap.mpr ⟨p.1,u _,List.mem_map.mpr ⟨p.2,v _,rfl⟩⟩⟩

theorem Listed.image (a : Listed α) (f : α → β) (onto : ∀ y, ∃ x, f x = y) : Listed β := by
  obtain ⟨l,h⟩ := a
  refine ⟨l.map f,fun y => ?_⟩
  obtain ⟨x,e⟩ := onto y
  exact List.mem_map.mpr ⟨x,h x,e⟩

theorem Listed.maps (a : Listed α) (b : Listed β) (y : β) : Listed (α → β) := by
  classical
  obtain ⟨l,hl⟩ := a
  obtain ⟨m,hm⟩ := b
  have aux (s : List α) : ∃ fs : List (α → β), ∀ f : α → β, ∃ g ∈ fs, ∀ x ∈ s, g x = f x := by
    induction s with
    | nil => exact ⟨[fun _ => y],fun _ => ⟨fun _ => y,by simp,by simp⟩⟩
    | cons x s ih =>
      obtain ⟨fs,all⟩ := ih
      refine ⟨fs.flatMap (fun g => m.map (fun z t => if t = x then z else g t)),fun f => ?_⟩
      obtain ⟨g,hg,e⟩ := all f
      refine ⟨_, List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,hm _,rfl⟩⟩,?_⟩
      intro t ht
      by_cases h : t = x
      · simp [h]
      · exact (ite_eq_right h).trans (e t ((List.mem_cons.mp ht).resolve_left h))
  obtain ⟨fs,all⟩ := aux l
  refine ⟨fs,fun f => ?_⟩
  obtain ⟨g,hg,e⟩ := all f
  exact (funext fun x => e x (hl x)) ▸ hg

/-- Remove possibilities one point at a time whenever a feasible subset
exists without that point. No decidability or monotonicity of P is needed. -/
theorem Listed.minimal (a : Listed α) (P : (α → Prop) → Prop) (seed : α → Prop) (ok : P seed) :
    ∃ U, P U ∧ (∀ x, U x → seed x) ∧
      ∀ T, P T → (∀ x, T x → U x) → ∀ x, U x → T x := by
  obtain ⟨l,hl⟩ := a
  have aux (s : List α) (D : α → Prop) (hd : P D) :
      ∃ U, P U ∧ (∀ x, U x → D x) ∧
        ∀ T, P T → (∀ x, T x → U x) → ∀ x ∈ s, U x → T x := by
    induction s generalizing D with
    | nil => exact ⟨D,hd,fun _ => id,by simp⟩
    | cons x s ih =>
      by_cases test : ∃ T, P T ∧ (∀ i, T i → D i) ∧ ¬T x
      · obtain ⟨E,hE,sub,no⟩ := test
        obtain ⟨U,hU,w,z⟩ := ih E hE
        refine ⟨U,hU,fun i h => sub i (w i h),fun T ht t i hi u => ?_⟩
        rcases List.mem_cons.mp hi with rfl|m
        · exact (no (w i u)).elim
        · exact z T ht t i m u
      · obtain ⟨U,hU,w,z⟩ := ih D hd
        refine ⟨U,hU,w,fun T ht t i hi u => ?_⟩
        rcases List.mem_cons.mp hi with rfl|m
        · exact Classical.byContradiction fun bad => test ⟨T,ht,fun k h => w k (t k h),bad⟩
        · exact z T ht t i m u
  obtain ⟨U,hU,w,z⟩ := aux l seed ok
  exact ⟨U,hU,w,fun T ht t i => z T ht t i (hl i)⟩

def Closed (A : Op V → Prop) (B : V → Prop) :=
  ∀ o, A o → ∀ a, (∀ i, B (a i)) → B (o.f a)

namespace Domain
variable (D : Domain V M) (A : Op V → Prop)

def Covers (B : V → Prop) := ∀ m, ∃ v, B v ∧ D.q v = m

structure Minimal : Prop where
  small : ∀ B, Closed A B → D.Covers B → (∀ x, B x → D.B x) → ∀ x, D.B x → B x

theorem shrink (finite : Listed V) (d : D.Divisor A) :
    ∃ E : Domain V M, E.Divisor A ∧ E.Minimal A ∧ E.g = D.g ∧ E.q = D.q := by
  have init : Closed A D.B := by
    intro o ho
    obtain ⟨f⟩ := d.linear o ho
    exact f.closed
  obtain ⟨B,⟨closed,onto⟩,sub,minimal⟩ := finite.minimal (fun B => Closed A B ∧ D.Covers B)
    D.B ⟨init,D.onto⟩
  let E : Domain V M := ⟨D.g,B,D.q,onto⟩
  refine ⟨E,⟨d.nontrivial,?_,?_,?_⟩,⟨fun T h t => minimal T ⟨h,t⟩⟩,rfl,rfl⟩
  · intro o ho
    obtain ⟨f⟩ := d.linear o ho
    exact ⟨⟨f.f,closed o ho,fun a ha => f.descends a (fun i => sub _ (ha i)),f.additive⟩⟩
  · intro U hu
    apply d.small U
    intro o ho a ha
    obtain ⟨f⟩ := d.linear o ho
    let b := fun i => E.rep (D.q (a i))
    have eq : (fun i => D.q (b i)) = (fun i => D.q (a i)) :=
      funext fun i => E.section_eq _
    have keep := hu o ho b (fun i => ⟨E.inside _, (E.section_eq (D.q (a i))).symm ▸ (ha i).2⟩)
    change U (D.q (o.f b)) at keep
    rw [f.descends b (fun i => sub _ (E.inside _)),eq] at keep
    rw [f.descends a (fun i => (ha i).1)]
    exact keep
  · obtain ⟨t,ht,e⟩ := d.malcev
    exact ⟨t,ht,fun a ha => e a (fun i => sub _ (ha i))⟩

end Domain

abbrev MapN (V : Type) (n : Nat) := (Fin n → V) → V

def Poly (E : V → V → Prop) (o : Op V) :=
  ∀ x y, (∀ i, E (x i) (y i)) → E (o.f x) (o.f y)

def Solution (E : V → V → Prop) (s : MapN V n) :=
  (∀ x, s (fun _ => x) = x) ∧ ∀ x y, (∀ i, E (x i) (y i)) → E (s x) (s y)

def compose (o : Op V) (a : Fin o.n → MapN V n) : MapN V n :=
  fun v => o.f (fun i => a i v)

def Sub (E : V → V → Prop) (S : MapN V n → Prop) :=
  ∀ o, Poly E o → ∀ a, (∀ i, S (a i)) → S (compose o a)

theorem allSub (E : V → V → Prop) : Sub (n := n) E (Solution E) := by
  intro o ho a ha
  constructor
  · intro x
    unfold compose
    rw [show (fun i => a i (fun _ => x)) = (fun _ => x) from funext fun i => (ha i).1 x,o.idem]
  · exact fun x y e => ho _ _ (fun i => (ha i).2 x y e)

/-- The coordinates are indexed by a finite list surjecting onto M². -/
structure Marks (D : Domain V M) (n : Nat) where
  pos : 0 < n
  idx : Fin n → M × M
  onto : ∀ p, ∃ i, idx i = p

namespace Marks
variable {D : Domain V M} (W : Marks D n) {E : V → V → Prop}

theorem exists_marks (D : Domain V M) (finite : Listed V) : ∃ n, Nonempty (Marks D n) := by
  have fin := finite.image D.q (fun m => by obtain ⟨v,_,e⟩ := D.onto m; exact ⟨v,e⟩)
  obtain ⟨xs,all⟩ := fin.prod fin
  exact ⟨xs.length,⟨⟨List.length_pos_of_mem (all (D.g.zero,D.g.zero)),xs.get,
    fun p => List.mem_iff_get.mp (all p)⟩⟩⟩

noncomputable def X (i : Fin n) := D.rep (W.idx i).1
noncomputable def Y (i : Fin n) := D.rep (W.idx i).2
noncomputable def Z (i : Fin n) := D.rep (D.g.add (W.idx i).1 (W.idx i).2)

noncomputable def label (s : MapN V n) := (D.q (s W.X),D.q (s W.Y))

theorem sum (d : D.Divisor (Poly E)) (s : MapN V n) (hs : Solution E s) :
    D.B (s W.X) ∧ D.B (s W.Y) ∧ D.B (s W.Z) ∧
      D.g.add (W.label s).1 (W.label s).2 = D.q (s W.Z) := by
  let o : Op V := ⟨n,W.pos,s,hs.1⟩
  apply (D.encode o).mp (d.linear o hs.2) W.X W.Y W.Z
  intro i
  exact ⟨D.inside _,D.inside _,D.inside _,by
    unfold X Y Z
    rw [D.section_eq,D.section_eq,D.section_eq]⟩

def Full (S : MapN V n → Prop) := ∀ p, ∃ s, S s ∧ W.label s = p

theorem projections (E : V → V → Prop) : W.Full (Solution E) := by
  intro p
  obtain ⟨i,e⟩ := W.onto p
  refine ⟨fun x => x i,⟨fun _ => rfl,fun _ _ h => h i⟩,?_⟩
  simp [label,X,Y,D.section_eq,e]

structure Lifted (E : V → V → Prop) (S : MapN V n → Prop) : Prop where
  solution : ∀ s, S s → Solution E s
  closed : Sub E S
  onto : W.Full S
  minimal : ∀ T, Sub E T → W.Full T → (∀ s, T s → S s) → ∀ s, S s → T s

theorem lift (E : V → V → Prop) (finite : Listed V) : ∃ S, W.Lifted E S := by
  let x := D.rep D.g.zero
  have fin := ((Listed.fin n).maps finite x).maps finite x
  obtain ⟨S,⟨closed,onto⟩,sub,minimal⟩ := fin.minimal (fun S => Sub E S ∧ W.Full S)
    (Solution E) ⟨allSub E,W.projections E⟩
  exact ⟨S,⟨sub,closed,onto,fun T h t => minimal T ⟨h,t⟩⟩⟩

end Marks

/-- From the named finite input to a minimal quotient domain and a
minimal lift in a power. The addition identity holds even for solutions
outside the selected subalgebra. -/
theorem minimalLift (external : FiniteDivisorTheorem V) (finite : Listed V)
    (E : V → V → Prop) (tay : ∃ o, Poly E o ∧ Taylor o) (failure : ¬ MeetSD (Poly E)) :
    ∃ (M : Type) (D : Domain V M) (n : Nat) (W : Marks D n) (S : MapN V n → Prop),
      D.Divisor (Poly E) ∧ D.Minimal (Poly E) ∧ W.Lifted E S ∧
      ∀ s, Solution E s → D.g.add (W.label s).1 (W.label s).2 = D.q (s W.Z) := by
  obtain ⟨xs,all⟩ := finite
  have fin : Listed V := ⟨xs,all⟩
  obtain ⟨M,D,d⟩ := fullDivisor external xs all (Poly E) tay failure
  obtain ⟨D',d',small,_,_⟩ := D.shrink _ fin d
  obtain ⟨n,⟨W⟩⟩ := Marks.exists_marks D' fin
  obtain ⟨S,hS⟩ := W.lift E fin
  exact ⟨M,D',n,W,S,d',small,hS,fun s hs => (W.sum d' s hs).2.2.2⟩

#print axioms Marks.sum
#print axioms minimalLift
end Triad.Affine
