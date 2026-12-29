import Std

/-! The finite-signature step of the triad argument. Work uniformly in
the choice of the quotient carrier, without enumerating groups. The graph
of addition pulled back to the domain is just one ternary relation. -/

namespace Triad.Affine

variable {V M : Type}

/-- An operation of positive arity with the diagonal identity. -/
structure Op (V : Type) where
  n : Nat
  pos : 0 < n
  f : (Fin n → V) → V
  idem : ∀ x, f (fun _ => x) = x

abbrev Rel (V : Type) := V × V × V → Prop

def Preserves (o : Op V) (R : Rel V) :=
  ∀ a b c, (∀ i, R (a i, b i, c i)) → R (o.f a, o.f b, o.f c)

structure Group (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  right : ∀ x, add x zero = x
  inv : ∀ x, add x (neg x) = zero

structure Domain (V M : Type) where
  g : Group M
  B : V → Prop
  q : V → M
  onto : ∀ m, ∃ x, B x ∧ q x = m

namespace Domain
variable (D : Domain V M)

def graph : Rel V := fun (x,y,z) =>
  D.B x ∧ D.B y ∧ D.B z ∧ D.g.add (D.q x) (D.q y) = D.q z

/-- Concrete requirements on the operation induced on classes. -/
structure Action (o : Op V) where
  f : (Fin o.n → M) → M
  closed : ∀ a, (∀ i, D.B (a i)) → D.B (o.f a)
  descends : ∀ a, (∀ i, D.B (a i)) → D.q (o.f a) = f (fun i => D.q (a i))
  additive : ∀ x y, f (fun i => D.g.add (x i) (y i)) = D.g.add (f x) (f y)

def Linear (o : Op V) := Nonempty (D.Action o)
end Domain

def Selected (A : Op V → Prop) (l : List (Op V)) :=
  ∀ o ∈ l, A o

def Reflects (A : Op V → Prop) (l : List (Op V)) :=
  ∀ R : Rel V, (∀ o ∈ l, Preserves o R) → ∀ o, A o → Preserves o R

structure Inputs (V : Type) : Prop where
  witnesses : ∀ xs : List V, (∀ x, x ∈ xs) → ∀ A : Op V → Prop,
    ∃ l, Selected A l ∧ Reflects A l
  encode : ∀ {M : Type} (D : Domain V M) (o : Op V), D.Linear o ↔ Preserves o D.graph

/-- Any prescribed finite seed, for instance a Taylor operation, can
be retained. A single finite list works for all possible quotient maps. -/
def Claim (V : Type) := ∀ xs : List V, (∀ x, x ∈ xs) →
  ∀ (A : Op V → Prop) (seed : List (Op V)), Selected A seed →
    ∃ l, Selected A l ∧ (∀ o ∈ seed, o ∈ l) ∧
      ∀ {M : Type} (D : Domain V M), (∀ o ∈ l, D.Linear o) → ∀ o, A o → D.Linear o

theorem main_of_inputs (I : Inputs V) : Claim V := by
  intro xs finite A seed good
  obtain ⟨w,ok,reflect⟩ := I.witnesses xs finite A
  refine ⟨seed ++ w,?_,fun o h => List.mem_append.mpr (.inl h),?_⟩
  · intro o ho
    exact (List.mem_append.mp ho).elim (good o) (ok o)
  · intro M D linear o ho
    exact (I.encode D o).mpr (reflect D.graph
      (fun p hp => (I.encode D p).mp (linear p (List.mem_append.mpr (.inr hp)))) o ho)

#print axioms main_of_inputs

private def patterns {X : Type} : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: xs =>
    let rest := patterns xs
    rest ++ rest.map (fun P y => y = x ∨ P y)

private theorem complete {X : Type} (xs : List X) (P : X → Prop) (sub : ∀ y, P y → y ∈ xs) :
    P ∈ patterns xs := by
  classical
  induction xs generalizing P with
  | nil =>
    have e : P = fun _ => False := funext fun y => propext ⟨fun h => by
      have := sub y h; simp at this, False.elim⟩
    simp [patterns,e]
  | cons x xs ih =>
    rw [patterns,List.mem_append]
    by_cases hx : P x
    · right
      let Q := fun y => P y ∧ y ≠ x
      have m : Q ∈ patterns xs := ih Q fun y hy =>
        (List.mem_cons.mp (sub y hy.1)).resolve_left hy.2
      refine List.mem_map.mpr ⟨Q,m,funext fun y => propext ?_⟩
      exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) And.left,
        fun h => if e : y = x then .inl e else .inr ⟨h,e⟩⟩
    · exact .inl (ih P fun y hy =>
        (List.mem_cons.mp (sub y hy)).resolve_left (fun e => hx (e ▸ hy)))

private theorem selectFor (A : Op V → Prop) (rs : List (Rel V)) :
    ∃ l, Selected A l ∧ ∀ R ∈ rs, (∀ o ∈ l, Preserves o R) → ∀ o, A o → Preserves o R := by
  induction rs with
  | nil => exact ⟨[],by simp [Selected],by simp⟩
  | cons R rs ih =>
    obtain ⟨l,ok,all⟩ := ih
    by_cases bad : ∃ o, A o ∧ ¬Preserves o R
    · obtain ⟨p,hp,fail⟩ := bad
      refine ⟨p::l,?_,?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl|h
        · exact hp
        · exact ok o h
      · intro T h hit
        rcases List.mem_cons.mp h with rfl|h
        · exact (fail (hit p (by simp))).elim
        · exact all T h fun o ho => hit o (List.mem_cons.mpr (.inr ho))
    · refine ⟨l,ok,?_⟩
      intro T h hit o ho
      rcases List.mem_cons.mp h with rfl|h
      · exact Classical.byContradiction fun e => bad ⟨o,ho,e⟩
      · exact all T h hit o ho

theorem witnesses (xs : List V) (finite : ∀ x, x ∈ xs) (A : Op V → Prop) :
    ∃ l, Selected A l ∧ Reflects A l := by
  let triples := xs.flatMap fun x => xs.flatMap fun y => xs.map fun z => (x,y,z)
  have full (a : V × V × V) : a ∈ triples :=
    List.mem_flatMap.mpr ⟨a.1,finite _,List.mem_flatMap.mpr
      ⟨a.2.1,finite _,List.mem_map.mpr ⟨a.2.2,finite _,rfl⟩⟩⟩
  obtain ⟨l,ok,all⟩ := selectFor A (patterns triples)
  exact ⟨l,ok,fun R => all R (complete triples R (fun t _ => full t))⟩

namespace Domain
variable (D : Domain V M)

noncomputable def rep (m : M) := Classical.choose (D.onto m)
theorem inside (m : M) : D.B (D.rep m) := (Classical.choose_spec (D.onto m)).1
theorem section_eq (m : M) : D.q (D.rep m) = m := (Classical.choose_spec (D.onto m)).2

/-- Adding a fixed zero representative to one tuple can give *any* tuple
in the same classes. Idempotence ensures the zero representative stays put. -/
theorem encode (o : Op V) : D.Linear o ↔ Preserves o D.graph := by
  constructor
  · rintro ⟨F⟩ a b c h
    have ha := fun i => (h i).1
    have hb := fun i => (h i).2.1
    have hc := fun i => (h i).2.2.1
    refine ⟨F.closed _ ha,F.closed _ hb,F.closed _ hc,?_⟩
    rw [F.descends _ ha,F.descends _ hb,F.descends _ hc,← F.additive]
    exact congrArg F.f (funext fun i => (h i).2.2.2)
  · intro keep
    let f := fun a : Fin o.n → M => D.q (o.f (fun i => D.rep (a i)))
    have move (a : Fin o.n → V) (ha : ∀ i, D.B (a i)) :
        D.B (o.f a) ∧ D.q (o.f a) = f (fun i => D.q (a i)) := by
      have e := keep a (fun _ => D.rep D.g.zero) (fun i => D.rep (D.q (a i)))
        (fun i => ⟨ha i,D.inside _,D.inside _,by rw [D.section_eq,D.section_eq,D.g.right]⟩)
      have eq := e.2.2.2
      rw [o.idem,D.section_eq,D.g.right] at eq
      exact ⟨e.1,eq⟩
    refine ⟨⟨f,fun a ha => (move a ha).1,fun a ha => (move a ha).2,?_⟩⟩
    intro a b
    exact (keep (fun i => D.rep (a i)) (fun i => D.rep (b i))
      (fun i => D.rep (D.g.add (a i) (b i))) (fun i =>
        ⟨D.inside _,D.inside _,D.inside _,by rw [D.section_eq,D.section_eq,D.section_eq]⟩)).2.2.2.symm

end Domain

theorem finiteSignature : Claim V := main_of_inputs ⟨witnesses, fun D => D.encode⟩

#print axioms finiteSignature

/-! Restricting the signature retains a failure of meet semidistributivity.
A model of the generated variety is given by satisfaction of all identities
of the original algebra. Use the same carrier and interpretation after
restriction, ignoring the operations outside the specified signature. -/

inductive Term (V X : Type) where
  | var (x : X)
  | app (o : Op V) (args : Fin o.n → Term V X)

abbrev Algebra (V B : Type) := (o : Op V) → (Fin o.n → B) → B

variable {X B : Type}

def Term.eval (F : Algebra V B) (a : X → B) : Term V X → B
  | .var x => a x
  | .app o args => F o (fun i => (args i).eval F a)

def Term.uses (A : Op V → Prop) : Term V X → Prop
  | .var _ => True
  | .app o args => A o ∧ ∀ i, (args i).uses A

theorem Term.mono {A C : Op V → Prop} (sub : ∀ o, C o → A o) (t : Term V X) :
    t.uses C → t.uses A := by
  induction t with
  | var => exact id
  | app o args ih =>
    intro h
    exact ⟨sub o h.1, fun i => ih i (h.2 i)⟩

def Model (A : Op V → Prop) (F : Algebra V B) :=
  ∀ (n : Nat) (s t : Term V (Fin n)), s.uses A → t.uses A →
    (∀ a, s.eval (fun o => o.f) a = t.eval (fun o => o.f) a) →
    ∀ b, s.eval F b = t.eval F b

def Cong (A : Op V → Prop) (F : Algebra V B) (R : B → B → Prop) :=
  Equivalence R ∧ ∀ o, A o → ∀ x y, (∀ i, R (x i) (y i)) → R (F o x) (F o y)

/-- Finite chains in the two congruences, the underlying equivalence
of their join. -/
inductive Join (R S : B → B → Prop) (x : B) : B → Prop
  | refl : Join R S x x
  | more {y z} : Join R S x y → (R y z ∨ S y z) → Join R S x z

def MeetSD (A : Op V → Prop) :=
  ∀ {B : Type} (F : Algebra V B), Model A F → ∀ R S T, Cong A F R → Cong A F S → Cong A F T →
    (∀ x y, R x y → (S x y ↔ T x y)) → ∀ x y, R x y → Join S T x y → S x y

theorem expandSD {A C : Op V → Prop} (sub : ∀ o, C o → A o) (sd : MeetSD C) : MeetSD A := by
  intro B F model R S T r s t
  have down (D) (c : Cong A F D) : Cong C F D :=
    ⟨c.1,fun o ho => c.2 o (sub o ho)⟩
  have m : Model C F := fun n u v hu hv => model n u v (u.mono sub hu) (v.mono sub hv)
  exact sd F m R S T (down R r) (down S s) (down T t)

def Taylor (o : Op V) := ∀ j : Fin o.n, ∃ a b : Fin o.n → Bool, a j ≠ b j ∧
    ∀ x y : V, o.f (fun i => if a i then x else y) = o.f (fun i => if b i then x else y)

namespace Domain

variable (D : Domain V M)

/-- Stability of a subset of the quotient, written using representatives. -/
def Stable (A : Op V → Prop) (U : M → Prop) :=
  ∀ o, A o → ∀ a, (∀ i, D.B (a i) ∧ U (D.q (a i))) → U (D.q (o.f a))

structure Divisor (A : Op V → Prop) : Prop where
  nontrivial : ∃ x : M, x ≠ D.g.zero
  linear : ∀ o, A o → D.Linear o
  small : ∀ U, D.Stable A U → U D.g.zero → (∃ x, U x ∧ x ≠ D.g.zero) → ∀ x, U x
  malcev : ∃ t : Term V (Fin 3), t.uses A ∧ ∀ a, (∀ i, D.B (a i)) →
    D.q (t.eval (fun o => o.f) a) = D.g.add (D.g.add (D.q (a 0)) (D.g.neg (D.q (a 1)))) (D.q (a 2))

theorem Divisor.expand {D : Domain V M} {A C : Op V → Prop} (d : D.Divisor C)
    (sub : ∀ o, C o → A o) (all : ∀ o, A o → D.Linear o) : D.Divisor A where
  nontrivial := d.nontrivial
  linear := all
  small U hu := d.small U (fun o ho => hu o (sub o ho))
  malcev := by
    obtain ⟨t,ht,e⟩ := d.malcev
    exact ⟨t,t.mono sub ht,e⟩
end Domain

/-- External finite-algebra input. This packages several type-theoretic
implications. It is an explicit hypothesis, not an axiom of this file. -/
def FiniteDivisorTheorem (V : Type) :=
  ∀ xs : List V, (∀ x, x ∈ xs) → ∀ l : List (Op V), (∃ o ∈ l, Taylor o) →
    ¬MeetSD (fun o => o ∈ l) → ∃ (M : Type) (D : Domain V M), D.Divisor (fun o => o ∈ l)

/-- No finite-signature restriction on A. For the intended application
A is the set of all idempotent polymorphisms of a fixed digraph. -/
theorem fullDivisor (external : FiniteDivisorTheorem V) (xs : List V) (finite : ∀ x, x ∈ xs)
    (A : Op V → Prop) (tay : ∃ o, A o ∧ Taylor o) (failure : ¬MeetSD A) :
    ∃ (M : Type) (D : Domain V M), D.Divisor A := by
  obtain ⟨t,ht,tay⟩ := tay
  obtain ⟨l,ok,seed,all⟩ := finiteSignature xs finite A [t] (by
    intro o ho
    have : o = t := by simpa using ho
    exact this.symm ▸ ht)
  have sub : ∀ o, (fun p => p ∈ l) o → A o := ok
  obtain ⟨M,D,d⟩ := external xs finite l ⟨t,seed t (by simp),tay⟩
    (fun sd => failure (expandSD sub sd))
  exact ⟨M,D,d.expand sub (all D d.linear)⟩

#print axioms expandSD
#print axioms fullDivisor
end Triad.Affine
