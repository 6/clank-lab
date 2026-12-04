import HomQuerySpecializations

open HomDigits HomRelDigits HomQueryTables HomTransfer
open scoped BigOperators

namespace HomGuessList

abbrev Triple (n h : ℕ) := Fin n × Fin h × Fin h

def candidates (n h : ℕ) : List (Triple n h) :=
  (List.finRange n) ×ˢ ((List.finRange h) ×ˢ (List.finRange h))
def legal (n h : ℕ) : List (Triple n h) :=
  (candidates n h).filter fun x => x.2.1 < x.2.2

def makeGuess {n h : ℕ} (x : {x // x ∈ legal n h}) : DifferenceGuess (Fin h) n :=
  ⟨x.val.1,x.val.2.1,x.val.2.2,by
    have hh := (List.mem_filter.mp x.property).2
    simpa using hh⟩

def guesses (n h : ℕ) : List (DifferenceGuess (Fin h) n) :=
  (legal n h).attach.map makeGuess

@[simp] theorem mem_candidates {n h : ℕ} (x : Triple n h) : x ∈ candidates n h := by
  rcases x with ⟨x,y,z⟩
  simp [candidates,List.mem_product]

@[simp] theorem mem_guesses {n h : ℕ} (g : DifferenceGuess (Fin h) n) :
    g ∈ guesses n h := by
  apply List.mem_map.mpr
  refine ⟨⟨(g.coordinate,g.low,g.high),?_⟩,List.mem_attach _ _,?_⟩
  · simp [legal,g.ordered]
  · cases g
    rfl

theorem guesses_nodup (n h : ℕ) : (guesses n h).Nodup := by
  apply List.Nodup.map
  · intro a b he
    apply Subtype.ext
    have hc := congrArg DifferenceGuess.coordinate he
    have hl := congrArg DifferenceGuess.low he
    have hh := congrArg DifferenceGuess.high he
    exact Prod.ext hc (Prod.ext hl hh)
  · apply List.nodup_attach.mpr
    exact ((List.nodup_finRange n).product
      ((List.nodup_finRange h).product (List.nodup_finRange h))).filter _

theorem guesses_length_le (n h : ℕ) : (guesses n h).length ≤ n*h^2 := by
  simp only [guesses,List.length_map,List.length_attach]
  exact (List.length_filter_le _ _).trans (by simp [candidates,pow_two,List.length_product])

/-- Recursive bounded cartesian product of adjacent first-difference witnesses. -/
def families (n h : ℕ) : (b : ℕ) → List (Fin b → DifferenceGuess (Fin h) n)
  | 0 => [Fin.elim0]
  | b+1 => (guesses n h).flatMap fun g => (families n h b).map (Fin.cons g)

@[simp] theorem mem_families {n h : ℕ} (b : ℕ) (f : Fin b → DifferenceGuess (Fin h) n) :
    f ∈ families n h b := by
  induction b with
  | zero => simp [families,Subsingleton.elim f Fin.elim0]
  | succ b ih =>
    apply List.mem_flatMap.mpr
    exact ⟨f 0,mem_guesses _,List.mem_map.mpr ⟨Fin.tail f,ih _,Fin.cons_self_tail f⟩⟩

theorem families_nodup (n h b : ℕ) : (families n h b).Nodup := by
  induction b with
  | zero => simp [families]
  | succ b ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro g _
      apply ih.map
      intro f k he
      funext i
      exact congrFun he i.succ
    · apply (guesses_nodup n h).imp
      intro a c hne f hf hk
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨k,_,he⟩ := List.mem_map.mp hk
      exact hne (congrFun he 0).symm

theorem families_length (n h b : ℕ) :
    (families n h b).length=(guesses n h).length^b := by
  induction b with
  | zero => simp [families]
  | succ b ih => simp [families,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

theorem families_length_le (n h b : ℕ) :
    (families n h b).length ≤ (n*h^2)^b := by
  rw [families_length]
  exact Nat.pow_le_pow_left (guesses_length_le n h) b

/-- Exact correspondence to the original Fintype sum, without enumerating maps of vertices. -/
theorem families_sum {M : Type} [AddCommMonoid M] (n h b : ℕ)
    (f : (Fin b → DifferenceGuess (Fin h) n) → M) :
    ((families n h b).map f).sum=∑ g,f g := by
  classical
  rw [← List.sum_toFinset f (families_nodup n h b)]
  congr 1
  ext g
  simp

/-- Number of constructor nodes visited by recursive family enumeration, counting the root. -/
def branchWork (n h : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => 1+(guesses n h).length*branchWork n h b

theorem branchWork_bound (n h b : ℕ) :
    branchWork n h b ≤ (b+1)*(n*h^2+1)^b := by
  induction b with
  | zero => simp [branchWork]
  | succ b ih =>
    have hk := guesses_length_le n h
    have hp : 1 ≤ (n*h^2+1)^b := Nat.one_le_pow b _ (by omega)
    simp only [branchWork,pow_succ]
    calc
      1+(guesses n h).length*branchWork n h b ≤
          1+(n*h^2)*((b+1)*(n*h^2+1)^b) := Nat.add_le_add_left (Nat.mul_le_mul hk ih) 1
      _ ≤ (b+1+1)*((n*h^2+1)^b*(n*h^2+1)) := by nlinarith


local instance (h : ℕ) : DecidableEq (Fin h) := fun a b => LinearOrder.toDecidableEq a b

/-- Materialized least-label query tables; no arbitrary finite-type enumeration. -/
structure ConcreteQuery (σ : Signature) (h : ℕ) where
  labels : ℕ
  edges : List (Edge labels)
  rows : (r : σ.Symbol) → List (Vector (Representative edges) (σ.arity r))
  pins : List (Representative edges × Fin h)

/-- Conflicting input or witness pins yield no oracle call. -/
def concreteDigit {σ : Signature} {n h b : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (g : Fin b → DifferenceGuess (Fin h) n) :
    Option (ConcreteQuery σ h) :=
  (quotientPins (digitEdges g) (digitInputPins pins g)).map fun out =>
    ⟨(b+1)*n,digitEdges g,quotientRows (digitEdges g) (digitInputRows rows),out⟩

def digitQueries {σ : Signature} {n h : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (b : ℕ) : List (Option (ConcreteQuery σ h)) :=
  (families n h b).map (concreteDigit rows pins)

def call {σ : Signature} {h : ℕ} (p : ℕ) (oracle : ConcreteQuery σ h → ℕ) :
    Option (ConcreteQuery σ h) → ℕ
  | none => 0
  | some q => oracle q % p

def digitValue {σ : Signature} {n h : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (b p : ℕ) (oracle : ConcreteQuery σ h → ℕ) : ℕ :=
  (((digitQueries rows pins b).map (call p oracle)).sum) % p

theorem concreteDigit_none {σ : Signature} {n h b : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (g : Fin b → DifferenceGuess (Fin h) n) :
    concreteDigit rows pins g=none ↔ ¬PinConsistent (queryPins pin g) := by
  simpa only [concreteDigit,Option.map_eq_none_iff] using digitQuery_none pins pin hs g

/-- No quotient query is silently deleted: rejected queries stay zero entries. -/
theorem digitQueries_length {σ : Signature} {n h : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (b : ℕ) :
    (digitQueries rows pins b).length=(guesses n h).length^b := by
  simp [digitQueries,families_length]

theorem digitValue_eq_sum {σ : Signature} {n h : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (b p : ℕ) (oracle : ConcreteQuery σ h → ℕ) :
    digitValue rows pins b p oracle=
      (∑ g : Fin b → DifferenceGuess (Fin h) n,call p oracle (concreteDigit rows pins g)) % p := by
  unfold digitValue digitQueries
  rw [List.map_map]
  rw [families_sum]
  congr 1
  apply Finset.sum_congr
  · ext g; simp
  · intro g _; rfl

/-- A pointwise correspondence to an abstract digit leaf lifts to the complete digit sum. -/
theorem digitValue_refine {σ : Signature} {n h : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (b p : ℕ) (oracle : ConcreteQuery σ h → ℕ)
    (abstractLeaf : (Fin b → DifferenceGuess (Fin h) n) → ℕ)
    (he : ∀ g,call p oracle (concreteDigit rows pins g)=abstractLeaf g) :
    digitValue rows pins b p oracle=(∑ g,abstractLeaf g) % p := by
  rw [digitValue_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  exact fun g _ => he g


/-- Contradictory source pins remain zero even without a functional-pin specification. -/
theorem concreteDigit_conflict {σ : Signature} {n h b : ℕ} (rows : Rows σ n)
    (pins : Pins n (Fin h)) (g : Fin b → DifferenceGuess (Fin h) n)
    (x : Fin n) (a c : Fin h) (ha : pinRel pins x a) (hc : pinRel pins x c)
    (hne : a ≠ c) : concreteDigit rows pins g=none := by
  unfold concreteDigit
  rw [Option.map_eq_none_iff,quotientPins_none]
  intro hconsistent
  have raw : ∀ v,pinRel pins x v →
      pinRel (digitInputPins pins g) (digitEncode (0,x)) v := by
    intro v hv
    simp only [pinRel,digitInputPins,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left]
    exact Or.inl (Or.inl ⟨0,(x,v),hv,rfl⟩)
  have mapped : ∀ v,pinRel pins x v →
      typedPinRel ((digitInputPins pins g).map (fun p =>
        (repMap (digitEdges g) p.1,p.2)))
        (repMap (digitEdges g) (digitEncode (0,x))) v := by
    intro v hv
    exact List.mem_map.mpr ⟨(digitEncode (0,x),v),raw v hv,rfl⟩
  exact hne (hconsistent _ a c (mapped a ha) (mapped c hc))

end HomGuessList
