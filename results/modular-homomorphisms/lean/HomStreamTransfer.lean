import HomStreamActions
import HomInverseWordProgram
import HomOracleCompose

open HomBoundedExpr HomHardness HomHardness.Stream HomArithmetic HomTransfer HomRelDigits HomCost HomExplicitSAT

namespace HomHardness.Stream
noncomputable section

/-- A literal machine consuming the emitted wire. The polynomial bounds both
wire length and actual machine fuel. No input-to-wire computation is asserted. -/
theorem polynomial_wire {I S : Type} [Fintype S] {b M : ℕ}
    (encode : I → Word) (answer : I → ℕ) (lookup : S → Fin (M+1)) (initial : S)
    (o : Word → Option ℕ) (values : Word → Val b)
    (stream : I → List (Action S Word b))
    (hp : ∃ c d : ℕ, ∀ x : I,
      (∀ q f, Action.ask q f ∈ stream x → o q = some (values q).val) ∧
      ((stream x).map (Action.cost List.length)).sum ≤ c*((encode x).length+1)^d ∧
      (lookup (Action.execute values initial (stream x))).val = answer x) :
    ∃ c d : ℕ, ∀ x : I,
      (actionWire (stream x)).length ≤ c*((encode x).length+1)^d ∧
      (actionMachine (b:=b) lookup initial).execute o
        (c*((encode x).length+1)^d) (actionWire (stream x)) = some (unary (answer x)) := by
  obtain ⟨c,d,h⟩ := hp
  let D := updateCount S+askCount S b+3
  let A := updateCount S+askCount S b+b+8
  let C := D*c + A*D*c + M+3
  refine ⟨C,d,fun x => ?_⟩
  obtain ⟨ho,hcost,hans⟩ := h x
  let xs := stream x
  let V := ((encode x).length+1)^d
  have hv : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hw := actionWire_length_le xs
  have hw' : (actionWire xs).length ≤ D*c*V := by
    exact hw.trans (by simpa [D,Nat.mul_assoc,V] using Nat.mul_le_mul_left D hcost)
  have ht : A*D*(xs.map (Action.cost List.length)).sum+M+3 ≤ C*V := by
    have hc : A*D*(xs.map (Action.cost List.length)).sum ≤ A*D*c*V := by
      simpa [Nat.mul_assoc,V] using Nat.mul_le_mul_left (A*D) hcost
    have hm : M+3 ≤ (M+3)*V := by simpa using Nat.mul_le_mul_left (M+3) hv
    calc
      _ ≤ A*D*c*V+(M+3)*V := by simpa only [Nat.add_assoc] using Nat.add_le_add hc hm
      _ ≤ D*c*V+(A*D*c*V+(M+3)*V) := Nat.le_add_left _ _
      _ = C*V := by dsimp only [C]; ring
  refine ⟨?_,?_⟩
  · calc
      _ ≤ D*c*V := hw'
      _ ≤ C*V := Nat.mul_le_mul_right V (by dsimp only [C]; omega)
  · have he := actionMachine_execute_work lookup initial o values xs ho
    rw [hans] at he
    change (actionMachine (b:=b) lookup initial).execute o
      (A*D*(xs.map (Action.cost List.length)).sum+M+3) (actionWire xs) = _ at he
    have hh := (actionMachine (b:=b) lookup initial).execute_mono o _
      (C*V-(A*D*(xs.map (Action.cost List.length)).sum+M+3)) _ _ he
    rw [Nat.add_sub_of_le ht] at hh
    exact hh
end
end HomHardness.Stream

namespace HomRelCode
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {m p : ℕ}

/-- The bounded decoder equals every actual answer on legal encoded inputs. -/
theorem boundedRead_reply (B : CountingProblem) (b : ℕ)
    (hg : GivesAnswers B (standardOracle B)) (hb : ∀ x, B.value x ≤ b)
    {w : Word} (hw : ∃ x : B.Input, B.encode x = w) :
    standardOracle B w = some (boundedRead B b w).val := by
  obtain ⟨x,rfl⟩ := hw
  have he := (hg _ _).mpr ⟨x,rfl,rfl⟩
  simp only [boundedRead, he, Option.getD_some, Nat.min_eq_left (hb x)]

/-- The specified emitted stream of the actual forward expression. -/
def forwardPhysicalStream (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (g : Input σ) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  (forwardWordExpr (b := max p (p^a)) (le_max_left _ _) (le_max_right _ _)
    (actualSurvivors (target bad) p a) symbols g).emit 3 0

def forwardPhysicalWire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (g : Input σ) : Word :=
  actionWire (forwardPhysicalStream hp a bad symbols g)

/-- The specified emitted stream of the actual inverse expression. -/
def inversePhysicalStream (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  (inverseWordExpr (b := max p (p^a)) hp (le_max_left _ _) (le_max_right _ _)
    bad symbols i g).emit (5*(actualSurvivors (target bad) p a).length+1) 0

def inversePhysicalWire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) : Word :=
  actionWire (inversePhysicalStream hp a bad symbols i g)

/-- Concrete fixed-host forward interpreter on the specified canonical wire. -/
theorem forward_physical_wire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    let L := actualSurvivors (target bad) p a
    let B := HomHardness.CommonInput.taggedFamily (survivorProblem L symbols p)
    let b := max p (p^a)
    ∃ c d : ℕ, ∀ g : Input σ,
      (forwardPhysicalWire hp a bad symbols g).length ≤ c*((g.encode symbols).length+1)^d ∧
      (actionMachine (b:=b) (fun s : Expr.Bank 3 b => s (Expr.reg 3 0))
        (fun _ => 0)).execute (standardOracle B)
        (c*((g.encode symbols).length+1)^d) (forwardPhysicalWire hp a bad symbols g) =
          some (unary ((plainProblem symbols bad (p^a)).value g)) := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let B := HomHardness.CommonInput.taggedFamily (survivorProblem L symbols p)
  let b := max p (p^a)
  have hg : GivesAnswers B (standardOracle B) := givesAnswers_of_injective B
    (HomHardness.CommonInput.taggedFamily_encode_injective _ fun _ =>
      prefix_injective (pins_prefix symbols hs))
  have hb (x : B.Input) : B.value x ≤ b :=
    (Nat.mod_lt _ hp.pos).le.trans (le_max_left _ _)
  apply polynomial_wire (fun g : Input σ => g.encode symbols)
    (fun g => (plainProblem symbols bad (p^a)).value g)
    (fun s : Expr.Bank 3 b => s (Expr.reg 3 0)) (fun _ => 0)
    (standardOracle B) (boundedRead B b) (forwardPhysicalStream hp a bad symbols)
  obtain ⟨c,d,h⟩ := encoded_bill_bound _ _ _ (forwardWords_bound L symbols hs hp.pos a)
  refine ⟨c,d,fun g => ⟨?_,?_,?Output⟩⟩
  · intro q f hf
    exact boundedRead_reply B b hg hb
      (forward_word_legal (le_max_left _ _) (le_max_right _ _) L symbols g 3 0 _ hf)
  · change (List.map (Action.cost List.length) ((forwardWordExpr (b:=b) (le_max_left _ _) (le_max_right _ _) L symbols g).emit 3 0)).sum ≤ _
    rw [Expr.emit_cost,forward_word_work]
    exact h g
  case Output =>
    let e := forwardWordExpr (b:=b) (le_max_left _ _) (le_max_right _ _) L symbols g
    have hx : 0+e.extra ≤ 3 := by simpa using forward_word_extra (le_max_left _ _) (le_max_right _ _) L symbols g
    change ((Action.execute (boundedRead B b) (fun _ => 0) (e.emit 3 0)) (Expr.reg 3 0)).val = _
    rw [(Expr.emit_correct (boundedRead B b) e 3 0 hx (fun _ => 0)).1]
    exact forward_word_correct hp (le_max_left _ _) (le_max_right _ _) bad symbols hs g

/-- Concrete fixed-host inverse interpreter on its specified canonical wire. -/
theorem inverse_physical_wire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    let L := actualSurvivors (target bad) p a
    let A := plainProblem symbols bad (p^a)
    let b := max p (p^a)
    ∀ i : Fin L.length, ∃ c d : ℕ,
      ∀ g : Pins σ (Nat.card L[i].Vertex),
      (inversePhysicalWire hp a bad symbols i g).length ≤ c*((g.encode symbols).length+1)^d ∧
      (actionMachine (b:=b)
        (fun s : Expr.Bank (5*L.length+1) b => s (Expr.reg (5*L.length+1) 0))
        (fun _ => 0)).execute (standardOracle A)
        (c*((g.encode symbols).length+1)^d) (inversePhysicalWire hp a bad symbols i g) =
          some (unary ((survivorProblem L symbols p i).value g)) := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let A := plainProblem symbols bad (p^a)
  let b := max p (p^a)
  have hg : GivesAnswers A (standardOracle A) := givesAnswers_of_injective A
    (prefix_injective (input_prefix symbols hs))
  have hb (x : A.Input) : A.value x ≤ b :=
    (Nat.mod_lt _ (pow_pos hp.pos a)).le.trans (le_max_right _ _)
  intro i
  apply polynomial_wire (fun g : Pins σ (Nat.card L[i].Vertex) => g.encode symbols)
    (fun g => (survivorProblem L symbols p i).value g)
    (fun s : Expr.Bank (5*L.length+1) b => s (Expr.reg (5*L.length+1) 0))
    (fun _ => 0) (standardOracle A) (boundedRead A b)
    (inversePhysicalStream hp a bad symbols i)
  obtain ⟨c,d,h⟩ := encoded_bill_bound _ _ _ (inverseWords_bound bad symbols hs hp i)
  refine ⟨c,d,fun g => ⟨?_,?_,?Output⟩⟩
  · intro q f hf
    exact boundedRead_reply A b hg hb
      (inverse_word_legal hp (le_max_left _ _) (le_max_right _ _) bad symbols i g _ _ _ hf)
  · change (List.map (Action.cost List.length) ((inverseWordExpr (b:=b) hp (le_max_left _ _) (le_max_right _ _) bad symbols i g).emit (5*L.length+1) 0)).sum ≤ _
    rw [Expr.emit_cost,inverse_word_work]
    exact h g
  case Output =>
    let e := inverseWordExpr (b:=b) hp (le_max_left _ _) (le_max_right _ _) bad symbols i g
    have he := inverse_word_extra hp (le_max_left _ _) (le_max_right _ _) bad symbols i g
    have hx : 0+e.extra ≤ 5*L.length+1 := by
      change e.extra ≤ 5*(L.length-i.val)+1 at he
      have hn := Nat.sub_le L.length i.val
      omega
    change ((Action.execute (boundedRead A b) (fun _ => 0) (e.emit (5*L.length+1) 0)) (Expr.reg (5*L.length+1) 0)).val = _
    rw [(Expr.emit_correct (boundedRead A b) e (5*L.length+1) 0 hx (fun _ => 0)).1]
    exact inverse_word_correct hp (le_max_left _ _) (le_max_right _ _) bad symbols hs i g
/-- On the actual canonical forward wire, the interpreter itself is linear. -/
theorem forward_physical_wire_linear (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (g : Input σ) :
    let L := actualSurvivors (target bad) p a
    let B := HomHardness.CommonInput.taggedFamily (survivorProblem L symbols p)
    let b := max p (p^a)
    let S := Expr.Bank 3 b
    (actionMachine (b:=b) (fun s : S => s (Expr.reg 3 0)) (fun _ => 0)).execute
      (standardOracle B) ((updateCount S+askCount S b+b+8)*
        (forwardPhysicalWire hp a bad symbols g).length+b+3)
      (forwardPhysicalWire hp a bad symbols g) =
        some (unary ((plainProblem symbols bad (p^a)).value g)) := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let B := HomHardness.CommonInput.taggedFamily (survivorProblem L symbols p)
  let b := max p (p^a)
  let e := forwardWordExpr (b:=b) (le_max_left _ _) (le_max_right _ _) L symbols g
  have hg : GivesAnswers B (standardOracle B) := givesAnswers_of_injective B
    (HomHardness.CommonInput.taggedFamily_encode_injective _ fun _ =>
      prefix_injective (pins_prefix symbols hs))
  have hb (x : B.Input) : B.value x ≤ b :=
    (Nat.mod_lt _ hp.pos).le.trans (le_max_left _ _)
  have hx : 0+e.extra ≤ 3 := by
    simpa using forward_word_extra (le_max_left _ _) (le_max_right _ _) L symbols g
  have he := emit_machine_execute e 3 0 hx (fun _ => 0) (standardOracle B) (boundedRead B b)
    (fun q f hf => boundedRead_reply B b hg hb
      (forward_word_legal (le_max_left _ _) (le_max_right _ _) L symbols g 3 0 _ hf))
  rw [show (e.eval (boundedRead B b)).val = _ from
    forward_word_correct hp (le_max_left _ _) (le_max_right _ _) bad symbols hs g] at he
  exact he

/-- The actual inverse wire also runs in linear physical time in its wire length. -/
theorem inverse_physical_wire_linear (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :
    let L := actualSurvivors (target bad) p a
    let A := plainProblem symbols bad (p^a)
    let b := max p (p^a)
    let S := Expr.Bank (5*L.length+1) b
    (actionMachine (b:=b) (fun s : S => s (Expr.reg (5*L.length+1) 0))
      (fun _ => 0)).execute (standardOracle A)
      ((updateCount S+askCount S b+b+8)*(inversePhysicalWire hp a bad symbols i g).length+b+3)
      (inversePhysicalWire hp a bad symbols i g) =
        some (unary ((survivorProblem L symbols p i).value g)) := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let A := plainProblem symbols bad (p^a)
  let b := max p (p^a)
  let e := inverseWordExpr (b:=b) hp (le_max_left _ _) (le_max_right _ _) bad symbols i g
  have hg : GivesAnswers A (standardOracle A) := givesAnswers_of_injective A
    (prefix_injective (input_prefix symbols hs))
  have hb (x : A.Input) : A.value x ≤ b :=
    (Nat.mod_lt _ (pow_pos hp.pos a)).le.trans (le_max_right _ _)
  have he := inverse_word_extra hp (le_max_left _ _) (le_max_right _ _) bad symbols i g
  have hx : 0+e.extra ≤ 5*L.length+1 := by
    change e.extra ≤ 5*(L.length-i.val)+1 at he
    have hn := Nat.sub_le L.length i.val
    omega
  have hr := emit_machine_execute e (5*L.length+1) 0 hx (fun _ => 0)
    (standardOracle A) (boundedRead A b)
    (fun q f hf => boundedRead_reply A b hg hb
      (inverse_word_legal hp (le_max_left _ _) (le_max_right _ _) bad symbols i g _ _ _ hf))
  rw [show (e.eval (boundedRead A b)).val = _ from
    inverse_word_correct hp (le_max_left _ _) (le_max_right _ _) bad symbols hs i g] at hr
  exact hr

end
end HomRelCode

#print axioms HomHardness.Stream.polynomial_wire
#print axioms HomRelCode.boundedRead_reply
#print axioms HomRelCode.forward_physical_wire
#print axioms HomRelCode.inverse_physical_wire

namespace HomHardness

/-- Reuse the existing word-preprocessor predicate and literal oracle inlining.
An intermediate Input type may itself be a subtype carrying the validity witness.
Only the intermediate and downstream oracle answer bounds are required. -/
theorem polyTuringLe_preprocess (A I B : CountingProblem)
    (hi : Function.Injective I.encode) (f : A.Input → I.Input)
    (hv : ∀ x, I.value (f x) = A.value x)
    (hm : PolyWordMap A.encode I.encode f) (hIB : PolyTuringLe I B)
    (b b' : ℕ) (hb : ∀ y, I.value y ≤ b) (hb' : ∀ z, B.value z ≤ b') :
    PolyTuringLe A B :=
  PolyTuringLe.trans_bounded A I B
    (polyTuringLe_of_polyWordMap A I hi f hv hm) hIB b b' hb hb'

end HomHardness

#print axioms HomRelCode.forward_physical_wire_linear
#print axioms HomRelCode.inverse_physical_wire_linear
#print axioms HomHardness.polyTuringLe_preprocess
