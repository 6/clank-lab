import HomStreamTransfer

open HomBoundedExpr HomHardness HomHardness.Stream HomArithmetic HomTransfer HomRelDigits
  HomCost HomExplicitSAT

namespace HomHardness
noncomputable section

/-- Valid intermediate wire codes carry their source witness. Encoding is the
word itself; choice is used only to define its extensional counting value. -/
def wireProblem (A : CountingProblem) (wire : A.Input → Word) : CountingProblem :=
  ⟨{w : Word // ∃ x : A.Input, wire x = w}, Subtype.val,
    fun w => A.value (Classical.choose w.property)⟩

/-- Any polynomial literal interpreter can follow a polynomial word map to its
specified wire, even when different source inputs have the same wire. -/
theorem polyTuringLe_of_physical_wire (A B : CountingProblem)
    (wire : A.Input → Word) (P : Machine) (c d : ℕ)
    (hB : GivesAnswers B (standardOracle B))
    (a b : ℕ) (hA : ∀ x, A.value x ≤ a) (hb : ∀ y, B.value y ≤ b)
    (hP : ∀ x, P.execute (standardOracle B) (c*(1+(wire x).length)^d)
      (wire x) = some (unary (A.value x)))
    (hm : PolyWordMap A.encode (fun w : Word => w) wire) : PolyTuringLe A B := by
  have hs (x y : A.Input) (he : wire x = wire y) : A.value x = A.value y := by
    have hx := hP x
    have hy := hP y
    rw [he] at hx
    have hu := congrArg List.length (Option.some.inj (hx.symm.trans hy))
    simpa only [unary,List.length_append,List.length_replicate,List.length_singleton,
      Nat.add_right_cancel_iff] using hu
  let I := wireProblem A wire
  let f : A.Input → I.Input := fun x => ⟨wire x, x, rfl⟩
  have hi : Function.Injective I.encode := fun x y h => Subtype.ext h
  have hv : ∀ x, I.value (f x) = A.value x := by
    intro x
    exact hs _ x (Classical.choose_spec (f x).property)
  have hI : PolyTuringLe I B := by
    refine ⟨hB,P,c,d,?_⟩
    intro w
    have hx := hP (Classical.choose w.property)
    have he := Classical.choose_spec w.property
    change P.execute (standardOracle B) (c*(1+w.val.length)^d) w.val = _
    rw [he] at hx
    exact hx
  exact polyTuringLe_preprocess A I B hi f hv hm hI a b
    (fun y => hA (Classical.choose y.property)) hb

/-- The common case needed by the stream compiler: literal linear interpreter,
polynomial literal preprocessor, and no assumption of injective source wires. -/
theorem polyTuringLe_of_linear_wire (A B : CountingProblem)
    (wire : A.Input → Word) (P : Machine) (K R : ℕ)
    (hB : GivesAnswers B (standardOracle B))
    (a b : ℕ) (hA : ∀ x, A.value x ≤ a) (hb : ∀ y, B.value y ≤ b)
    (hP : ∀ x, P.execute (standardOracle B) (K*(wire x).length+R)
      (wire x) = some (unary (A.value x)))
    (hm : PolyWordMap A.encode (fun w : Word => w) wire) : PolyTuringLe A B := by
  apply polyTuringLe_of_physical_wire A B wire P (K+R) 1 hB a b hA hb _ hm
  intro x
  have he : K*(wire x).length+R ≤ (K+R)*(1+(wire x).length)^1 := by
    simp only [pow_one]
    nlinarith
  have hh := P.execute_mono (standardOracle B) _
    ((K+R)*(1+(wire x).length)^1-(K*(wire x).length+R)) _ _ (hP x)
  simpa only [Nat.add_sub_of_le he] using hh
end
end HomHardness

namespace HomRelCode
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {m p : ℕ}

/-- The forward literal reduction is now conditional only on physical production
of its exact named wire, using the existing PolyWordMap predicate. -/
theorem forward_polyTuringLe_of_wire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (hm : PolyWordMap (fun g : Input σ => g.encode symbols) (fun w : Word => w)
      (forwardPhysicalWire hp a bad symbols)) :
    PolyTuringLe (plainProblem symbols bad (p^a))
      (HomHardness.CommonInput.taggedFamily
        (survivorProblem (actualSurvivors (target bad) p a) symbols p)) := by
  let L := actualSurvivors (target bad) p a
  let B := HomHardness.CommonInput.taggedFamily (survivorProblem L symbols p)
  let b := max p (p^a)
  let S := Expr.Bank 3 b
  let P := actionMachine (b:=b) (fun s : S => s (Expr.reg 3 0)) (fun _ => 0)
  apply polyTuringLe_of_linear_wire (plainProblem symbols bad (p^a)) B
    (forwardPhysicalWire hp a bad symbols) P (updateCount S+askCount S b+b+8) (b+3)
    (givesAnswers_of_injective B (HomHardness.CommonInput.taggedFamily_encode_injective _
      fun _ => prefix_injective (pins_prefix symbols hs))) (p^a) p
    (fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le)
    (fun _ => (Nat.mod_lt _ hp.pos).le) _ hm
  intro g
  exact forward_physical_wire_linear hp a bad symbols hs g

/-- The inverse literal reduction likewise needs only its specified physical
wire preprocessor. The empty survivor family gives no inverse index. -/
theorem inverse_polyTuringLe_of_wire (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (hm : PolyWordMap
      (fun g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex) => g.encode symbols)
      (fun w : Word => w) (inversePhysicalWire hp a bad symbols i)) :
    PolyTuringLe (survivorProblem (actualSurvivors (target bad) p a) symbols p i)
      (plainProblem symbols bad (p^a)) := by
  let L := actualSurvivors (target bad) p a
  let A := plainProblem symbols bad (p^a)
  let b := max p (p^a)
  let S := Expr.Bank (5*L.length+1) b
  let P := actionMachine (b:=b) (fun s : S => s (Expr.reg (5*L.length+1) 0)) (fun _ => 0)
  apply polyTuringLe_of_linear_wire (survivorProblem L symbols p i) A
    (inversePhysicalWire hp a bad symbols i) P (updateCount S+askCount S b+b+8) (b+3)
    (givesAnswers_of_injective A (prefix_injective (input_prefix symbols hs))) p (p^a)
    (fun _ => (Nat.mod_lt _ hp.pos).le)
    (fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le) _ hm
  intro g
  exact inverse_physical_wire_linear hp a bad symbols hs i g
end
end HomRelCode

#print axioms HomHardness.polyTuringLe_of_physical_wire
#print axioms HomHardness.polyTuringLe_of_linear_wire
#print axioms HomRelCode.forward_polyTuringLe_of_wire
#print axioms HomRelCode.inverse_polyTuringLe_of_wire
