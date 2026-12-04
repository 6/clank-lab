import HomSATJointCode

namespace HomHardness.SATJoint
open HomTransfer HomExplicitSAT TemplateMachine RelationTableMachine
variable {σ : Signature.{0}} {n m : ℕ}

theorem relations_count (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) :
    (relClauses symbols rows bad).length=tablesCount (natBad bad) (natRows rows) symbols := by
  induction symbols with
  | nil => simp [relClauses,tablesCount]
  | cons r rs ih =>
    simp only [relClauses,List.flatMap_cons,List.length_append] at *
    simp [tablesCount,natBad,natRows,tableCNF,ih]

theorem joint_encode (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) (pr : Fin n → Option (Fin m)) :
    (compileJoint symbols rows bad pr).encode =
      unary (n*m)++unary (programCount n (natTemplate (oneHot m)) (natBad bad)
        (natRows rows) symbols (natPins pr))++programBody m n (natTemplate (oneHot m))
        (natBad bad) (natRows rows) symbols (natPins pr) := by
  have hl : (blockCNF n m (oneHot m)).clauses.length=n*(oneHot m).length := by simp [blockCNF]
  let positive : List (List (Fin (n*m) × Bool)) := (blockCNF n m (oneHot m)).clauses
  change unary (n*m)++unary ((positive++relClauses symbols rows bad++pinClauses pr).length)++
    bodyEncode (positive++relClauses symbols rows bad++pinClauses pr)=_
  change positive.length=n*(oneHot m).length at hl
  rw [List.length_append,List.length_append,hl,relations_count,pins_count,
    bodyEncode_append,bodyEncode_append]
  change _++_++(bodyEncode (blockCNF n m (oneHot m)).clauses++_++_)=_
  rw [block_body,relations_body,pins_body]
  simp only [programCount,programBody,natTemplate_length]

theorem standard_tables (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n)) :
    tablesWord (natRows rows) symbols=HomRelCode.codeRows symbols rows := by
  unfold tablesWord HomRelCode.codeRows
  apply congrArg (List.flatMap · symbols)
  funext r
  simp [natRows,HomRelCode.tableCode,rowsWord_standard]

theorem standard_pins (pr : Fin n → Option (Fin m)) :
    PinMachine.pinsWord (natPins pr)=(List.ofFn pr).flatMap HomRelCode.optCode := by
  simp only [natPins,PinMachine.pinsWord,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  cases h : pr x <;> simp [h,PinMachine.pinWord,HomRelCode.optCode,HomRelCode.vertexCode]

theorem standard_input (symbols : List σ.Symbol) (g : HomRelCode.Pins σ m) :
    g.encode symbols=unary g.query.vertices++tablesWord (natRows g.query.rows) symbols++
      PinMachine.pinsWord (natPins g.fixAt) := by
  rw [standard_tables,standard_pins]
  simp only [HomRelCode.Pins.encode,HomRelCode.Input.encode]

/-- Actual quadratic finite-control word-map, with no oracle calls or computation instructions. -/
theorem pinned_toSAT_poly (symbols : List σ.Symbol) (bad : ∀r,List (Row σ r m)) :
    PolyWordMap (HomRelCode.Pins.encode (m := m) symbols) CNF.encode
      (fun g => compileJoint symbols g.query.rows bad g.fixAt) := by
  let xs := natTemplate (oneHot m)
  let bs := natBad bad
  refine ⟨machine m xs σ.arity bs symbols,programConstant m xs bs symbols,2,?_⟩
  intro g
  have hb : ∀r∈symbols,∀cs∈bs r,cs.length=σ.arity r := by
    intro r _ cs hcs
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hcs
    simp [natRow]
  have hr : ∀r∈symbols,∀cs∈natRows g.query.rows r,cs.length=σ.arity r := by
    intro r _ cs hcs
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hcs
    simp [natRow]
  have hp : (natPins g.fixAt).length=g.query.vertices := by simp [natPins]
  have hc : ∀c∈natPins g.fixAt,∀x∈c,x<m := by
    intro c hc x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    cases hi : g.fixAt i with
    | none => simp [hi] at hx
    | some y =>
      rw [hi] at hx
      have hx' : y.val=x := by simpa using hx
      exact hx' ▸ y.isLt
  have he := machine_execute (fun _ => none) m g.query.vertices xs σ.arity bs
    (natRows g.query.rows) symbols hb hr (natPins g.fixAt) hp
  have hle := programCost_bound m g.query.vertices xs σ.arity bs
    (natRows g.query.rows) symbols hb hr (natPins g.fixAt) hp hc
  have he' := (machine m xs σ.arity bs symbols).execute_mono (fun _ => none)
    (programCost m g.query.vertices xs bs (natRows g.query.rows) symbols (natPins g.fixAt)+1)
    (programConstant m xs bs symbols*
      (1+(unary g.query.vertices++tablesWord (natRows g.query.rows) symbols++
        PinMachine.pinsWord (natPins g.fixAt)).length)^2-
      (programCost m g.query.vertices xs bs (natRows g.query.rows) symbols (natPins g.fixAt)+1)) _ _ he
  rw [Nat.add_sub_of_le hle] at he'
  rw [standard_input,joint_encode]
  exact he'

theorem joint_count (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) (pr : Fin n → Option (Fin m)) (p : ℕ) :
    countSAT p (compileJoint symbols rows bad pr)=
      countSAT p (compile symbols rows bad (explicitPins pr)) := by
  unfold countSAT
  congr 2
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,joint_accepts]

theorem pinned_toSAT_value [Finite σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀r,r∈symbols) (bad : ∀r,List (Row σ r m)) (p : ℕ) (g : HomRelCode.Pins σ m) :
    (HomRelCode.pinnedProblem symbols bad p).value g=
      (satProblem p).value (compileJoint symbols g.query.rows bad g.fixAt) := by
  rw [HomRelCode.toSAT_value symbols hs bad p g]
  exact (joint_count symbols g.query.rows bad g.fixAt p).symm

end HomHardness.SATJoint
#print axioms HomHardness.SATJoint.pinned_toSAT_poly
#print axioms HomHardness.SATJoint.pinned_toSAT_value
