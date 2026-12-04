import HomInverseArithmetic
import HomForwardWordProgram

open HomTransfer HomRelDigits HomCost HomExplicitSAT HomHardness HomHardness.CommonInput
  HomBoundedExpr HomArithmetic
open scoped BigOperators

namespace HomRelCode
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {m b p a : ℕ}

/-- Every inverse leaf calls the actual ordinary row-list oracle on a legal encoded instance. -/
def inverseWordExpr [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b) (hq : p^a ≤ b)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) : Expr Word b :=
  (recoverExpr hb hq _ (actualDiagonals (target bad) hp) i (numberedInverseInput g)).bind
    (fun Q => .ask ((numberedPlain Q).encode symbols))

theorem inverse_word_correct [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b)
    (hq : p^a ≤ b) (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :
    ((inverseWordExpr hp hb hq bad symbols i g).eval
      (boundedRead (plainProblem symbols bad (p^a)) b)).val =
      (pinnedProblem symbols (survivorBad (actualSurvivors (target bad) p a)[i]) p).value g := by
  let A := plainProblem symbols bad (p^a)
  have hgood : GivesAnswers A (standardOracle A) := givesAnswers_of_injective A
    (prefix_injective (input_prefix symbols hs))
  have hsmall (x : A.Input) : A.value x ≤ b :=
    (Nat.mod_lt _ (pow_pos hp.pos a)).le.trans hq
  unfold inverseWordExpr
  rw [Expr.eval_bind, recover_eval]
  have htarget := inverseWords_correct bad symbols hs hp i g
  unfold inverseWords at htarget
  rw [HomCost.Tree.eval_bind] at htarget
  apply Eq.trans _ htarget
  apply congrArg (recoverTree _ (actualDiagonals (target bad) hp) i (numberedInverseInput g)).eval
  funext Q
  exact boundedRead_valid A b hgood hsmall (numberedPlain Q)

theorem inverse_word_extra [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b)
    (hq : p^a ≤ b) (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :
    (inverseWordExpr hp hb hq bad symbols i g).extra ≤
      5*((actualSurvivors (target bad) p a).length-i.val)+1 := by
  unfold inverseWordExpr
  have hr := Expr.extra_bind_le (fun Q : Query σ =>
    (Expr.ask ((numberedPlain Q).encode symbols) : Expr Word b)) 0 (fun _ => Nat.le_refl 0)
    (recoverExpr hb hq _ (actualDiagonals (target bad) hp) i (numberedInverseInput g))
  exact (by simpa using hr : _ ≤ _).trans (recover_extra hb hq _ _ i _)

theorem inverse_word_work [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b)
    (hq : p^a ≤ b) (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :
    (inverseWordExpr hp hb hq bad symbols i g).work List.length =
      bill (fun Q : Input σ => (Q.encode symbols).length) (inverseWords bad hp i g) := by
  unfold inverseWordExpr inverseWords
  rw [expr_work_rename, recover_work, bill_rename]
  rfl

theorem inverse_word_legal [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b)
    (hq : p^a ≤ b) (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) (k j : ℕ) :
    ∀ x ∈ (inverseWordExpr hp hb hq bad symbols i g).emit k j,
      Allowed (fun w => ∃ y : (plainProblem symbols bad (p^a)).Input,
        (plainProblem symbols bad (p^a)).encode y = w) x := by
  apply emitted_allowed
  apply uses_rename
  exact fun Q => ⟨numberedPlain Q,rfl⟩

/-- A finite residue bank and a polynomial total charge for every actual pinned input.
The same statement includes a=0; the survivor index itself may then be uninhabited. -/
theorem inverse_word_program (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    let L := actualSurvivors (target bad) p a
    let A := plainProblem symbols bad (p^a)
    let b := max p (p^a)
    ∀ i : Fin L.length, ∃ c d : ℕ,
      ∀ g : Pins σ (Nat.card L[i].Vertex),
      ∃ stream : List (Action (Expr.Bank (5*L.length+1) b) Word b),
        (∀ x ∈ stream, Allowed (fun w => ∃ y : A.Input, A.encode y = w) x) ∧
        (stream.map (Action.cost List.length)).sum ≤ c*((g.encode symbols).length+1)^d ∧
        ∀ registers,
          ((Action.execute (boundedRead A b) registers stream) (Expr.reg (5*L.length+1) 0)).val =
            (survivorProblem L symbols p i).value g := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let A := plainProblem symbols bad (p^a)
  let b := max p (p^a)
  have hb : p ≤ b := le_max_left _ _
  have hq : p^a ≤ b := le_max_right _ _
  intro i
  obtain ⟨c,d,hcd⟩ := encoded_bill_bound _ _ _ (inverseWords_bound bad symbols hs hp i)
  refine ⟨c,d,fun g => ?_⟩
  let e := inverseWordExpr hp hb hq bad symbols i g
  refine ⟨e.emit (5*L.length+1) 0,inverse_word_legal hp hb hq bad symbols i g _ _,?_,?_⟩
  · rw [Expr.emit_cost, show e.work List.length = _ from inverse_word_work hp hb hq bad symbols i g]
    exact hcd g
  · intro regs
    have he := inverse_word_extra hp hb hq bad symbols i g
    have hn : L.length-i.val ≤ L.length := Nat.sub_le _ _
    have bound : 0+e.extra ≤ 5*L.length+1 := by
      change e.extra ≤ 5*(L.length-i.val)+1 at he
      omega
    rw [(Expr.emit_correct (boundedRead A b) e (5*L.length+1) 0 bound regs).1]
    exact inverse_word_correct hp hb hq bad symbols hs i g

end
end HomRelCode

#print axioms HomRelCode.inverse_word_correct
#print axioms HomRelCode.inverse_word_extra
#print axioms HomRelCode.inverse_word_work
#print axioms HomRelCode.inverse_word_legal
#print axioms HomRelCode.inverse_word_program
