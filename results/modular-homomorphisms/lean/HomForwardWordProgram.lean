import HomForwardArithmetic
import HomTaggedTransfer

open HomTransfer HomRelDigits HomCost HomExplicitSAT HomHardness HomHardness.CommonInput
  HomBoundedExpr HomArithmetic
open scoped BigOperators

namespace HomArithmetic
variable {Q R : Type*} {b : ℕ}

def Uses (P : Q → Prop) : Expr Q b → Prop
  | .lit _ => True
  | .ask q => P q
  | .map _ x => Uses P x
  | .pair _ x y => Uses P x ∧ Uses P y

def Allowed {S : Type*} (P : Q → Prop) : Action S Q b → Prop
  | .update _ => True
  | .ask q _ => P q

theorem uses_rename (f : Q → R) (P : R → Prop) (hf : ∀ q, P (f q)) (e : Expr Q b) :
    Uses P (e.bind (fun q => .ask (f q))) := by
  induction e <;> simp_all [Uses,Expr.bind]

theorem emitted_allowed (P : Q → Prop) (e : Expr Q b) (k j : ℕ) (h : Uses P e) :
    ∀ x ∈ e.emit k j, Allowed P x := by
  induction e generalizing j with
  | lit => simp [Expr.emit,Allowed]
  | ask => simpa only [Expr.emit,List.forall_mem_singleton,Allowed] using h
  | map _ _ ih =>
    intro z hz
    simp only [Expr.emit,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact ih _ h _ hz
    · trivial
  | pair _ _ _ ihx ihy =>
    intro z hz
    simp only [Expr.emit,List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|hz) | rfl
    · exact ihx _ h.1 _ hz
    · exact ihy _ h.2 _ hz
    · trivial

theorem encoded_bill_bound {I : Type*} (iBits : I → ℕ) (qBits : Q → ℕ)
    (tree : I → HomCost.Tree Q) (h : HomRelCode.EncodedTreeBound iBits qBits tree) :
    ∃ c d : ℕ, ∀ x, bill qBits (tree x) ≤ c*(iBits x+1)^d := by
  obtain ⟨c,d,k,h⟩ := h
  refine ⟨(k+2)*c,2+d,fun x => ?_⟩
  obtain ⟨hn,hf⟩ := h x
  have hl := bill_le (tree x) qBits _ hf
  have hx : 1 ≤ (iBits x+1)^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  calc
    _ ≤ (k*(iBits x+1)^2+2)*(tree x).nodes := (Nat.le_succ _).trans hl
    _ ≤ ((k+2)*(iBits x+1)^2)*(c*(iBits x+1)^d) :=
      Nat.mul_le_mul (by nlinarith) hn
    _ = _ := by rw [pow_add]; ring

end HomArithmetic

namespace HomRelCode
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {m b p a : ℕ}

/-- Each literal encodes a legal input to the survivor's actual tagged counting oracle. -/
def forwardWordExpr [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (L : List (WeightedHost σ)) (symbols : List σ.Symbol) (g : Input σ) : Expr Word b :=
  let B := survivorProblem L symbols p
  (forwardExpr hp hq L g.toQuery).bind (fun Q =>
    .ask ((taggedFamily B).encode ⟨(numberedForward Q).1,(numberedForward Q).2⟩))

def boundedRead (B : CountingProblem) (b : ℕ) (w : Word) : Val b :=
  ⟨min ((standardOracle B w).getD 0) b, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem boundedRead_valid (B : CountingProblem) (b : ℕ) (hg : GivesAnswers B (standardOracle B))
    (hb : ∀ x, B.value x ≤ b) (x : B.Input) :
    (boundedRead B b (B.encode x)).val = (standardOracle B (B.encode x)).getD 0 := by
  have he := (hg _ _).mpr ⟨x,rfl,rfl⟩
  simp [boundedRead,he,hb x]

theorem forward_word_correct [NeZero p] [NeZero (p^a)] (hp : p.Prime) (hb : p ≤ b)
    (hq : p^a ≤ b) (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (g : Input σ) :
    let L := actualSurvivors (target bad) p a
    let B := taggedFamily (survivorProblem L symbols p)
    ((forwardWordExpr hb hq L symbols g).eval (boundedRead B b)).val =
      (plainProblem symbols bad (p^a)).value g := by
  dsimp only
  let L := actualSurvivors (target bad) p a
  let B := taggedFamily (survivorProblem L symbols p)
  have hgood : GivesAnswers B (standardOracle B) := givesAnswers_of_injective B
    (taggedFamily_encode_injective _ fun _ => prefix_injective (pins_prefix symbols hs))
  have hsmall (x : B.Input) : B.value x ≤ b :=
    (Nat.mod_lt _ hp.pos).le.trans hb
  unfold forwardWordExpr
  rw [Expr.eval_bind,forward_eval]
  have htarget := forward_tagged_correct bad symbols hs hp (a := a) g
  dsimp only at htarget
  unfold forwardWords at htarget
  rw [HomCost.Tree.eval_bind] at htarget
  apply Eq.trans _ htarget
  apply congrArg (forwardTree p a L g.toQuery).eval
  funext Q
  exact boundedRead_valid B b hgood hsmall _

omit [Fintype σ.Symbol] in
theorem forward_word_extra [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (L : List (WeightedHost σ)) (symbols : List σ.Symbol) (g : Input σ) :
    (forwardWordExpr hp hq L symbols g).extra ≤ 3 := by
  unfold forwardWordExpr
  exact (by simpa using Expr.extra_bind_le _ 0 (fun _ => Nat.zero_le _) (forwardExpr hp hq L g.toQuery) :
    _ ≤ _).trans (forward_extra hp hq L g.toQuery)

theorem forward_word_work [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (L : List (WeightedHost σ)) (symbols : List σ.Symbol) (g : Input σ) :
    (forwardWordExpr hp hq L symbols g).work List.length =
      bill (forwardBits L symbols) (forwardWords p a L g) := by
  unfold forwardWordExpr forwardWords
  rw [expr_work_rename,forward_work,bill_rename]
  rfl

omit [Fintype σ.Symbol] in
theorem forward_word_legal [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (L : List (WeightedHost σ)) (symbols : List σ.Symbol) (g : Input σ) (k j : ℕ) :
    let B := taggedFamily (survivorProblem L symbols p)
    ∀ x ∈ (forwardWordExpr hp hq L symbols g).emit k j,
      Allowed (fun w => ∃ y : B.Input, B.encode y = w) x := by
  apply emitted_allowed
  apply uses_rename
  exact fun Q => ⟨⟨(numberedForward Q).1,(numberedForward Q).2⟩,rfl⟩

/-- Four registers suffice for every source input. The displayed polynomial charges every
encoded query bit and every primitive finite-register operation. -/
theorem forward_signal_program (hp : p.Prime) (a : ℕ)
    (bad : ∀ r, List (Row σ r m)) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    let L := actualSurvivors (target bad) p a
    let B := taggedFamily (survivorProblem L symbols p)
    let b := max p (p^a)
    ∃ c d : ℕ, ∀ g : Input σ, ∃ stream : List (Action (Expr.Bank 3 b) Word b),
      (∀ x ∈ stream, Allowed (fun w => ∃ y : B.Input, B.encode y = w) x) ∧
      (stream.map (Action.cost List.length)).sum ≤ c*((g.encode symbols).length+1)^d ∧
      ∀ registers, ((Action.execute (boundedRead B b) registers stream) (Expr.reg 3 0)).val =
        (plainProblem symbols bad (p^a)).value g := by
  dsimp only
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let L := actualSurvivors (target bad) p a
  let B := taggedFamily (survivorProblem L symbols p)
  let b := max p (p^a)
  have hp' : p ≤ b := le_max_left _ _
  have hq : p^a ≤ b := le_max_right _ _
  obtain ⟨c,d,hcd⟩ := encoded_bill_bound _ _ _ (forwardWords_bound L symbols hs hp.pos a)
  refine ⟨c,d,fun g => ?_⟩
  let e := forwardWordExpr hp' hq L symbols g
  refine ⟨e.emit 3 0,forward_word_legal hp' hq L symbols g 3 0,?_,?_⟩
  · rw [Expr.emit_cost, show e.work List.length = _ from forward_word_work hp' hq L symbols g]
    exact hcd g
  · intro regs
    have bound : 0+e.extra ≤ 3 := by simpa using forward_word_extra hp' hq L symbols g
    rw [(Expr.emit_correct (boundedRead B b) e 3 0 bound regs).1]
    exact forward_word_correct hp hp' hq bad symbols hs g


end
end HomRelCode
#print axioms HomArithmetic.emitted_allowed
#print axioms HomArithmetic.encoded_bill_bound
#print axioms HomRelCode.forward_word_correct
#print axioms HomRelCode.forward_word_extra
#print axioms HomRelCode.forward_word_work
#print axioms HomRelCode.forward_word_legal

#print axioms HomRelCode.forward_signal_program
