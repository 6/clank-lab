import HomScaledToken

namespace HomHardness.Blocks
open Function HomHardness.TemplateMachine
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block
def rowLiterals (src counter flag dst out : T) (m : ℕ) : List ℕ → Block T
  | [] => .skip
  | c::cs => .seq (.indexedLiteral src counter flag dst out m c false)
    (.rowLiterals src counter flag dst out m cs)
def rowClause (src counter flag dst out : T) (m : ℕ) (cs : List ℕ) : Block T :=
  .seq (.literal out (unary cs.length).reverse) (.rowLiterals src counter flag dst out m cs)
end Block

def rowWord (xs : List ℕ) : Word := xs.flatMap unary
def rowLitsWord (m : ℕ) : List ℕ → List ℕ → Word
  | c::cs,x::xs => (unary (x*m+c)++[false])++rowLitsWord m cs xs
  | _,_ => []
def rowLitsCost (m : ℕ) : List ℕ → List ℕ → ℕ
  | c::cs,x::xs => (4*x+5+((m+2)*x+1)+(2*(x*m)+1+(c+1+(1+1))))+rowLitsCost m cs xs
  | _,_ => 1

theorem rowLiterals_exec (src counter flag dst out : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (hcd : counter≠dst) (hsd : src≠dst) (hdo : dst≠out) (hso : src≠out)
    (hco : counter≠out) (hfo : flag≠out)
    (m : ℕ) (cs xs : List ℕ) (hlen : xs.length=cs.length) (tail : Word) (s : Store T)
    (hs : s src=rowWord xs++tail) (hc : s counter=[]) (hf : s flag=[]) (hd : s dst=[]) :
    Executes o (.rowLiterals src counter flag dst out m cs) s (rowLitsCost m cs xs)
      (update (update s src tail) out ((rowLitsWord m cs xs).reverse++s out)) := by
  induction cs generalizing xs s with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero hlen
    subst xs
    have hu : update (update s src tail) out ((rowLitsWord m [] []).reverse++s out)=s := by
      simp only [rowWord,List.flatMap_nil,List.nil_append] at hs
      simp only [rowLitsWord,List.reverse_nil,List.nil_append]
      rw [← hs,update_eq_self,update_eq_self]
    rw [hu]
    exact Executes.skip _
  | cons c cs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length=cs.length := by simpa using hlen
      let s' := update (update s src (rowWord xs++tail)) out
        ((unary (x*m+c)++[false]).reverse++s out)
      have hhead := indexedLiteral_exec (o := o) src counter flag dst out
        hsc hsf hcf hcd hsd hdo hso m x c false (rowWord xs++tail) s
        (by simpa only [rowWord,List.flatMap_cons,List.append_assoc] using hs) hc hf hd
      have htail := ih xs hlen' s'
        (by simp [s',hso])
        (by simpa [s',Ne.symm hsc,hco] using hc)
        (by simpa [s',Ne.symm hsf,hfo] using hf)
        (by simpa [s',Ne.symm hsd,hdo] using hd)
      have he := Executes.seq hhead htail
      have hu : update (update s' src tail) out ((rowLitsWord m cs xs).reverse++s' out) =
          update (update s src tail) out ((rowLitsWord m (c::cs) (x::xs)).reverse++s out) := by
        funext j
        by_cases hj : j=src <;> by_cases ho : j=out <;> (try subst j) <;>
          simp_all [s',rowLitsWord,List.reverse_append,List.append_assoc]
      rw [hu] at he
      exact he

theorem rowClause_exec (src counter flag dst out : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (hcd : counter≠dst) (hsd : src≠dst) (hdo : dst≠out) (hso : src≠out)
    (hco : counter≠out) (hfo : flag≠out)
    (m : ℕ) (cs xs : List ℕ) (hlen : xs.length=cs.length) (tail : Word) (s : Store T)
    (hs : s src=rowWord xs++tail) (hc : s counter=[]) (hf : s flag=[]) (hd : s dst=[]) :
    Executes o (.rowClause src counter flag dst out m cs) s (cs.length+2+rowLitsCost m cs xs)
      (update (update s src tail) out
        ((unary cs.length++rowLitsWord m cs xs).reverse++s out)) := by
  let s' := update s out ((unary cs.length).reverse++s out)
  have hhead := literal_exec (o := o) s out (unary cs.length).reverse
  have htail := rowLiterals_exec (o := o) src counter flag dst out
    hsc hsf hcf hcd hsd hdo hso hco hfo m cs xs hlen tail s'
    (by simpa [s',hso] using hs)
    (by simpa [s',hco] using hc)
    (by simpa [s',hfo] using hf)
    (by simpa [s',hdo] using hd)
  have he := Executes.seq hhead htail
  have hu : update (update s' src tail) out ((rowLitsWord m cs xs).reverse++s' out) =
      update (update s src tail) out
        ((unary cs.length++rowLitsWord m cs xs).reverse++s out) := by
    funext j
    by_cases hj : j=src <;> by_cases ho : j=out <;> (try subst j) <;>
      simp_all [s',List.reverse_append,List.append_assoc]
  rw [hu] at he
  simpa only [Block.rowClause,List.length_reverse,unary,List.length_append,List.length_replicate,
    List.length_singleton,Nat.add_assoc,Nat.reduceAdd] using he

end HomHardness.Blocks

#print axioms HomHardness.Blocks.rowClause_exec
