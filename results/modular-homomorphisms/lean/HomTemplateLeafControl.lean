import HomTemplateDigitEndpoint
import HomEnumerationLeaf
import HomNestedFoldSemantic

namespace HomDigitLabels.LeafControl
open HomHardness HomHardness.Blocks HomTransfer HomRelCode HomRelDigits HomDigits
open HomExplicitSAT HomHardness.Blocks.CounterScan.QueryLeaf
open HomDigitLabels.RowMachine
variable {σ : Signature.{0}} {h b : ℕ}

def addTable (p : ℕ) (hp : 0<p) (a r : ℕ) : Fin (p+1) :=
  ⟨(a+r)%p, (Nat.mod_lt _ hp).trans_le (Nat.le_succ _)⟩

theorem legal_reply (symbols : List σ.Symbol)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ)
    (x : Input σ) (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) (pin : Word)
    (hw : PinArray.pinWord g v=some pin)
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols bad p) oracle) :
    oracle ((QueryMachine.query g x.rows).encode symbols++pin)=
      some (PinArray.wordCall oracle symbols g x.rows v) := by
  cases hc : PinArray.collect (PinArray.candidates g v) with
  | none =>
    have hn := (PinArray.pinWord_none g v).mpr hc
    rw [hn] at hw
    contradiction
  | some out =>
    have he := ForwardBridge.dense_encoding symbols g x.rows v pin out hc hw
    have hv := ForwardBridge.dense_value symbols bad p g x.rows v out hc
    have ho := (hg _ _).mpr ⟨ForwardBridge.denseInput g x.rows out,rfl,hv⟩
    rw [TemplateEndpoint.wordCall_answer_of_gives symbols bad p g x.rows v oracle hg]
    change oracle ((ForwardBridge.denseInput g x.rows out).encode symbols)=_ at ho
    rw [he] at ho
    exact ho

def cost (symbols : List σ.Symbol) (p : ℕ) (x : Input σ)
    (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) : ℕ :=
  let q := (QueryMachine.query g x.rows).encode symbols
  let pin := (PinArray.pinWord g v).getD []
  let result := PinPhysical.results g v q.reverse []
  sourceCost x g v symbols+(2*x.vertices+1)+
    max (2*(q++pin).length+2*p+p+10)
      (2*result.2.length+2*result.1.length+3)

theorem leaf_mod_exec {P : Type} [DecidableEq P]
    (symbols : List σ.Symbol) (badRows : ∀ r,List (Row σ r h))
    (p : ℕ) (hp : 0<p) (x : Input σ)
    (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h))
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols badRows p) oracle)
    (f : Store P) (saved vertex bad rem acc : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hs : f saved=x.encode symbols++(List.ofFn v).flatMap optCode)
    (hv : f vertex=Physical.ones x.vertices) (hb : f bad=[]) (hr : f rem=[])
    (a : ℕ) (ha : f acc=unary a) (hap : a<p) :
    ∃ k≤cost symbols p x g v,
      Executes oracle
        (leaf saved vertex bad rem acc symbols (fun i=>((g i).low,(g i).high))
          [] p p (addTable p hp))
        (frame (HomDigitLabels.CopyTable.σ (fun i=>(g i).coordinate) [] [] 0 [] 0) f) k
        (frame (HomDigitLabels.CopyTable.σ (fun i=>(g i).coordinate) [] [] 0 [] 0)
          (Function.update f acc
            (unary ((a+PinArray.wordCall oracle symbols g x.rows v)%p)))) := by
  cases hw : PinArray.pinWord g v with
  | none =>
    obtain ⟨k,hk,he⟩ := leaf_conflict (o:=oracle) x g v symbols f saved vertex bad rem acc
      hvr hbr hs hv hb hr hw [] p p (addTable p hp)
    have hz := (ForwardBridge.dense_conflict symbols g x.rows v hw oracle).1
    refine ⟨k,?_,?_⟩
    · dsimp only [cost]
      exact hk.trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simpa only [hz,Nat.add_zero,Nat.mod_eq_of_lt hap,←ha,Function.update_eq_self] using he
  | some pin =>
    let r := PinArray.wordCall oracle symbols g x.rows v
    have hrp : r<p := by
      dsimp only [r]
      rw [TemplateEndpoint.wordCall_answer_of_gives symbols badRows p g x.rows v oracle hg]
      exact ForwardBridge.dense_answer_lt g x.rows v badRows p hp
    obtain ⟨k,hk,he⟩ := leaf_success (o:=oracle) x g v symbols pin f saved vertex bad rem acc
      hvr hbr hs hv hb hr hw [] p p (addTable p hp) a r ha (Nat.le_of_lt hap)
      (Nat.le_of_lt hrp) (by simpa only [List.nil_append] using legal_reply symbols badRows p x g v pin hw oracle hg)
    refine ⟨k,?_,he⟩
    dsimp only [cost]
    rw [hw,Option.getD_some]
    simp only [List.length_nil,Nat.add_zero] at hk
    exact hk.trans (Nat.add_le_add_left (le_max_left _ _) _)

end HomDigitLabels.LeafControl
#print axioms HomDigitLabels.LeafControl.legal_reply
#print axioms HomDigitLabels.LeafControl.leaf_mod_exec
