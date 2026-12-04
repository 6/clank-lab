import HomTemplateLeafControl

namespace HomDigitLabels.LeafControl
open HomHardness HomHardness.Blocks HomTransfer HomRelCode HomRelDigits HomDigits
open HomExplicitSAT HomHardness.Blocks.CounterScan.QueryLeaf
variable {σ : Signature.{0}} {h b n : ℕ}

theorem blocks_length {X : Type} (xs : List X) (f : X→Word) (L : ℕ)
    (hf : ∀ x∈xs,(f x).length≤L) : (xs.flatMap f).length≤xs.length*L := by
  rw [List.length_flatMap]
  simpa using (xs.map (fun x=>(f x).length)).sum_le_card_nsmul L
    (by simpa only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] using hf)

theorem table_length {k n : ℕ} (rows : List (Fin k→Fin n)) :
    (tableCode rows).length≤rows.length+1+rows.length*(k*n) := by
  have hv (i : Fin n) : (vertexCode i).length≤n := by
    simpa [vertexCode,unary] using Nat.succ_le_of_lt i.isLt
  have hr (row : Fin k→Fin n) : (rowCode row).length≤k*n := by
    simpa [rowCode] using blocks_length (List.ofFn row) vertexCode n (fun i _=>hv i)
  have ht := blocks_length rows rowCode (k*n) (fun row _=>hr row)
  simpa only [tableCode,unary,List.length_append,List.length_replicate,List.length_singleton]
    using Nat.add_le_add_left ht (rows.length+1)

def wordConstant (b : ℕ) (symbols : List σ.Symbol) : ℕ :=
  1+(symbols.map (fun r=>(b+1)^2*(σ.arity r+2))).sum

theorem rows_word_bound (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (symbols : List σ.Symbol) (N : ℕ)
    (hn : n≤N) (hr : (codeRows symbols rows).length≤N) :
    (codeRows symbols (fun r=>CopyTable.mappedRows g (rows r))).length≤
      (symbols.map (fun r=>(b+1)^2*(σ.arity r+2))).sum*(N+1)^2 := by
  induction symbols with
  | nil => simp [codeRows]
  | cons r rs ih =>
    have hrr : (tableCode (rows r)).length+(codeRows rs rows).length≤N := by
      change (tableCode (rows r)++codeRows rs rows).length≤N at hr
      simpa only [List.length_append] using hr
    have ht : (tableCode (rows r)).length≤N := by omega
    have htail : (codeRows rs rows).length≤N := by omega
    have hl : (rows r).length≤N := by
      simp only [tableCode,unary,List.length_append,List.length_replicate,List.length_singleton] at ht
      omega
    have hb := table_length (CopyTable.mappedRows g (rows r))
    rw [CopyTable.mappedRows_length] at hb
    have hv := (PinArray.vertices_bound g).trans (Nat.mul_le_mul_left (b+1) hn)
    have hh : (tableCode (CopyTable.mappedRows g (rows r))).length≤
        (b+1)^2*(σ.arity r+2)*(N+1)^2 := by
      calc
        _ ≤ (b+1)*N+1+((b+1)*N)*(σ.arity r*((b+1)*N)) := by
          apply hb.trans
          gcongr
        _ ≤ _ := by
          have h₁ : (b+1)*N+1≤2*((b+1)^2*(N+1)^2) := by
            have hbn : (b+1)*N≤(b+1)^2*(N+1)^2 := by
              apply Nat.mul_le_mul
              · nlinarith
              · nlinarith
            have hone : 1≤(b+1)^2*(N+1)^2 := Nat.succ_le_of_lt (by positivity)
            omega
          have h₂ : ((b+1)*N)*(σ.arity r*((b+1)*N))≤
              σ.arity r*((b+1)^2*(N+1)^2) := by
            calc
              _ = σ.arity r*((b+1)^2*N^2) := by ring
              _ ≤ _ := by gcongr; omega
          nlinarith only [h₁,h₂]
    simpa only [codeRows,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      Nat.add_mul] using Nat.add_le_add hh (ih htail)

theorem query_word_bound (symbols : List σ.Symbol) (x : Input σ)
    (g : Fin b → DifferenceGuess (Fin h) x.vertices) :
    ((QueryMachine.query g x.rows).encode symbols).length≤
      ((b+1)+wordConstant b symbols)*((x.encode symbols).length+1)^2 := by
  let N := (x.encode symbols).length
  have hn : x.vertices≤N := by simp [N,Input.encode,unary]
  have hr : (codeRows symbols x.rows).length≤N := by simp [N,Input.encode]
  have hh := rows_word_bound g x.rows symbols N hn hr
  have hv := (PinArray.vertices_bound g).trans (Nat.mul_le_mul_left (b+1) hn)
  change (unary (base (coords g) b x.vertices)++
    codeRows symbols (fun r=>CopyTable.mappedRows g (x.rows r))).length≤_
  simp only [List.length_append,unary,List.length_replicate,List.length_singleton]
  dsimp only [wordConstant]
  nlinarith [show N+1≤(N+1)^2 by nlinarith]

theorem segment_length (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n→Option (Fin h)) (x : Fin n) (u : Word)
    (hu : PinArray.segmentWord g v x=some u) : u.length≤(b+1)*(h+2) := by
  apply PinPhysical.wordFold_length _ (h+2) _ u hu |>.trans
  · simp only [List.length_ofFn]
    exact Nat.mul_le_mul_right (h+2) (Nat.succ_le_succ (PinArray.cuts_le (coords g) x b))
  · intro q hq w hw
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hq
    cases hc : PinArray.colourResult (PinArray.colours g v x i) with
    | none => simp [hc] at hi; subst q; simp_all
    | some a =>
      simp only [hc,Option.map_some] at hi
      have he := Option.some.inj (hi.trans hw)
      subst w
      cases a with
      | none => simp [optCode]
      | some a =>
        have ha := a.isLt
        simp [optCode,vertexCode,unary]

theorem pin_word_bound (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n→Option (Fin h)) (u : Word) (hu : PinArray.pinWord g v=some u) :
    u.length≤n*((b+1)*(h+2)) := by
  simpa only [List.length_ofFn] using
    PinPhysical.wordFold_length _ ((b+1)*(h+2)) (by
      intro q hq w hw
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hq
      exact segment_length g v i w (hi.trans hw)) u hu

theorem batch_lengths (qs : List (Option Word)) (L : ℕ)
    (hl : ∀ q∈qs,∀ u,q=some u→u.length≤L) (w bad : Word) :
    (PinPhysical.batchResult qs w bad).1.length≤w.length+qs.length*L ∧
    (PinPhysical.batchResult qs w bad).2.length≤bad.length+qs.length := by
  induction qs generalizing w bad with
  | nil => simp [PinPhysical.batchResult]
  | cons q qs ih =>
    have ht := ih (fun q hq=>hl q (by simp [hq]))
    cases q with
    | none =>
      have hh := ht w (true::bad)
      simp only [List.length_cons] at hh
      simp only [PinPhysical.batchResult,PinPhysical.result,List.length_cons,Nat.succ_mul]
      constructor <;> omega
    | some u =>
      have hu := hl (some u) (by simp) u rfl
      have hh := ht (u.reverse++w) bad
      simp only [List.length_append,List.length_reverse] at hh
      simp only [PinPhysical.batchResult,PinPhysical.result,List.length_cons,Nat.succ_mul]
      constructor <;> omega


def sourceConstant (b h : ℕ) (symbols : List σ.Symbol) : ℕ :=
  5*(h+3)+2+(40*b+50+QueryMachine.tablesConstant b symbols)*(h+3)^2+
    5+2+(80*b+h+6+(b+1)*(h+2))

def costConstant (b h p : ℕ) (symbols : List σ.Symbol) : ℕ :=
  sourceConstant b h symbols+3+
    (4*((b+1)+wordConstant b symbols)+4*((b+1)*(h+2))+3*p+15)

set_option maxHeartbeats 1000000 in
theorem cost_polynomial (symbols : List σ.Symbol) (p : ℕ) (x : Input σ)
    (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices→Option (Fin h)) :
    cost symbols p x g v≤costConstant b h p symbols*((x.encode symbols).length+1)^2 := by
  let N := (x.encode symbols).length
  let S := (N+1)^2
  have hS : 1≤S := Nat.succ_le_of_lt (by dsimp [S]; positivity)
  have hn : x.vertices≤N := by simp [N,Input.encode,unary]
  have hNS : N≤S := by dsimp [S]; nlinarith
  have hnS := hn.trans hNS
  have hsrc : ((List.ofFn v).flatMap optCode).length≤x.vertices*(h+2) := by
    apply (blocks_length (List.ofFn v) optCode (h+2) ?_).trans_eq
    · simp
    · intro a _
      cases a with
      | none => simp [optCode]
      | some a => simp [optCode,vertexCode,unary]
  have hlong : N+((List.ofFn v).flatMap optCode).length+1≤(h+3)*(N+1) := by
    have hh := hsrc.trans (Nat.mul_le_mul_right (h+2) hn)
    nlinarith only [hh]
  have hw := QueryMachine.physical_query_cost x g symbols ((List.ofFn v).flatMap optCode++[])
  have hlongpow := Nat.pow_le_pow_left hlong 2
  have hw' : QueryMachine.work g x.rows symbols ((List.ofFn v).flatMap optCode++[])≤
      (40*b+50+QueryMachine.tablesConstant b symbols)*(h+3)^2*S := by
    apply hw.trans
    simp only [List.append_nil]
    calc
      _ ≤ (40*b+50+QueryMachine.tablesConstant b symbols)*((h+3)*(N+1))^2 :=
        Nat.mul_le_mul_left _ hlongpow
      _ = _ := by simp only [S,Nat.mul_pow]; ring
  have hf := PinPhysical.fuel_quadratic b h x.vertices
  have hf' : PinPhysical.fuel b h x.vertices≤
      (80*b+h+6+(b+1)*(h+2))*S :=
    hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2))
  have hsource : sourceCost x g v symbols≤sourceConstant b h symbols*S := by
    have hwords : (x.encode symbols++((List.ofFn v).flatMap optCode++[])).length≤(h+3)*S := by
      simp only [List.length_append,List.append_nil]
      have hlin : N+((List.ofFn v).flatMap optCode).length≤(h+3)*(N+1) := by omega
      exact hlin.trans (Nat.mul_le_mul_left _ (by dsimp [S]; nlinarith))
    dsimp only [sourceCost,sourceConstant]
    nlinarith only [hwords,hw',hf',hnS,hS]
  let q := (QueryMachine.query g x.rows).encode symbols
  let L := (b+1)*(h+2)
  let Q := (b+1)+wordConstant b symbols
  have hq : q.length≤Q*S := query_word_bound symbols x g
  have hpin : ((PinArray.pinWord g v).getD []).length≤L*S := by
    cases hh : PinArray.pinWord g v with
    | none => simp
    | some u =>
      simp only [Option.getD_some]
      exact (pin_word_bound g v u hh).trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right L hnS)
  have hbatch := batch_lengths (List.ofFn (PinArray.segmentWord g v)) L (by
    intro c hc u hu
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hc
    exact segment_length g v i u (hi.trans hu)) q.reverse []
  simp only [List.length_reverse,List.length_ofFn,List.length_nil,Nat.zero_add] at hbatch
  have hr₁ : (PinPhysical.results g v q.reverse []).1.length≤(Q+L)*S := by
    have hnl := Nat.mul_le_mul_right L hnS
    dsimp only [PinPhysical.results]
    calc
      _ ≤ q.length+x.vertices*L := hbatch.1
      _ ≤ Q*S+L*S := Nat.add_le_add hq (by simpa only [Nat.mul_comm] using hnl)
      _ = _ := by ring
  have hr₂ : (PinPhysical.results g v q.reverse []).2.length≤S := by
    exact hbatch.2.trans hnS
  have hsucc : 2*(q++(PinArray.pinWord g v).getD []).length+2*p+p+10≤
      (2*Q+2*L+3*p+10)*S := by
    simp only [List.length_append]
    nlinarith only [hq,hpin,hS]
  have hfail : 2*(PinPhysical.results g v q.reverse []).2.length+
      2*(PinPhysical.results g v q.reverse []).1.length+3≤(2+2*Q+2*L+3)*S := by
    nlinarith only [hr₁,hr₂,hS]
  have hmax := max_le (hsucc.trans (Nat.mul_le_mul_right S (by omega :
      2*Q+2*L+3*p+10≤4*Q+4*L+3*p+15)))
    (hfail.trans (Nat.mul_le_mul_right S (by omega :
      2+2*Q+2*L+3≤4*Q+4*L+3*p+15)))
  dsimp only [cost,costConstant]
  change sourceCost x g v symbols+(2*x.vertices+1)+
    max (2*(q++(PinArray.pinWord g v).getD []).length+2*p+p+10)
      (2*(PinPhysical.results g v q.reverse []).2.length+
        2*(PinPhysical.results g v q.reverse []).1.length+3)≤_
  change _≤(sourceConstant b h symbols+3+(4*Q+4*L+3*p+15))*S
  nlinarith only [hsource,hnS,hS,hmax]

end HomDigitLabels.LeafControl
