import HomEnumerationPinnedLeaf

namespace HomHardness.Blocks.CounterScan.QueryLeaf
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- A fixed bounded unary decoder. Malformed and over-bound inputs have no
advertised behavior; valid bounded replies are decoded by literal pops. -/
def bounded (t : T) : ℕ → (ℕ → Block T) → Block T
  | 0, next => .branch t .skip (next 0) .skip
  | N+1, next => .branch t .skip (next 0) (bounded t N (fun i=>next (i+1)))

theorem bounded_exec (t : T) (N : ℕ) (next : ℕ → Block T)
    (s : Store T) (r C : ℕ) (hr : r≤N) (hs : s t=unary r)
    (out : ℕ → Store T)
    (hc : ∀ i≤N, ∃ k≤C, Executes o (next i) (update s t []) k (out i)) :
    ∃ k≤C+r+1, Executes o (bounded t N next) s k (out r) := by
  induction N generalizing next s r out with
  | zero =>
    have er : r=0 := by omega
    subst r
    obtain ⟨k,hk,he⟩ := hc 0 (by omega)
    exact ⟨1+k,by omega,Executes.zero hs he⟩
  | succ N ih =>
    cases r with
    | zero =>
      obtain ⟨k,hk,he⟩ := hc 0 (by omega)
      exact ⟨1+k,by omega,Executes.zero hs he⟩
    | succ r =>
      have ht : s t=true::unary r := by simpa [unary] using hs
      obtain ⟨k,hk,he⟩ := ih (fun i=>next (i+1)) (update s t (unary r)) r
        (by omega) (by simp) (fun i=>out (i+1)) (by
          intro i hi
          simpa only [update_idem] using hc (i+1) (by omega))
      exact ⟨1+k,by omega,Executes.one ht he⟩

/-- Actual oracle call and finite lookup update. The accumulator and replies
are self-delimiting unary words; all decoding is bounded finite control. -/
def lookup (q acc : T) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1)) : Block T :=
  .seq (.query q) (bounded q B (fun r => bounded acc M
    (fun a => .literal acc (unary (table a r).val))))

theorem lookup_exec (q acc : T) (hqa : q≠acc) (B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) (s : Store T) (a r : ℕ)
    (ha : a≤M) (hr : r≤B) (hs : s acc=unary a) (ho : o (s q)=some r) :
    ∃ k≤2*M+B+5, Executes o (lookup q acc B M table) s k
      (update (update s q []) acc (unary (table a r).val)) := by
  have hcall := Executes.query (o:=o) q s r ho
  let s₁ := update s q (unary r)
  obtain ⟨k,hk,he⟩ := bounded_exec (o:=o) q B (fun r => bounded acc M
    (fun a => .literal acc (unary (table a r).val))) s₁ r (2*M+3) hr
      (by simp [s₁]) (fun r=>update (update s q []) acc (unary (table a r).val)) (by
        intro v hv
        have hsacc : (update s₁ q []) acc=unary a := by simp [s₁,Ne.symm hqa,hs]
        obtain ⟨j,hj,hjexec⟩ := bounded_exec (o:=o) acc M
          (fun a => .literal acc (unary (table a v).val)) (update s₁ q []) a (M+2) ha hsacc
          (fun a=>update (update s q []) acc (unary (table a v).val)) (by
            intro c hc
            refine ⟨(unary (table c v).val).length+1,?_,?_⟩
            · simp only [unary,List.length_append,List.length_replicate,List.length_singleton]
              have ht := (table c v).isLt
              omega
            · simpa [s₁,update_idem] using literal_exec (o:=o)
                (update (update s₁ q []) acc []) acc (unary (table c v).val))
        exact ⟨j,by omega,hjexec⟩)
  exact ⟨1+k,by omega,Executes.seq hcall he⟩

def taggedLookup (collector q acc : T) (tag B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) : Block T :=
  .seq (.move collector q) (.seq (.literal q (unary tag)) (lookup q acc B M table))

theorem taggedLookup_exec (collector q acc : T) (hcq : collector≠q)
    (hqa : q≠acc) (hca : collector≠acc) (tag B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) (s : Store T) (word : Word) (a r : ℕ)
    (ha : a≤M) (hr : r≤B) (hs : s collector=word.reverse) (hq : s q=[])
    (hacc : s acc=unary a) (ho : o (unary tag++word)=some r) :
    ∃ k≤2*word.length+tag+2*M+B+9,
      Executes o (taggedLookup collector q acc tag B M table) s k
        (update (update (update s collector []) q []) acc (unary (table a r).val)) := by
  have hm := move_exec (o:=o) collector q hcq word.reverse s hs
  simp only [List.length_reverse,List.reverse_reverse,hq,List.append_nil] at hm
  let s₁ := update (update s collector []) q word
  have hl := literal_exec (o:=o) s₁ q (unary tag)
  have hv : s₁ q=word := by simp [s₁]
  rw [hv] at hl
  obtain ⟨j,hj,he⟩ := lookup_exec q acc hqa B M table
    (update s₁ q (unary tag++word)) a r ha hr
    (by simp [s₁,Ne.symm hqa,Ne.symm hca,hacc]) (by simpa using ho)
  refine ⟨(2*word.length+1)+((unary tag).length+1+j),?_,?_⟩
  · simp only [unary,List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simpa only [taggedLookup,s₁,update_idem] using Executes.seq hm (Executes.seq hl he)

def prefixedLookup (collector q acc : T) (tagWord : Word) (B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) : Block T :=
  .seq (.move collector q) (.seq (.literal q (tagWord)) (lookup q acc B M table))

theorem prefixedLookup_exec (collector q acc : T) (hcq : collector≠q)
    (hqa : q≠acc) (hca : collector≠acc) (tagWord : Word) (B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) (s : Store T) (word : Word) (a r : ℕ)
    (ha : a≤M) (hr : r≤B) (hs : s collector=word.reverse) (hq : s q=[])
    (hacc : s acc=unary a) (ho : o (tagWord++word)=some r) :
    ∃ k≤2*word.length+tagWord.length+2*M+B+9,
      Executes o (prefixedLookup collector q acc tagWord B M table) s k
        (update (update (update s collector []) q []) acc (unary (table a r).val)) := by
  have hm := move_exec (o:=o) collector q hcq word.reverse s hs
  simp only [List.length_reverse,List.reverse_reverse,hq,List.append_nil] at hm
  let s₁ := update (update s collector []) q word
  have hl := literal_exec (o:=o) s₁ q (tagWord)
  have hv : s₁ q=word := by simp [s₁]
  rw [hv] at hl
  obtain ⟨j,hj,he⟩ := lookup_exec q acc hqa B M table
    (update s₁ q (tagWord++word)) a r ha hr
    (by simp [s₁,Ne.symm hqa,Ne.symm hca,hacc]) (by simpa using ho)
  refine ⟨(2*word.length+1)+((tagWord).length+1+j),?_,?_⟩
  · omega
  · simpa only [prefixedLookup,s₁,update_idem] using Executes.seq hm (Executes.seq hl he)


/-- Addition modulo a fixed positive modulus is a literal finite table. -/
def addTable (M : ℕ) (a r : ℕ) : Fin (M+1) := ⟨(a+r)%(M+1),Nat.mod_lt _ (by omega)⟩

theorem taggedAdd_exec (collector q acc : T) (hcq : collector≠q)
    (hqa : q≠acc) (hca : collector≠acc) (tag B M : ℕ)
    (s : Store T) (word : Word) (a r : ℕ)
    (ha : a≤M) (hr : r≤B) (hs : s collector=word.reverse) (hq : s q=[])
    (hacc : s acc=unary a) (ho : o (unary tag++word)=some r) :
    ∃ k≤2*word.length+tag+2*M+B+9,
      Executes o (taggedLookup collector q acc tag B M (addTable M)) s k
        (update (update (update s collector []) q []) acc (unary ((a+r)%(M+1)))) :=
  taggedLookup_exec collector q acc hcq hqa hca tag B M (addTable M) s word a r
    ha hr hs hq hacc ho

end HomHardness.Blocks.CounterScan.QueryLeaf
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.bounded_exec
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.lookup_exec
