import HomTemplateDigitEndpoint
import HomEnumerationOracleLeaf
import HomFixedTraversal

namespace HomDigitLabels.OuterControl
open HomHardness HomHardness.Blocks Function
open HomHardness.Blocks.CounterScan
open HomHardness.Blocks.CounterScan.QueryLeaf
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- Finite-control saturation; on legal bounded prefixes the minimum is inert. -/
def mergeTable (M weight : ℕ) (a r : ℕ) : Fin (M+1) :=
  ⟨min M (a+weight*r), by omega⟩

/-- Consume one layer's digit and merge its fixed weight into the total. -/
def merge (digit total : T) (B M weight : ℕ) : Block T :=
  bounded digit B (fun r => bounded total M
    (fun a => .literal total (unary (mergeTable M weight a r).val)))

theorem merge_exec (digit total : T) (hne : digit≠total)
    (B M weight a r : ℕ) (s : Store T)
    (ha : a≤M) (hr : r≤B) (hd : s digit=unary r)
    (ht : s total=unary a) (hsum : a+weight*r≤M) :
    ∃ k≤2*M+B+4, Executes o (merge digit total B M weight) s k
      (update (update s digit []) total (unary (a+weight*r))) := by
  obtain ⟨k,hk,he⟩ := bounded_exec (o:=o) digit B
    (fun r=>bounded total M (fun a=>.literal total (unary (mergeTable M weight a r).val)))
    s r (2*M+3) hr hd
    (fun r=>update (update s digit []) total (unary (mergeTable M weight a r).val)) (by
      intro v hv
      obtain ⟨j,hj,hje⟩ := bounded_exec (o:=o) total M
        (fun a=>.literal total (unary (mergeTable M weight a v).val))
        (update s digit []) a (M+2) ha (by simp [Ne.symm hne,ht])
        (fun a=>update (update s digit []) total (unary (mergeTable M weight a v).val)) (by
          intro c hc
          refine ⟨(unary (mergeTable M weight c v).val).length+1,?_,?_⟩
          · have := (mergeTable M weight c v).isLt
            simp only [unary,List.length_append,List.length_replicate,List.length_singleton]
            omega
          · simpa only [update_idem,update_self,List.append_nil] using literal_exec (o:=o)
              (update (update s digit []) total []) total
              (unary (mergeTable M weight c v).val))
      exact ⟨j,by omega,hje⟩)
  exact ⟨k,by omega,by simpa [merge,mergeTable,Nat.min_eq_right hsum] using he⟩

/-- An actually finite program: there are only a fixed number of digit layers. -/
def layers (digit total : T) (B M : ℕ) (weight : ℕ→ℕ)
    (step : ℕ→Block T) : ℕ→Block T
  | 0 => .skip
  | j+1 => .seq (layers digit total B M weight step j)
      (.seq (step j) (merge digit total B M (weight j)))

def prefixValue (weight digits : ℕ→ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, weight i * digits i

@[simp] theorem prefix_zero (weight digits : ℕ→ℕ) : prefixValue weight digits 0=0 := by
  simp [prefixValue]

@[simp] theorem prefix_succ (weight digits : ℕ→ℕ) (j : ℕ) :
    prefixValue weight digits (j+1)=prefixValue weight digits j+weight j*digits j := by
  simp [prefixValue,Finset.sum_range_succ]

/-- Control/application theorem. The only premise specific to the digit
enumerator is an exact execution of each layer. In particular no oracle or
loop is introduced by this composition theorem. -/
theorem layers_exec (digit total : T) (hne : digit≠total)
    (B M a C : ℕ) (weight digits : ℕ→ℕ) (step : ℕ→Block T)
    (s : Store T) (hd : s digit=[]) (ht : s total=unary 0)
    (hp : ∀ j≤a,prefixValue weight digits j≤M)
    (hb : ∀ j<a,digits j≤B)
    (loop : ∀ j<a, ∃ k≤C, Executes o (step j)
      (update s total (unary (prefixValue weight digits j))) k
      (update (update s total (unary (prefixValue weight digits j))) digit (unary (digits j)))) :
    ∃ k≤a*(C+(2*M+B+4))+1,
      Executes o (layers digit total B M weight step a) s k
        (update s total (unary (prefixValue weight digits a))) := by
  induction a with
  | zero =>
    exact ⟨1,by omega,by simpa [layers,←ht] using (Executes.skip (o:=o) s)⟩
  | succ a ih =>
    obtain ⟨k,hk,he⟩ := ih (fun j hj=>hp j (by omega))
      (fun j hj=>hb j (by omega)) (fun j hj=>loop j (by omega))
    obtain ⟨l,hl,hle⟩ := loop a (by omega)
    let u := update (update s total (unary (prefixValue weight digits a))) digit (unary (digits a))
    have huD : u digit=unary (digits a) := by simp [u]
    have huT : u total=unary (prefixValue weight digits a) := by simp [u,Ne.symm hne]
    obtain ⟨m,hm,hme⟩ := merge_exec digit total hne B M (weight a)
      (prefixValue weight digits a) (digits a) u (hp a (by omega))
      (hb a (by omega)) huD huT (by simpa using hp (a+1) (by omega))
    have hu : update (update u digit []) total
        (unary (prefixValue weight digits a+weight a*digits a)) =
        update s total (unary (prefixValue weight digits (a+1))) := by
      funext t
      by_cases h : t=total
      · subst t; simp
      · by_cases h' : t=digit
        · subst t; simp [u,h,hd]
        · simp [u,Function.update_of_ne,h,h']
    rw [hu] at hme
    refine ⟨k+(l+m),?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · exact Executes.seq he (Executes.seq hle hme)

theorem layers_polynomial (digit total : T) (hne : digit≠total)
    (B M a c d N : ℕ) (weight digits : ℕ→ℕ) (step : ℕ→Block T)
    (s : Store T) (hd : s digit=[]) (ht : s total=unary 0)
    (hp : ∀ j≤a,prefixValue weight digits j≤M) (hb : ∀ j<a,digits j≤B)
    (loop : ∀ j<a, ∃ k≤c*(N+1)^d, Executes o (step j)
      (update s total (unary (prefixValue weight digits j))) k
      (update (update s total (unary (prefixValue weight digits j))) digit (unary (digits j)))) :
    ∃ k≤(a*(c+(2*M+B+4))+1)*(N+1)^d,
      Executes o (layers digit total B M weight step a) s k
        (update s total (unary (prefixValue weight digits a))) := by
  obtain ⟨k,hk,he⟩ := layers_exec digit total hne B M a (c*(N+1)^d)
    weight digits step s hd ht hp hb loop
  refine ⟨k,le_trans hk ?_,he⟩
  have hn : 1≤(N+1)^d := Nat.one_le_pow d (N+1) (by omega)
  calc
    _ = a*c*(N+1)^d+a*(2*M+B+4)+1 := by ring
    _ ≤ a*c*(N+1)^d+(a*(2*M+B+4))*(N+1)^d+1*(N+1)^d := by
      have h₁ := Nat.mul_le_mul_left (a*(2*M+B+4)) hn
      omega
    _ = _ := by ring

open HomRelCode HomTransfer HomRelDigits HomDigits HomExplicitSAT
open scoped BigOperators
variable {σ : Signature.{0}} {h : ℕ}
open Classical

noncomputable def digitValue (symbols : List σ.Symbol) (p : ℕ)
    (oracle : Word→Option ℕ) (x : Input σ) (j : ℕ) : ℕ :=
  (∑ g : Fin (p^j-1)→DifferenceGuess (Fin h) x.vertices,
    PinArray.wordCall oracle symbols g x.rows (fun _=>none))%p

theorem prefix_wordLift (symbols : List σ.Symbol) (p a : ℕ)
    (oracle : Word→Option ℕ) (x : Input σ) :
    prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) a =
      TemplateEndpoint.wordLift (h:=h) symbols p a oracle x := rfl

theorem prefix_bound (symbols : List σ.Symbol)
    (bad : ∀ r,List (Row σ r h)) {p a : ℕ} (hp : p.Prime)
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols bad p) oracle)
    (x : Input σ) (j : ℕ) (hj : j≤a) :
    prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) j ≤ p^a := by
  have hm : prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) j ≤
      prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) a := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      (fun i _ _=>Nat.zero_le _)
  have ha : prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) a =
      (plainProblem symbols bad (p^a)).value x :=
    TemplateEndpoint.wordLift_correct symbols bad hp oracle hg x
  rw [ha] at hm
  exact le_trans hm (Nat.le_of_lt (Nat.mod_lt _ (pow_pos hp.pos a)))

/-- Actual untagged per-template layers. The enumerator premise is deliberately
an ordinary hypothesis, not an axiom or an arithmetic-tree compilation rule. -/
theorem wordLift_layers (digit total : T) (hne : digit≠total)
    (symbols : List σ.Symbol) (bad : ∀ r,List (Row σ r h)) {p a : ℕ} (hp : p.Prime)
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols bad p) oracle)
    (x : Input σ) (c d : ℕ) (step : ℕ→Block T)
    (s : Store T) (hd : s digit=[]) (ht : s total=unary 0)
    (loop : ∀ j<a, ∃ k≤c*((x.encode symbols).length+1)^d,
      Executes oracle (step j)
      (update s total (unary (prefixValue (fun j=>p^j) (digitValue (h:=h) symbols p oracle x) j))) k
      (update (update s total (unary (prefixValue (fun j=>p^j)
        (digitValue (h:=h) symbols p oracle x) j))) digit
        (unary (digitValue (h:=h) symbols p oracle x j)))) :
    ∃ k≤(a*(c+(2*p^a+p+4))+1)*((x.encode symbols).length+1)^d,
      Executes oracle (layers digit total p (p^a) (fun j=>p^j) step a) s k
        (update s total (unary ((plainProblem symbols bad (p^a)).value x))) := by
  obtain ⟨k,hk,he⟩ := layers_polynomial digit total hne p (p^a) a c d
    (x.encode symbols).length (fun j=>p^j) (digitValue (h:=h) symbols p oracle x)
    step s hd ht (fun j hj=>prefix_bound symbols bad hp oracle hg x j hj)
    (fun j _=>Nat.le_of_lt (Nat.mod_lt _ hp.pos)) loop
  rw [prefix_wordLift,TemplateEndpoint.wordLift_correct symbols bad hp oracle hg x] at he
  exact ⟨k,hk,he⟩


/-- Close the standard-input machine endpoint once the two physical interfaces
are supplied: source preparation, and the concrete bounded digit loop. All
other control, arithmetic, output and padding are literal stack instructions. -/
theorem physicalLift_of_layers [Fintype T] [Fintype σ.Symbol]
    (inp digit total : T) (hne : digit≠total)
    (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) {p a : ℕ} (hp : p.Prime)
    (startup : Block T) (step : ℕ→Block T) (state : Input σ→Store T)
    (c₀ d₀ c d : ℕ)
    (hd : ∀ x,state x digit=[]) (ht : ∀ x,state x total=unary 0)
    (prep : ∀ x,∃ k≤c₀*((x.encode symbols).length+1)^d₀,
      Executes (standardOracle (pinnedProblem symbols bad p)) startup
        (update (fun _=>[]) inp (x.encode symbols)) k (state x))
    (loop : ∀ x,∀ j<a, ∃ k≤c*((x.encode symbols).length+1)^d,
      Executes (standardOracle (pinnedProblem symbols bad p)) (step j)
      (update (state x) total (unary (prefixValue (fun j=>p^j)
        (digitValue (h:=h) symbols p (standardOracle (pinnedProblem symbols bad p)) x) j))) k
      (update (update (state x) total (unary (prefixValue (fun j=>p^j)
        (digitValue (h:=h) symbols p (standardOracle (pinnedProblem symbols bad p)) x) j)))
        digit (unary (digitValue (h:=h) symbols p
          (standardOracle (pinnedProblem symbols bad p)) x j)))) :
    TemplateEndpoint.PhysicalLift symbols bad p a := by
  let K := a*(c+(2*p^a+p+4))+1
  let program := Block.seq startup (layers digit total p (p^a) (fun j=>p^j) step a)
  refine ⟨program.machine inp total,c₀+K+1,d₀+d,fun x=>?_⟩
  obtain ⟨k₀,hk₀,he₀⟩ := prep x
  obtain ⟨k,hk,he⟩ := wordLift_layers digit total hne symbols bad hp
    _ (pinnedOracle symbols hs bad p) x c d step (state x) (hd x) (ht x) (loop x)
  have hm := (Executes.seq he₀ he).machine (out:=total)
  simp only [update_self] at hm
  have hv : 1≤((x.encode symbols).length+1)^d₀ := Nat.one_le_pow _ _ (by omega)
  have hw : 1≤((x.encode symbols).length+1)^d := Nat.one_le_pow _ _ (by omega)
  have hb : k₀+k+1≤(c₀+K+1)*((x.encode symbols).length+1)^(d₀+d) := by
    rw [pow_add]
    have h₀ := Nat.mul_le_mul_left (c₀*((x.encode symbols).length+1)^d₀) hw
    have h₁ := Nat.mul_le_mul_left (K*((x.encode symbols).length+1)^d) hv
    have hvw := Nat.mul_le_mul hv hw
    dsimp [K] at *
    nlinarith
  have hm' := (program.machine inp total).execute_mono _ (k₀+k+1)
    ((c₀+K+1)*((x.encode symbols).length+1)^(d₀+d)-(k₀+k+1))
    (x.encode symbols) _ hm
  rw [Nat.add_sub_of_le hb] at hm'
  simpa only [Nat.add_comm 1,TemplateEndpoint.wordLift_standard symbols hs bad hp x] using hm'

end HomDigitLabels.OuterControl
