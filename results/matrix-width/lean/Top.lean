/- Conditional dependency check, Lean 4.34.0 core.
   K is intended to be ℂ. No instance of Inputs is supplied. -/
namespace Width

abbrev Mat (K : Type) (n : Nat) := Fin n → Fin n → K

inductive Poly (K : Type) where
  | const (a : K)
  | var (i : Nat)
  | add (p q : Poly K)
  | mul (p q : Poly K)

variable {K : Type} [Zero K] [One K] [Add K] [Mul K] {n : Nat}
def sum {r : Nat} (f : Fin r → K) : K := (List.ofFn f).foldl (· + ·) 0
def diag (v : Fin n → K) : Mat K n := fun i j => if i = j then v i else 0
def scalar (a : K) : Mat K n := diag fun _ => a
def tr (A : Mat K n) := sum fun i => A i i
def prod (A B : Mat K n) : Mat K n := fun i j => sum fun k => A i k * B k j
def eval (x : Nat → Mat K n) : Poly K → Mat K n
  | .const a => scalar a
  | .var i => x i
  | .add p q => fun i j => eval x p i j + eval x q i j
  | .mul p q => prod (eval x p) (eval x q)

def InImage (p : Poly K) (A : Mat K n) := ∃ x, eval x p = A
def Lin (S : Mat K n → Prop) (r : Nat) (T : Mat K n) :=
  ∃ (A : Fin r → Mat K n) (c : Fin r → K), (∀ i, S (A i)) ∧
    ∀ i j, T i j = sum fun t => c t * A t i j
def Span (p : Poly K) (T : Mat K n) := ∃ r, Lin (InImage p) r T
def Can (p : Poly K) (T : Mat K n) (h : Nat) := ∃ r, r ≤ h ∧ Lin (InImage p) r T
def Upper (K : Type) [Zero K] [Add K] [Mul K] (n h : Nat) :=
  ∀ (p : Poly K) (T : Mat K n), Span p T → Can p T h
def Exact (K : Type) [Zero K] [Add K] [Mul K] (n h : Nat) :=
  Upper K n h ∧ ¬ Upper K n (h-1)

def Noncentral (n : Nat) (p : Poly K) :=
  ∃ A : Mat K n, InImage p A ∧ ¬ ∃ c, A = scalar c
def Binary (K : Type) [Zero K] [Add K] [Mul K] (n : Nat) :=
  ∃ p : Poly K, Noncentral n p ∧
    (∀ A : Mat K n, InImage p A → ∃ c, prod A A = scalar c) ∧
    (∃ A : Mat K n, InImage p A ∧ prod A A ≠ scalar 0)

def Claim (K : Type) [Zero K] [Add K] [Mul K] (n : Nat) :=
  (n = 2 → Exact K n 2) ∧
  (3 ≤ n → ¬ (8 ≤ n ∧ Binary K n) → Exact K n 3) ∧
  (8 ≤ n → Binary K n → Exact K n 4)

def Similar (A B : Mat K n) :=
  ∃ P Q, prod P Q = scalar 1 ∧ prod Q P = scalar 1 ∧ prod (prod P A) Q = B
def Blocks (A : Mat K n) (k : Nat) :=
  ∃ (d : Nat) (v : Fin k → K) (b : Fin n → Fin k), 0 < d ∧ n = k*d ∧
    (∀ i j, v i = v j → i = j) ∧
    (∀ i, ((List.finRange n).filter (fun j => b j == i)).length = d) ∧
    Similar (diag (fun j => v (b j))) A

-- For the residual matrix T-X, record only multiplicity inequalities.
-- The sign of the first peak is chosen so that it is nonzero.
structure Counts [Neg K] (m : K → Nat) (n : Nat) : Prop where
  symmetric : ∀ a, m (-a) = m a
  two : ∀ a b, a ≠ b → m a + m b ≤ n
  three : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → m a + m b + m c ≤ n
  peaks : (∃ a, a ≠ -a ∧ n ≤ m a + 2) ∨
    (∃ a b, a ≠ b ∧ a ≠ -a ∧ b ≠ -a ∧ n ≤ 2 * (m a + 1) ∧ n ≤ 2 * (m b + 1))

omit [Zero K] [One K] [Add K] [Mul K] in
theorem impossible_counts [Neg K] (hn : 8 ≤ n) (m : K → Nat) (h : Counts m n) : False := by
  rcases h.peaks with ⟨a,ha,_⟩ | ⟨a,b,hab,ha,hb,_,_⟩
  · have := h.two a (-a) ha
    rw [h.symmetric] at this
    omega
  · have := h.three a b (-a) hab ha hb
    rw [h.symmetric] at this
    omega

variable [Neg K]
structure Inputs (K : Type) [Neg K] [Zero K] [One K] [Add K] [Mul K] (n : Nat) : Prop where
  size : 2 ≤ n
  scalarLine : ∀ p : Poly K, ¬ Noncentral n p → ∀ T : Mat K n, Span p T → Can p T 1
  generic : ∀ p : Poly K, Noncentral n p →
    ∃ (D : Mat K n) (k : Nat), InImage p D ∧ 2 ≤ k ∧ k ≤ n ∧ Blocks D k ∧
      (k = 2 → Binary K n) ∧ (∀ T : Mat K n, Span p T → tr D = 0 → tr T = 0)
  conjugate : ∀ (p : Poly K) (D A : Mat K n), InImage p D → Similar D A → InImage p A
  -- Crawley-Boevey + scalar construction, with the trace restriction
  orbit : ∀ (D T : Mat K n) k, 2 ≤ k → Blocks D k → (tr D = 0 → tr T = 0) →
    Lin (Similar D) (if k = 2 then 4 else 3) T
  small : ∀ (p : Poly K) (D T : Mat K n), n < 8 → InImage p D → Blocks D 2 →
    (tr D = 0 → tr T = 0) → Span p T → Can p T (if n = 2 then 2 else 3)
  nilpotent : n = 2 → ∃ T : Mat K n, Span (.mul (.var 0) (.var 0)) T ∧
    ¬ Can (.mul (.var 0) (.var 0)) T 1
  traceGraph : 3 ≤ n → ∃ p : Poly K, Span p (scalar (n := n) 1) ∧
    ¬ Can p (scalar (n := n) 1) 2
  residualSpectrum : 8 ≤ n → Binary K n → ∃ (p : Poly K) (T : Mat K n),
    (∀ A : Mat K n, Span p A) ∧ tr T = 0 ∧ (Can p T 3 → ∃ m : K → Nat, Counts m n)

theorem main_of_inputs (I : Inputs K n) : Claim K n := by
  have bound (h : Nat) (h2 : 2 ≤ h) (h3 : 3 ≤ n → 3 ≤ h)
      (h4 : 8 ≤ n → Binary K n → 4 ≤ h) : Upper K n h := by
    intro p T hs
    by_cases nc : Noncentral n p
    · obtain ⟨D,k,hd,hk,kn,hb,bi,ht⟩ := I.generic p nc
      by_cases low : k = 2 ∧ n < 8
      · obtain ⟨r,hr,hl⟩ := I.small p D T low.2 hd (low.1 ▸ hb) (ht T hs) hs
        exact ⟨r, by split at hr <;> omega, hl⟩
      obtain ⟨A,c,ha,e⟩ := I.orbit D T k hk hb (ht T hs)
      refine ⟨if k = 2 then 4 else 3, ?_, A,c, fun i => I.conjugate p D _ hd (ha i),e⟩
      split
      · exact h4 (by omega) (bi (by omega))
      · exact h3 (by omega)
    · obtain ⟨r,hr,hl⟩ := I.scalarLine p nc T hs
      exact ⟨r,by omega,hl⟩
  refine ⟨?_,?_,?_⟩
  · intro hn
    obtain ⟨T,hs,ht⟩ := I.nilpotent hn
    exact ⟨bound 2 (by decide) (by omega) (by omega), fun u => ht (u _ T hs)⟩
  · intro hn hb
    obtain ⟨p,hs,ht⟩ := I.traceGraph hn
    exact ⟨bound 3 (by decide) (by omega) (fun e b => False.elim (hb ⟨e,b⟩)),
      fun u => ht (u p _ hs)⟩
  · intro hn hb
    obtain ⟨p,T,hs,_,ht⟩ := I.residualSpectrum hn hb
    refine ⟨bound 4 (by decide) (by omega) (by omega), ?_⟩
    intro u
    obtain ⟨m,hm⟩ := ht (u p T (hs T))
    exact impossible_counts hn m hm

#print axioms impossible_counts
#print axioms main_of_inputs
end Width
