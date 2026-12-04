import HomExplicitSAT

/-! Self-delimiting finite row-list input for the two relational counting oracles.
Repeated rows are allowed. The target and order of its finite signature are fixed. -/
namespace HomRelCode

open HomHardness HomExplicitSAT HomTransfer

variable {σ : Signature.{0}} {n m : ℕ}

structure Input (σ : Signature.{0}) where
  vertices : ℕ
  rows : ∀ r, List (Row σ r vertices)

structure Pins (σ : Signature.{0}) (m : ℕ) where
  query : Input σ
  fixAt : Fin query.vertices → Option (Fin m)

def vertexCode {n : ℕ} (x : Fin n) : Word := unary x.val
def rowCode {k n : ℕ} (x : Fin k → Fin n) : Word := (List.ofFn x).flatMap vertexCode
def tableCode {k n : ℕ} (xs : List (Fin k → Fin n)) : Word :=
  unary xs.length ++ xs.flatMap rowCode

def codeRows (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n)) : Word :=
  symbols.flatMap fun r => tableCode (rows r)

def Input.encode (symbols : List σ.Symbol) (g : Input σ) : Word :=
  unary g.vertices ++ codeRows symbols g.rows

def optCode {m : ℕ} : Option (Fin m) → Word
  | none => [false]
  | some x => true :: vertexCode x

def Pins.encode (symbols : List σ.Symbol) (g : Pins σ m) : Word :=
  g.query.encode symbols ++ (List.ofFn g.fixAt).flatMap optCode

private theorem vertex_prefix {n : ℕ} : PrefixCode (@vertexCode n) := by
  intro i j u v h
  obtain ⟨he,hu⟩ := unary_prefix _ _ u v h
  exact ⟨Fin.ext he,hu⟩

private theorem row_prefix {k n : ℕ} : PrefixCode (@rowCode k n) := by
  intro x y u v h
  obtain ⟨he,hu⟩ := fixed_prefix vertex_prefix (List.ofFn x) (List.ofFn y) (by simp) _ _ h
  exact ⟨List.ofFn_injective he,hu⟩

private theorem opt_prefix {m : ℕ} : PrefixCode (@optCode m) := by
  rintro (x|x) (y|y) u v h <;> simp_all [optCode]
  obtain ⟨he,hu⟩ := vertex_prefix x y u v h
  exact ⟨he,hu⟩

private theorem rows_prefix (symbols : List σ.Symbol) (x y : ∀ r, List (Row σ r n))
    (u v : Word) (he : codeRows symbols x ++ u = codeRows symbols y ++ v) :
    (∀ r ∈ symbols, x r = y r) ∧ u = v := by
  induction symbols generalizing u v with
  | nil => simp_all [codeRows]
  | cons r rs ih =>
    simp only [codeRows, List.flatMap_cons, List.append_assoc] at he
    obtain ⟨hr,ht⟩ := list_prefix row_prefix (x r) (y r) _ _ he
    obtain ⟨hrs,hu⟩ := ih u v ht
    exact ⟨fun z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hr) (hrs z),hu⟩

theorem input_prefix (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    PrefixCode (Input.encode symbols) := by
  rintro ⟨n,x⟩ ⟨n',y⟩ u v h
  simp only [Input.encode, List.append_assoc] at h
  obtain ⟨rfl,he⟩ := unary_prefix _ _ _ _ h
  obtain ⟨hr,hu⟩ := rows_prefix symbols x y u v he
  exact ⟨by rw [funext fun r => hr r (hs r)],hu⟩

theorem pins_prefix (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) :
    PrefixCode (Pins.encode (m := m) symbols) := by
  rintro ⟨g,x⟩ ⟨g',x'⟩ u v h
  simp only [Pins.encode, List.append_assoc] at h
  obtain ⟨rfl,he⟩ := input_prefix symbols hs _ _ _ _ h
  obtain ⟨hr,hu⟩ := fixed_prefix opt_prefix (List.ofFn x) (List.ofFn x') (by simp) _ _ he
  obtain rfl := List.ofFn_injective hr
  exact ⟨rfl,hu⟩

def prefix_injective {A : Type} {enc : A → Word} (h : PrefixCode enc) : Function.Injective enc :=
  fun _ _ he => (h _ _ [] [] (by simpa using he)).1

noncomputable def plainProblem (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r m))
    (q : ℕ) : CountingProblem :=
  ⟨Input σ, Input.encode symbols, fun x => Nat.card {f : Fin x.vertices → Fin m // Preserves (source x.rows) (target bad) f} % q⟩

noncomputable def pinnedProblem (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r m))
    (p : ℕ) : CountingProblem :=
  ⟨Pins σ m, Pins.encode symbols, fun x =>
    Nat.card (PinnedHom (source x.query.rows) (target bad) (pinValue x.fixAt)) % p⟩

theorem plainOracle (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r m)) (q : ℕ) :
    GivesAnswers (plainProblem symbols bad q) (standardOracle (plainProblem symbols bad q)) :=
  givesAnswers_of_injective _ (prefix_injective (input_prefix symbols hs))

theorem pinnedOracle (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r m)) (p : ℕ) :
    GivesAnswers (pinnedProblem symbols bad p) (standardOracle (pinnedProblem symbols bad p)) :=
  givesAnswers_of_injective _ (prefix_injective (pins_prefix symbols hs))

private theorem rows_lower (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n)) :
    rowCount symbols rows ≤ (codeRows symbols rows).length := by
  induction symbols with
  | nil => simp [rowCount,codeRows]
  | cons r rs ih =>
    simp only [rowCount,codeRows,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
    apply Nat.add_le_add _ ih
    simp [tableCode,unary]

theorem input_size_le (symbols : List σ.Symbol) (g : Pins σ m) :
    g.query.vertices + rowCount symbols g.query.rows + 1 ≤ (g.encode symbols).length := by
  have h := rows_lower symbols g.query.rows
  simp only [Pins.encode, Input.encode, List.length_append, unary, List.length_replicate,
    List.length_singleton]
  omega

theorem toSAT_value [Finite σ.Symbol] (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r m)) (p : ℕ) (g : Pins σ m) :
    (pinnedProblem symbols bad p).value g =
      (satProblem p).value (compile symbols g.query.rows bad (explicitPins g.fixAt)) :=
  count_compiled p symbols hs g.query.rows bad g.fixAt

/-- The actual query bit length is bounded by a quadratic in the actual input bit length. -/
theorem toSAT_quadratic (symbols : List σ.Symbol) (bad : ∀ r, List (Row σ r m))
    (a b : ℕ) (ha : ∀ r, σ.arity r ≤ a) (hb : ∀ r, (bad r).length ≤ b) (g : Pins σ m) :
    (compile symbols g.query.rows bad (explicitPins g.fixAt)).encode.length ≤
      (m+2+(m*m+2+b)*(2+(m+2+a)*(m+3))) * (g.encode symbols).length^2 :=
  (encoded_size _ _ _ _ _ _ ha hb).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_size_le symbols g) 2))

end HomRelCode

#print axioms HomRelCode.plainOracle
#print axioms HomRelCode.pinnedOracle
#print axioms HomRelCode.toSAT_value
#print axioms HomRelCode.toSAT_quadratic
