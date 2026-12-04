import HomHardness
import Mathlib.Data.List.OfFn

/-! Prefix-free encodings and the actual oracles in the cited hardness theorem. -/
namespace HomHardness

def PrefixCode {α : Type} (encode : α → Word) : Prop :=
  ∀ (x y : α) (u v : Word), encode x ++ u = encode y ++ v → x = y ∧ u = v

theorem unary_prefix : PrefixCode unary := by
  intro x
  induction x with
  | zero =>
    intro y u v h
    cases y <;> simp_all [unary, List.replicate_succ]
  | succ x ih =>
    intro y u v h
    cases y with
    | zero => simp [unary, List.replicate_succ] at h
    | succ y =>
      have h' : unary x ++ u = unary y ++ v := by
        simpa [unary, List.replicate_succ] using h
      obtain ⟨rfl, rfl⟩ := ih y u v h'
      exact ⟨rfl, rfl⟩

theorem fixed_prefix {α : Type} {encode : α → Word}
    (hc : PrefixCode encode) (xs ys : List α) (hlen : xs.length = ys.length)
    (u v : Word) (h : xs.flatMap encode ++ u = ys.flatMap encode ++ v) :
    xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, ht⟩ := hc x y _ _ h
      obtain ⟨rfl, rfl⟩ := ih ys (by simpa using hlen) ht
      exact ⟨rfl, rfl⟩

theorem list_prefix {α : Type} {encode : α → Word} (hc : PrefixCode encode) :
    PrefixCode (fun xs : List α => unary xs.length ++ xs.flatMap encode) := by
  intro xs ys u v h
  simp only [List.append_assoc] at h
  obtain ⟨hl, ht⟩ := unary_prefix _ _ _ _ h
  exact fixed_prefix hc xs ys hl u v ht

private theorem literal_prefix (n : ℕ) :
    PrefixCode (fun x : Fin n × Bool => unary x.1.val ++ [x.2]) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ u v h
  simp only [List.append_assoc] at h
  obtain ⟨hi, ht⟩ := unary_prefix _ _ _ _ h
  obtain rfl := Fin.ext hi
  simp only [List.singleton_append, List.cons.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  exact ⟨rfl, rfl⟩

theorem cnf_encode_injective : Function.Injective CNF.encode := by
  rintro ⟨n, xs⟩ ⟨m, ys⟩ h
  unfold CNF.encode at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, ht⟩ := unary_prefix _ _ _ _ h
  obtain ⟨hl, hm⟩ := unary_prefix _ _ _ _ ht
  have he := fixed_prefix (list_prefix (literal_prefix n)) xs ys hl [] [] (by simpa using hm)
  cases he.1
  rfl

private theorem rows_injective {l r : ℕ} (f g : Fin l → Fin r → Bool)
    (h : (List.ofFn fun i => List.ofFn (f i)).flatten =
         (List.ofFn fun i => List.ofFn (g i)).flatten) : f = g := by
  have hc : PrefixCode (fun a : Fin r → Bool => List.ofFn a) := by
    intro x y u v hp
    obtain ⟨ha, hb⟩ := List.append_inj hp (by simp)
    exact ⟨List.ofFn_injective ha, hb⟩
  have ht : (List.ofFn f).flatMap (fun a => List.ofFn a) =
            (List.ofFn g).flatMap (fun a => List.ofFn a) := by
    simpa [List.flatMap_def, List.map_ofFn, Function.comp_def] using h
  have he := fixed_prefix hc (List.ofFn f) (List.ofFn g) (by simp) [] [] (by simpa using ht)
  exact List.ofFn_injective he.1

theorem bipartite_encode_injective : Function.Injective BipartiteInput.encode := by
  rintro ⟨l, r, f⟩ ⟨l', r', g⟩ h
  unfold BipartiteInput.encode at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, ht⟩ := unary_prefix _ _ _ _ h
  obtain ⟨rfl, hm⟩ := unary_prefix _ _ _ _ ht
  cases rows_injective f g hm
  rfl

theorem givesAnswers_of_injective (B : CountingProblem) (hB : Function.Injective B.encode) :
    GivesAnswers B (standardOracle B) := by
  classical
  intro w n
  unfold standardOracle
  split
  next h =>
    constructor
    · intro e
      exact ⟨h.choose, h.choose_spec, Option.some.inj e⟩
    · rintro ⟨x, hx, hv⟩
      have he : h.choose = x := hB (h.choose_spec.trans hx.symm)
      simp [he, hv]
  next h =>
    constructor
    · simp
    · rintro ⟨x, hx, _⟩
      exact False.elim (h ⟨x, hx⟩)

theorem satOracle_correct (p : ℕ) :
    GivesAnswers (satProblem p) (standardOracle (satProblem p)) :=
  givesAnswers_of_injective _ cnf_encode_injective

theorem bisOracle_correct (p : ℕ) (l r : ZMod p) :
    GivesAnswers (bisProblem p l r) (standardOracle (bisProblem p l r)) :=
  givesAnswers_of_injective _ bipartite_encode_injective

end HomHardness

#print axioms HomHardness.cnf_encode_injective
#print axioms HomHardness.bipartite_encode_injective
#print axioms HomHardness.satOracle_correct
#print axioms HomHardness.bisOracle_correct
