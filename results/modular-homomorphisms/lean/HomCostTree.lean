import HomCost

open scoped BigOperators

namespace HomCost

noncomputable section

/-- A finite arithmetic query tree. Every query node carries its actual input. -/
inductive Tree (Q : Type*) where
  | pure (answer : ℕ)
  | query (input : Q)
  | node {I : Type} [Fintype I] (children : I → Tree Q) (combine : (I → ℕ) → ℕ)

namespace Tree

variable {Q R : Type*}

def eval (oracle : Q → ℕ) : Tree Q → ℕ
  | .pure answer => answer
  | .query q => oracle q
  | @node _ _ _ children combine => combine fun i => eval oracle (children i)

def calls : Tree Q → ℕ
  | .pure _ => 0
  | .query _ => 1
  | @node _ I _ children _ => ∑ i : I, calls (children i)

def fits (size : Q → ℕ) (bound : ℕ) : Tree Q → Prop
  | .pure _ => True
  | .query q => size q ≤ bound
  | @node _ I _ children _ => ∀ i : I, fits size bound (children i)

def bind (substitute : Q → Tree R) : Tree Q → Tree R
  | .pure answer => .pure answer
  | .query q => substitute q
  | @node _ I inst children combine => @node _ I inst (fun i => bind substitute (children i)) combine

theorem eval_bind (oracle : R → ℕ) (substitute : Q → Tree R) (t : Tree Q) :
    eval oracle (bind substitute t) = eval (fun q => eval oracle (substitute q)) t := by
  induction t with
  | pure _ => rfl
  | query _ => rfl
  | node children combine ih =>
    simp only [bind, eval]
    congr 1
    funext i
    exact ih i

theorem fits_mono (size : Q → ℕ) (t : Tree Q) {m n : ℕ} (h : fits size m t)
    (hle : m ≤ n) : fits size n t := by
  induction t with
  | pure _ => trivial
  | query q => exact (show size q ≤ m from h).trans hle
  | node children combine ih => exact fun i => ih i (h i)

theorem bind_calls_le (size : Q → ℕ) (substitute : Q → Tree R) (t : Tree Q)
    {m L : ℕ} (fit : fits size m t) (h : ∀ q, size q ≤ m → calls (substitute q) ≤ L) :
    calls (bind substitute t) ≤ calls t * L := by
  induction t with
  | pure _ => simp [bind, calls]
  | query q => simpa [bind, calls] using h q fit
  | node children combine ih =>
    simp only [bind, calls, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => ih i (fit i)

theorem bind_fits (size : Q → ℕ) (size' : R → ℕ) (substitute : Q → Tree R) (t : Tree Q)
    {m M : ℕ} (fit : fits size m t) (h : ∀ q, size q ≤ m → fits size' M (substitute q)) :
    fits size' M (bind substitute t) := by
  induction t with
  | pure _ => trivial
  | query q => exact h q fit
  | node children combine ih => exact fun i => ih i (fit i)

theorem node_calls_le {I : Type} [Fintype I] (children : I → Tree Q) (f : (I → ℕ) → ℕ)
    (L : ℕ) (h : ∀ i, calls (children i) ≤ L) :
    calls (.node children f) ≤ Fintype.card I * L := by
  calc
    _ ≤ ∑ _i : I, L := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

end Tree

/-- A polynomial number of leaves and a linear bound on each leaf size. -/
def PolyBound {Q R : Type*} (inputSize : Q → ℕ) (outputSize : R → ℕ) (build : Q → Tree R) : Prop :=
  ∃ C D K : ℕ, ∀ q, (build q).calls ≤ C * (inputSize q + 1) ^ D ∧
    (build q).fits outputSize (K * (inputSize q + 1))

/-- Substitution preserves these bounds, so any fixed finite composition does as well. -/
theorem PolyBound.bind {Q R S : Type*} {sizeQ : Q → ℕ} {sizeR : R → ℕ} {sizeS : S → ℕ}
    {build : Q → Tree R} {expand : R → Tree S}
    (hbuild : PolyBound sizeQ sizeR build) (hexpand : PolyBound sizeR sizeS expand) :
    PolyBound sizeQ sizeS (fun q => (build q).bind expand) := by
  obtain ⟨C, D, K, h⟩ := hbuild
  obtain ⟨C', D', K', h'⟩ := hexpand
  have pad (q : Q) (r : R) (hr : sizeR r ≤ K * (sizeQ q + 1)) :
      sizeR r + 1 ≤ (K + 1) * (sizeQ q + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨C * (C' * (K + 1) ^ D'), D + D', K' * (K + 1), fun q => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ (build q).calls * (C' * ((K + 1) * (sizeQ q + 1)) ^ D') :=
        Tree.bind_calls_le sizeR expand _ (h q).2 (fun r hr =>
          (h' r).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pad q r hr) _)))
      _ ≤ (C * (sizeQ q + 1) ^ D) * (C' * ((K + 1) * (sizeQ q + 1)) ^ D') :=
        Nat.mul_le_mul_right _ (h q).1
      _ = _ := by
        rw [Nat.mul_pow, Nat.pow_add]
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · rw [Nat.mul_assoc]
    exact Tree.bind_fits sizeR sizeS expand _ (h q).2 (fun r hr =>
      Tree.fits_mono sizeS _ (h' r).2 (Nat.mul_le_mul_left _ (pad q r hr)))

/-- A fixed finite collection of polynomial query expressions remains polynomial. -/
theorem PolyBound.node {Q R : Type*} {I : Type} [Fintype I]
    (sizeQ : Q → ℕ) (sizeR : R → ℕ) (build : I → Q → Tree R)
    (combine : (I → ℕ) → ℕ) (hbuild : ∀ i, PolyBound sizeQ sizeR (build i)) :
    PolyBound sizeQ sizeR (fun q => .node (fun i => build i q) combine) := by
  classical
  choose C D K h using hbuild
  let maxC := Finset.univ.sup C
  let maxD := Finset.univ.sup D
  let maxK := Finset.univ.sup K
  refine ⟨Fintype.card I * maxC, maxD, maxK, fun q => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ Fintype.card I * (maxC * (sizeQ q + 1) ^ maxD) := by
        apply Tree.node_calls_le
        intro i
        exact (h i q).1.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ i))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.le_sup (Finset.mem_univ i))))
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · intro i
    exact Tree.fits_mono sizeR _ (h i q).2
      (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))

end

end HomCost
