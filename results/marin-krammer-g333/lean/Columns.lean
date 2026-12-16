import Specialize

/- Independent column description in the basis v, X₀,…,X₂, A₀,…,A₂, P, Q.
   Columns start in slot zero. Place each in its slot after forming the sum.
   Addition is concatenation, u n multiplies by uⁿ and d by -q/u. -/
namespace Marin.Explicit.Columns
def e (i : Ix) : Code := [⟨i,0,0,0,1⟩]
def col (j : Ix) (x : Code) : Code := x.map fun t => {t with j}
def v := e 0
def X (i : Fin 3) := e ⟨1 + i.val, by omega⟩
def A (i : Fin 3) := e ⟨4 + i.val, by omega⟩
def P := e 7
def Q := e 8
def u (n : ℤ) := scale 0 n 1
def d := scale 1 (-1) (-1)
def neg := scale 0 0 (-1)
def ℓ := u (-3)

def S : Code :=
  let cv := u (-3) (d (d (v ++ neg (u 2 v))) ++ neg (d (u 1 v)))
  col 0 (ℓ v) ++ (List.finRange 3).flatMap (fun i =>
    col (1+i.val : ℕ) (A i) ++ col (4+i.val : ℕ) (X i ++ d (A i) ++ neg (d v))) ++
    col 7 (u 1 Q) ++ col 8 (u (-1) P ++ d Q ++ cv)

def T (i : Fin 3) : Code :=
  let j := i-1
  let k := i+1
  let ak := u (-1) (A j) ++ d (A k) ++ neg (d (u (-2) (A i)))
  let y := X k ++ neg (d v) ++ d (A k)
  let x (r : Fin 3) (a : Code) := col (1+r.val : ℕ) a
  let a (r : Fin 3) (z : Code) := col (4+r.val : ℕ) z
  col 0 (X i) ++
    x i (v ++ d (X i) ++ neg (d (ℓ (A i)))) ++ x j P ++
    x k (Q ++ d y ++ neg (d (u (-1) (A i))) ++ d (X i) ++ neg (d ak)) ++
    a i (ℓ (A i)) ++ a j (u 1 (A k)) ++ a k ak ++
    col 7 (X j ++ d P ++ neg (d (u 1 (ℓ (A i))))) ++ col 8 y

def columns : Fin 4 → Code
  | 0 => S
  | 1 => T 0
  | 2 => T 1
  | 3 => T 2

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
theorem matching : ∀ i, check (letter (i,true)) (columns i) = true ∧
    (columns i).all (fun t => decide (0 ≤ t.a)) = true := by decide +kernel

noncomputable section
theorem generic_columns (i : Fin 4) : gen generic i = readM generic (columns i) :=
  checked generic (matching i).1

theorem formal_columns (i : Fin 4) : formal [(i,true)] = entries chartQ (mono 0) (columns i) := by
  apply Matrix.map_injective (show Function.Injective toFrac from IsFractionRing.injective _ _)
  change toFrac.mapMatrix (formal [(i,true)]) = toFrac.mapMatrix (entries chartQ (mono 0) (columns i))
  rw [formal, orbit_map, entries_map]
  change orbit (toFrac chartQ) formalVars.u [(i,true)] =
    entries (toFrac chartQ) formalVars.u (columns i)
  rw [← formal_q, entries_vars _ _ (matching i).2, orbit_vars, cons, nil, mul_one]
  exact checked formalVars (matching i).1

variable {F : Type} [Field F] [CharZero F] (m : F)
def generator (i : Fin 4) : Mat (PowerSeries F) :=
  entries (-(exponential 1 - exponential (-1)) * exponential (-m / 3))
    (fun b => exponential (-(b : F) * m / 3)) (columns i)

theorem generator_eq (i : Fin 4) :
    representation m (braid.eval [(i,true)]) = generator m i := by
  rw [braid_eval]
  change atParameter m [(i,true)] = _
  rw [← subst_formal, formal_columns, entries_map]
  have h : ∀ b, substitute m (mono 0 b) = exponential (-(b : F) * m / 3) := by
    intro b; simp [subst_mono, neg_div]
  rw [chartQ, map_mul, map_neg, map_sub, h, funext h, subst_mono, subst_mono]
  simp [generator]

theorem faithful_columns (hm : ∀ r : ℚ, m ≠ r) :
    (∀ i, representation m (braid.eval [(i,true)]) = generator m i) ∧
    (∀ x y, representation m (braid.mul x y) = representation m x * representation m y) ∧
    Function.Injective (representation m) :=
  ⟨generator_eq m, representation_mul m, injective m hm⟩

#print axioms faithful_columns
end
end Marin.Explicit.Columns
