import Labels
namespace LV
variable {n : Nat}

/-- Signs are bits, false = + and true = −. Products are xor.
The middle product appears here before its alternating minus sign. -/
def Uniform (k : Nat) (f : Sub n → Bool) : Prop :=
  ∀ (u : Sub n) (x y z t : Fin n), card u + 2 = k →
  x < y → y < z → z < t → ¬ u x → ¬ u y → ¬ u z → ¬ u t →
  let p := fun i j => f (addPoint (addPoint u i) j)
  let a := p x y ^^ p z t
  let b := p x z ^^ p y t
  let c := p x t ^^ p y z
  a = b ∨ b = c

noncomputable def reverseOne (f : Sub n → Bool) (s u : Sub n) : Bool := by
  classical
  exact if u = s then !(f u) else f u

variable {A : Board n}

theorem relabel (a : Labels A) (law : Laws A) (reg : Regular A) (k : Nat) :
    Uniform k (fun u => A.f (a.encode u)) ↔ rowGP A k := by
  constructor
  · intro h s x y z t hk hxy hyz hzt hx hy hz ht
    let u := a.decode s
    have e : a.encode u = s := a.round law _
    have avoid (x) (hx : ¬ A.has s x) : ¬ u (a.index x) := by
      rw [← a.mem law, e]
      exact hx
    have size : card u + 2 = k := by rw [← a.counted law reg, e, hk]
    have g := h u _ _ _ _ size ((a.order _ _).mp hxy) ((a.order _ _).mp hyz)
      ((a.order _ _).mp hzt) (avoid _ hx) (avoid _ hy) (avoid _ hz) (avoid _ ht)
    simpa only [a.add law, a.right, e, GP, pair] using g
  · intro h u x y z t hk hxy hyz hzt hx hy hz ht
    have lt (i j) (h : i < j) : A.lt (a.point i) (a.point j) := by
      rw [a.order, a.left, a.left]; exact h
    have avoid (i) (hi : ¬ u i) : ¬ A.has (a.encode u) (a.point i) := by
      rw [a.mem law, a.left]; exact hi
    have g := h (a.encode u) _ _ _ _ (by rw [a.counted law reg, hk])
      (lt _ _ hxy) (lt _ _ hyz) (lt _ _ hzt)
      (avoid _ hx) (avoid _ hy) (avoid _ hz) (avoid _ ht)
    simpa only [a.add law, GP, pair] using g

theorem flipped (a : Labels A) (law : Laws A) (reg : Regular A) (k : Nat) (s : Sub n) :
    Uniform k (reverseOne (fun u => A.f (a.encode u)) s) ↔
      rowGP (flip A (a.encode s)) k := by
  let a' : Labels (flip A (a.encode s)) :=
    ⟨a.point, a.index, a.left, a.right, a.order, a.empty, a.none, a.zero⟩
  have L : Laws (flip A (a.encode s)) :=
    ⟨law.ext, law.put, law.cut, law.linear, law.asymm⟩
  have R : Regular (flip A (a.encode s)) :=
    ⟨reg.bound, reg.inward, reg.outward, reg.twice, reg.trans, reg.swap, reg.inside, reg.outside⟩
  have eq (u) : a'.encode u = a.encode u := by
    apply law.ext
    intro x
    exact (a'.mem L u x).trans (a.mem law u x).symm
  rw [← relabel a' L R]
  apply iff_of_eq
  apply congrArg (Uniform k)
  funext u
  rw [eq]
  by_cases e : u = s
  · simp [flip, reverseOne, e]
  · have ne := mt (a.unique law u s).mp e
    simp [flip, reverseOne, e, ne]

def witness (u : Sub 96) := example96.f (layout.encode u)

/-- A concrete uniform sign assignment on rank 53 of Fin 96.
No reversal at a single basis is a uniform sign assignment. -/
theorem counterexample :
    Uniform 53 witness ∧
    ∀ b : Sub 96, card b = 53 → ¬ Uniform 53 (reverseOne witness b) := by
  have law : Laws example96 :=
    joinLaws _ pos (joinLaws _ w2 (joinLaws _ w1 seedLaws))
  have reg : Regular example96 :=
    regular pos (regular w2 (regular w1 (goodSeed checked).toRegular))
  refine ⟨(relabel layout law reg _).mpr noMutation.1, ?_⟩
  intro b hb h
  exact noMutation.2 _ ((layout.counted law reg b).trans hb)
    ((flipped layout law reg _ b).mp h)

#print axioms counterexample
end LV
