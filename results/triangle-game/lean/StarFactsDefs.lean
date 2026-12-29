import StarGameDefs
import AssemblyDefs
import Chance
import Symmetry

/-!
# From the star to the numbers of section 6: definitions

One partner `w` of the centre. Its leaves are indexed by the turns of their joins. All joins up to the time `N` of the
star are used; there is no earlier stop.
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg)
open StarTwins (rect starAt nbr)
open TestRule
open scoped Classical

variable {V S κ : Type} [Fintype V] [Fintype S] [Fintype κ]

/-- The vertices outside all classes: `W` and `V₀`. -/
noncomputable def outside (B : κ → Finset V) : Finset V := univ.filter fun y => ∀ k, y ∉ B k

/-- The classes: disjoint, not empty, outside `W`, and each inside `F` or disjoint from `F`. -/
structure Classes (B : κ → Finset V) (inC : κ → Bool) (W F : Finset V) : Prop where
  ne : ∀ k, (B k).Nonempty
  disj : ∀ k l, k ≠ l → Disjoint (B k) (B l)
  outW : ∀ k, Disjoint W (B k)
  inF : ∀ k, inC k = false → B k ⊆ F
  offF : ∀ k, inC k = true → Disjoint (B k) F

/-- Free partners at time `t`. -/
noncomputable def Fr (St : ℕ → State V S) (t : ℕ) (y : V) : Finset V := nbr (St t).free y

/-- `X(w,z)·q` of section 4 at the time `t`: how much `N(z) ∩ F(w)` has above chance, summed over the classes. -/
noncomputable def above (St : ℕ → State V S) (B : κ → Finset V) (t : ℕ) (w z : V) : ℝ :=
  Chance.exc (fun y => nbr (St t).maker y) B univ (Fr St t w) z

/-- The leaves of `w` in the classes, by the turns of their joins. -/
noncomputable def kept (u v : ℕ → V) (N : ℕ) (B : κ → Finset V) (w : V) : Finset ℕ :=
  (joins u v N w).filter fun t => ∃ k, leaf u v w t ∈ B k

/-- The joins of `w` that break (L4): `X(w,z) > 2ν` or `X(z,w) > 2ν` just before the join. -/
noncomputable def badJoins (St : ℕ → State V S) (u v : ℕ → V) (N : ℕ) (B : κ → Finset V) (q : ℕ) (ν : ℝ) (w : V) :
    Finset ℕ := (kept u v N B w).filter fun t =>
  2 * ν * q < above St B t w (leaf u v w t) ∨ 2 * ν * q < above St B t (leaf u v w t) w

/-- The class of a kept leaf. -/
noncomputable def classOf {u v : ℕ → V} {N : ℕ} {B : κ → Finset V} {w : V} (i : kept u v N B w) : κ :=
  (mem_filter.1 i.2).2.choose

/-- `Σ (o_i(B_j) - o_j(B_i))⁺` over the pairs of leaves `j ≤ i`: `o_i` is the share of a class that is free to `z_i`
just before the join of `z_i`. -/
noncomputable def asym (St : ℕ → State V S) (u v : ℕ → V) (N : ℕ) (B : κ → Finset V) (w : V) : ℝ :=
  ∑ j : kept u v N B w, ∑ i : kept u v N B w, if j ≤ i then
    max 0 (Symmetry.share (Fr St) B i (leaf u v w i) (classOf j) -
      Symmetry.share (Fr St) B j (leaf u v w j) (classOf i)) else 0

/-- **A good partner `w`:** it breaks none of the bounds (L2), one for each class, nor (L2') for the vertices outside the
classes; it has few bad joins; openness is symmetric up to `σ` (steps 1 to 3 of (L5)); and it has enough neighbours in
`F`. `κ₁ q` is the error of (L2') and `κ₂ q²` that of (L2). -/
structure Good (q : ℕ) (η c₀ κ₁ κ₂ ν β σ stop : ℝ) (N : ℕ) (St : ℕ → State V S) (u v : ℕ → V) (B : κ → Finset V)
    (F : Finset V) (Sq : ℝ) (w : V) : Prop where
  rows : ∀ k, ¬ Breaks q η (κ₂ * (q : ℝ) ^ 2) N St u v (B k) w
  crowd_out : ¬ Crowds q c₀ (κ₁ * q) N St (outside B) w
  few : ((badJoins St u v N B q ν w).card : ℝ) ≤ β * q
  sym : asym St u v N B w ≤ σ * (q : ℝ) ^ 2
  inner : (Sq - stop) * q ≤ ((nbr (St N).maker w ∩ F).card : ℝ)

/-- **The numbers of `w`.** The leaves are the turns in `kept`; `o_i(k)`, `u_ik` are shares of the class `k`. -/
noncomputable def numbers (q : ℕ) (St : ℕ → State V S) (u v : ℕ → V) (N : ℕ) (B : κ → Finset V) (inC : κ → Bool)
    (ν Sq : ℝ) (w : V) : Assembly.Leaves (kept u v N B w) κ where
  q := q
  S := Sq
  inner i := !inC (classOf i)
  inC := inC
  V k := (B k).card / (q : ℝ) ^ 2
  e i j := min (Symmetry.share (Fr St) B i (leaf u v w i) (classOf j))
    (Symmetry.share (Fr St) B j (leaf u v w j) (classOf i))
  x i := (seen St u v w i).card / q
  c i := cl q St u v i / q
  s i := 1 - deg (St i).toPos (leaf u v w i) / q
  new i k := (news St u v w i ∩ B k).card / q
  rest i := (news St u v w i ∩ outside B).card / q
  f i k := (nbr (St i).maker (leaf u v w i) ∩ B k).card / q
  u i k := Symmetry.share (Fr St) B i w k
  bad i := decide (i.1 ∈ badJoins St u v N B q ν w)
  OF i := ∑ k, (if inC k then 0 else Symmetry.share (Fr St) B i (leaf u v w i) k) * ((B k).card / (q : ℝ) ^ 2)
  OC i := ∑ k, (if inC k then Symmetry.share (Fr St) B i (leaf u v w i) k else 0) * ((B k).card / (q : ℝ) ^ 2)

/-- The errors of `w`; `m` classes, `Z` the mass outside the classes over `q²`. -/
noncomputable def errors (m η ε₁ c₀ κ₁ κ₂ ν β σ stop Z : ℝ) : Assembly.Errors where
  η := η
  stop := stop + (2 * Z / c₀ + κ₁)
  row := m * κ₂
  leaf := m * κ₂
  free := ε₁
  sym := 2 * ν + (2 * Z / c₀ + κ₁) + β + σ
  rest := Z
  bad := β
  chance := 2 * ν

end StarGame
