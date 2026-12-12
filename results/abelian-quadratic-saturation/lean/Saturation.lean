import Std

namespace Saturation

abbrev Alphabet := Fin 1025
abbrev Word := Nat → Alphabet

/-- With an explicit common endpoint, differences telescope even for overlapping intervals. -/
def prefixCount (w : Word) (c : Alphabet) : Nat → Nat
  | 0 => 0
  | t + 1 => prefixCount w c t + if w t = c then 1 else 0

def inventory (w : Word) (a d : Nat) : Alphabet → Nat :=
  fun c => prefixCount w c (a+d) - prefixCount w c a

theorem prefix_mono (w : Word) (c : Alphabet) (a d : Nat) :
    prefixCount w c a ≤ prefixCount w c (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Exchanging the interval length and the shift preserves inventory equality. -/
theorem swap_length_shift (w : Word) (a d k : Nat) :
    inventory w a d = inventory w (a+k) d ↔
      inventory w a k = inventory w (a+d) k := by
  have eqEnd : a+k+d = a+d+k := by omega
  constructor <;> intro h <;> funext c <;> have hc := congrFun h c <;>
    simp only [inventory, eqEnd] at hc ⊢ <;>
    have h₁ := prefix_mono w c a d <;>
    have h₂ := prefix_mono w c a k <;>
    have h₃ := prefix_mono w c (a+d) k <;>
    have h₄ := prefix_mono w c (a+k) d <;>
    rw [eqEnd] at h₄ <;> omega

def separated (w : Word) (D : Nat) : Prop :=
  ∀ a d k, D ≤ d → d ≤ k → k ≤ d^4 →
    inventory w a d ≠ inventory w (a+k) d

/-- Bucket all starts with one inventory into clusters of diameter less than d. -/
theorem bucket_diameter {w : Word} {D a b d : Nat} (hs : separated w D)
    (hd : D ≤ d) (order : a ≤ b) (width : b-a ≤ d^4)
    (same : inventory w a d = inventory w b d) : b-a < d := by
  apply Nat.lt_of_not_ge
  intro h
  have ha : a + (b-a) = b := by omega
  exact hs a d (b-a) hd h width (by rwa [ha])

def squareSum (xs : List Int) : Int := (xs.map (fun x => x*x)).sum

/-- Summing (K−m)^2 ≥ 0 gives a support-size bound, with no division. -/
theorem support_step (xs : List Int) (K : Int) :
    2*K*xs.sum ≤ (xs.length : Int)*K*K + squareSum xs := by
  induction xs with
  | nil => simp [squareSum]
  | cons x xs ih =>
    have hsq := Int.sq_nonneg (K-x)
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ, squareSum,
      List.map_cons] at *
    grind

/-- Energy at most B*n² and interval mass at least n²/2 imply ≥ n²/(4B) types. -/
theorem support_bound (xs : List Int) (B n : Int) (hB : 0 < B)
    (mass : n*n ≤ 2*xs.sum) (energy : squareSum xs ≤ B*(n*n)) :
    n*n ≤ 4*B*(xs.length : Int) := by
  have h₁ := support_step xs (2*B)
  have h₂ := Int.mul_le_mul_of_nonneg_left mass (Int.le_of_lt hB)
  have h₃ : B*(n*n) ≤ B*(4*B*(xs.length : Int)) := by grind
  exact Int.le_of_mul_le_mul_left h₃ hB

def inventories (w : Word) (a n : Nat) : List (Alphabet → Nat) :=
  ((List.range n).flatMap fun i =>
    (List.range (n-i)).map fun j => inventory w (a+i) (j+1))

noncomputable def multiplicities (w : Word) (a n : Nat) : List Int := by
  classical
  let values := inventories w a n
  exact values.eraseDups.map fun v => (values.count v : Int)

/-- Adding an observation increments the sum once for each matching key. -/
private theorem sum_insert [DecidableEq α] (a : α) (xs keys : List α) :
    (keys.map fun k => ((a::xs).count k : Int)).sum =
      (keys.map fun k => (xs.count k : Int)).sum + keys.count a := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    by_cases h : a = k
    · subst k
      simp [List.count_cons_self, ih]
      omega
    · simp [List.count_cons_of_ne h, List.count_cons_of_ne (Ne.symm h), ih]
      omega

private theorem counted_mass [DecidableEq α] (xs keys : List α)
    (covers : ∀ x ∈ xs, x ∈ keys) :
    (xs.length : Int) ≤ (keys.map fun k => (xs.count k : Int)).sum := by
  induction xs with
  | nil =>
    have zero : (keys.map (fun _ => (0 : Int))).sum = 0 := by
      induction keys with
      | nil => rfl
      | cons k ks ih => simpa using ih (fun _ hx => by simp at hx)
    simp [zero]
  | cons a xs ih =>
    have tail := ih (fun x hx => covers x (by simp [hx]))
    have ha := covers a (by simp)
    have hc : 0 < keys.count a := List.count_pos_iff.mpr ha
    rw [sum_insert]
    simp only [List.length_cons, Int.natCast_succ]
    omega

private theorem interval_lengths (n : Nat) :
    2 * ((List.range n).map (fun i => n-i)).sum = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Nat.sub_zero]
    simp only [Function.comp_def, Nat.succ_sub_succ_eq_sub]
    grind

theorem interval_mass (w : Word) (a n : Nat) :
    (n : Int)*n ≤ 2*(multiplicities w a n).sum := by
  classical
  let xs := inventories w a n
  have h := counted_mass xs xs.eraseDups (fun _ hx => List.mem_eraseDups.mpr hx)
  have hl : xs.length = ((List.range n).map (fun i => n-i)).sum := by
    simp [xs, inventories, List.length_flatMap]
  have hn := interval_lengths n
  rw [← hl] at hn
  have hi : 2*(xs.length : Int) = (n : Int)*(n+1) := by exact_mod_cast hn
  change (n : Int)*n ≤ 2*(xs.eraseDups.map (fun k => (xs.count k : Int))).sum
  grind

def rich (w : Word) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ a n : Nat,
    (n : Int)*n ≤ C*((multiplicities w a n).length : Int)

/-- The remaining construction and collision-energy obligations are explicit. -/
theorem main_of_inputs {D : Nat}
    (construct : ∃ w, separated w D)
    (collisionEnergy : ∀ (w : Word), separated w D → ∀ (a n : Nat),
      squareSum (multiplicities w a n) ≤ (4*(D : Int)+17)*((n : Int)*n)) :
    ∃ w, rich w := by
  obtain ⟨w, hw⟩ := construct
  refine ⟨w, 16*D+68, by omega, ?_⟩
  intro a n
  have h := support_bound (multiplicities w a n) (4*(D : Int)+17) n
    (by omega) (interval_mass w a n) (collisionEnergy w hw a n)
  push_cast
  grind

#print axioms swap_length_shift
#print axioms bucket_diameter
#print axioms support_bound
#print axioms interval_mass
#print axioms main_of_inputs
end Saturation
