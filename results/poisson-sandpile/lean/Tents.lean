import Std

/-!
Integer tents for the repair of sparse marks.
The Laplacian is the sum of the two neighbour increments along each axis.
All lists of requests retain multiplicities. Only the global upper bound
by one needs uniqueness of endpoints within a coordinate.
-/

namespace Sandpile.Tents

def second (f : Int → Int) (u : Int) : Int :=
  f (u + 1) + f (u - 1) - 2 * f u

def spike (p u : Int) : Int := if p = u then 1 else 0

/-- Clipping below at zero implements the extension outside [a,b]. -/
def tent (a z b u : Int) : Int :=
  max 0 (min (min (u - a) (b - u)) (min (z - a) (b - z)))

theorem tent_nonneg (a z b u : Int) : 0 ≤ tent a z b u := by
  unfold tent
  omega

theorem tent_outside {a z b u : Int} (h : u ≤ a ∨ b ≤ u) : tent a z b u = 0 := by
  unfold tent
  omega

theorem tent_inside {a z b u : Int} (ha : a ≤ z) (hb : z ≤ b)
    (hu : a ≤ u) (hv : u ≤ b) :
    tent a z b u = min (min (u - a) (b - u)) (min (z - a) (b - z)) := by
  unfold tent
  omega

private def ramp (p u : Int) : Int := max 0 (u - p)

private theorem second_ramp (p u : Int) : second (ramp p) u = spike p u := by
  unfold second ramp spike
  split <;> omega

/-- Four slope changes. No order between z and its reflection is needed. -/
private theorem tent_ramps {a z b : Int} (ha : a ≤ z) (hb : z ≤ b) (u : Int) :
    tent a z b u = ramp a u + ramp b u - ramp z u - ramp (a + b - z) u := by
  unfold tent ramp
  omega

/-- Coincident points contribute separately, including a double apex. -/
theorem second_tent {a z b : Int} (ha : a ≤ z) (hb : z ≤ b) (u : Int) :
    second (tent a z b) u =
      spike a u + spike b u - spike z u - spike (a + b - z) u := by
  rw [← second_ramp, ← second_ramp, ← second_ramp, ← second_ramp]
  simp only [second, tent_ramps ha hb]
  omega

/-- For unordered input the clipped tent is identically zero. -/
theorem second_tent_all (a z b u : Int) :
    second (tent a z b) u =
      if a ≤ z ∧ z ≤ b then
        spike a u + spike b u - spike z u - spike (a + b - z) u
      else 0 := by
  split
  · next h => exact second_tent h.1 h.2 u
  · next h =>
      have hz (t : Int) : tent a z b t = 0 := by unfold tent; omega
      simp [second, hz]

/-- Weak inequalities also cover collapsed tents. -/
structure Request where
  a : Int
  z : Int
  b : Int
  left : a ≤ z
  right : z ≤ b

def endpoints (rs : List Request) : List Int := rs.flatMap fun r => [r.a, r.b]
def centers (rs : List Request) : List Int := rs.map Request.z
def reflections (rs : List Request) : List Int := rs.map fun r => r.a + r.b - r.z

def g (rs : List Request) (u : Int) : Int :=
  (rs.map fun r => tent r.a r.z r.b u).sum

theorem g_nonneg (rs : List Request) (u : Int) : 0 ≤ g rs u := by
  induction rs with
  | nil => simp [g]
  | cons r rs ih =>
    have ht := tent_nonneg r.a r.z r.b u
    simp only [g, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem count_step (p u : Int) (ps : List Int) :
    ((p :: ps).count u : Int) = spike p u + (ps.count u : Int) := by
  simp only [List.count_cons, beq_iff_eq, spike]
  split <;> omega

/-- Positive and negative atoms counted with multiplicity, even across requests. -/
def charge (rs : List Request) (u : Int) : Int :=
  ((endpoints rs).count u : Int) - ((centers rs).count u : Int) -
    ((reflections rs).count u : Int)

theorem second_g (rs : List Request) (u : Int) : second (g rs) u = charge rs u := by
  induction rs with
  | nil => simp [g, second, charge, centers, endpoints, reflections]
  | cons r rs ih =>
    have ht := second_tent r.left r.right u
    simp only [second, g, List.map_cons, List.sum_cons, charge, endpoints,
      List.flatMap_cons, List.cons_append, List.nil_append, centers, reflections,
      count_step] at ht ih ⊢
    omega

private theorem count_le_one {ps : List Int} (hn : ps.Nodup) (u : Int) :
    ps.count u ≤ 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp hn
    simp only [List.count_cons, beq_iff_eq]
    split
    · next h => subst u; simp [List.count_eq_zero_of_not_mem hp]
    · exact ih ht

theorem charge_le_one {rs : List Request} (hu : (endpoints rs).Nodup) (u : Int) :
    charge rs u ≤ 1 := by
  have h := count_le_one hu u
  unfold charge
  omega

theorem charge_le_neg {rs : List Request} {u : Int} {m : Nat}
    (he : u ∉ endpoints rs) (hm : m ≤ (centers rs).count u) :
    charge rs u ≤ -(m : Int) := by
  unfold charge
  rw [List.count_eq_zero_of_not_mem he]
  omega

theorem endpoint_of_charge_pos {rs : List Request} {u : Int}
    (hp : 0 < charge rs u) : u ∈ endpoints rs := by
  apply List.count_pos_iff.mp
  unfold charge at hp
  omega

/-! The lattice and the touching inequality. -/

abbrev Site (d : Nat) := Fin d → Int
abbrev Family (d : Nat) := Fin d → List Request

variable {d : Nat}

def shift (x : Site d) (j : Fin d) (t : Int) : Site d :=
  fun k => if k = j then x k + t else x k

def axisDiff (h : Site d → Int) (x : Site d) (j : Fin d) : Int :=
  h (shift x j 1) + h (shift x j (-1)) - 2 * h x

def laplacian (h : Site d → Int) (x : Site d) : Int :=
  ((List.finRange d).map (axisDiff h x)).sum

private theorem sum_nonpos (f : Fin d → Int) (js : List (Fin d))
    (hf : ∀ j ∈ js, f j ≤ 0) : (js.map f).sum ≤ 0 := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hj := hf j (by simp)
    have ht := ih fun k hk => hf k (List.mem_cons_of_mem j hk)
    rw [List.map_cons, List.sum_cons]
    omega

private theorem sum_le_at (f : Fin d → Int) (i : Fin d) (js : List (Fin d))
    (hn : js.Nodup) (hi : i ∈ js) (hf : ∀ j, j ≠ i → f j ≤ 0) :
    (js.map f).sum ≤ f i := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases h : j = i
    · subst j
      have hs := sum_nonpos f js fun k hk => hf k (by
        intro e
        exact hj (e ▸ hk))
      omega
    · have hi' := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      have hs := ih ht hi'
      have hl := hf j h
      omega

/-- A univariate upper bound that agrees at x controls the whole Laplacian.
All other axes contribute nonpositive second differences. -/
theorem laplacian_le_of_touch {h : Site d → Int} {x : Site d} {i : Fin d}
    {f : Int → Int} (hle : ∀ y, h y ≤ f (y i)) (heq : h x = f (x i)) :
    laplacian h x ≤ second f (x i) := by
  have other (j : Fin d) (hj : j ≠ i) : axisDiff h x j ≤ 0 := by
    have hp := hle (shift x j 1)
    have hm := hle (shift x j (-1))
    simp only [shift, ite_eq_right (Ne.symm hj)] at hp hm
    unfold axisDiff
    omega
  have along : axisDiff h x i ≤ second f (x i) := by
    have hp := hle (shift x i 1)
    have hm := hle (shift x i (-1))
    simp only [shift, ite_true, ← Int.sub_eq_add_neg] at hp hm
    unfold axisDiff second
    omega
  exact Int.le_trans (sum_le_at _ i _ (List.nodup_finRange d)
    (List.mem_finRange i) other) along

/-! Coordinate minima and the bounds used for each isolated candidate. -/

private def values (R : Family d) (x : Site d) : List Int :=
  (List.finRange d).map fun i => g (R i) (x i)

private theorem value_mem (R : Family d) (x : Site d) (i : Fin d) :
    g (R i) (x i) ∈ values R x :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- For positive dimension take the minimum over every coordinate. -/
def hC (hd : 0 < d) (R : Family d) (x : Site d) : Int :=
  (values R x).min (List.ne_nil_of_mem (value_mem R x ⟨0, hd⟩))

variable (hd : 0 < d) (R : Family d) (x : Site d)

theorem hC_le (i : Fin d) : hC hd R x ≤ g (R i) (x i) :=
  List.min_le_of_mem (value_mem R x i)

theorem hC_attained : ∃ i, hC hd R x = g (R i) (x i) := by
  have hm : hC hd R x ∈ values R x := List.min_mem _
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  exact ⟨i, hi.symm⟩

theorem hC_nonneg : 0 ≤ hC hd R x := by
  obtain ⟨i, hi⟩ := hC_attained hd R x
  rw [hi]
  exact g_nonneg _ _

/-- Works at every minimizer, including ties between coordinates. -/
theorem laplacian_hC_le {i : Fin d} (hi : hC hd R x = g (R i) (x i)) :
    laplacian (hC hd R) x ≤ charge (R i) (x i) := by
  rw [← second_g]
  exact laplacian_le_of_touch (fun y => hC_le hd R y i) hi

theorem laplacian_hC_le_one (hu : ∀ i, (endpoints (R i)).Nodup) :
    laplacian (hC hd R) x ≤ 1 := by
  obtain ⟨i, hi⟩ := hC_attained hd R x
  exact Int.le_trans (laplacian_hC_le hd R x hi) (charge_le_one (hu i) _)

/-- The block estimate needs only endpoint exclusion at this site and
a lower bound on the number of requests at each projection. -/
theorem laplacian_hC_le_neg (m : Nat) (he : ∀ i, x i ∉ endpoints (R i))
    (hm : ∀ i, m ≤ (centers (R i)).count (x i)) :
    laplacian (hC hd R) x ≤ -(m : Int) := by
  obtain ⟨i, hi⟩ := hC_attained hd R x
  exact Int.le_trans (laplacian_hC_le hd R x hi) (charge_le_neg (he i) (hm i))

theorem laplacian_hC_on_blocks (P : Fin d → Int → Prop)
    (hx : ∀ i, P i (x i))
    (he : ∀ i u, P i u → u ∉ endpoints (R i))
    (hm : ∀ i u, P i u → 10 * d ≤ (centers (R i)).count u) :
    laplacian (hC hd R) x ≤ -(10 * (d : Int)) := by
  simpa using laplacian_hC_le_neg hd R x (10 * d)
    (fun i => he i _ (hx i)) (fun i => hm i _ (hx i))

theorem endpoint_of_laplacian_pos (hp : 0 < laplacian (hC hd R) x) :
    ∃ i, x i ∈ endpoints (R i) := by
  obtain ⟨i, hi⟩ := hC_attained hd R x
  exact ⟨i, endpoint_of_charge_pos (Int.lt_of_lt_of_le hp (laplacian_hC_le hd R x hi))⟩

/-- Specialize the predicate to the prescribed residue class in each axis. -/
theorem colour_of_laplacian_pos (colour : Fin d → Int → Prop)
    (hc : ∀ i u, u ∈ endpoints (R i) → colour i u)
    (hp : 0 < laplacian (hC hd R) x) : ∃ i, colour i (x i) := by
  obtain ⟨i, hi⟩ := endpoint_of_laplacian_pos hd R x hp
  exact ⟨i, hc i _ hi⟩

/-- With distinct endpoints, a positive Laplacian forces exactly one
endpoint and no negative atoms at every minimizing coordinate. -/
theorem counts_of_laplacian_pos {i : Fin d} (hi : hC hd R x = g (R i) (x i))
    (hu : (endpoints (R i)).Nodup) (hp : 0 < laplacian (hC hd R) x) :
    laplacian (hC hd R) x = 1 ∧
    (endpoints (R i)).count (x i) = 1 ∧
    (centers (R i)).count (x i) = 0 ∧
    (reflections (R i)).count (x i) = 0 := by
  have h := laplacian_hC_le hd R x hi
  have hn := count_le_one hu (x i)
  unfold charge at h
  omega

end Sandpile.Tents
