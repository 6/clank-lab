import Mathlib.Basic.Real.Basic

/-!
# Signed distance on an ordered real line

For every finite nondecreasing list of real sites with zero total mass in
each of two signed weight functions, `real_signed_distance` evaluates the
literal ordered-pair distance sum. The cumulative masses include all labels
seen through the left endpoint of each gap. Equal coordinates give gaps of
length zero. The stronger `real_inertia_bound` gives the upper bound used
immediately before correcting the repeated-coordinate directions.

-/

namespace Grunbaum

noncomputable section

/-- A site on the line and the two signed weights at that site. -/
structure Site (K : Type) where
  pos : K
  u : K
  v : K

variable {K : Type} [Lean.Grind.CommRing K] [LE K] [DecidableLE K]

def distance (s t : K) : K := if s ≤ t then t - s else s - t

def massU : List (Site K) → K
  | [] => 0
  | a :: tail => a.u + massU tail

def massV : List (Site K) → K
  | [] => 0
  | a :: tail => a.v + massV tail

/-- Contributions from both orientations of the pair consisting of
    the first site and one later site. -/
def cross (a : Site K) : List (Site K) → K
  | [] => 0
  | b :: tail => distance a.pos b.pos * (a.u * b.v + a.v * b.u) + cross a tail

def energy : List (Site K) → K
  | [] => 0
  | a :: tail => cross a tail + energy tail

/-- Add the two current prefix masses and move the cut to the next site. -/
def merge (a b : Site K) : Site K := ⟨b.pos, a.u + b.u, a.v + b.v⟩

/-- Sum of (length of gap) times (prefix u-mass) times (prefix v-mass). -/
def gaps (a : Site K) : List (Site K) → K
  | [] => 0
  | b :: tail => (b.pos - a.pos) * a.u * a.v + gaps (merge a b) tail

private theorem cross_merge (a b : Site K) (tail : List (Site K))
    (ha : ∀ c ∈ tail, a.pos ≤ c.pos) (hb : ∀ c ∈ tail, b.pos ≤ c.pos) :
    cross a tail + cross b tail =
      (b.pos - a.pos) * (a.u * massV tail + a.v * massU tail) +
        cross (merge a b) tail := by
  induction tail with
  | nil => simp only [cross, massV, massU]; grind
  | cons c tail ih =>
    have ha' := ha c (by simp)
    have hb' := hb c (by simp)
    have h := ih (fun c hc => ha c (by simp [hc])) (fun c hc => hb c (by simp [hc]))
    simp only [cross, massU, massV, merge, distance, ite_eq_left ha', ite_eq_left hb']
    change cross a tail + cross b tail =
      (b.pos - a.pos) * (a.u * massV tail + a.v * massU tail) +
        cross ⟨b.pos, a.u + b.u, a.v + b.v⟩ tail at h
    grind

/-- The signed distance identity for any nonempty ordered finite list.
    Coincident sites are allowed. The only weight restrictions are zero
    total u-mass and zero total v-mass. -/
theorem signed_gap_identity (a : Site K) (tail : List (Site K))
    (hs : (a :: tail).Pairwise (fun x y => x.pos ≤ y.pos))
    (hu : a.u + massU tail = 0) (hv : a.v + massV tail = 0) :
    energy (a :: tail) = -(2 * gaps a tail) := by
  induction tail generalizing a with
  | nil => simp only [energy, cross, gaps]; grind
  | cons b tail ih =>
    have h₁ := List.pairwise_cons.mp hs
    have h₂ := List.pairwise_cons.mp h₁.2
    have hab := h₁.1 b (by simp)
    have hc := cross_merge a b tail (fun c hc => h₁.1 c (by simp [hc])) h₂.1
    have hs' : (merge a b :: tail).Pairwise (fun x y => x.pos ≤ y.pos) :=
      List.pairwise_cons.mpr ⟨h₂.1, h₂.2⟩
    simp only [massU, massV] at hu hv
    have hu' : (merge a b).u + massU tail = 0 := by change (a.u + b.u) + massU tail = 0; grind
    have hv' : (merge a b).v + massV tail = 0 := by change (a.v + b.v) + massV tail = 0; grind
    have hi := ih (merge a b) hs' hu' hv'
    have remainingU : b.u + massU tail = -a.u := by grind
    have remainingV : b.v + massV tail = -a.v := by grind
    calc
      energy (a :: b :: tail) = energy (merge a b :: tail) +
          (b.pos - a.pos) * (a.u * (b.v + massV tail) + a.v * (b.u + massU tail)) := by
            simp only [energy, cross, distance, ite_eq_left hab]
            grind
      _ = -(2 * gaps a (b :: tail)) := by
        rw [hi, remainingU, remainingV]
        simp only [gaps]
        grind

/-- One row of the distance matrix with its u-weight on the left. -/
def row (a : Site K) : List (Site K) → K
  | [] => 0
  | b :: tail => distance a.pos b.pos * (a.u * b.v) + row a tail

/-- Sum over every ordered pair of labeled sites, including the diagonal. -/
def doubleSum : List (Site K) → List (Site K) → K
  | [], _ => 0
  | a :: tail, sites => row a sites + doubleSum tail sites

private def column (a : Site K) : List (Site K) → K
  | [] => 0
  | b :: tail => distance b.pos a.pos * (b.u * a.v) + column a tail

private theorem split_column (xs : List (Site K)) (a : Site K) (ys : List (Site K)) :
    doubleSum xs (a :: ys) = column a xs + doubleSum xs ys := by
  induction xs with
  | nil => simp only [doubleSum, column]; grind
  | cons b xs ih => simp only [row, column, doubleSum, ih]; grind

variable [Std.IsLinearOrder K]

private theorem distance_comm (s t : K) : distance s t = distance t s := by
  by_cases h : s ≤ t <;> by_cases j : t ≤ s <;> simp [distance, h, j] <;> grind

private theorem row_column (a : Site K) (xs : List (Site K)) :
    row a xs + column a xs = cross a xs := by
  induction xs with
  | nil => simp only [row, column, cross]; grind
  | cons b xs ih =>
    simp only [row, column, cross]
    rw [distance_comm b.pos a.pos]
    grind

private theorem doubleSum_self (xs : List (Site K)) : doubleSum xs xs = energy xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hd : distance a.pos a.pos = 0 := by simp [distance]; grind
    have hs := row_column a xs
    simp only [doubleSum, energy, row, hd, split_column, ih]
    grind

def prefixSum : List (Site K) → K
  | [] => 0
  | a :: tail => gaps a tail

/-- The full ordered-pair sum, for any finite nondecreasing list, is
    minus twice the sum over consecutive gaps of the product of the
    cumulative signed masses. Only the two zero total masses are required. -/
theorem signed_distance (xs : List (Site K))
    (hs : xs.Pairwise (fun a b => a.pos ≤ b.pos))
    (hu : massU xs = 0) (hv : massV xs = 0) :
    doubleSum xs xs = -(2 * prefixSum xs) := by
  rw [doubleSum_self]
  cases xs with
  | nil => simp only [energy, prefixSum]; grind
  | cons a tail => exact signed_gap_identity a tail hs hu hv

private theorem distance_real (s t : ℝ) : distance s t = |s - t| := by
  by_cases h : s ≤ t
  · rw [distance, ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [distance, ite_eq_right h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]

private theorem row_real (a : Site ℝ) (ys : List (Site ℝ)) :
    row a ys = (ys.map (fun b => |a.pos - b.pos| * (a.u * b.v))).sum := by
  induction ys with
  | nil => rfl
  | cons b ys ih => simp only [row, List.map_cons, List.sum_cons, distance_real, ih]

private theorem double_real (xs ys : List (Site ℝ)) :
    doubleSum xs ys = (xs.map (fun a =>
      (ys.map (fun b => |a.pos - b.pos| * (a.u * b.v))).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [doubleSum, List.map_cons, List.sum_cons, row_real, ih]

/-- The distance matrix in the geometric proof, over the real numbers. -/
theorem real_signed_distance (xs : List (Site ℝ))
    (hs : xs.Pairwise (fun a b => a.pos ≤ b.pos))
    (hu : massU xs = 0) (hv : massV xs = 0) :
    (xs.map (fun a => (xs.map (fun b => |a.pos - b.pos| * (a.u * b.v))).sum)).sum =
      -(2 * prefixSum xs) := by
  rw [← double_real]
  exact signed_distance xs hs hu hv

/-- The weighted absolute-distance form, with weights selected separately
    for the two arguments. Each occurrence of a site is a separate label. -/
def D (xs : List (Site ℝ)) (w z : Site ℝ → ℝ) : ℝ :=
  (xs.map (fun a => (xs.map (fun b => |a.pos - b.pos| * (w a * z b))).sum)).sum

/-- Integrate a function of both cumulative masses over consecutive gaps. -/
def weightedGaps (f : ℝ → ℝ → ℝ) (a : Site ℝ) : List (Site ℝ) → ℝ
  | [] => 0
  | b :: tail => (b.pos - a.pos) * f a.u a.v + weightedGaps f (merge a b) tail

def gapIntegral (xs : List (Site ℝ)) (f : ℝ → ℝ → ℝ) : ℝ :=
  match xs with
  | [] => 0
  | a :: tail => weightedGaps f a tail

private def uu (a : Site ℝ) : Site ℝ := ⟨a.pos, a.u, a.u⟩
private def vv (a : Site ℝ) : Site ℝ := ⟨a.pos, a.v, a.v⟩

private theorem diagonal_masses (xs : List (Site ℝ)) :
    massU (xs.map uu) = massU xs ∧ massV (xs.map uu) = massU xs ∧
      massU (xs.map vv) = massV xs ∧ massV (xs.map vv) = massV xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a xs ih =>
    simp only [List.map_cons, massU, massV, uu, vv, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    trivial

private theorem combine_gaps (xs : List (Site ℝ)) :
    2 * (prefixSum (xs.map uu) + prefixSum (xs.map vv) - prefixSum xs) =
      gapIntegral xs (fun p q => p ^ 2 + q ^ 2) +
      gapIntegral xs (fun p q => (p - q) ^ 2) := by
  cases xs with
  | nil => simp [prefixSum, gapIntegral]
  | cons a tail =>
    change 2 * (gaps (uu a) (tail.map uu) + gaps (vv a) (tail.map vv) - gaps a tail) =
      weightedGaps _ a tail + weightedGaps _ a tail
    induction tail generalizing a with
    | nil => simp [gaps, weightedGaps]
    | cons b tail ih =>
      have h := ih (merge a b)
      simp only [List.map_cons, gaps, weightedGaps]
      change 2 * ((b.pos - a.pos) * a.u * a.u +
        gaps (uu (merge a b)) (tail.map uu) +
        ((b.pos - a.pos) * a.v * a.v + gaps (vv (merge a b)) (tail.map vv)) -
        ((b.pos - a.pos) * a.u * a.v + gaps (merge a b) tail)) = _
      grind

private theorem squared_difference_nonneg (xs : List (Site ℝ))
    (hs : xs.Pairwise (fun a b => a.pos ≤ b.pos)) :
    0 ≤ gapIntegral xs (fun p q => (p - q) ^ 2) := by
  cases xs with
  | nil => exact le_refl 0
  | cons a tail =>
    change 0 ≤ weightedGaps _ a tail
    induction tail generalizing a with
    | nil => exact le_refl 0
    | cons b tail ih =>
      have h₁ := List.pairwise_cons.mp hs
      have h₂ := List.pairwise_cons.mp h₁.2
      have ordered : (merge a b :: tail).Pairwise (fun x y => x.pos ≤ y.pos) :=
        List.pairwise_cons.mpr ⟨h₂.1, h₂.2⟩
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (h₁.1 b (by simp))) (sq_nonneg _))
        (ih (merge a b) ordered)

/-- The exact inequality used before the repeated-position correction.
    No first-moment constraint or distinctness of positions is required. -/
theorem real_inertia_bound (xs : List (Site ℝ))
    (hs : xs.Pairwise (fun a b => a.pos ≤ b.pos))
    (hu : massU xs = 0) (hv : massV xs = 0) :
    D xs Site.u Site.u + D xs Site.v Site.v - D xs Site.u Site.v ≤
      -gapIntegral xs (fun p q => p ^ 2 + q ^ 2) := by
  have hm := diagonal_masses xs
  have highU := real_signed_distance (xs.map uu) (List.pairwise_map.mpr hs)
    (hm.1.trans hu) (hm.2.1.trans hu)
  have highV := real_signed_distance (xs.map vv) (List.pairwise_map.mpr hs)
    (hm.2.2.1.trans hv) (hm.2.2.2.trans hv)
  have low := real_signed_distance xs hs hu hv
  have eu : D xs Site.u Site.u = -(2 * prefixSum (xs.map uu)) := by
    simpa only [D, List.map_map, Function.comp_def, uu] using highU
  have ev : D xs Site.v Site.v = -(2 * prefixSum (xs.map vv)) := by
    simpa only [D, List.map_map, Function.comp_def, vv] using highV
  rw [eu, ev, show D xs Site.u Site.v = _ from low]
  have he := combine_gaps xs
  have hn := squared_difference_nonneg xs hs
  grind




end

end Grunbaum
