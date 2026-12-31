import DensityShift.Sums

/-!
# The square lattice `{(x,y) : m² + 1 ∣ y - m x}`
-/

namespace DensityShift

open Finset

/-- The square lattice spanned by `(1,m)` and `(-m,1)`, of index `m² + 1`. -/
def Lat (m x y : ℤ) : Prop := (m ^ 2 + 1) ∣ y - m * x

instance (m x y : ℤ) : Decidable (Lat m x y) := by unfold Lat; infer_instance

lemma lat_iff_x {m x y : ℤ} : Lat m x y ↔ x ≡ -(m * y) [ZMOD (m ^ 2 + 1)] := by
  rw [Int.modEq_iff_dvd]; unfold Lat
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-(m * k) - x, by linear_combination (-m) * hk⟩
  · rintro ⟨k, hk⟩; exact ⟨y + m * k, by linear_combination m * hk⟩

lemma lat_iff_y {m x y : ℤ} : Lat m x y ↔ y ≡ m * x [ZMOD (m ^ 2 + 1)] := by
  rw [Int.modEq_iff_dvd]; unfold Lat
  rw [← dvd_neg]; ring_nf

/-- Distinct lattice points are at sup-distance at least `m`. -/
lemma lat_sep {m x y x' y' : ℤ} (hm : 0 < m) (h : Lat m x y) (h' : Lat m x' y')
    (hx : |x - x'| < m) (hy : |y - y'| < m) : x = x' ∧ y = y' := by
  obtain ⟨j, hj⟩ : (m ^ 2 + 1) ∣ (y - y') - m * (x - x') := by
    have := dvd_sub h h'
    rwa [show y - m * x - (y' - m * x') = (y - y') - m * (x - x') by ring] at this
  set s := x - x'
  set t := y - y'
  rw [abs_lt] at hx hy
  -- `t = m s + (m²+1) j`, so with `i = s + m j` we get `t = m i + j`, `s = i - m j`
  set i := s + m * j with hi
  have ht : t = m * i + j := by rw [hi]; linear_combination hj
  have hs : s = i - m * j := by rw [hi]; ring
  have : i = 0 ∧ j = 0 := by
    rcases lt_trichotomy i 0 with h1 | h1 | h1 <;> rcases lt_trichotomy j 0 with h2 | h2 | h2
    · nlinarith
    · subst h2; nlinarith
    · nlinarith
    · rw [h1] at ht hs; nlinarith
    · exact ⟨h1, h2⟩
    · rw [h1] at ht hs; nlinarith
    · nlinarith
    · subst h2; nlinarith
    · nlinarith
  obtain ⟨h1, h2⟩ := this
  rw [h1, h2] at ht hs
  simp only [mul_zero, add_zero, sub_zero] at ht hs
  constructor <;> omega

/-- Points of a residue class in an interval: at most length`/E + 1`. -/
lemma card_modEq_le {E a b c : ℤ} (hE : 0 < E) (hab : a ≤ b) :
    E * (((Ico a b).filter (fun x => x ≡ c [ZMOD E])).card : ℤ) ≤ b - a + E := by
  have h := Int.Ico_filter_modEq_card a b hE c
  rw [h]
  have hE' : (0 : ℚ) < E := by exact_mod_cast hE
  have h1 := Int.ceil_lt_add_one (((b : ℚ) - c) / E)
  have h2 := Int.le_ceil (((a : ℚ) - c) / E)
  rcases le_total (⌈((b : ℚ) - c) / E⌉ - ⌈((a : ℚ) - c) / E⌉) 0 with h0 | h0
  · rw [max_eq_right h0]; linarith
  · rw [max_eq_left h0]
    have : ((E * (⌈((b : ℚ) - c) / E⌉ - ⌈((a : ℚ) - c) / E⌉) : ℤ) : ℚ) < ((b - a + E : ℤ) : ℚ) := by
      push_cast
      calc (E : ℚ) * (⌈((b : ℚ) - c) / E⌉ - ⌈((a : ℚ) - c) / E⌉)
          < E * (((b : ℚ) - c) / E + 1 - ((a : ℚ) - c) / E) := by
            apply mul_lt_mul_of_pos_left _ hE'; linarith
        _ = _ := by field_simp; ring
    exact (by exact_mod_cast this : _ < _).le

/-- One full period contains exactly one point of a residue class. -/
lemma card_modEq_period {E a c : ℤ} (hE : 0 < E) :
    ((Ico a (a + E)).filter (fun x => x ≡ c [ZMOD E])).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨a + (c - a) % E, ?_⟩
  have h1 := Int.emod_nonneg (c - a) hE.ne'
  have h2 := Int.emod_lt_of_pos (c - a) hE
  ext x
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have : (x - a) % E = (c - a) % E := Int.ModEq.sub_right a h5
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : (c - a) % E ≡ c - a [ZMOD E] := Int.mod_modEq _ _
    have := this.add_left a
    simpa using this

/-- A sum over `[cE, (c+n)E)` cut into blocks of length `E`. -/
lemma sum_blocks (f : ℤ → ℤ) {E : ℤ} (hE : 0 < E) (c : ℤ) (n : ℕ) :
    ∑ x ∈ Ico (c * E) ((c + n) * E), f x =
      ∑ i ∈ Ico c (c + n), ∑ x ∈ Ico (i * E) (i * E + E), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : c * E ≤ (c + n) * E := mul_le_mul_of_nonneg_right (by omega) hE.le
    have e2 : (c + n) * E ≤ (c + (n + 1 : ℕ)) * E := mul_le_mul_of_nonneg_right (by omega) hE.le
    rw [sum_split f e1 e2, ih, sum_split (fun i => ∑ x ∈ Ico (i * E) (i * E + E), f x)
      (a := c) (b := c + n) (c := c + (n + 1 : ℕ)) (by omega) (by omega)]
    congr 1
    rw [show Ico (c + (n : ℤ)) (c + (n + 1 : ℕ)) = {c + (n : ℤ)} by ext; simp; omega]
    simp only [sum_singleton]
    congr 2; push_cast; ring

/-- A residue class against a weight constant on the blocks. -/
lemma sum_blocks_class (g : ℤ → ℤ) {E : ℤ} (hE : 0 < E) (c z : ℤ) (n : ℕ) :
    ∑ x ∈ Ico (c * E) ((c + n) * E), (if x ≡ z [ZMOD E] then g (x / E) else 0) =
      ∑ i ∈ Ico c (c + n), g i := by
  rw [sum_blocks _ hE]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun x => if x ≡ z [ZMOD E] then g i else 0), ← sum_filter, sum_const,
    card_modEq_period hE, one_smul]
  intro x hx
  rw [mem_Ico] at hx
  rw [show x / E = i by
    rw [Int.ediv_eq_iff_of_pos hE]; constructor <;> linarith]

/-- The cyclic pattern keeps exactly `d` out of `n` consecutive blocks. -/
lemma sum_cyclic (n d : ℕ) (hd : d ≤ n) (hn : 0 < n) (c j : ℤ) :
    ∑ i ∈ Ico c (c + n), (if (i + j) % n < d then (1 : ℤ) else 0) = d := by
  have hper : ∀ x : ℤ, (if (x + n + j) % n < d then (1 : ℤ) else 0)
      = if (x + j) % n < d then 1 else 0 := by
    intro x; rw [show x + n + j = x + j + n by ring, Int.add_emod_right]
  rw [sum_periodic (f := fun i => if (i + j) % n < d then (1 : ℤ) else 0) (by omega) hper c]
  have h2 := sum_periodic (f := fun i : ℤ => if i % n < d then (1 : ℤ) else 0) (M := n)
    (by omega) (fun x => by simp) j
  have h3 := sum_shift (fun i : ℤ => if i % n < d then (1 : ℤ) else 0) 0 n j
  rw [zero_add, add_comm (n : ℤ) j] at h3
  rw [← h3, h2]
  rw [← sum_filter, sum_const, show (Ico (0 : ℤ) (n : ℤ)).filter (fun i : ℤ => i % (n : ℤ) < (d : ℤ)) = Ico (0 : ℤ) (d : ℤ) by
    ext i; simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [Int.emod_eq_of_lt h1 h2] at h3; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; rw [Int.emod_eq_of_lt h1 (by omega)]; omega]
  simp

end DensityShift
