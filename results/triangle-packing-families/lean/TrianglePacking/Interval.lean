import Mathlib
/-! Interval arithmetic with integers in units of `10⁻¹⁶`, and the point at distance 1 from two given points. -/
namespace TrianglePacking

abbrev Iv := Int × Int
def NN : Int := 10 ^ 16

def Iv.add (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def Iv.sub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
def Iv.half (a : Iv) : Iv := (a.1 / 2, -((-a.2) / 2))
def Iv.mul (a b : Iv) : Iv :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) / NN,
    -(-(max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) / NN))
def Iv.nat (n : ℕ) : Iv := (n * NN, n * NN)

/-- `x` lies in the interval -/
def In (x : ℝ) (a : Iv) : Prop := (a.1 : ℝ) ≤ x * 10 ^ 16 ∧ x * 10 ^ 16 ≤ a.2

theorem NN_cast : ((NN : ℤ) : ℝ) = 10 ^ 16 := by unfold NN; norm_num

theorem In.add {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x + y) (a.add b) := by
  unfold In Iv.add at *; push_cast; constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem In.sub {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x - y) (a.sub b) := by
  unfold In Iv.sub at *; push_cast; constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem In.nat (n : ℕ) : In n (Iv.nat n) := by
  unfold In Iv.nat; push_cast; rw [NN_cast]; exact ⟨le_rfl, le_rfl⟩

theorem ediv_le (a : ℤ) {n : ℤ} (hn : 0 < n) : ((a / n : ℤ) : ℝ) * n ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hn.ne'

theorem In.half {x : ℝ} {a : Iv} (h : In x a) : In (x / 2) a.half := by
  have h1 := ediv_le a.1 (n := 2) (by norm_num)
  have h2 := ediv_le (-a.2) (n := 2) (by norm_num)
  unfold In Iv.half at *; push_cast at *; constructor <;> linarith [h.1, h.2]

theorem mul_ge {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · refine le_trans (min_le_left _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right h1 hy))
    rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)
  · refine le_trans (min_le_right _ _) (le_trans ?_ (mul_le_mul_of_nonpos_right h2 hy))
    rcases le_total 0 b with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)

theorem mul_le' {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · refine le_trans (le_trans (mul_le_mul_of_nonneg_right h2 hy) ?_) (le_max_right _ _)
    rcases le_total 0 b with ha | ha
    · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)
  · refine le_trans (le_trans (mul_le_mul_of_nonpos_right h1 hy) ?_) (le_max_left _ _)
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)

theorem In.mul {x y : ℝ} {a b : Iv} (h : In x a) (k : In y b) : In (x * y) (a.mul b) := by
  have hN : 0 < NN := by unfold NN; norm_num
  have h1 := mul_ge h.1 h.2 k.1 k.2
  have h2 := mul_le' h.1 h.2 k.1 k.2
  have h3 := ediv_le (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) hN
  have h4 := ediv_le (-(max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))) hN
  rw [NN_cast] at h3 h4
  unfold In Iv.mul
  push_cast at *
  constructor <;> nlinarith

/-- distance 1 -/
def Touch (a b : ℝ × ℝ) : Prop := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1
/-- `x` is on the left of the way from `p` to `q`, or on this line -/
def OnLeft (p q x : ℝ × ℝ) : Prop := 0 ≤ (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

abbrev Box := Iv × Iv
def InB (x : ℝ × ℝ) (a : Box) : Prop := In x.1 a.1 ∧ In x.2 a.2

def dist2 (p q : Box) : Iv :=
  ((q.1.sub p.1).mul (q.1.sub p.1)).add ((q.2.sub p.2).mul (q.2.sub p.2))

/-- bounds for `√(1/d - 1/4)` -/
def hgt (d : Iv) : Iv :=
  (Nat.sqrt ((4 * NN - d.2) * NN * NN / (4 * d.2)).toNat, Nat.sqrt ((4 * NN - d.1) * NN * NN / (4 * d.1)).toNat + 1)

def hgtOk (d : Iv) : Bool :=
  decide (0 < d.1) && decide (4 * ((hgt d).1 * (hgt d).1) * d.2 ≤ (4 * NN - d.2) * (NN * NN)) &&
    decide ((4 * NN - d.1) * (NN * NN) ≤ 4 * ((hgt d).2 * (hgt d).2) * d.1)

/-- the point at distance 1 from `p` and `q`, to the left of the way from `p` to `q` -/
def meet (p q : Box) : Box :=
  let h := hgt (dist2 p q)
  ((p.1.add q.1).half.sub ((q.2.sub p.2).mul h), (p.2.add q.2).half.add ((q.1.sub p.1).mul h))

theorem hgt_sound {d : Iv} (h : hgtOk d = true) {D H : ℝ} (hD : In D d) (hH : 0 ≤ H)
    (e : 4 * H ^ 2 * D = 4 - D) : 0 < D ∧ In H (hgt d) := by
  simp only [hgtOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hL : (0 : ℤ) ≤ (hgt d).1 := by unfold hgt; positivity
  have hU : (0 : ℤ) ≤ (hgt d).2 := by unfold hgt; positivity
  have hN : (0 : ℝ) < 10 ^ 16 := by positivity
  have hd : (0 : ℝ) < d.1 := by exact_mod_cast h1
  obtain ⟨d1, d2⟩ := hD
  have hD0 : 0 < D * 10 ^ 16 := by linarith
  have hD1 : 0 < D := pos_of_mul_pos_left hD0 hN.le
  have h2' : 4 * (((hgt d).1 : ℝ) * (hgt d).1) * d.2 ≤ (4 * 10 ^ 16 - d.2) * (10 ^ 16 * 10 ^ 16) := by
    rw [← NN_cast]; exact_mod_cast h2
  have h3' : (4 * 10 ^ 16 - (d.1 : ℝ)) * (10 ^ 16 * 10 ^ 16) ≤ 4 * (((hgt d).2 : ℝ) * (hgt d).2) * d.1 := by
    rw [← NN_cast]; exact_mod_cast h3
  have hL' : (0 : ℝ) ≤ (hgt d).1 := by exact_mod_cast hL
  have hU' : (0 : ℝ) ≤ (hgt d).2 := by exact_mod_cast hU
  have key : 4 * (H * 10 ^ 16) ^ 2 * (D * 10 ^ 16) = (4 * 10 ^ 16 - D * 10 ^ 16) * (10 ^ 16 * 10 ^ 16) := by
    linear_combination (10 ^ 16) ^ 3 * e
  have hHN : 0 ≤ H * 10 ^ 16 := by positivity
  refine ⟨hD1, ?_⟩
  unfold In
  generalize ((hgt d).1 : ℝ) = L at *
  generalize ((hgt d).2 : ℝ) = U at *
  constructor
  · refine (sq_le_sq₀ hL' hHN).1 ?_
    have a1 : 4 * L ^ 2 * (D * 10 ^ 16) ≤ 4 * L ^ 2 * d.2 := mul_le_mul_of_nonneg_left d2 (by positivity)
    have a2 : (4 * 10 ^ 16 - (d.2 : ℝ)) * (10 ^ 16 * 10 ^ 16) ≤ (4 * 10 ^ 16 - D * 10 ^ 16) * (10 ^ 16 * 10 ^ 16) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a3 : L ^ 2 * (4 * (D * 10 ^ 16)) ≤ (H * 10 ^ 16) ^ 2 * (4 * (D * 10 ^ 16)) := by linarith
    exact le_of_mul_le_mul_right a3 (by positivity)
  · refine (sq_le_sq₀ hHN hU').1 ?_
    have a1 : 4 * U ^ 2 * d.1 ≤ 4 * U ^ 2 * (D * 10 ^ 16) := mul_le_mul_of_nonneg_left d1 (by positivity)
    have a2 : (4 * 10 ^ 16 - D * 10 ^ 16) * (10 ^ 16 * 10 ^ 16) ≤ (4 * 10 ^ 16 - (d.1 : ℝ)) * (10 ^ 16 * 10 ^ 16) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a3 : (H * 10 ^ 16) ^ 2 * (4 * (D * 10 ^ 16)) ≤ U ^ 2 * (4 * (D * 10 ^ 16)) := by linarith
    exact le_of_mul_le_mul_right a3 (by positivity)

theorem meet_sound {p q x : ℝ × ℝ} {P Q : Box} (hp : InB p P) (hq : InB q Q)
    (hok : hgtOk (dist2 P Q) = true) (h1 : Touch x p) (h2 : Touch x q) (h3 : OnLeft p q x) :
    InB x (meet P Q) := by
  have hD : In ((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)) (dist2 P Q) :=
    ((hq.1.sub hp.1).mul (hq.1.sub hp.1)).add ((hq.2.sub hp.2).mul (hq.2.sub hp.2))
  unfold Touch at h1 h2
  unfold OnLeft at h3
  set D := (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) with hDd
  set K := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1) with hK
  have hpos : 0 < D := by
    have h4 : 0 < (dist2 P Q).1 := by
      simp only [hgtOk, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1
    have h5 : (0 : ℝ) < ((dist2 P Q).1 : ℝ) := by exact_mod_cast h4
    have := hD.1; linarith
  have hdot : 2 * ((x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2)) = D := by
    rw [hDd]; linear_combination h1 - h2
  have hK2 : 4 * K ^ 2 = 4 * D - D ^ 2 := by
    have : K ^ 2 + ((x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2)) ^ 2 =
        ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * D := by rw [hK, hDd]; ring
    rw [h1] at this
    have h6 : (x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2) = D / 2 := by linarith
    rw [h6] at this; linarith
  have hH := (hgt_sound hok hD (H := K / D) (by positivity) (by field_simp; linarith)).2
  have e1 : x.1 = (p.1 + q.1) / 2 - (q.2 - p.2) * (K / D) := by
    have : (x.1 - p.1) * D = D / 2 * (q.1 - p.1) - (q.2 - p.2) * K := by
      rw [show D / 2 = (x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2) by linarith, hK, hDd]; ring
    field_simp; linarith
  have e2 : x.2 = (p.2 + q.2) / 2 + (q.1 - p.1) * (K / D) := by
    have : (x.2 - p.2) * D = D / 2 * (q.2 - p.2) + (q.1 - p.1) * K := by
      rw [show D / 2 = (x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2) by linarith, hK, hDd]; ring
    field_simp; linarith
  constructor
  · rw [e1]; exact (hp.1.add hq.1).half.sub ((hq.2.sub hp.2).mul hH)
  · rw [e2]; exact (hp.2.add hq.2).half.add ((hq.1.sub hp.1).mul hH)

end TrianglePacking
