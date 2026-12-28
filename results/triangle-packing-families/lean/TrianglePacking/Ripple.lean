import Mathlib
/-! The 1995 patterns: the recursion for the ripple, its monotonicity, and lower bounds for the side. -/
namespace TrianglePacking

/-- the squared height of the row above the ripple -/
noncomputable def Y (s : ℝ) : ℝ := 3 / 4 * (1 + s) ^ 2

noncomputable def step (y2 z : ℝ) : ℝ := 2 - √(4 * y2 / (z ^ 2 + y2) - y2)

noncomputable def z (s : ℝ) : ℕ → ℝ
  | 0 => (1 + s) / 2
  | i + 1 => step (Y s) (z s i)

theorem Y_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Y s := by unfold Y; positivity

theorem Y_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : Y s ≤ Y t := by
  unfold Y; gcongr

theorem step_nonneg {y2 z : ℝ} (hy : 0 < y2) : 0 ≤ step y2 z := by
  have h1 : 4 * y2 / (z ^ 2 + y2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z]
  have : √(4 * y2 / (z ^ 2 + y2) - y2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  unfold step; linarith

theorem z_nonneg {s : ℝ} (hs : 0 ≤ s) : ∀ i, 0 ≤ z s i
  | 0 => by unfold z; positivity
  | i + 1 => step_nonneg (Y_pos hs)

/-- the step increases with the distance -/
theorem step_mono {y2 a b : ℝ} (hy : 0 < y2) (ha : 0 ≤ a) (hab : a ≤ b) :
    step y2 a ≤ step y2 b := by
  unfold step
  have : 4 * y2 / (b ^ 2 + y2) ≤ 4 * y2 / (a ^ 2 + y2) := by gcongr
  have := Real.sqrt_le_sqrt (sub_le_sub_right this y2)
  linarith

/-- the step increases with the height, where `2a ≤ a² + y²` -/
theorem step_mono_height {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a)
    (h : 2 * a ≤ a ^ 2 + x) : step x a ≤ step y a := by
  unfold step
  have hx' : 0 < a ^ 2 + x := by positivity
  have hy' : 0 < a ^ 2 + y := by linarith
  have : 4 * y / (a ^ 2 + y) - y ≤ 4 * x / (a ^ 2 + x) - x := by
    have h1 : (4 * x / (a ^ 2 + x) - x) - (4 * y / (a ^ 2 + y) - y) =
        (y - x) * ((a ^ 2 + x) * (a ^ 2 + y) - 4 * a ^ 2) / ((a ^ 2 + x) * (a ^ 2 + y)) := by
      field_simp; ring
    have h2 : 0 ≤ (a ^ 2 + x) * (a ^ 2 + y) - 4 * a ^ 2 := by
      have := mul_le_mul h (h.trans (by linarith : a ^ 2 + x ≤ a ^ 2 + y)) (by positivity) hx'.le
      nlinarith
    have : 0 ≤ (4 * x / (a ^ 2 + x) - x) - (4 * y / (a ^ 2 + y) - y) := by
      rw [h1]; exact div_nonneg (mul_nonneg (by linarith) h2) (by positivity)
    linarith
  have := Real.sqrt_le_sqrt this
  linarith

/-- where the next contact exists the distances do not decrease -/
theorem le_step {y2 a : ℝ} (hy : 0 < y2) (ha : 0 ≤ a) (h : a ^ 2 + y2 ≤ 4) : a ≤ step y2 a := by
  have ha2 : a ≤ 2 := by nlinarith
  have : √(4 * y2 / (a ^ 2 + y2) - y2) ≤ 2 - a := by
    rw [Real.sqrt_le_left (by linarith), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((a - 1) ^ 2 + y2 - 1)]
  unfold step; linarith

/-- below height 1 the recursion stays under its fixed point -/
theorem z_le_fix {s : ℝ} (hs : 0 ≤ s) (hY : Y s ≤ 1) : ∀ i, z s i ≤ 1 - √(1 - Y s)
  | 0 => by
    have h1 : √(1 - Y s) ≤ (1 - s) / 2 := by
      have : s ≤ 1 := by unfold Y at hY; nlinarith
      rw [Real.sqrt_le_left (by linarith)]
      unfold Y; nlinarith
    unfold z; linarith
  | i + 1 => by
    have ih := z_le_fix hs hY i
    have h0 := z_nonneg hs i
    have hp := Y_pos hs
    set w := √(1 - Y s) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = 1 - Y s := Real.sq_sqrt (by linarith)
    have h1 : 0 < 1 - w := by nlinarith
    refine (step_mono hp h0 ih).trans ?_
    unfold step
    have e : (1 - w) ^ 2 + Y s = 2 * (1 - w) := by nlinarith
    have : 4 * Y s / ((1 - w) ^ 2 + Y s) - Y s = (1 + w) ^ 2 := by
      rw [e, show Y s = (1 - w) * (1 + w) by nlinarith]; field_simp; ring
    rw [this, Real.sqrt_sq (by linarith)]; linarith

theorem two_z_le {s : ℝ} (hs : 0 ≤ s) (i : ℕ) : 2 * z s i ≤ z s i ^ 2 + Y s := by
  by_cases hY : Y s ≤ 1
  · have h1 := z_le_fix hs hY i
    have h2 : √(1 - Y s) ^ 2 = 1 - Y s := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - Y s)]
  · nlinarith [sq_nonneg (z s i - 1)]

/-- monotone in the excess -/
theorem z_mono_excess {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : ∀ i, z s i ≤ z t i
  | 0 => by unfold z; linarith
  | i + 1 => (step_mono_height (Y_pos hs) (Y_mono hs h) (z_nonneg hs i) (two_z_le hs i)).trans
      (step_mono (Y_pos (hs.trans h)) (z_nonneg hs i) (z_mono_excess hs h i))

/-- monotone in the index, as long as all contacts exist -/
theorem z_mono_index {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hv : ∀ i < n, z t i ^ 2 + Y t ≤ 4) {i : ℕ}
    (hi : i ≤ n) : z t i ≤ z t n := by
  induction n with
  | zero => rw [Nat.le_zero.1 hi]
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (ih (fun j hj => hv j (by omega)) (by omega)).trans
        (le_step (Y_pos ht) (z_nonneg ht n) (hv n (by omega)))
    · rw [le_antisymm hi h]

/-! ### The contacts -/

/-- The pattern with parameters `p`, `q` and excess `s`, for `m = (p+1)(q+1) - 2` rows and side
`m - 1 + s`. Upright triangle `i` is moved by `(u i, 0)` from its lattice place, inverted triangle `i`
by `(w i, e i)`; the lattice above is moved by `(s/2, s√3/2)`. Disk `j` of row `r` has lattice place
`(j + r/2, r√3/2)`. -/
structure Pattern (p q : ℕ) (s : ℝ) (u w e : ℕ → ℝ) : Prop where
  q_pos : 1 ≤ q
  /-- the first upright triangle stands in the left corner -/
  left : u 0 = 0
  /-- the last disk of the floor is in the right corner -/
  right : ((p * (q + 1) + (q - 1) : ℕ) : ℝ) + u p = ((((p + 1) * (q + 1) - 2 : ℕ) : ℝ) - 1) + s
  /-- in each row, inverted triangle `i` touches upright triangle `i` -/
  touch_left : ∀ i < p, ∀ r < q,
    (((i * (q + 1) + (q - r) : ℕ) : ℝ) + r / 2 + w i - (((i * (q + 1) + (q - r - 1) : ℕ) : ℝ) + r / 2 + u i)) ^ 2
      + (r * (√3 / 2) + e i - r * (√3 / 2)) ^ 2 = 1
  /-- in each row, inverted triangle `i` touches upright triangle `i + 1` -/
  touch_right : ∀ i < p, ∀ r < q,
    ((((i + 1) * (q + 1) : ℕ) : ℝ) + r / 2 + u (i + 1) - (((i * (q + 1) + q : ℕ) : ℝ) + r / 2 + w i)) ^ 2
      + (r * (√3 / 2) - (r * (√3 / 2) + e i)) ^ 2 = 1
  /-- the top row of inverted triangle `i` touches row `q`, disk by disk -/
  touch_top : ∀ i < p, ∀ j, 1 ≤ j → j ≤ q →
    (((i * (q + 1) + j : ℕ) : ℝ) + (q - 1) / 2 + w i - (((i * (q + 1) + (j - 1) : ℕ) : ℝ) + q / 2 + s / 2)) ^ 2
      + ((q + s) * (√3 / 2) - ((q - 1) * (√3 / 2) + e i)) ^ 2 = 1
  /-- neighbors stand in their order from left to right -/
  order_left : ∀ i < p, 0 ≤ 1 + w i - u i
  order_right : ∀ i < p, 0 ≤ 1 + u (i + 1) - w i
  /-- of the two places at distance 1 from the disk before it and the disk above, the raised one takes the right one -/
  side : ∀ i < p, 0 ≤ (1 + w i - u i) * ((1 + s) * (√3 / 2)) - e i * ((1 + s) / 2 - u i)

theorem sq_y (s : ℝ) : ((1 + s) * (√3 / 2)) ^ 2 = Y s := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold Y; rw [mul_pow, div_pow, h3]; ring

/-- solving the contacts of one raised disk -/
theorem solve {a b x y : ℝ} (hy : 0 < y) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : (a - x) ^ 2 + (y - b) ^ 2 = 1)
    (h : 0 ≤ a * y - b * x) :
    x ^ 2 + y ^ 2 ≤ 4 ∧ x + 2 - 2 * a = step (y ^ 2) x := by
  have hd : 0 < x ^ 2 + y ^ 2 := by positivity
  have hdot : 2 * (a * x + b * y) = x ^ 2 + y ^ 2 := by nlinarith
  have hL : (a * y - b * x) ^ 2 = (x ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2) ^ 2 / 4 := by
    have : (a * y - b * x) ^ 2 + (a * x + b * y) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [h1] at this; nlinarith
  refine ⟨by nlinarith [sq_nonneg (a * y - b * x)], ?_⟩
  have h2a : 2 * a - x = 2 * y * (a * y - b * x) / (x ^ 2 + y ^ 2) := by
    rw [eq_div_iff hd.ne']; linear_combination x * hdot
  have hn : 0 ≤ 2 * a - x := by rw [h2a]; positivity
  have e : 4 * y ^ 2 / (x ^ 2 + y ^ 2) - y ^ 2 = (2 * a - x) ^ 2 := by
    rw [h2a, div_pow, mul_pow, hL]; field_simp; ring
  have hs : √(4 * y ^ 2 / (x ^ 2 + y ^ 2) - y ^ 2) = 2 * a - x := by rw [e, Real.sqrt_sq hn]
  unfold step; rw [hs]; ring

/-- A ripple of `n` raised disks in the bottom row, counted from a corner of the triangle, under the lattice
lifted by `s` rows: floor disk `i` is at `(2i + u i, 0)`, raised disk `i` at `(2i + 1 + w i, e i)`, and the
disk of row 1 above it at `(2i + (1+s)/2, (1+s)√3/2)`. -/
structure Ripple (n : ℕ) (s : ℝ) (u w e : ℕ → ℝ) : Prop where
  left : u 0 = 0
  touch_left : ∀ i < n, (1 + w i - u i) ^ 2 + e i ^ 2 = 1
  touch_right : ∀ i < n, (1 + u (i + 1) - w i) ^ 2 + e i ^ 2 = 1
  touch_top : ∀ i < n, (1 + w i - (1 + s) / 2) ^ 2 + ((1 + s) * (√3 / 2) - e i) ^ 2 = 1
  order_left : ∀ i < n, 0 ≤ 1 + w i - u i
  order_right : ∀ i < n, 0 ≤ 1 + u (i + 1) - w i
  side : ∀ i < n, 0 ≤ (1 + w i - u i) * ((1 + s) * (√3 / 2)) - e i * ((1 + s) / 2 - u i)

theorem Ripple.values {n : ℕ} {s : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s) (h : Ripple n s u w e) :
    (∀ i ≤ n, (1 + s) / 2 - u i = z s i) ∧ (∀ i < n, z s i ^ 2 + Y s ≤ 4) := by
  have key : ∀ i < n, ((1 + s) / 2 - u i) ^ 2 + Y s ≤ 4 ∧
      (1 + s) / 2 - u (i + 1) = step (Y s) ((1 + s) / 2 - u i) := by
    intro i hi
    have h1 := h.touch_left i hi
    have h2 := h.touch_right i hi
    have h3 : ((1 + w i - u i) - ((1 + s) / 2 - u i)) ^ 2 + ((1 + s) * (√3 / 2) - e i) ^ 2 = 1 := by
      linear_combination h.touch_top i hi
    have heq : 1 + u (i + 1) - w i = 1 + w i - u i := by
      have : (1 + u (i + 1) - w i) ^ 2 = (1 + w i - u i) ^ 2 := by linarith
      exact (sq_eq_sq₀ (h.order_right i hi) (h.order_left i hi)).1 this
    obtain ⟨g1, g2⟩ := solve (by positivity) h1 h3 (h.side i hi)
    rw [sq_y] at g1 g2
    exact ⟨g1, by rw [← g2]; linarith⟩
  have all : ∀ i ≤ n, (1 + s) / 2 - u i = z s i := by
    intro i
    induction i with
    | zero => intro _; rw [h.left]; simp [z]
    | succ i ih => intro hi; rw [(key i (by omega)).2, ih (by omega)]; rfl
  exact ⟨all, fun i hi => by rw [← all i hi.le]; exact (key i hi).1⟩

theorem Pattern.ripple {p q : ℕ} {s : ℝ} {u w e : ℕ → ℝ} (h : Pattern p q s u w e) :
    Ripple p s u w e := by
  have hq := h.q_pos
  have c1 : ((q - 0 : ℕ) : ℝ) = q := by simp
  have c2 : ((q - 0 - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.sub_zero, Nat.cast_sub hq, Nat.cast_one]
  refine ⟨h.left, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h.order_left, h.order_right, h.side⟩
  · have h1 := h.touch_left i hi 0 (by omega)
    push_cast [c1, c2] at h1
    linear_combination h1
  · have h2 := h.touch_right i hi 0 (by omega)
    push_cast [c1, c2] at h2
    linear_combination h2
  · have h3 := h.touch_top i hi 1 le_rfl hq
    push_cast at h3
    linear_combination h3

theorem Pattern.closes {p q : ℕ} {s : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s) (h : Pattern p q s u w e) :
    z s p = (3 - s) / 2 := by
  have hq := h.q_pos
  have h1 := h.right
  have c1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  have c2 : (((p + 1) * (q + 1) - 2 : ℕ) : ℝ) = (p + 1) * (q + 1) - 2 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  push_cast [c1, c2] at h1
  rw [← (h.ripple.values hs).1 p le_rfl]; linarith

/-- The pattern has excess greater than `2/√3 - 1`. -/
theorem Pattern.excess {p q : ℕ} {s : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s) (h : Pattern p q s u w e) :
    2 / √3 - 1 < s := by
  by_contra hh
  push Not at hh
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have h4 : (1 + s) * √3 ≤ 2 := by rw [← le_div_iff₀ h3']; linarith
  have hY : Y s ≤ 1 := by rw [← sq_y]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + s) h3'.le]
  have h5 := z_le_fix hs hY p
  rw [h.closes hs] at h5
  have := Real.sqrt_nonneg (1 - Y s)
  have : s < 1 := by unfold Y at hY; nlinarith
  linarith

/-- If the ripple at excess `t` stays open after `n` steps, then no pattern with `p ≤ n` closes at an excess up to `t`. -/
theorem Pattern.excess_of_open {p q n : ℕ} {s t : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s)
    (h : Pattern p q s u w e) (hp : p ≤ n) (hv : ∀ i < n, z t i ^ 2 + Y t ≤ 4)
    (ho : z t n < (3 - t) / 2) : t < s := by
  by_contra hh
  push Not at hh
  have h1 := z_mono_excess hs hh p
  have h2 := z_mono_index (hs.trans hh) hv hp
  rw [h.closes hs] at h1
  linarith

/-! ### Rational upper bounds for the recursion -/

/-- Upper bounds `U / N` for `z`, with `Y = A / B`. Each step tests the inequality it needs. -/
def rip (A B N : ℕ) : ℕ → ℕ → Option ℕ
  | 0, U => some U
  | k + 1, U =>
    let D := B * U * U + A * N * N
    let L := Nat.sqrt (4 * A * N ^ 4 / D - (A * N ^ 2 / B + 1))
    if D ≤ 4 * B * N * N ∧ L * L * (B * D) + A * N * N * D ≤ 4 * A * B * N ^ 4 ∧ L ≤ 2 * N then
      rip A B N k (2 * N - L) else none

theorem step_bound {A B N U L : ℕ} (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x)
    (hU : x ≤ U / N) (h : L * L * (B * (B * U * U + A * N * N)) + A * N * N * (B * U * U + A * N * N)
      ≤ 4 * A * B * N ^ 4) (hL : L ≤ 2 * N) :
    step ((A : ℝ) / B) x ≤ ((2 * N - L : ℕ) : ℝ) / N := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (step_mono (by positivity) hx hU).trans ?_
  have h' : (L : ℝ) * L * (B * (B * U * U + A * N * N)) + A * N * N * (B * U * U + A * N * N)
      ≤ 4 * A * B * N ^ 4 := by exact_mod_cast h
  have : (L : ℝ) / N ≤ √(4 * ((A : ℝ) / B) / (((U : ℝ) / N) ^ 2 + A / B) - A / B) := by
    apply Real.le_sqrt_of_sq_le
    have hD : (0 : ℝ) < B * U * U + A * N * N := by positivity
    have e : 4 * ((A : ℝ) / B) / (((U : ℝ) / N) ^ 2 + A / B) - A / B - (L / N) ^ 2 =
        (4 * A * B * N ^ 4 - (L * L * (B * (B * U * U + A * N * N)) + A * N * N * (B * U * U + A * N * N)))
          / (N ^ 2 * B * (B * U * U + A * N * N)) := by
      field_simp
      ring
    have : 0 ≤ 4 * ((A : ℝ) / B) / (((U : ℝ) / N) ^ 2 + A / B) - A / B - (L / N) ^ 2 := by
      rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  rw [Nat.cast_sub hL, sub_div]
  unfold step
  have : ((2 * N : ℕ) : ℝ) / N = 2 := by push_cast; field_simp
  linarith

theorem rip_sound {A B N : ℕ} (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (hY : Y t = (A : ℝ) / B) : ∀ (k j U W : ℕ), z t j ≤ U / N → rip A B N k U = some W →
      z t (j + k) ≤ W / N ∧ ∀ i < k, z t (j + i) ^ 2 + Y t ≤ 4
  | 0, j, U, W, hz, h => by
    simp only [rip, Option.some.injEq] at h; subst h; exact ⟨hz, by simp⟩
  | k + 1, j, U, W, hz, h => by
    simp only [rip] at h
    split_ifs at h with hc
    obtain ⟨c1, c2, c3⟩ := hc
    generalize Nat.sqrt _ = L at h c2 c3
    have h1 : z t (j + 1) ≤ ((2 * N - L : ℕ) : ℝ) / N := by
      have := step_bound hA hB hN (z_nonneg ht j) hz c2 c3
      rw [← hY] at this; exact this
    obtain ⟨r1, r2⟩ := rip_sound hA hB hN ht hY k (j + 1) _ W h1 h
    refine ⟨by rw [show j + (k + 1) = j + 1 + k by ring]; exact r1, ?_⟩
    intro i hi
    rcases i with _ | i
    · have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have c1' : (B : ℝ) * U * U + A * N * N ≤ 4 * B * N * N := by exact_mod_cast c1
      have h2 : z t j ^ 2 ≤ ((U : ℝ) / N) ^ 2 := pow_le_pow_left₀ (z_nonneg ht j) hz 2
      have h3 : ((U : ℝ) / N) ^ 2 + A / B ≤ 4 := by
        have : ((U : ℝ) / N) ^ 2 + A / B = (B * U * U + A * N * N) / (B * N * N) := by field_simp
        rw [this, div_le_iff₀ (by positivity)]; linarith
      rw [add_zero, hY]; linarith
    · rw [show j + (i + 1) = j + 1 + i by ring]; exact r2 i (by omega)

/-- the ripple stays open for `n` steps at excess `E / 10^5` -/
def openB (E n : ℕ) : Bool :=
  let N := 10 ^ 40
  match rip (3 * (10 ^ 5 + E) ^ 2) (4 * 10 ^ 10) N n ((10 ^ 5 + E) * (N / 10 ^ 5) / 2 + 1) with
  | none => false
  | some W => decide (2 * W * 10 ^ 5 + E * N < 3 * 10 ^ 5 * N)

theorem start_sound {E n W : ℕ}
    (hW : rip (3 * (10 ^ 5 + E) ^ 2) (4 * 10 ^ 10) (10 ^ 40) n ((10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) / 2 + 1) = some W) :
    z ((E : ℝ) / 10 ^ 5) n ≤ (W : ℝ) / ((10 ^ 40 : ℕ) : ℝ) ∧
      ∀ i < n, z ((E : ℝ) / 10 ^ 5) i ^ 2 + Y ((E : ℝ) / 10 ^ 5) ≤ 4 := by
  have ht : (0 : ℝ) ≤ (E : ℝ) / 10 ^ 5 := by positivity
  have hY : Y ((E : ℝ) / 10 ^ 5) = ((3 * (10 ^ 5 + E) ^ 2 : ℕ) : ℝ) / ((4 * 10 ^ 10 : ℕ) : ℝ) := by
    unfold Y; push_cast; field_simp; ring
  have h0 : z ((E : ℝ) / 10 ^ 5) 0 ≤
      (((10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) / 2 + 1 : ℕ) : ℝ) / ((10 ^ 40 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) ≤ 2 * ((10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) / 2 + 1) := by omega
    have h2 : ((10 : ℝ) ^ 5 + E) * 10 ^ 35 ≤
        2 * (((10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) / 2 + 1 : ℕ) : ℝ) := by
      have h3 : (10 ^ 5 + E) * 10 ^ 35 ≤ 2 * ((10 ^ 5 + E) * (10 ^ 40 / 10 ^ 5) / 2 + 1) := by
        simpa using h1
      exact_mod_cast h3
    have e : z ((E : ℝ) / 10 ^ 5) 0 * ((10 ^ 40 : ℕ) : ℝ) = ((10 : ℝ) ^ 5 + E) * 10 ^ 35 / 2 := by
      unfold z; push_cast; ring
    rw [e]; linarith
  obtain ⟨r1, r2⟩ := rip_sound (by positivity) (by norm_num) (by positivity) ht hY n 0 _ W h0 hW
  simp only [zero_add] at r1 r2
  exact ⟨r1, r2⟩

theorem openB_sound {E n : ℕ} (h : openB E n = true) :
    (∀ i < n, z ((E : ℝ) / 10 ^ 5) i ^ 2 + Y ((E : ℝ) / 10 ^ 5) ≤ 4) ∧
      z ((E : ℝ) / 10 ^ 5) n < (3 - (E : ℝ) / 10 ^ 5) / 2 := by
  unfold openB at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i W hW
    rw [decide_eq_true_eq] at h
    obtain ⟨r1, r2⟩ := start_sound hW
    refine ⟨r2, lt_of_le_of_lt r1 ?_⟩
    have h' : (2 : ℝ) * W * 10 ^ 5 + E * 10 ^ 40 < 3 * 10 ^ 5 * 10 ^ 40 := by exact_mod_cast h
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith

/-- `z_n ≤ C / 10^5` at excess `E / 10^5`, with all contacts present -/
def leB (E n C : ℕ) : Bool :=
  let N := 10 ^ 40
  match rip (3 * (10 ^ 5 + E) ^ 2) (4 * 10 ^ 10) N n ((10 ^ 5 + E) * (N / 10 ^ 5) / 2 + 1) with
  | none => false
  | some W => decide (W * 10 ^ 5 ≤ C * N)

theorem leB_sound {E n C : ℕ} (h : leB E n C = true) :
    (∀ i < n, z ((E : ℝ) / 10 ^ 5) i ^ 2 + Y ((E : ℝ) / 10 ^ 5) ≤ 4) ∧
      z ((E : ℝ) / 10 ^ 5) n ≤ (C : ℝ) / 10 ^ 5 := by
  unfold leB at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i W hW
    rw [decide_eq_true_eq] at h
    obtain ⟨r1, r2⟩ := start_sound hW
    refine ⟨r2, r1.trans ?_⟩
    have h' : (W : ℝ) * 10 ^ 5 ≤ C * 10 ^ 40 := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith

/-- the definition is not empty: the pattern for `T(2)+1 = 4` disks, with side `√3` -/
theorem pattern_one : ∃ u w e, Pattern 1 1 (√3 - 1) u w e := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 1 ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
  have h3'' : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨fun i => if i = 0 then 0 else √3 - 2, fun _ => √3 / 2 - 1, fun _ => 1 / 2, ?_⟩
  constructor
  · norm_num
  · simp
  · norm_num
  · intro i hi r hr
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 0 := by omega
    norm_num; nlinarith
  · intro i hi r hr
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 0 := by omega
    norm_num; nlinarith
  · intro i hi j hj hj'
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    norm_num; nlinarith
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp; linarith
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp; linarith
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp; nlinarith

end TrianglePacking
