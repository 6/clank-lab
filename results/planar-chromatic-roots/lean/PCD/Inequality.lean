import Mathlib

/-! # The polynomial inequalities -/

namespace PCD

/-- Horner value of a list of integer coefficients, constant term first. -/
def hv : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * hv cs y

/-- Lower and upper bounds of `hv` for `0 ≤ y ≤ 1/d`, as integers after rounding outward. -/
def lb (d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + min 0 (lb d cs / d)

lemma lb_le (d : ℤ) (hd : 0 < d) (cs : List ℤ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y * d ≤ 1) :
    (lb d cs : ℝ) ≤ hv cs y := by
  induction cs with
  | nil => simp [lb, hv]
  | cons c cs ih =>
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    set l := lb d cs with hl
    have key : ((min 0 (l / d) : ℤ) : ℝ) ≤ y * hv cs y := by
      rcases le_or_gt 0 l with h | h
      · have h2 : (0 : ℝ) ≤ l := by exact_mod_cast h
        have h3 : ((min 0 (l / d) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_left _ _
        exact h3.trans (mul_nonneg h0 (h2.trans ih))
      · have h2 : (l : ℝ) < 0 := by exact_mod_cast h
        have h3 : ((min 0 (l / d) : ℤ) : ℝ) ≤ ((l / d : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
        have h4 : ((l / d : ℤ) : ℝ) * d ≤ l := by exact_mod_cast Int.ediv_mul_le l hd.ne'
        have h5 : (l : ℝ) ≤ y * d * l := by nlinarith
        have h6 : ((l / d : ℤ) : ℝ) ≤ y * l := by
          have : ((l / d : ℤ) : ℝ) * d ≤ (y * l) * d := by nlinarith
          exact le_of_mul_le_mul_right this hd'
        exact h3.trans (h6.trans (mul_le_mul_of_nonneg_left ih h0))
    simp only [lb, hv]
    push_cast at key ⊢
    linarith

variable {R : Type*} [CommRing R]

/-- Coefficients of the characteristic polynomial of the right ring's matrix. -/
def cA (x : R) : R :=
  (x - 3) * (x^7 - 21*x^6 + 197*x^5 - 1079*x^4 + 3757*x^3 - 8365*x^2 + 11030*x - 6596)
def cB (x : R) : R :=
  -(x - 3)^4 * (5*x^8 - 142*x^7 + 1789*x^6 - 13042*x^5 + 60139*x^4 - 179544*x^3 + 338666*x^2
    - 368504*x + 176716)
def cC (x : R) : R :=
  2 * (x - 4) * (x - 3)^9 * (x - 2) * (x^2 - 9*x + 19) * (x^3 - 9*x^2 + 29*x - 32)^2

/-- The cofactor of `(x - 3)^12 (x^2 - 5 x + 5)` in `C A^3 - B^3`. -/
def cH (x : R) : R :=
  2*x^29 - 182*x^28 + 8046*x^27 - 230194*x^26 + 4789828*x^25 - 77230716*x^24 + 1003875812*x^23 - 10804556407*x^22 + 98137738277*x^21 - 762_841_977_301*x^20 + 5127802163214*x^19 - 30041134334479*x^18 + 154274493925441*x^17 - 697341197911425*x^16 + 2781824200973332*x^15 - 9807237700944447*x^14 + 30560693942773621*x^13 - 84083739033660675*x^12 + 203780014431989096*x^11 - 433363935286941592*x^10 + 804254004061334616*x^9 - 1292684879252773328*x^8 + 1781179476623144728*x^7 - 2075101628698669336*x^6 + 2005728194003373248*x^5 - 1566093241730511904*x^4 + 949528659828817312*x^3 - 419562999755039520*x^2 + 120210690214468416*x^1 - 16763029854420032*x^0

theorem factor (x : R) : cB x ^ 3 - cC x * cA x ^ 3 = -((x - 3)^12 * (x^2 - 5*x + 5) * cH x) := by
  unfold cA cB cC cH; ring

/-- `-1000^29 cH (3.618 + t)` in powers of `t`. -/
def listH : List ℤ := [967751676724752221781658746064140210569558808972075363592630172680302399434956734464,
    -121707571430920739976340911521287142255952747435212116718062650255842276673174110208000,
    -4054862262827888039714797031232385130953517215913992882709732587091508492798787584000000,
    -68683492008263891551544307060232241406091992069266648179918112696491526053691392000000000,
    -484279860508792827941588864956286562168620670329372056138329167533185104347136000000000000,
    -12608793081081829206211988991873413184452076409041876859623292495845927157760000000000000000,
    -135640944270097629260115953672964200811655166788530874552428814784559841280000000000000000000,
    -611700277900499930687472892180759782402453991610274689204817864624701440000000000000000000000,
    -1291409822275814479671039928750328881272116930422633199212290082078720000000000000000000000000,
    -1054620068375761450725493115134682725266178245920006839476431093760000000000000000000000000000,
    890552310840511037864387647505301877953780828793256838021775360000000000000000000000000000000,
    4216916535767262560843176578417655157028559037312822888366080000000000000000000000000000000000,
    8064604391383663773137920499952127338900472961041559715840000000000000000000000000000000000000,
    10730518319095795376680074265375675415896557545650257920000000000000000000000000000000000000000,
    11049433319444438855855737704716366342540198199951360000000000000000000000000000000000000000000,
    9268602748994581861854804537859967250147037675520000000000000000000000000000000000000000000000,
    6311863090618357049121727344183223351107010560000000000000000000000000000000000000000000000000,
    3450413277542616134668968800115294955642880000000000000000000000000000000000000000000000000000,
    1411815048491448366764480095157261885440000000000000000000000000000000000000000000000000000000,
    303900474665767298474582926143467520000000000000000000000000000000000000000000000000000000000,
    -103324673229159328393479742407680000000000000000000000000000000000000000000000000000000000000,
    -166647008439109558027826455040000000000000000000000000000000000000000000000000000000000000000,
    -110703197957627869781457920000000000000000000000000000000000000000000000000000000000000000000,
    -53574136083320182760960000000000000000000000000000000000000000000000000000000000000000000000,
    -19876943620383775680000000000000000000000000000000000000000000000000000000000000000000000000,
    -5921238479587552000000000000000000000000000000000000000000000000000000000000000000000000000,
    -1355237989856000000000000000000000000000000000000000000000000000000000000000000000000000000,
    -237690288000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    -27844000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    -2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

/-- `-1000^7 cA (3.618 + t) / (0.618 + t)` in powers of `t`. -/
def listA : List ℤ := [32506283684298359168,
    476772193332000832000,
    -11729754752368928000000,
    -35051227962160000000000,
    -18981016120000000000000,
    -16020404000000000000000,
    -4326000000000000000000,
    -1000000000000000000000]

lemma lbH : 0 < lb 250 listH := by decide +kernel
lemma lbA : 0 < lb 250 listA := by decide +kernel

lemma hvH (x : ℝ) : hv listH (x - 3.618) = -(1000^29 * cH x) := by
  simp only [hv, listH, cH]; push_cast; ring

lemma hvA (x : ℝ) : (x - 3) * hv listA (x - 3.618) = -(1000^7 * cA x) := by
  simp only [hv, listA, cA]; push_cast; ring

variable {x : ℝ}

lemma cH_neg (h0 : 3.618 ≤ x) (h1 : x ≤ 3.622) : cH x < 0 := by
  have := lb_le 250 (by norm_num) listH (y := x - 3.618) (by linarith) (by push_cast; linarith)
  rw [hvH] at this
  have h2 : (0 : ℝ) < lb 250 listH := by exact_mod_cast lbH
  have h3 : 1000^29 * cH x < 0 := by linarith
  exact neg_of_mul_neg_right h3 (by positivity)

lemma cA_neg (h0 : 3.618 ≤ x) (h1 : x ≤ 3.622) : cA x < 0 := by
  have := lb_le 250 (by norm_num) listA (y := x - 3.618) (by linarith) (by push_cast; linarith)
  have h2 : (0 : ℝ) < lb 250 listA := by exact_mod_cast lbA
  have h3 : 0 < (x - 3) * hv listA (x - 3.618) := mul_pos (by linarith) (by linarith)
  rw [hvA] at h3
  have h4 : 1000^7 * cA x < 0 := by linarith
  exact neg_of_mul_neg_right h4 (by positivity)

lemma cC_pos (h0 : 3.618 ≤ x) (h1 : x ≤ 3.622) : 0 < cC x := by
  have a1 : 0 < x - 3 := by linarith
  have a2 : 0 < 4 - x := by linarith
  have a3 : 0 < x - 2 := by linarith
  have a4 : 0 < -(x^2 - 9*x + 19) := by nlinarith
  have a5 : 0 < x^3 - 9*x^2 + 29*x - 32 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), sq_nonneg (x - 3)]
  have e : cC x = 2 * (4 - x) * (x - 3)^9 * (x - 2) * (-(x^2 - 9*x + 19))
      * (x^3 - 9*x^2 + 29*x - 32)^2 := by unfold cC; ring
  rw [e]; positivity

/-- Above `τ + 2 = (5 + √5) / 2` and up to `3.622`. -/
lemma key_ineq (h0 : (5 + √5) / 2 < x) (h1 : x ≤ 3.622) :
    cC x * cA x ^ 3 < cB x ^ 3 ∧ 3.618 ≤ x := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs1 : 2.236 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hx : 3.618 ≤ x := by linarith
  have hq : 0 < x^2 - 5*x + 5 := by
    have : x^2 - 5*x + 5 = (x - (5 + √5) / 2) * (x - (5 - √5) / 2) := by
      linear_combination hs / 4
    rw [this]; exact mul_pos (by linarith) (by linarith)
  refine ⟨?_, hx⟩
  have hf := factor x
  have : 0 < (x - 3)^12 * (x^2 - 5*x + 5) * (-cH x) :=
    mul_pos (mul_pos (pow_pos (by linarith) 12) hq) (neg_pos.2 (cH_neg hx h1))
  linarith

/-! ### Cubics -/

/-- A real cubic with positive product of roots `C` has a complex root with `|z|^3 ≥ C`. -/
lemma big_root (A B C : ℝ) (hC : 0 < C) :
    ∃ z : ℂ, z^3 - A * z^2 + B * z - C = 0 ∧ C ≤ ‖z‖^3 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.X^3 - Polynomial.C (A : ℂ) * Polynomial.X^2 + Polynomial.C (B : ℂ) * Polynomial.X
      - Polynomial.C (C : ℂ)) (by
        have : (Polynomial.X^3 - Polynomial.C (A : ℂ) * Polynomial.X^2
          + Polynomial.C (B : ℂ) * Polynomial.X - Polynomial.C (C : ℂ)).degree = 3 := by
          compute_degree!
        rw [this]; decide)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root
    (Polynomial.X^2 + Polynomial.C (a - A) * Polynomial.X + Polynomial.C (a^2 - A * a + B)) (by
        have : (Polynomial.X^2 + Polynomial.C (a - A) * Polynomial.X
          + Polynomial.C (a^2 - A * a + B)).degree = 2 := by compute_degree!
        rw [this]; decide)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at ha hb
  set c : ℂ := A - a - b with hc
  have hb' : b^3 - A * b^2 + B * b - C = 0 := by linear_combination ha + (b - a) * hb
  have hc' : c^3 - A * c^2 + B * c - C = 0 := by
    rw [hc]; linear_combination ha + (A - 2 * a - b) * hb
  have habc : a * b * c = C := by rw [hc]; linear_combination ha - a * hb
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = C := by
    rw [← norm_mul, ← norm_mul, habc, Complex.norm_real, Real.norm_of_nonneg hC.le]
  by_contra hcon
  push Not at hcon
  have h1 := hcon a ha
  have h2 := hcon b hb'
  have h3 := hcon c hc'
  have h4 : (‖a‖ * ‖b‖ * ‖c‖)^3 < C * C * C := by
    have e : (‖a‖ * ‖b‖ * ‖c‖)^3 = ‖a‖^3 * ‖b‖^3 * ‖c‖^3 := by ring
    rw [e]
    have p1 : ‖a‖^3 * ‖b‖^3 < C * C := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    exact mul_lt_mul'' p1 h3 (by positivity) (by positivity)
  rw [hn] at h4
  exact absurd h4 (by rw [not_lt]; exact le_of_eq (by ring))

/-- The right cubic has no real root `s` with `s^3 ≥ C`. -/
lemma no_root_right (h0 : (5 + √5) / 2 < x) (h1 : x ≤ 3.622) {s : ℝ} (hs : 0 ≤ s)
    (hC : cC x ≤ s^3) (hr : s^3 - cA x * s^2 + cB x * s - cC x = 0) : False := by
  obtain ⟨hk, hx⟩ := key_ineq h0 h1
  have hA := cA_neg hx h1
  have hCp := cC_pos hx h1
  have hs0 : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hC; linarith
  have h2 : 0 ≤ s * (cA x * s - cB x) := by nlinarith
  have h3 : cB x ≤ cA x * s := by
    by_contra h; push Not at h
    nlinarith [mul_pos hs0 (sub_pos.2 h)]
  -- `cB ^ 3 ≤ (cA s) ^ 3 = cA ^ 3 s ^ 3 ≤ cA ^ 3 cC`
  have h4 : cB x ^ 3 ≤ (cA x * s)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h3
  have h5 : cA x ^ 3 < 0 := Odd.pow_neg (by decide) hA
  have h6 : (cA x * s)^3 ≤ cC x * cA x ^ 3 := by
    rw [mul_pow, mul_comm (cC x)]; exact mul_le_mul_of_nonpos_left hC h5.le
  linarith

/-- The left cubic has no real root `s` with `s^3 ≥ C`. -/
lemma no_root_left (h0 : 3 < x) (h1 : x < (5 + √5) / 2) {s : ℝ} (hs : 0 ≤ s)
    (hC : (x - 3) * (x - 2) ≤ s^3)
    (hr : s^3 - (x - 3) * s^2 + (x - 3) * s - (x - 3) * (x - 2) = 0) : False := by
  have hq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hlt : √5 < 2.24 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set a := x - 3 with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hx2 : x - 2 = a + 1 := by rw [ha]; ring
  rw [hx2] at hC hr
  have hP : a * (a + 1) < 1 := by
    have h2 : a < (√5 - 1) / 2 := by rw [ha]; linarith
    nlinarith
  have hspos : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hC; nlinarith
  have h2 : 0 ≤ a * (s * (s - 1)) := by nlinarith
  have h3 : 1 ≤ s := by
    by_contra h; push Not at h
    nlinarith [mul_pos ha0 (mul_pos hspos (sub_pos.2 h))]
  have h4 : s^3 - a * s^2 + a * s - a * (a + 1)
      = (1 - a * (a + 1)) + (s - 1) * (s^2 * (1 - a) + a * s * (s - 1) + s + 1) := by ring
  rw [h4] at hr
  have h5 : 0 ≤ (s - 1) * (s^2 * (1 - a) + a * s * (s - 1) + s + 1) := by
    apply mul_nonneg (by linarith)
    have := mul_nonneg (sq_nonneg s) (sub_nonneg.2 ha1.le)
    have := mul_nonneg (mul_nonneg ha0.le hs) (sub_nonneg.2 h3)
    linarith
  linarith

end PCD
