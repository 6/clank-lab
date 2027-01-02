import Covariance

/-!
Simultaneous order in every pure decomposition of the Goto-Koma trial limit.
The finite-volume quadratic forms and the analytic inputs are hypotheses
here. Decomposition.lean verifies them for the model.
-/
namespace NJL
open Lean.Grind Std OrderedRing
variable {R S : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Real quadratic form of the three coefficients of the identity,
the two-order sum and its orthogonal flavour partner. -/
structure QForm (R : Type) where
  xx : R
  yy : R
  zz : R
  xy : R
  xz : R
  yz : R

def QForm.at3 (q : QForm R) (x y z : R) : R :=
  q.xx*x*x + q.yy*y*y + q.zz*z*z + q.xy*x*y + q.xz*x*z + q.yz*y*z

theorem three_terms (q : QForm R) (pos : ∀ x y z, 0 ≤ q.at3 x y z) (h s : R) :
    4*(1-h)^2 * q.at3 1 0 0 ≤
      (2+4*h^2)*(q.at3 1 1 0 + q.at3 1 h s + q.at3 1 h (-s)) := by
  have ident :
      (2+4*h^2)*(q.at3 1 1 0 + q.at3 1 h s + q.at3 1 h (-s)) -
        4*(1-h)^2 * q.at3 1 0 0 =
      q.at3 0 0 (2*s) + q.at3 (1+2*h) (1+2*h*h) (2*h*s)
        + q.at3 (1+2*h) (1+2*h*h) (-2*h*s) := by
    unfold QForm.at3
    grind
  have p := pos 0 0 (2*s)
  have v := pos (1+2*h) (1+2*h*h) (2*h*s)
  have w := pos (1+2*h) (1+2*h*h) (-2*h*s)
  grind

theorem Lim.scale {f : Nat → R} {a c : R} (hf : Lim f a) (hc : 0 < c) :
    Lim (fun n => c * f n) (c*a) := by
  intro ε hp
  have he : c*(ε/c) = ε := by grind
  have he' : 0 < ε/c := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hc).mp
    grind
  obtain ⟨N,hN⟩ := hf _ he'
  refine ⟨N, ?_⟩
  intro n hn
  have lo := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hc).mpr (hN n hn).1
  have hi := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hc).mpr (hN n hn).2
  grind

theorem Lim.compare {f g : Nat → R} {a b : R} (hf : Lim f a) (hg : Lim g b)
    (ineq : ∀ n, f n ≤ g n) : a ≤ b := by
  suffices ¬ b < a from by grind
  intro gt
  have half : 0 < (a-b)/2 := by grind
  obtain ⟨N,lo⟩ := hf _ half
  obtain ⟨M,hi⟩ := hg _ half
  have := (lo (N+M) (by omega)).1
  have := (hi (N+M) (by omega)).2
  have := ineq (N+M)
  grind

/-- One local positive test evaluated along the subsequence of tori.
For each volume, q is the three-coefficient form divided by D_L.
The majorant b is K₀² times the finite bottom-state expectation.
The rotated trial expectation u at infinite volume is bounded by
the limit of b, and C = K₀⁴ is uniform over the local tests. -/
def LocalProbe (h s C v₀ vp vm u : R) : Prop :=
  ∃ (q : Nat → QForm R) (b : Nat → R) (B : R),
    (∀ i x y z, 0 ≤ (q i).at3 x y z) ∧
    (∀ i, b i ≤ C * (q i).at3 1 0 0) ∧
    Lim b B ∧ u ≤ B ∧
    Lim (fun i => (q i).at3 1 1 0) v₀ ∧
    Lim (fun i => (q i).at3 1 h s) vp ∧
    Lim (fun i => (q i).at3 1 h (-s)) vm

theorem coeff_pos {h : R} (hh : h < 1) : 0 < 4*(1-h)^2 := by
  have hd : 0 < 1-h := by grind
  have := mul_pos hd hd
  grind

theorem weight_pos {h C : R} (h₀ : 0 ≤ h) (cp : 0 < C) :
    0 < C * (2+4*h^2) := by
  have := mul_nonneg h₀ h₀
  exact mul_pos cp (by grind)

theorem LocalProbe.bound {h s C v₀ vp vm u : R} (p : LocalProbe h s C v₀ vp vm u)
    (h₀ : 0 ≤ h) (hh : h < 1) (cp : 0 < C) :
    4*(1-h)^2 * u ≤ (C * (2+4*h^2)) * (v₀ + vp + vm) := by
  obtain ⟨q, b, B, pos, bound, limit, ub, e, ep, em⟩ := p
  have ht := coeff_pos hh
  apply le_trans (mul_le_mul_of_nonneg_left ub (le_of_lt ht))
  apply (limit.scale ht).compare (((e.add ep).add em).scale (weight_pos h₀ cp))
  intro i
  have b₁ := mul_le_mul_of_nonneg_left (bound i) (le_of_lt ht)
  have b₂ := mul_le_mul_of_nonneg_left (three_terms (q i) (pos i) h s) (le_of_lt cp)
  grind

/-- One sequence of local tests, with the cube-size limit taken only
after each local comparison has been made in infinite volume. -/
def Probe (h s v₀ vp vm u : R) : Prop :=
  ∃ (C : R) (f g l m : Nat → R), 0 < C ∧ Lim f v₀ ∧ Lim g vp ∧ Lim l vm ∧ Lim m u ∧
    ∀ n, LocalProbe h s C (f n) (g n) (l n) (m n)

theorem Probe.zero {h s u : R} (p : Probe h s 0 0 0 u)
    (h₀ : 0 ≤ h) (hh : h < 1) : u ≤ 0 := by
  obtain ⟨C, f, g, l, m, cp, ef, eg, el, em, tests⟩ := p
  have ht := coeff_pos hh
  have le := (em.scale ht).compare (((ef.add eg).add el).scale (weight_pos h₀ cp))
    (fun n => (tests n).bound h₀ hh cp)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
  grind

inductive Word where
  | nil
  | ax (w : Word)
  | pl (w : Word)
  | mi (w : Word)
  | tr (w : Word)

def Word.move (k : R) : Word → Means R → Means R
  | .nil, v => v
  | .ax w, v => axial k (w.move k v)
  | .pl w, v => plus k (w.move k v)
  | .mi w, v => minus k (w.move k v)
  | .tr w, v => turn (w.move k v)

theorem pair_word {k : R} (hk : 0 < k) (v : Means R) (ha : 0 < v.a) :
    ∃ w : Word, 0 < (w.move k v).a ∧ 0 < (w.move k v).d := by
  let P := fun t => ∃ w : Word, t = w.move k v
  have sym : Symmetries P k := by
    refine ⟨hk, ?_, ?_, ?_, ?_⟩
    all_goals rintro _ ⟨w, rfl⟩
    · exact ⟨w.ax, rfl⟩
    · exact ⟨w.pl, rfl⟩
    · exact ⟨w.mi, rfl⟩
    · exact ⟨w.tr, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, a, d⟩ := orbit sym v ⟨.nil, rfl⟩ ha
  exact ⟨w, a, d⟩

def tilted (h s : R) (v : Means R) : Means R :=
  ⟨h*v.a+s*v.b, h*v.b-s*v.a, h*v.c+s*v.d, h*v.d-s*v.c⟩

def Bounded (M : R) (v : Means R) : Prop :=
  -M ≤ v.b ∧ v.b ≤ M ∧ -M ≤ v.c ∧ v.c ≤ M

def Below (r : R) (v : Means R) : Prop := v.a ≤ r ∨ v.d ≤ r

theorem small_angle {M h s r : R} (hh : 0 ≤ h) (hs : 0 ≤ s) (small : M*s ≤ r)
    {v : Means R} (b : Bounded M v) (b₀ : Below 0 v) :
    Below r (tilted h s v) ∧ Below r (tilted h (-s) v) := by
  obtain ⟨b1, b2, c1, c2⟩ := b
  unfold Below tilted
  rcases b₀ with ha | hd
  · have := mul_le_mul_of_nonneg_left ha hh
    have := mul_le_mul_of_nonneg_left b1 hs
    have := mul_le_mul_of_nonneg_left b2 hs
    grind
  · have := mul_le_mul_of_nonneg_left hd hh
    have := mul_le_mul_of_nonneg_left c1 hs
    have := mul_le_mul_of_nonneg_left c2 hs
    grind

/- The integrand obtained by the positive local test in (4). -/
open Classical in
noncomputable def detect (r : R) (v : Means R) : R :=
  if Below r v then 0 else (v.a-r)^2 * (v.d-r)^2

theorem detect_pos {r : R} {v : Means R} (h : ¬ Below r v) : 0 < detect r v := by
  have ha : 0 < v.a-r := by unfold Below at h; grind
  have hd : 0 < v.d-r := by unfold Below at h; grind
  rw [detect, ite_eq_right h]
  have := mul_pos (mul_pos ha ha) (mul_pos hd hd)
  grind

theorem detect_nn (r : R) (v : Means R) : 0 ≤ detect r v := by
  by_cases b : Below r v
  · rw [detect, ite_eq_left b]
    exact le_refl _
  · have := detect_pos b
    grind

/-- Routine integration facts and countable intersections. -/
structure Integral (μ : Law S R) : Prop where
  pos : ∀ f, μ.good f → (∀ t, 0 ≤ f t) → 0 ≤ μ.avg f
  zero : ∀ f, μ.good f → μ.full (fun t => f t = 0) → μ.avg f = 0
  vanishes : ZeroIntegral μ
  many : ∀ P : Word → Nat → S → Prop, (∀ w n, μ.full (P w n)) →
    μ.full (fun t => ∀ w n, P w n t)

noncomputable def reading (μ : Law S R) (r : R) (v : S → Means R) :=
  μ.avg (fun t => detect r (v t))

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem reading_zero {μ : Law S R} (law : Integral μ)
    {r : R} {v : S → Means R} (good : μ.good (fun t => detect r (v t)))
    (below : μ.full (fun t => Below r (v t))) : reading μ r v = 0 := by
  apply law.zero _ good
  apply μ.mono below
  intro t ht
  exact ite_eq_left ht

theorem below_of_reading {μ : Law S R} (law : Integral μ)
    {r : R} {v : S → Means R} (good : μ.good (fun t => detect r (v t)))
    (small : reading μ r v ≤ 0) : μ.full (fun t => Below r (v t)) := by
  have nn (t : S) := detect_nn r (v t)
  have eq := le_antisymm small (law.pos _ good nn)
  apply μ.mono (law.vanishes _ good nn eq)
  intro t ht
  apply Classical.byContradiction
  intro hn
  have := detect_pos hn
  grind

/-- The four limits on a decomposition of the trial state. In the real
application r n = 1/(n+1), h n and s n are the cosine and sine of
an arbitrarily small but nonzero flavour angle chosen for that n. -/
structure Components (μ : Law S R) (v : S → Means R) (M k : R) (r h s : Nat → R) : Prop where
  law : Integral μ
  first : μ.good (fun t => (v t).a)
  signal : 0 < μ.avg (fun t => (v t).a)
  bound : μ.full (fun t => Bounded M (v t))
  kp : 0 < k
  rp : ∀ n, 0 < r n
  tends : Lim r 0
  hp : ∀ n, 0 ≤ h n
  lt : ∀ n, h n < 1
  sp : ∀ n, 0 ≤ s n
  small : ∀ n, M * s n ≤ r n
  moved : ∀ (w : Word) n, μ.good (fun t => detect (r n) (w.move k (v t)))
  tilt : ∀ n, μ.good (fun t => detect (r n) (tilted (h n) (s n) (v t)))
  opposite : ∀ n, μ.good (fun t => detect (r n) (tilted (h n) (-s n) (v t)))
  tests : ∀ (w : Word) n, Probe (h n) (s n) (reading μ (r n) v)
    (reading μ (r n) (fun t => tilted (h n) (s n) (v t)))
    (reading μ (r n) (fun t => tilted (h n) (-s n) (v t)))
    (reading μ (r n) (fun t => w.move k (v t)))

variable {μ : Law S R} {v : S → Means R} {M k : R} {r h s : Nat → R}

theorem moved_below (x : Components μ v M k r h s)
    (no : μ.full (fun t => Below 0 (v t))) (w : Word) (n : Nat) :
    μ.full (fun t => Below (r n) (w.move k (v t))) := by
  have both := μ.mono (μ.inter x.bound no)
    (fun t ht => small_angle (x.hp n) (x.sp n) (x.small n) ht.1 ht.2)
  have low : μ.full (fun t => Below (r n) (v t)) := by
    apply μ.mono no
    intro t ht
    have := x.rp n
    unfold Below at *
    grind
  have z := reading_zero (v := v) x.law (r := r n) (x.moved .nil n) low
  have p := reading_zero (v := fun t => tilted (h n) (s n) (v t)) x.law
    (x.tilt n) (μ.mono both (fun _ a => a.1))
  have m := reading_zero (v := fun t => tilted (h n) (-s n) (v t)) x.law
    (x.opposite n) (μ.mono both (fun _ a => a.2))
  have test := x.tests w n
  rw [z, p, m] at test
  exact below_of_reading x.law (x.moved w n) (test.zero (x.hp n) (x.lt n))

/-- The complement of simultaneous strict positivity cannot have full
measure in the decomposition. -/
theorem coexistence (x : Components μ v M k r h s) :
    ¬ μ.full (fun t => (v t).a ≤ 0 ∨ (v t).d ≤ 0) := by
  intro no
  have all := x.law.many _ (moved_below x no)
  apply not_le_of_gt x.signal
  apply μ.nonpos _ x.first
  apply μ.mono all
  intro t ht
  suffices ¬ 0 < (v t).a from by grind
  intro ha
  obtain ⟨w, a, d⟩ := pair_word x.kp (v t) ha
  have e : ∃ ε, 0 < ε ∧ ε ≤ (w.move k (v t)).a ∧ ε ≤ (w.move k (v t)).d := by
    by_cases b : (w.move k (v t)).a ≤ (w.move k (v t)).d
    · exact ⟨_, a, le_refl _, b⟩
    · exact ⟨_, d, by grind, le_refl _⟩
  obtain ⟨ε, hp, h1, h2⟩ := e
  obtain ⟨N, hN⟩ := x.tends ε hp
  have hh := (hN N (le_refl _)).2
  have bad := ht w N
  unfold Below at bad
  grind

open Classical in
noncomputable def negativeTest (a : R) : R := if 0 ≤ a then 0 else a^2

/-- In the point-mass case, the last test uses the reversal iτ₂ and
the positive observable given by the square of the negative part. -/
theorem excludes_pure_trial (a b h s : R) (ha : 0 < a) (h₀ : 0 ≤ h) (hh : h < 1)
    (small₁ : 0 ≤ h*a+s*b) (small₂ : 0 ≤ h*a-s*b)
    (test : Probe h s (negativeTest a) (negativeTest (h*a+s*b))
      (negativeTest (h*a-s*b)) (negativeTest (-a))) : False := by
  have hn : ¬ 0 ≤ -a := by grind
  simp only [negativeTest, ite_eq_left (le_of_lt ha), ite_eq_left small₁,
    ite_eq_left small₂, ite_eq_right hn] at test
  have := test.zero h₀ hh
  have := mul_pos ha ha
  grind

#print axioms three_terms
#print axioms LocalProbe.bound
#print axioms coexistence
#print axioms excludes_pure_trial
end NJL
