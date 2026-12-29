import Scottish115.Comparison

/-! Direct finite-time estimates in a single tube. -/

noncomputable section
namespace Scottish115.Tubes

variable {X Z : Type*} [MetricSpace X] [TopologicalSpace Z] {T G : X ≃ₜ X}
    {P : ℝ} {N : ℕ} {A : Tubes T P Z}

theorem Fast.iterate (h : A.Fast G) (s : ℝ) (z : Z) (b : Bool) (j : ℕ) :
    (move G b)^[j] (A.ψ s z) = A.ψ (s + j * (sign b * speed P (A.weight z))) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, h.2]
    push_cast
    ring_nf

theorem iterate_T (A : Tubes T P Z) (s : ℝ) (z : Z) (b : Bool) (j : ℕ) :
    (move T b)^[j] (A.ψ s z) = A.ψ (s + j * sign b) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, A.shift]
    push_cast
    ring_nf

theorem Fast.away (h : A.Fast G) {x : X} (hx : A.Away x) (b : Bool) (j : ℕ) :
    (move G b)^[j] x = (move T b)^[j] x ∧ A.Away ((move G b)^[j] x) := by
  induction j with
  | zero => exact ⟨rfl, hx⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.1 _ ih.2]
    exact ⟨congrArg (move T b) ih.1, ih.2.move b⟩

private theorem safe_time (hP : 8*(N:ℝ) + 32 < P) {s v : ℝ}
    (hs : Window P s) (hs' : 2 < |s|) (hv : 1 ≤ v) (hv' : v ≤ 4/3) :
    ∃ b, ∀ j ≤ N, ∀ t : ℝ, |t| ≤ 2 → ¬Modulo P (s + j * (sign b * v)) t := by
  have hp : 0 < P := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have bound (j : ℕ) (hj : j ≤ N) : 0 ≤ (j:ℝ)*v ∧ (j:ℝ)*v ≤ (N:ℝ)*(4/3) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith),
      mul_le_mul (Nat.cast_le.mpr hj) hv' (by linarith) (Nat.cast_nonneg _)⟩
  rcases lt_abs.mp hs' with h | h
  · refine ⟨true, fun j hj t ht hm => ?_⟩
    change Modulo P (s + j * (1*v)) t at hm
    rw [one_mul] at hm
    rcases hm.trichotomy hp with he | he | he <;>
      linarith [hs.2, (abs_le.mp ht).1, (abs_le.mp ht).2, (bound j hj).1,
        (bound j hj).2, Nat.cast_nonneg (α := ℝ) N]
  · refine ⟨false, fun j hj t ht hm => ?_⟩
    change Modulo P (s + j * (-1*v)) t at hm
    rw [neg_one_mul, mul_neg] at hm
    rcases hm.trichotomy hp with he | he | he <;>
      linarith [hs.1, (abs_le.mp ht).1, (abs_le.mp ht).2, (bound j hj).1,
        (bound j hj).2, Nat.cast_nonneg (α := ℝ) N]

theorem Fast.avoids (hf : A.Fast G) (hP : 8*(N:ℝ) + 32 < P)
    {K : Set X} (hK : ∀ x ∈ K, x ∉ A.central) : Avoids G A.central K N := by
  have hp : 32 < P := by linarith [Nat.cast_nonneg (α := ℝ) N]
  intro x hx
  by_cases ha : A.Away x
  · refine ⟨true, ?_⟩
    rintro j _ ⟨t, z, _, he⟩
    exact (hf.away ha true j).2 t z he
  unfold Away at ha
  push Not at ha
  obtain ⟨u, z, rfl⟩ := ha
  obtain ⟨s, hs, hm⟩ := window_rep (by linarith : 0 < P) u
  have hs' : 2 < |s| := lt_of_not_ge fun h => hK _ hx ⟨s,z,h,A.eq_time hm z⟩
  obtain ⟨hl, hu⟩ := speed_bounds hp (A.bounds z)
  obtain ⟨b, hb⟩ := safe_time hP hs hs' hl hu
  refine ⟨b, ?_⟩
  rintro j hj ⟨t, w, ht, he⟩
  rw [A.eq_time hm z, hf.iterate] at he
  exact hb j hj t ht ((A.eq_iff _ _ _ _).mp he).2

/-- A modulus only at the scale needed in this step. -/
def Slip (A : Tubes T P Z) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ s t z, |s-t| ≤ ((N:ℝ)+1) * (8/(P-8)) → dist (A.ψ s z) (A.ψ t z) < δ

theorem Fast.close (hf : A.Fast G) (hP : 32 < P) {δ : ℝ} (hδ : 0 < δ)
    (slip : A.Slip N δ) (x : X) (b : Bool) {j : ℕ} (hj : j ≤ N+1) :
    dist ((move G b)^[j] x) ((move T b)^[j] x) < δ := by
  by_cases ha : A.Away x
  · rw [(hf.away ha b j).1, dist_self]
    exact hδ
  unfold Away at ha
  push Not at ha
  obtain ⟨s,z,rfl⟩ := ha
  rw [hf.iterate, A.iterate_T]
  apply slip
  rw [show s + (j:ℝ) * (sign b * speed P (A.weight z)) - (s + j * sign b) =
    (j:ℝ) * sign b * (speed P (A.weight z) - 1) by ring, abs_mul, abs_mul, abs_sign,
    mul_one, abs_of_nonneg (Nat.cast_nonneg j)]
  exact mul_le_mul (by exact_mod_cast hj) (speed_slip hP (A.bounds z))
    (abs_nonneg _) (by positivity)

theorem Fast.dist_lt [CompactSpace X] (hf : A.Fast G) (hP : 32 < P)
    {δ : ℝ} (hδ : 0 < δ) (slip : A.Slip N δ) : D G T < δ :=
  D_lt hδ (fun x b => hf.close hP hδ slip x b (j := 1) (Nat.succ_le_succ (Nat.zero_le N)))

theorem Fast.hits (hf : A.Fast G) (hP : 32 < P) {ε δ : ℝ} (hδ : 0 < δ)
    (slip : A.Slip N δ) (he : δ ≤ ε/4)
    (hits : ∀ x b, Hits T x b N (ε/4)) : ∀ x b, Hits G x b N (ε/2) := by
  intro x b y
  obtain ⟨j, hj, hy⟩ := hits x b y
  have hc := hf.close hP hδ slip x b (hj.trans (Nat.le_succ _))
  exact ⟨j, hj, by linarith [dist_triangle ((move G b)^[j] x) ((move T b)^[j] x) y]⟩

end Scottish115.Tubes
