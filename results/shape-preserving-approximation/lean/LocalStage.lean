import WindowTail

/- From the local polynomial approximation
   to the exact Stage required by Reduction.lean. No estimates on arbitrary rival
   polynomials or integral functionals are assumed of the proxy construction. -/
noncomputable section
open Set Polynomial
namespace KLPS

variable {w f : Fn} {q n k K s : ℕ} {p : Poly} {ε : ℝ} {B : ℕ → ℝ}

/-- The squared frequency gap absorbs the number of coefficients and all q
    derivative losses. We use m = 4q+4. -/
lemma tail_small (w : Fn) (q : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hs : 1 ≤ s) (hn : n ≤ (3*s)^2)
    (hsig : 6 * mass w (4*q+4) ≤ (s : ℝ))
    (hleak : 24 * (1+b) * 3^(4*q+2) * mass w (4*q+4) ≤ (s : ℝ)) :
    let t := mass w (4*q+4) / (s : ℝ)^(4*q+4)
    t ≤ 1/6 ∧ (n : ℝ) * (2*(1+b)*((n : ℝ)^(2*q) * t)) ≤ 1/12 := by
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hm := mass_nonneg w (4*q+4)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith [le_self_pow₀ hs₁ (show 4*q+4 ≠ 0 by omega)]
  · have hpow : (n : ℝ)^(2*q+1) ≤ 3^(4*q+2) * (s : ℝ)^(4*q+2) := by
      rw [← mul_pow, show 4*q+2 = 2*(2*q+1) by omega, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    calc
      _ = 2*(1+b)*(n : ℝ)^(2*q+1)*mass w (4*q+4) / (s : ℝ)^(4*q+4) := by
        rw [pow_succ _ (2*q)]; ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).mpr
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2*(1+b))) hm
        have h' := mul_le_mul_of_nonneg_right
          (hleak.trans (le_self_pow₀ hs₁ (by decide : (2 : ℕ) ≠ 0)))
          (by positivity : 0 ≤ (s : ℝ)^(4*q+2))
        rw [show 4*q+4 = 4*q+2+2 by omega, pow_add _ _ 2]
        linarith

lemma Weight.leak (hw : Weight w) {m : ℕ} (hs : 0 < s)
    (hK : n + (s+m) ≤ K+1) {b : ℝ} (hb : 0 ≤ b)
    (ht : (n : ℝ) * (2*(1+b)*((n : ℝ)^(2*q) * (mass w m / (s : ℝ)^m))) ≤ 1/12)
    (he : 0 < ε) (hp : p.natDegree < n) (hprox : Near f p (b*ε))
    (P : Poly) (hP : P.natDegree < n) (hnear : Near f P (scale w q * ε)) :
    |(scale w q • moment hw.toWindow (wave_cont K) q) (P-p)| ≤ scale w q * ε / 12 := by
  have hd : (P-p).natDegree < n :=
    (natDegree_sub_le P p).trans_lt (max_lt hP hp)
  have hdiff : ∀ x ∈ I, |val (P-p) x| ≤ (1+b)*ε := by
    intro x hx
    have h := (hnear _ hx).trans
      (mul_le_mul_of_nonneg_right (scale_le w q) he.le)
    have h' := hprox x hx
    simp only [val, eval_sub] at h h' ⊢
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2,
      (abs_le.mp h').1, (abs_le.mp h').2]
  let t := mass w m / (s : ℝ)^m
  have ht₀ : 0 ≤ t := div_nonneg (mass_nonneg _ _) (by positivity)
  have hbas := pd_bound _ ht₀ (osc_bound hw.toWindow hs hK) q
  have h := extend_bound ((osc hw.toWindow K).comp (pd q))
    (show 0 ≤ (1+b)*ε by positivity) hbas hd hdiff
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (scale_pos w q), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos w q).le
  refine h.trans ?_
  convert mul_le_mul_of_nonneg_right ht he.le using 1 <;> (try unfold t) <;> ring

/-- Uniform jet estimates on a polynomial proxy, plus its much more precise
    approximation to one wave on the window. The constants B are fixed before
    choosing the neighborhood. -/
structure Proxy (w : Fn) (q k n K s : ℕ) (B : ℕ → ℝ) (f : Fn) where
  p : Poly
  ε : ℝ
  pos : 0 < ε
  deg : p.natDegree < n
  size : n ≤ (3*s)^2
  gap : n + 2*s ≤ K+1
  band : ∀ x ∈ I, w x ≠ 0 → |D q (val p) x - ε * wave K x| ≤ ε/12
  jets : ∀ r ≤ k, ∀ x ∈ I,
    (n : ℝ)^q * |D r f x - D r (val p) x| ≤ B r * ((n : ℝ)^r * ε)

def constants (w : Fn) (q : ℕ) (B : ℕ → ℝ) (r : ℕ) := B r / scale w q

lemma constants_nonneg (w : Fn) (q : ℕ) (hB : ∀ r, 0 ≤ B r) (r : ℕ) :
    0 ≤ constants w q B r := div_nonneg (hB r) (scale_pos w q).le

def Proxy.stage (a : Proxy w q k n K s B f) (hw : Weight w) (hf : Smooth f)
    (hflat : ∀ x ∈ I, w x * D q f x = 0) (hB : ∀ r, 0 ≤ B r)
    (hn : k+q < n) (hs : 4*q+4 ≤ s)
    (hsig : 6 * mass w (4*q+4) ≤ (s : ℝ))
    (hleak : 24 * (1+B 0) * 3^(4*q+2) * mass w (4*q+4) ≤ (s : ℝ)) :
    Stage q k n (constants w q B) f := by
  have ht := tail_small w q (hB 0) (by omega) a.size hsig hleak
  have hK := a.gap
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hε := a.pos
  have hc := scale_pos w q
  have h₀ : Near f a.p (B 0 * a.ε) := by
    intro x hx
    have h := a.jets 0 (Nat.zero_le _) x hx
    simp only [D, iteratedDerivWithin_zero, pow_zero, one_mul] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hn₁)).trans h
  refine ⟨scale w q * a.ε, by positivity, a.p, a.deg,
    scale w q • moment hw.toWindow (wave_cont K) q,
    hw.signal (by omega) (by omega) ht.1 a.pos a.band,
    hw.leak (by omega) (by omega) (hB 0) ht.2 a.pos a.deg h₀, ?_, ?_⟩
  · exact fun _ _ hp h => cost hw.toWindow hw.nonneg (wave_cont K)
      (fun _ hx => le_of_abs_le (wave_bound K hx)) hf hflat hp (by positivity) h
  · intro r hr
    have hr' := (Finset.mem_Icc.mp hr).2
    have hn₀ : 0 < (n : ℝ)^q := by positivity
    have he : free r n f ≤ B r * ((n : ℝ)^r * a.ε) / (n : ℝ)^q :=
      free_le_proxy a.deg (by omega) fun x hx =>
        (le_div_iff₀' hn₀).mpr (a.jets r hr' x hx)
    rw [constants, show B r / scale w q * ((n : ℝ)^r * (scale w q * a.ε)) =
      B r * ((n : ℝ)^r * a.ε) by field_simp]
    exact (le_div_iff₀' hn₀).mp he


variable {X : Type} [TopologicalSpace X] {F : X → Fn}

/-- The remaining density problem only concerns a single proxy in each open set.
    The gap parameter can be taken to be half the integer square root of n. -/
def DenseProxies (w : Fn) (q : ℕ) (B : ℕ → ℝ) (F : X → Fn) : Prop :=
  ∀ (k S : ℕ) (U : Set X), IsOpen U → U.Nonempty →
    ∃ x ∈ U, ∃ n K s : ℕ, k+q < n ∧ S ≤ s ∧ Nonempty (Proxy w q k n K s B (F x))

theorem local_stage_of_proxies (hw : Weight w) (hB : ∀ r, 0 ≤ B r)
    (hf : ∀ x, Smooth (F x)) (hflat : ∀ x, ∀ y ∈ I, w y * D q (F x) y = 0)
    (hd : DenseProxies w q B F) (k : ℕ) (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ n : ℕ, k+q < n ∧ Nonempty (Stage q k n (constants w q B) (F x)) := by
  obtain ⟨S, hS⟩ := exists_nat_gt (max (6 * mass w (4*q+4))
    (24 * (1+B 0) * 3^(4*q+2) * mass w (4*q+4)))
  obtain ⟨x, hx, n, K, s, hn, hs, ⟨a⟩⟩ := hd k (max (4*q+4) S) U ho hne
  have h := hS.le.trans (show (S : ℝ) ≤ s by exact_mod_cast (show S ≤ s by omega))
  exact ⟨x, hx, n, hn, ⟨a.stage hw (hf x) (hflat x) hB hn (by omega)
    (max_le_iff.mp h).1 (max_le_iff.mp h).2⟩⟩

end KLPS

#print axioms KLPS.Weight.leak
#print axioms KLPS.Proxy.stage
#print axioms KLPS.local_stage_of_proxies
