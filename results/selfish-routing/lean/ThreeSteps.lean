import CurlSums

/-! A three-coordinate table on positive grid levels. The middle shift
moves the initial j increment in D onto the weight v. -/

namespace Traffic.V2.ThreeSteps
noncomputable section
open Finset Curl CurlSums

/-- Replace exactly the selected profile entries when the indices are distinct. -/
def X {m : ℕ} (p : Profile m) (i j k : Fin m) (τ : ℝ) (a b c : ℕ) : Profile m :=
  Function.update (Function.update (Function.update p i (a * τ)) j (b * τ)) k (c * τ)

variable {g : Grid} {Y : Prices g.m} {p : Profile g.m} {i j k : Fin g.m}
variable {τ : ℝ} {L a b c : ℕ} {u v w : ℕ → ℝ}

private theorem has_update (hp : g.has p) {r : ℝ} (hr : r ∈ g.S) (i : Fin g.m) :
    g.has (Function.update p i r) := by
  intro x
  by_cases h : x = i
  · subst x
    simpa only [Function.update_self] using hr
  · rw [Function.update_of_ne h]
    exact hp x

/-- The table is grid-valued on the positive box. No level zero is required. -/
theorem has_X (hp : g.has p) (hS : ∀ l : ℕ, 1 ≤ l → l ≤ L → (l : ℝ) * τ ∈ g.S)
    (ha : 1 ≤ a) (ha' : a ≤ L) (hb : 1 ≤ b) (hb' : b ≤ L) (hc : 1 ≤ c) (hc' : c ≤ L) :
    g.has (X p i j k τ a b c) :=
  has_update (has_update (has_update hp (hS a ha ha') i) (hS b hb hb') j) (hS c hc hc') k

section Increments
variable {m : ℕ} {q : Profile m} {r s t : Fin m}

theorem X_left (hrs : r < s) (hst : s < t) :
    X q r s t τ (a + 1) b c = X q r s t τ a b c + bump r τ := by
  funext x
  by_cases h : x = r
  · subst x
    simp [X, hrs.ne, (lt_trans hrs hst).ne, bump, add_mul]
  · simp [X, Function.update_apply, h, bump]

theorem X_mid (hst : s < t) :
    X q r s t τ a (b + 1) c = X q r s t τ a b c + bump s τ := by
  funext x
  by_cases h : x = s
  · subst x
    simp [X, hst.ne, bump, add_mul]
  · simp [X, Function.update_apply, h, bump]

theorem X_right :
    X q r s t τ a b (c + 1) = X q r s t τ a b c + bump t τ := by
  funext x
  by_cases h : x = t
  · subst x
    simp [X, bump, add_mul]
  · simp [X, Function.update_apply, h, bump]

end Increments

/-- The weighted triangle in ordinary price differences. Only the left side
is reindexed, including the last level with its predecessor's weight. -/
theorem weighted_triangle_of_support
    (ht : Tests g Y) (hτ : 0 ≤ τ) (hij : i < j) (hjk : j < k)
    (hp : g.has p) (hS : ∀ l : ℕ, 1 ≤ l → l ≤ L → (l : ℝ) * τ ∈ g.S)
    (hu : Weight L u) (hv : Weight L v) (hw : Weight L w) :
    (∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), ∑ c ∈ range (L + 1),
      u a * prev v b * w c * (τ *
        (Curl.delta i τ (fun y => Y.price y j) (X p i j k τ a b c) -
         Curl.delta k τ (fun y => Y.price y j) (X p i j k τ a b c)))) ≤
    ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), ∑ c ∈ range (L + 1),
      terms u v w a b c (A Y (X p i j k τ a b c) i j τ)
        (A Y (X p i j k τ a b c) j k τ) := by
  have hs : ∀ a b c, a ≤ L → b ≤ L → c ≤ L →
      u a ≠ 0 → v b ≠ 0 → w c ≠ 0 → Steps g i j k τ (X p i j k τ) a b c := by
    intro a b c ha hb hc ha₀ hb₀ hc₀
    obtain ⟨ha₁, ha₂⟩ := hu.interior ha ha₀
    obtain ⟨hb₁, hb₂⟩ := hv.interior hb hb₀
    obtain ⟨hc₁, hc₂⟩ := hw.interior hc hc₀
    exact ⟨X_left hij hjk, X_mid hjk, X_right,
      has_X hp hS (Nat.succ_pos a) ha₂ hb₁ hb hc₁ hc,
      has_X hp hS ha₁ ha (Nat.succ_pos b) hb₂ hc₁ hc,
      has_X hp hS ha₁ ha hb₁ hb (Nat.succ_pos c) hc₂⟩
  refine le_trans (le_of_eq ?_) (CurlSums.weighted_triangle_of_support ht hτ hij hjk hu hv hw hs)
  refine sum_congr rfl fun a _ => ?_
  simpa only [mul_sum, mul_assoc, D, X_mid hjk] using
    congrArg (u a * ·) (CurlSums.shift hv.last (fun b =>
      ∑ c ∈ range (L + 1), w c * (τ *
        (Curl.delta i τ (fun y => Y.price y j) (X p i j k τ a b c) -
         Curl.delta k τ (fun y => Y.price y j) (X p i j k τ a b c))))).symm

end
end Traffic.V2.ThreeSteps

#print axioms Traffic.V2.ThreeSteps.has_X
#print axioms Traffic.V2.ThreeSteps.weighted_triangle_of_support
