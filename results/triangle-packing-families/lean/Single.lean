import Rows
import SingleData
import SingleBound

/-! Proposition 11. Use the unscaled rational coordinates of the bottom
layer. Add the lifted rows analytically, as in the proof of Lemma 6. -/
namespace TrianglePacking.Single
open Layer

abbrev V : ℤ := 500_000_000_000
abbrev F : ℤ := 89217635000

def grid (a : C) : Pt := ((a.1 : ℤ) - a.2, a.2)

private lemma metric (a b : Pt) :
    d2 a b = (a.1 + a.2 - (b.1 + b.2)) ^ 2 + 3 * (a.2 - b.2) ^ 2 := by
  unfold d2
  ring

private lemma sqDist_eq (x y : ℕ) : (sqDist x y : ℤ) = ((x : ℤ) - y)^2 := by
  unfold sqDist
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_mul, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_mul, Nat.cast_sub h]
    ring

private lemma far_ok (a : C) : ∀ l : List C,
    l.Pairwise (fun b c => b.1 ≤ c.1) → far a l = true →
    ∀ b ∈ l, 4 * (V*V) ≤ d2 (grid a) (grid b)
  | [], _, _, _, hb => by simp at hb
  | b :: t, hs, hf, c, hc => by
    rw [List.pairwise_cons] at hs
    rw [far] at hf
    rw [metric]
    simp only [grid, sub_add_cancel]
    split at hf
    · rename_i hab
      have hbc : b.1 ≤ c.1 := by
        rcases List.mem_cons.mp hc with rfl | h
        · exact le_rfl
        · exact hs.1 _ h
      have hx : (U : ℤ) ≤ (c.1 : ℤ) - a.1 := by omega
      have := pow_le_pow_left₀ (by positivity) hx 2
      norm_num [U] at this
      unfold V
      nlinarith [sq_nonneg ((a.2 : ℤ) - c.2)]
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hf
      rcases List.mem_cons.mp hc with rfl | h
      · have hx : ((U * U : ℕ) : ℤ) ≤
            (((c.1-a.1)*(c.1-a.1) + 3*sqDist a.2 c.2 : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hf.1
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, sqDist_eq] at hx
        have hd : ((c.1-a.1 : ℕ) : ℤ)^2 ≤ ((a.1 : ℤ) - c.1)^2 := by
          rcases le_total a.1 c.1 with h | h
          · rw [Nat.cast_sub h]
            exact le_of_eq (by ring)
          · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
            simpa using sq_nonneg ((a.1 : ℤ) - c.1)
        norm_num [U, V] at hx ⊢
        nlinarith
      · have := far_ok a t hs.2 hf.2 c h
        rw [metric] at this
        simpa only [grid, sub_add_cancel] using this

private theorem test_ok : ∀ l : List C, test l = true →
    l.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (l.map grid).Pairwise (fun a b => 4 * (V*V) ≤ d2 a b) ∧
    ∀ a ∈ l, good a.1 a.2 = true
  | [], _ => by simp
  | [a], h => by simpa [test] using h
  | a :: b :: t, h => by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hab, ha⟩, hf⟩, ht⟩ := h
    obtain ⟨hs, hp, hg⟩ := test_ok (b::t) ht
    refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp hs).1 _ h)
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact far_ok a _ hs hf x hx
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact ha
      · exact hg _ h

private lemma row_ok (a : C) (hg : good a.1 a.2 = true)
    (r i : ℕ) (hr : 9 ≤ r) :
    4 * (V*V) ≤ d2 (grid a) (2 * V * (i : ℤ), (r : ℤ)*V + F) := by
  rw [metric]
  simp only [grid, sub_add_cancel]
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨-, -⟩, hq⟩, hleft⟩, hright⟩ := hg
  by_cases h : r = 9
  · subst r
    let t := (a.1 + 410_782_365_000) % U
    have hy : a.2 ≤ Q := by unfold Q; omega
    have ht : t ≤ U := (Nat.mod_lt _ (by decide : 0 < U)).le
    have hl : ((U : ℤ)*U) ≤ (t : ℤ)*t + 3*((Q-a.2 : ℕ) : ℤ)*((Q-a.2 : ℕ) : ℤ) := by
      exact_mod_cast hleft
    have hh : ((U : ℤ)*U) ≤ ((U-t : ℕ) : ℤ)*((U-t : ℕ) : ℤ) +
        3*((Q-a.2 : ℕ) : ℤ)*((Q-a.2 : ℕ) : ℤ) := by exact_mod_cast hright
    rw [Nat.cast_sub hy] at hl hh
    rw [Nat.cast_sub ht] at hh
    have hd : (t : ℤ) ≤ (a.1 : ℤ) - (1000000000000*i + 4589217635000) ∨
        (U : ℤ) - t ≤ 1000000000000*i + 4589217635000 - (a.1 : ℤ) := by
      unfold t U
      omega
    clear_value t
    norm_num [U, Q] at hl hh
    norm_num [V, F]
    rcases hd with hd | hd
    · nlinarith [pow_le_pow_left₀ (by positivity) hd 2]
    · have hn : (0 : ℤ) ≤ (U : ℤ) - t := by omega
      have := pow_le_pow_left₀ hn hd 2
      norm_num [U] at this
      nlinarith
  · have hd : (900_000_000_000 : ℤ) ≤ r * V + F - (a.2 : ℤ) := by
      unfold V F
      omega
    have := pow_le_pow_left₀ (by decide) hd 2
    have : (900_000_000_000 : ℤ)^2 ≤ ((a.2 : ℤ) - (r * V + F))^2 := by
      rwa [sub_sq_comm]
    unfold V at *
    nlinarith [sq_nonneg ((a.1 : ℤ) - (2 * 500_000_000_000 * i + (r * 500_000_000_000 + F)))]

theorem single_fits : Fits (T 1440 + 1) 1439.17843527 := by
  obtain ⟨l, hn, ht⟩ := data
  obtain ⟨-, hp, hg⟩ := test_ok l ht
  have hw : ∀ a ∈ l.map grid, 0 ≤ a.2 ∧ 0 ≤ a.1 ∧
      a.1 + 2*a.2 ≤ ((1440 : ℤ)-1)*(2*V)+2*F := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have := hg b hb
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [grid, V, F]
    omega
  have h := fits_join (m := 1440) (k := 9) (v := V) (f := F) (by decide) (by decide)
    (by decide) _ hp hw (by
      intro a ha r i hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact row_ok b (hg b hb) r i hr)
  rw [List.length_map, hn] at h
  convert h using 1
  · decide +kernel
  · norm_num [V, F]

end TrianglePacking.Single

namespace TrianglePacking

theorem single :
    T 1440 + 1 = 1037521 ∧ L (T 1440 + 1) ≤ 1439.1784368 ∧
    ∀ (s : ℝ) (u w e : ℕ → ℝ), 0 ≤ s → Pattern 720 1 s u w e →
      1439.178437 < 1439 + s := by
  refine ⟨by decide, ?_, fun _ _ _ _ hs hp => single_pattern hs hp⟩
  exact (Single.single_fits.L_le (by norm_num)).trans (by norm_num)

end TrianglePacking
