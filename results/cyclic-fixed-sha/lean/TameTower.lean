/-! The inequality behind the length count in the proof of Theorem 11 (the
paper's Section 7 and Appendix C). Core Lean only; Theorem 11 itself is not
formalized.

Let `O` be totally ramified of degree `r` over `Z_p`, with uniformizer `ϖ`, so
that `p` has `ϖ`-valuation `r`. The term `C(p^j, i) ϖ^i` of
`(1 + ϖ)^(p^j) - 1` has `ϖ`-valuation `r (j - m) + i`, where `m = v_p(i)`
(Kummer). The term `i = 1` has valuation `r j + 1`.

* `length_step`: if `r + 2 ≤ p` and `m ≥ 1`, then `r m + 2 ≤ p^m`.
* `term_gt`: every term with `2 ≤ i ≤ p^j` has valuation larger than
  `r j + 1`. The hypothesis `m = 0 ∨ p^m ≤ i` holds when `p^m` divides `i`.
* `length_sharp`: `length_step` fails for `r = p - 1` and `m = 1`.

So the valuation of `(1 + ϖ)^(p^j) - 1` is exactly `r j + 1` when
`r ≤ p - 2`. Kummer's formula for `v_p(C(p^j, i))` is not formalized. -/

namespace TameTower

/-- `r m + 2 ≤ p^m` for `r ≤ p - 2` and `m ≥ 1`. -/
theorem length_step {p r m : Nat} (hr : r + 2 ≤ p) (hm : 1 ≤ m) :
    r * m + 2 ≤ p ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hr
    | succ k =>
      have h1 : r * (k + 1) + 2 ≤ p ^ (k + 1) := ih (by omega)
      have h2 : p ≤ p ^ (k + 1) := by
        have := Nat.pow_le_pow_right (show 1 ≤ p by omega) (show 1 ≤ k + 1 by omega)
        simpa using this
      have h3 : p ^ (k + 1 + 1) = p ^ (k + 1) * p := Nat.pow_succ p (k + 1)
      have h4 : p ^ (k + 1) * 2 ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left _ (by omega)
      have h5 : r * (k + 1 + 1) = r * (k + 1) + r := by rw [Nat.mul_succ]
      omega

/-- Each term `i` with `2 ≤ i` has valuation `r (j - m) + i > r j + 1`, where
`m ≤ j` and either `m = 0` or `p^m ≤ i`. -/
theorem term_gt {p r j m i : Nat} (hr : r + 2 ≤ p) (hmj : m ≤ j) (hi : 2 ≤ i)
    (hpm : m = 0 ∨ p ^ m ≤ i) : r * j + 1 < r * (j - m) + i := by
  have hsplit : r * (j - m) + r * m = r * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hmj]
  rcases hpm with h0 | hle
  · subst h0
    simp
    omega
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp
      omega
    · have := length_step hr hpos
      omega

/-- The bound `r ≤ p - 2` cannot be weakened to `r ≤ p - 1`. -/
theorem length_sharp : ¬ ∀ p r m : Nat, r + 1 ≤ p → 1 ≤ m → r * m + 2 ≤ p ^ m := by
  intro h
  have := h 7 6 1 (by decide) (by decide)
  omega

/-- info: 'TameTower.length_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TameTower.length_step

/-- info: 'TameTower.term_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TameTower.term_gt

/-- info: 'TameTower.length_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TameTower.length_sharp

end TameTower
