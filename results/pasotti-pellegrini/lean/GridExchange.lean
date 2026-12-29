import BacherPrimePower.ReflectionSwitch

/-!
The exact-length reduction in Section 1 of the odd-grid argument.
This strengthens the unit substitution lemmas in ReflectionSwitch to
simultaneous replacements with the appropriate divisibility, allowing
repeated values on either side. The grid matching remains to be supplied.
-/

namespace BacherPrimePower

/-- Any occurrence of a length divisible by gcd(d,v) may be changed to d. -/
theorem exchange_divisible {n old d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n)
    (hg : Nat.gcd d (2 * n + 1) ∣ old)
    (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    {h0 : ZMod (2 * n + 1)} (hfix : ∀ z, μ z = z ↔ z = h0)
    {M : Multiset ℕ} (hlen : doubleLengths (2 * n + 1) μ = old ::ₘ old ::ₘ M) :
    ∃ (h : ZMod (2 * n + 1)) (ν : Equiv.Perm (ZMod (2 * n + 1))),
      ν * ν = 1 ∧ (∀ z, ν z = z ↔ z = h) ∧
      doubleLengths (2 * n + 1) ν = d ::ₘ d ::ₘ M := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  have hm : old ∈ doubleLengths v μ := by rw [hlen]; simp
  obtain ⟨u, hu, hdist⟩ := Multiset.mem_map.mp hm
  have huf : u ∈ Finset.univ.filter fun z : ZMod v => μ z ≠ z := hu
  let w := μ u
  have huw : u ≠ w := (Finset.mem_filter.mp huf).2.symm
  have hu0 : u ≠ h0 := fun h => huw ((hfix u).mpr h).symm
  have hw0 : w ≠ h0 := fun h => huw (μ.injective ((hfix w).mpr h).symm)
  obtain ⟨hinv, hlen', hholes⟩ := del_edge_perm μ hμ huw rfl
  rw [hdist, hlen] at hlen'
  have hM : doubleLengths v (μ * Equiv.swap u w) = M := by
    simpa using hlen'.symm
  subst M
  -- Orient the deleted edge to realise its shorter difference.
  change min (u - w).val (w - u).val = old at hdist
  rw [← hdist] at hg
  rcases min_cases (u - w).val (w - u).val with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hg
    apply insertion_three_holes hd hnd _ hinv hw0 huw.symm hu0.symm _ hg
    intro z
    rw [hholes, hfix]
    tauto
  · rw [he] at hg
    apply insertion_three_holes hd hnd _ hinv hu0 huw hw0.symm _ hg
    intro z
    rw [hholes, hfix]
    tauto

/-- Substitute a whole labelled list. R records unaffected doubled lengths. -/
theorem grid_exchange {n : ℕ} {olds news : List ℕ}
    (pairs : List.Forall₂ (fun a d => 1 ≤ d ∧ d ≤ n ∧ Nat.gcd d (2*n+1) ∣ a) olds news)
    (μ : Equiv.Perm (ZMod (2*n+1))) (h0 : ZMod (2*n+1)) (R : Multiset ℕ)
    (hμ : μ * μ = 1) (hfix : ∀ z, μ z = z ↔ z = h0)
    (hlen : doubleLengths (2*n+1) μ = (olds : Multiset ℕ) + (olds : Multiset ℕ) + R) :
    ∃ (h : ZMod (2*n+1)) (ν : Equiv.Perm (ZMod (2*n+1))),
      ν * ν = 1 ∧ (∀ z, ν z = z ↔ z = h) ∧
      doubleLengths (2*n+1) ν = (news : Multiset ℕ) + (news : Multiset ℕ) + R := by
  induction pairs generalizing μ h0 R with
  | nil => exact ⟨h0, μ, hμ, hfix, hlen⟩
  | @cons a d old ds hd _ ih =>
    have ha : doubleLengths (2*n+1) μ =
        a ::ₘ a ::ₘ ((old : Multiset ℕ) + (old : Multiset ℕ) + R) := by
      rw [hlen]
      simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    obtain ⟨h, ν, hν, hh, he⟩ := exchange_divisible hd.1 hd.2.1 hd.2.2 μ hμ hfix ha
    obtain ⟨x, ξ, hξ, hx, hxlen⟩ := ih ν h (d ::ₘ d ::ₘ R) hν hh (by
      rw [he]
      simp only [Multiset.add_cons])
    refine ⟨x, ξ, hξ, hx, ?_⟩
    rw [hxlen]
    simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

#print axioms grid_exchange

end BacherPrimePower
