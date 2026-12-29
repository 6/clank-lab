import GridSmoke

/-! The two formulations, with the matching and divisor conditions written out.
The imported examples test the empty list and both outcomes at order 105. -/

open BacherPrimePower

-- A prescribed vertex is left uncovered. Each index names one pair.
example {v n : ℕ} (hv : v = 2*n+1)
    (L : Fin n → ℕ) (hr : ∀ i, 1 ≤ L i ∧ L i ≤ n) (hole : ZMod v) :
    (∃ e : (Fin n ⊕ Fin n) ≃ {z : ZMod v // z ≠ hole}, ∀ i,
      min ((e (.inl i)).val - (e (.inr i)).val).val
          ((e (.inr i)).val - (e (.inl i)).val).val = L i) ↔
    ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun i => d ∣ L i).card ≤ (v - d) / 2 :=
  pasotti_pellegrini_iff hv L hr hole

-- The same question in the language of undirected edges, with no specified hole.
private def distance (v : ℕ) : Sym2 (Fin v) → ℕ :=
  Sym2.lift ⟨fun x y =>
    let a := (x.val - y.val) + (y.val - x.val)
    min a (v - a), fun x y => by simp only [Nat.add_comm]⟩

example {v n : ℕ} (hv : v = 2*n+1)
    (L : Multiset ℕ) (hc : L.card = n) (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) :
    (∃ F : Finset (Sym2 (Fin v)),
       (F.card = n ∧ (∀ e ∈ F, ¬ e.IsDiag) ∧
         ∀ e ∈ F, ∀ f ∈ F, ∀ x, x ∈ e → x ∈ f → e = f) ∧
       F.val.map (distance v) = L) ↔
    ∀ d : ℕ, d ∣ v → 2 * (L.filter (d ∣ ·)).card + d ≤ v :=
  Restate.PP_iff hv L hc hr

/-- info: 'BacherPrimePower.pasotti_pellegrini_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BacherPrimePower.pasotti_pellegrini_iff

/-- info: 'BacherPrimePower.Restate.PP_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BacherPrimePower.Restate.PP_iff

/-- info: 'BacherPrimePower.nine_seats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BacherPrimePower.nine_seats

/-- info: 'BacherPrimePower.dvd_complement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BacherPrimePower.dvd_complement

/-- info: 'BacherPrimePower.orient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BacherPrimePower.orient_iff

/-- info: 'BacherPrimePower.kovacs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BacherPrimePower.kovacs_iff
