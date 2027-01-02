import SeparationBB

namespace BlackBox
open Separation Finset
open scoped Classical
noncomputable section

structure Raw (k : ℕ) where
  step : ℕ → Action (Vertex k)
  ticks : ℕ
  gates : ℕ

variable {k : ℕ}
def Raw.charge (a : Raw k) := a.ticks * (2*a.gates+1)
def Raw.ok (a : Raw k) (O : Language) (i : Idx k) :=
  ∃ v, execute a.step O a.gates a.ticks 0 = some v ∧ Sol none (circuit O i) v

/-- An interpreter maps a natural-number description and the public
input index to a clocked machine, independently of the oracle. -/
abbrev Interpreter := ∀ k, ℕ → Idx k → Raw k

def truncate (U : Interpreter) : Machines := fun k d i =>
  let a := U k d.val i
  if e : a.charge ≤ q k then ⟨a.step,a.ticks,a.gates,e⟩
  else ⟨fun _ => .stop none,0,0,by simp⟩

lemma eventually (A D : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, A*(k+1)^D ≤ q k := by
  refine ⟨2^(5+A+2*D),fun k hk => ?_⟩
  have hk' : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hk)
  let t := k.log2
  have ht : 5+A+2*D ≤ t := (Nat.le_log2 hk').mpr hk
  have he : A+(t+1)*D ≤ k := by
    have h1 := Nat.mul_le_mul_right t ht
    have h2 := square_lt_pow (show 5 ≤ t by omega)
    have h3 : 2^t ≤ k := Nat.log2_self_le hk'
    nlinarith
  calc
    _ ≤ 2^A * (2^(t+1))^D :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_log2_self D)
    _ = 2^(A+(t+1)*D) := by rw [← pow_mul,← pow_add]
    _ ≤ q k := Nat.pow_le_pow_right (by decide) he

/-- One Boolean oracle, every polynomial bound (also on inverse success),
all sufficiently large scales, then arbitrary mixtures of short programs.
The cutoff depends on the polynomial. -/
theorem polynomial (U : Interpreter) :
    ∃ O : Language, (∃ w, O = language (book w)) ∧
    ∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → ℕ, (∀ c, d c < 2^(A*(k+1)^D)) →
        (∀ c i, (U k (d c) i).charge ≤ A*(k+1)^D) →
        ∃ i : Idx k, chance p (fun c => (U k (d c) i).ok O i) <
          1 / ((A*(k+1)^D:ℕ) + 1 : K) := by
  obtain ⟨O,ho,hu⟩ := separation (truncate U)
  refine ⟨O,ho,fun A D => ?_⟩
  obtain ⟨r,hr⟩ := eventually (72*(A+1)) D
  refine ⟨r,?_⟩
  intro k hk C K _ _ _ _ p hp hm d hd hc
  have he := hr k hk
  have hg : 36*(A*(k+1)^D+1) < q k := by
    have hw : 1 ≤ (k+1)^D := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hh : q k ≤ h k := by unfold h b; nlinarith
  let f : C → Code k := fun c => ⟨d c,(hd c).trans_le
    (Nat.pow_le_pow_right (by decide) (show A*(k+1)^D ≤ h k by omega))⟩
  obtain ⟨i,hi⟩ := hu k C K p hp hm f
  have hx (c : C) : (U k (d c) i).ok O i ↔ correct O i (truncate U k (f c) i) := by
    have hfit := (hc c i).trans (show A*(k+1)^D ≤ q k by omega)
    simp only [truncate,f,hfit,↓reduceDIte]
    rfl
  refine ⟨i,?_⟩
  simp only [chance,hx]
  refine hi.trans_lt ?_
  rw [div_lt_div_iff₀ (by unfold groups; positivity) (by positivity),one_mul]
  have hg' : q k ≤ groups k := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hg.trans_le hg'

#print axioms polynomial
end
end BlackBox
