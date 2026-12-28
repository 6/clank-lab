import Reduction

/-! Version 2. Fix a family of finite samples before making claims about it.
The distance and price tests are separate, with no comparison time in
any of the three estimates. -/
namespace Traffic
noncomputable section
open Finset

-- Degeneracy of the first estimate.
def Collapse : Prop := ∀ ε : ℝ, 0 < ε → ∃ g : Grid,
  ∀ Y, Tests g Y → Y.h (flat g.m 1) ≤ ε

theorem empty_list_iff : Estimates ↔ Collapse := by
  constructor
  · intro he ε hε
    obtain ⟨g,W,hw,hb⟩ := he (ε/3) (by positivity)
    refine ⟨g, fun Y hy => ?_⟩
    obtain ⟨a,b,c⟩ := hb Y hy
    have := sum_bound hy W hw
    linarith
  · intro he ε hε
    obtain ⟨g,hg⟩ := he ε hε
    exact ⟨g, [], by simp, fun Y hy => by simpa using And.intro (hg Y hy) hε.le⟩

namespace V2

def Distance (g : Grid) (h : Profile g.m → ℝ) : Prop :=
  h (flat g.m g.s) ≤ g.s ∧
  ∀ p q, g.has p → g.has q → ∀ d : ℝ,
    (∀ k ≤ g.m, stamp q k - stamp p k ≤ d) → h q - h p ≤ d

def Charges (g : Grid) (P : Profile g.m → Profile g.m) : Prop :=
  P (flat g.m g.s) = flat g.m 0 ∧
  (∑ a, P (flat g.m 1) a) ≤ 1 ∧
  ∀ (p q : Profile g.m), g.has p → g.has q → ∀ (d : ℝ), 0 ≤ d →
    (∃ k ≤ g.m, d = stamp q k - stamp p k) →
    ∀ x, compatible p q d x →
      0 ≤ ∑ a, x a * (P q a - P p a)

theorem distance_of_tests {g : Grid} {Y : Prices g.m} (ht : Tests g Y) :
    Distance g Y.h := by
  refine ⟨ht.1, ?_⟩
  intro p q hp hq d hd
  let f (k : ℕ) := stamp q k - stamp p k
  have h0 : 0 ∈ range (g.m+1) := mem_range.mpr (by omega)
  obtain ⟨k,hk,hmax⟩ := exists_max_image _ f ⟨0,h0⟩
  have hf (l : ℕ) (hl : l ≤ g.m) : stamp q l - stamp p l ≤ f k :=
    hmax l (mem_range.mpr (by omega))
  have hn : 0 ≤ f k := by simpa [stamp] using hf 0 (by omega)
  have hroad : compatible p q (f k) (flat g.m 0) := by
    intro i
    exact Or.inl ⟨sub_nonpos.mpr (hf _ i.isLt.le), sub_nonpos.mpr (hf _ i.isLt), rfl⟩
  have hkm : k ≤ g.m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh := (le_max_right _ _).trans
    (ht.2.2.2 _ _ hp hq _ hn ⟨k,hkm,rfl⟩ _ hroad)
  simp only [pay, flat, zero_mul, sum_const_zero, sub_nonpos] at hh
  exact hh.trans (hd _ hkm)

theorem charges_of_tests {g : Grid} {Y : Prices g.m} (ht : Tests g Y) :
    Charges g Y.price := by
  refine ⟨ht.2.1,ht.2.2.1,?_⟩
  intro p q hp hq d hn hd x hx
  exact (le_max_left _ _).trans (ht.2.2.2 _ _ hp hq _ hn hd _ hx)

structure Sample where
  g : Grid
  W : List (Event g.m)

namespace Sample
variable (S : Sample)
def amount (h : Profile S.g.m → ℝ) : ℝ :=
  (S.W.map fun e => e.w * (h e.q - h e.p)).sum

def Covers (ε : ℝ) : Prop :=
  ∀ h, Distance S.g h → h (flat S.g.m 1) ≤ ε + S.amount h

def Own (ε : ℝ) : Prop :=
  ∀ P, Charges S.g P →
    (S.W.map fun e => e.own ⟨fun _ => 0, P⟩).sum ≤ ε

def Later (ε : ℝ) : Prop :=
  ∀ P, Charges S.g P →
    (S.W.map fun e => e.later ⟨fun _ => 0, P⟩).sum ≤ ε

theorem stamp_flat (a : ℝ) :
    stamp (flat S.g.m a) S.g.m = a := by
  have hm : (S.g.m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast S.g.phases)
  simp [stamp, flat, mul_comm, mul_div_cancel_right₀ _ hm]

theorem required_movement {ε : ℝ} (h : S.Covers ε) :
    1 - ε ≤ S.amount (fun p => stamp p S.g.m) := by
  have hd : Distance S.g (fun p => stamp p S.g.m) := by
    exact ⟨(S.stamp_flat _).le, fun _ _ _ _ _ hb => hb S.g.m le_rfl⟩
  have h' := h _ hd
  rw [S.stamp_flat] at h'
  linarith

theorem nonempty {ε : ℝ} (he : ε < 1) (h : S.Covers ε) : S.W ≠ [] := by
  intro hw
  have ht := S.required_movement h
  simp [amount, hw] at ht
  linarith

end Sample

-- Inputs are indexed by the proposed construction. No field can
-- change the grids or weights chosen for the others.
structure Inputs (A : ℝ → Sample) : Prop where
  valid : ∀ ε, 0 < ε → ∀ e ∈ (A ε).W, Event.Valid (A ε).g e
  covers : ∀ ε, 0 < ε → (A ε).Covers ε
  own : ∀ ε, 0 < ε → (A ε).Own ε
  later : ∀ ε, 0 < ε → (A ε).Later ε
  duality : Alternative
  realization : ∀ (G : Network) (m : ℕ), Phases G m → G.Equilibrium

theorem main_of_inputs {A : ℝ → Sample} : Inputs A → Claim := by
  intro data
  refine Traffic.main_of_inputs ⟨?_, data.duality, data.realization⟩
  intro ε he
  refine ⟨(A ε).g, (A ε).W, data.valid ε he, ?_⟩
  intro Y hy
  have hp := charges_of_tests hy
  exact ⟨data.covers ε he _ (distance_of_tests hy),
         data.own ε he _ hp, data.later ε he _ hp⟩

end V2
end
end Traffic

#print axioms Traffic.empty_list_iff
#print axioms Traffic.V2.distance_of_tests
#print axioms Traffic.V2.charges_of_tests
#print axioms Traffic.V2.Sample.required_movement
#print axioms Traffic.V2.Sample.nonempty
#print axioms Traffic.V2.main_of_inputs
