import Flight.GapVolume

/-! # Grid the longer edge first, then the difference of slopes -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}

omit [Setting] in
lemma grid18 {R : ℝ} (hu : 0 < U) (hp : 0 < P) (hr : P ≤ R) :
    ∃ (N : ℕ) (f : ℕ → ℝ), (N:ℝ) ≤ 17*R/P ∧
      ∀ t : ℝ, |t| * U ≤ 2*R → ∃ n ∈ Finset.range N, |t-f n| * U ≤ P/4 := by
  have hR := hp.trans_le hr
  obtain ⟨N,f,hN,h⟩ := Edge.mesh (T:=2*R/U) (s:=P/4/U) (by positivity) (by positivity)
  refine ⟨N,f,hN.trans ?_,fun t ht => ?_⟩
  · field_simp; linarith
  obtain ⟨n,hn,he⟩ := h t ((le_div_iff₀ hu).mpr ht)
  exact ⟨n,hn,(le_div_iff₀ hu).mp he⟩

def gridTest (U V P Q D t s x y : ℝ) : Prop :=
  |t-x| * U ≤ P/4 ∧ |s-y| * V ≤ Q/4 ∧ |y-x| * min U V ≤ 2*D ∧
    (D ≤ 8*max P Q ∨ D ≤ 4*(|y-x| * min U V))

omit [Setting] in
lemma grid_long (hv : 0 < V) (hu : V ≤ U) (hp : 0 < P) (hq : 0 < Q)
    (hw : P ≤ W) (hd : max P Q ≤ D) :
    ∃ (N M : ℕ) (f g : ℕ → ℕ → ℝ), (N:ℝ)*M ≤ (17*W/P)*(17*D/Q) ∧
      ∀ t s : ℝ, |t| * U ≤ 2*W → D/2 < max (max P Q) (|s-t| * V) → |s-t| * V ≤ D →
        ∃ n ∈ Finset.range N, ∃ m ∈ Finset.range M, gridTest U V P Q D t s (f n m) (g n m) := by
  have hp' := (le_max_left P Q).trans hd
  have hq' := (le_max_right P Q).trans hd
  obtain ⟨N,f,hn,hf⟩ := grid18 (hv.trans_le hu) hp hw
  obtain ⟨M,g,hm,hg⟩ := grid18 hv hq hq'
  refine ⟨N,M,fun n _ => f n,fun n m => f n + g m,mul_le_mul hn hm (by positivity)
    ((Nat.cast_nonneg _).trans hn),fun t s ht hl hh => ?_⟩
  obtain ⟨n,hN,he⟩ := hf t ht
  have he' := (mul_le_mul_of_nonneg_left hu (abs_nonneg (t-f n))).trans he
  obtain ⟨m,hM,he''⟩ := hg (s-f n) ((mul_le_mul_of_nonneg_right
    (abs_sub_le s t (f n)) hv.le).trans (by rw [add_mul]; linarith))
  have hs : |s-(f n+g m)| * V ≤ Q/4 := by rwa [←sub_sub]
  have hh' : |(f n+g m)-f n| * V ≤ 2*D := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_le (f n+g m) s (f n)) hv.le
    have h' := mul_le_mul_of_nonneg_right (abs_sub_le s t (f n)) hv.le
    rw [add_mul,abs_sub_comm (f n+g m) s] at h
    rw [add_mul] at h'
    linarith
  refine ⟨n,hN,m,hM,he,hs,by rwa [min_eq_right hu],?_⟩
  rw [min_eq_right hu]
  by_cases h : D ≤ 8*max P Q
  · exact Or.inl h
  right
  have hx := mul_le_mul_of_nonneg_right (abs_sub_le s (f n+g m) t) hv.le
  have hy := mul_le_mul_of_nonneg_right (abs_sub_le (f n+g m) (f n) t) hv.le
  rw [add_mul] at hx
  rw [add_mul,abs_sub_comm (f n) t] at hy
  rcases lt_max_iff.mp hl with h'|h' <;> linarith [le_max_left P Q,le_max_right P Q]

omit [Setting] in
theorem pair_grid (hu : 0 < U) (hv : 0 < V) (hp : 0 < P) (hq : 0 < Q)
    (hw : P ≤ W) (hw' : Q ≤ W) (hd : max P Q ≤ D) :
    ∃ (N M : ℕ) (f g : ℕ → ℕ → ℝ), (N:ℝ)*M ≤ (17*W/P)*(17*D/Q) ∧
      ∀ t s : ℝ, |t| * U ≤ 2*W → |s| * V ≤ 2*W →
        D/2 < max (max P Q) (|s-t| * min U V) → |s-t| * min U V ≤ D →
        ∃ n ∈ Finset.range N, ∃ m ∈ Finset.range M, gridTest U V P Q D t s (f n m) (g n m) := by
  rcases le_total V U with h|h
  · obtain ⟨N,M,f,g,hn,hg⟩ := grid_long hv h hp hq hw hd
    refine ⟨N,M,f,g,hn,fun t s ht _ => ?_⟩
    rw [min_eq_right h]
    exact hg t s ht
  obtain ⟨N,M,f,g,hn,hg⟩ := grid_long (D:=D) hu h hq hp hw' (by rwa [max_comm])
  refine ⟨N,M,g,f,hn.trans_eq (by ring),fun t s _ hs => ?_⟩
  rw [min_eq_left h,abs_sub_comm,max_comm P Q]
  intro hlo hhi
  obtain ⟨n,hn,m,hm,h₁,h₂,h₃,h₄⟩ := hg s t hs hlo hhi
  refine ⟨n,hn,m,hm,h₂,h₁,?_⟩
  rw [min_comm,max_comm P Q,abs_sub_comm]
  exact ⟨h₃,h₄⟩

end SixSeven.Flight.Twin
