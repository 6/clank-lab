import Scheme

/-! The results, with every definition they need written out from Mathlib.

Jobs run for one unit of time on one machine and have to start at their release times. A
running job can be aborted, and only completed jobs count. -/

open MeasureTheory
namespace UnitIntervals
noncomputable section
open Classical

/-- A job is a pair: its release time and its weight. -/
abbrev Job := ℝ × ℝ

/-- An input is a finite list of jobs in order of release, with nonnegative times and weights. -/
def Input (h : List Job) : Prop :=
  h.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ a ∈ h, 0 ≤ a.1 ∧ 0 ≤ a.2

/-- An input whose jobs have distinct release times. -/
def Distinct (h : List Job) : Prop := Input h ∧ h.Pairwise (fun a b => a.1 < b.1)

/-- Release time and weight of job `i`, counted from 0. -/
def release (h : List Job) (i : ℕ) : ℝ := (h[i]?.map Prod.fst).getD 0
def weight (h : List Job) (i : ℕ) : ℝ := (h[i]?.map Prod.snd).getD 0

/-- One machine can complete all jobs with indices in `I`. -/
def Schedule (h : List Job) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, i < h.length) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → release h i + 1 ≤ release h j

/-- A deterministic online algorithm sees the jobs released so far and says whether to start
the last of them. Starting a job aborts the job that is running, if any. -/
abbrev Algorithm := List Job → Prop

/-- Job `i` is started, and no other job is started before it ends. -/
def Completes (A : Algorithm) (h : List Job) (i : ℕ) : Prop :=
  i < h.length ∧ A (h.take (i+1)) ∧
    ∀ j < h.length, i < j → release h j < release h i + 1 → ¬ A (h.take (j+1))

/-- Total weight of the completed jobs. -/
def value (A : Algorithm) (h : List Job) : ℝ :=
  ∑ i ∈ Finset.range h.length, if Completes A h i then weight h i else 0

/-- Some randomized algorithm, which is a random deterministic one, has on every input in the
class `P` an expected value of at least `1/c` times the weight of every schedule. -/
def Competitive (P : List Job → Prop) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Ω → Algorithm),
    IsProbabilityMeasure μ ∧ (∀ h, MeasurableSet {ω | A ω h}) ∧
    ∀ h, P h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∫ ω, value (A ω) h ∂μ

/-- The best competitive ratio of a randomized algorithm. -/
def ratio : ℝ := sInf {c | Competitive Input c}

/-! Algorithms that may also stop the running job without starting another one. -/

/-- Job `i` is completed by an algorithm that also stops jobs. As before, `A` says whether to
start the last of the jobs released so far. When the jobs `g` have been released, the running
job is stopped at time `S g`, or at once if this time has passed, unless a further job is
released by then. So job `i` has to complete under `A`, and at each release `j` during its run
the time for stopping is not before its end, or not before the next release. -/
def StopCompletes (A : Algorithm) (S : List Job → ℝ) (h : List Job) (i : ℕ) : Prop :=
  Completes A h i ∧ ∀ j < h.length, i ≤ j → release h j < release h i + 1 →
    release h i + 1 ≤ S (h.take (j+1)) ∨
      (j + 1 < h.length ∧ release h (j+1) ≤ S (h.take (j+1)))

/-- Total weight of the jobs completed by an algorithm that also stops jobs. -/
def stopValue (A : Algorithm) (S : List Job → ℝ) (h : List Job) : ℝ :=
  ∑ i ∈ Finset.range h.length, if StopCompletes A S h i then weight h i else 0

/-- The same as `Competitive`, for randomized algorithms that also stop jobs. -/
def StopCompetitive (P : List Job → Prop) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Ω → Algorithm)
    (S : Ω → List Job → ℝ),
    IsProbabilityMeasure μ ∧ (∀ h, MeasurableSet {ω | A ω h}) ∧
    (∀ h, Measurable fun ω => S ω h) ∧
    ∀ h, P h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∫ ω, stopValue (A ω) (S ω) h ∂μ

/-! Algorithms that see all jobs with the same release time together. -/

/-- The jobs of `h` released up to time `t`. -/
def seen (h : List Job) (t : ℝ) : List Job := h.filter fun a => a.1 ≤ t

/-- At each release time the algorithm is given all jobs released so far, including all those
released at this time. It answers with the index of one of the latter, to start that job, or
with `none`. Any other answer starts nothing. -/
abbrev Together := List Job → Option ℕ

/-- Job `i` is started at its release time. -/
def Starts (B : Together) (h : List Job) (i : ℕ) : Prop :=
  i < h.length ∧ B (seen h (release h i)) = some i

/-- Job `i` is started, and no job is started later but before it ends. -/
def TogetherCompletes (B : Together) (h : List Job) (i : ℕ) : Prop :=
  Starts B h i ∧
    ∀ j, Starts B h j → release h i < release h j → release h i + 1 ≤ release h j

/-- The same if the running job is also stopped at time `S g`, or at once if this time has
passed, when `g` are the jobs released so far and no further job is released by then. -/
def TogetherStopCompletes (B : Together) (S : List Job → ℝ) (h : List Job) (i : ℕ) : Prop :=
  TogetherCompletes B h i ∧
    ∀ j < h.length, release h i ≤ release h j → release h j < release h i + 1 →
      release h i + 1 ≤ S (seen h (release h j)) ∨
        ∃ k < h.length, release h j < release h k ∧ release h k ≤ S (seen h (release h j))

/-- Total weight of the completed jobs. -/
def togetherValue (B : Together) (h : List Job) : ℝ :=
  ∑ i ∈ Finset.range h.length, if TogetherCompletes B h i then weight h i else 0
def togetherStopValue (B : Together) (S : List Job → ℝ) (h : List Job) : ℝ :=
  ∑ i ∈ Finset.range h.length, if TogetherStopCompletes B S h i then weight h i else 0

/-- The same as `Competitive`, for randomized algorithms that see all jobs with the same
release time together. -/
def TogetherCompetitive (P : List Job → Prop) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → Together),
    IsProbabilityMeasure μ ∧ (∀ g i, MeasurableSet {ω | B ω g = some i}) ∧
    ∀ h, P h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∫ ω, togetherValue (B ω) h ∂μ

/-- The same if these algorithms may also stop the running job without starting another. -/
def TogetherStopCompetitive (P : List Job → Prop) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → Together)
    (S : Ω → List Job → ℝ),
    IsProbabilityMeasure μ ∧ (∀ g i, MeasurableSet {ω | B ω g = some i}) ∧
    (∀ g, Measurable fun ω => S ω g) ∧
    ∀ h, P h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∫ ω, togetherStopValue (B ω) (S ω) h ∂μ

/-! The linear programs. -/

/-- A word lists jobs, the newest first, as pairs `(d, m)`: when the job is released, exactly
the first `d` jobs have had time to end, and `m` is its weight. -/
abbrev Word := List (ℕ × ℕ)

/-- The number `d` never falls and is at most the number of earlier jobs, and `1 ≤ m ≤ B`. -/
def Legal (B : ℕ) : Word → Prop
  | [] => True
  | x :: u => Legal B u ∧ (u.head?.map Prod.fst).getD 0 ≤ x.1 ∧ x.1 ≤ u.length ∧ 1 ≤ x.2 ∧ x.2 ≤ B

/-- The largest weight of a schedule, either without the newest job or with it added to a
schedule of the first `d` jobs. -/
def opt : Word → ℕ
  | [] => 0
  | x :: u => max (opt u) (opt (u.drop (u.length - x.1)) + x.2)
termination_by u => u.length
decreasing_by all_goals simp

/-- Weight of job `p`, counted from 0 at the oldest. -/
def wt : Word → ℕ → ℕ
  | [], _ => 0
  | x :: u, p => if p < u.length then wt u p else x.2

/-- The program for words of length at most `N` has a solution of value `s`. Here `H u p` is `s`
times the probability that job `p` is running or completed after the word `u`. -/
def Solvable (B N : ℕ) (s : ℝ) : Prop :=
  ∃ H : Word → ℕ → ℝ, (∀ u p, 0 ≤ H u p) ∧
    ∀ x u, Legal B (x :: u) → (x :: u).length ≤ N →
      (∀ p < u.length, H (x :: u) p ≤ H u p) ∧
      (∀ p < x.1, H (x :: u) p = H u p) ∧
      ∑ p ∈ Finset.Ico x.1 (u.length + 1), H (x :: u) p ≤ s ∧
      (opt (x :: u) : ℝ) ≤ ∑ p ∈ Finset.range (u.length + 1), wt (x :: u) p * H (x :: u) p

/-- The optimal value of program `k`. -/
def program (k : ℕ) : ℝ :=
  sInf {s | Solvable (2^k * 2^(2*k*2^k)) (1 + (2^k)^2 * (2*k*2^k + 2*k)) s}

/-! These definitions agree with those used in the proofs. -/

theorem competitive_input :
    Competitive Input = IntervalScheduling.Competitive IntervalScheduling.Input := rfl
theorem competitive_distinct :
    Competitive Distinct = IntervalScheduling.Competitive IntervalScheduling.Distinct := rfl

theorem legal_eq (B : ℕ) : ∀ u : Word, Legal B u = IntervalScheduling.Legal B u
  | [] => rfl
  | x :: u => by
    simp only [Legal, IntervalScheduling.Legal, legal_eq B u]
    cases u <;> rfl

theorem opt_eq : ∀ (n : ℕ) (u : Word), u.length = n → opt u = IntervalScheduling.opt u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro (_ | ⟨x, u⟩) h
    · simp [opt, IntervalScheduling.opt]
    · simp only [List.length_cons] at h
      rw [opt, IntervalScheduling.opt, ih _ (by omega) u rfl,
        ih _ (by simp only [List.length_drop]; omega) (u.drop (u.length - x.1)) rfl]

theorem wt_eq : ∀ (u : Word) (p : ℕ), wt u p = IntervalScheduling.wt u p
  | [], _ => rfl
  | x :: u, p => by simp only [wt, IntervalScheduling.wt, wt_eq u p]

theorem solvable_eq (B N : ℕ) (s : ℝ) : Solvable B N s = IntervalScheduling.Solvable B N s := by
  simp only [Solvable, IntervalScheduling.Solvable, legal_eq, wt_eq, fun u => opt_eq _ u rfl]

theorem program_eq (k : ℕ) : program k = IntervalScheduling.program k := by
  simp only [program, IntervalScheduling.program, solvable_eq]
  rfl

/-! The results. -/

/-- Fung, Poon and Zheng conjectured that no `c` below 2 is possible. -/
theorem below_two : Competitive Input (29258/15279) ∧ (29258/15279 : ℝ) < 1.915 :=
  ⟨IntervalScheduling.upper, by norm_num⟩

/-- A lower bound, which needs only inputs with distinct release times. -/
theorem lower_bound (c : ℝ) (hc : Competitive Distinct c) : 1 + Real.log 2 + 1/10^6 ≤ c :=
  IntervalScheduling.lower hc

/-- Finite linear programs approximate the best ratio, with a known error. -/
theorem approximation (k : ℕ) (hk : 1 ≤ k) :
    program k ≤ ratio ∧ ratio ≤ program k + 8*2^k/((2:ℝ)^k - 1)^2 := by
  rw [program_eq]
  exact ⟨(IntervalScheduling.program_bounds hk).1, (IntervalScheduling.program_bounds hk).2.2⟩

/-- The best ratio stays the same if only inputs with distinct release times count. -/
theorem ratio_distinct : sInf {c | Competitive Distinct c} = ratio := by
  have low : BddBelow {c | Competitive Distinct c} := ⟨_, fun c h => lower_bound c h⟩
  have sub : {c | Competitive Input c} ⊆ {c | Competitive Distinct c} :=
    fun c h => IntervalScheduling.Competitive.distinct h
  refine le_antisymm (csInf_le_csInf low ⟨_, below_two.1⟩ sub) ?_
  refine le_of_tendsto IntervalScheduling.program_tendsto (Filter.Eventually.of_forall fun k => ?_)
  refine csInf_le_csInf ⟨1, fun s h => ?_⟩ ⟨_, sub below_two.1⟩ fun c h =>
    IntervalScheduling.Competitive.solvable h _ _
  exact h.one_le (Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos _))
    (by unfold IntervalScheduling.maxLength; omega)

/-- The best ratio lies strictly between the lower bound of Epstein and Levin and 2. -/
theorem ratio_bounds : 1 + Real.log 2 + 1/10^6 ≤ ratio ∧ ratio ≤ 29258/15279 :=
  ⟨le_csInf ⟨_, below_two.1⟩ fun c h => lower_bound c (IntervalScheduling.Competitive.distinct h),
    csInf_le ⟨_, fun c h => lower_bound c (IntervalScheduling.Competitive.distinct h)⟩ below_two.1⟩

/-- The shares of the optimum named in the README: at least 52.2% is possible, and the bound
`1 + ln 2` allows at most 59.1%, rounded. -/
theorem shares : (0.522 : ℝ) < 1/(29258/15279) ∧
    0.5905 < 1/(1 + Real.log 2) ∧ 1/(1 + Real.log 2) < 0.5915 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h0 : 0 < 1 + Real.log 2 := by linarith
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

/-! Stopping jobs does not help: continue the job until the next start instead. -/

theorem input_weight {h : List Job} (H : Input h) (i : ℕ) : 0 ≤ weight h i :=
  IntervalScheduling.Input.weight_nonneg (h := h) H i

theorem stopValue_nonneg {h : List Job} (H : Input h) (A : Algorithm) (S : List Job → ℝ) :
    0 ≤ stopValue A S h :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [input_weight H i]

theorem stopValue_le {h : List Job} (H : Input h) (A : Algorithm) (S : List Job → ℝ) :
    stopValue A S h ≤ value A h :=
  Finset.sum_le_sum fun i _ => by
    by_cases c : StopCompletes A S h i
    · rw [ite_eq_left c, ite_eq_left c.1]
    · rw [ite_eq_right c]; split_ifs <;> simp [input_weight H i]

theorem integrable_value {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Algorithm} (hA : ∀ h, MeasurableSet {ω | A ω h}) (h : List Job) :
    Integrable (fun ω => value (A ω) h) μ :=
  integrable_finsetSum _ fun i _ => by
    have m : MeasurableSet {ω | Completes (A ω) h i} :=
      IntervalScheduling.measurable_completes hA h i
    exact ((integrable_const (weight h i)).indicator m).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])

/-- An algorithm that never stops a job without starting another. -/
theorem stopValue_never {h : List Job} (H : Input h) (A : Algorithm) :
    stopValue A (fun g => release g (g.length - 1) + 1) h = value A h := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : StopCompletes A (fun g => release g (g.length - 1) + 1) h i ↔ Completes A h i := by
    refine ⟨fun c => c.1, fun c => ⟨c, fun j hj hij _ => Or.inl ?_⟩⟩
    have l : (h.take (j+1)).length - 1 = j := by simp; omega
    have r : release (h.take (j+1)) j = release h j := by simp [release]
    have m : release h i ≤ release h j := by
      rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      · have := List.pairwise_iff_getElem.1 H.1 i j c.1 hj hij
        simpa [release, hj, c.1] using this
    simp only [l, r]; linarith
  simp only [e]

theorem stopCompetitive_iff {P : List Job → Prop} (hP : ∀ h, P h → Input h)
    (h1 : P [((0:ℝ), (1:ℝ))]) (c : ℝ) : StopCompetitive P c ↔ Competitive P c := by
  constructor
  · rintro ⟨Ω, _, μ, A, S, _, hA, _, H⟩
    have c0 : 0 ≤ c := by
      have h4 := H _ h1 {0} ⟨by simp, by simp⟩
      have h2 : 0 ≤ ∫ ω, stopValue (A ω) (S ω) [((0:ℝ), (1:ℝ))] ∂μ :=
        integral_nonneg fun ω => stopValue_nonneg (hP _ h1) _ _
      by_contra! hc
      have h3 := mul_nonpos_of_nonpos_of_nonneg hc.le h2
      simp [weight] at h4
      linarith
    exact ⟨Ω, _, μ, A, ‹_›, hA, fun h Hh I hI => (H h Hh I hI).trans <|
      mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ω => stopValue_nonneg (hP h Hh) _ _) (integrable_value hA h)
        (Filter.Eventually.of_forall fun ω => stopValue_le (hP h Hh) _ _)) c0⟩
  · rintro ⟨Ω, _, μ, A, _, hA, H⟩
    exact ⟨Ω, _, μ, A, fun _ g => release g (g.length - 1) + 1, ‹_›, hA,
      fun _ => measurable_const, fun h Hh I hI => by
        simpa only [stopValue_never (hP h Hh)] using H h Hh I hI⟩

/-- The best ratio stays the same if an algorithm may also stop the running job at any time
without starting another, on all inputs and on those with distinct release times. -/
theorem ratio_stop : sInf {c | StopCompetitive Input c} = ratio ∧
    sInf {c | StopCompetitive Distinct c} = ratio := by
  simp only [stopCompetitive_iff (P := Input) (fun _ h => h) (by simp [Input]),
    stopCompetitive_iff (P := Distinct) (fun _ h => h.1) (by simp [Distinct, Input])]
  exact ⟨rfl, ratio_distinct⟩

/-! Seeing all jobs with the same release time together does not help either. -/

theorem release_mono {h : List Job} (H : Input h) {i j : ℕ} (hij : i ≤ j) (hj : j < h.length) :
    release h i ≤ release h j := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · have := List.pairwise_iff_getElem.1 H.1 i j (by omega) hj hij
    simpa [release, hj, hij.trans hj] using this

theorem release_take {h : List Job} {m j : ℕ} (hj : j < m) :
    release (h.take m) j = release h j := by simp [release, hj]

/-- The jobs released up to time `t` come first. -/
theorem seen_take (t : ℝ) : ∀ {h : List Job}, Input h →
    ∃ m ≤ h.length, seen h t = h.take m ∧ ∀ j < h.length, j < m ↔ release h j ≤ t
  | [], _ => ⟨0, by simp [seen]⟩
  | a :: h, H => by
    obtain ⟨H1, H2⟩ := H
    rw [List.pairwise_cons] at H1
    by_cases c : a.1 ≤ t
    · obtain ⟨m, hm, e, f⟩ := seen_take t (h := h) ⟨H1.2, fun b hb => H2 b (by simp [hb])⟩
      refine ⟨m+1, by simpa using hm, by simpa [seen, c] using e, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa [release] using c
      · have := f j (by simpa using hj)
        simpa [release] using this
    · refine ⟨0, by simp, ?_, fun j hj => ?_⟩
      · simp only [seen, List.take_zero, List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simpa using c
        · have := H1.1 b hb
          simp only [decide_eq_true_eq]; linarith
      · have : a.1 ≤ release (a :: h) j := by
          have := release_mono (h := a :: h) ⟨List.pairwise_cons.2 H1, H2⟩ (Nat.zero_le j) hj
          simpa [release] using this
        constructor
        · omega
        · intro h'; linarith

/-- The jobs seen at the release of job `i`. -/
theorem seen_release {h : List Job} (H : Input h) {i : ℕ} (hi : i < h.length) :
    ∃ m ≤ h.length, i < m ∧ seen h (release h i) = h.take m ∧
      release h (m-1) = release h i ∧ ∀ j < h.length, j < m ↔ release h j ≤ release h i := by
  obtain ⟨m, hm, e, f⟩ := seen_take (release h i) H
  have him : i < m := (f i hi).2 le_rfl
  exact ⟨m, hm, him, e, le_antisymm ((f (m-1) (by omega)).1 (by omega))
    (release_mono H (by omega) (by omega)), f⟩

theorem seen_distinct {h : List Job} (H : Distinct h) {i : ℕ} (hi : i < h.length) :
    seen h (release h i) = h.take (i+1) := by
  obtain ⟨m, hm, him, e, r, -⟩ := seen_release H.1 hi
  have : m = i + 1 := by
    by_contra hne
    have := List.pairwise_iff_getElem.1 H.2 i (m-1) hi (by omega) (by omega)
    have h1 : m - 1 < h.length := by omega
    simp [release, hi, h1] at r
    linarith
  rw [e, this]

/-- `A` starts job `k` of `g` at the last release time in `g`, and no job after it. -/
def LastStart (A : Algorithm) (g : List Job) (k : ℕ) : Prop :=
  k < g.length ∧ release g k = release g (g.length - 1) ∧ A (g.take (k+1)) ∧
    ∀ j < g.length, k < j → ¬ A (g.take (j+1))

/-- Start the last job that `A` starts at this release time. -/
def together (A : Algorithm) : Together := fun g =>
  if c : ∃ k, LastStart A g k then some c.choose else none

theorem together_eq (A : Algorithm) (g : List Job) (k : ℕ) :
    together A g = some k ↔ LastStart A g k := by
  have u : ∀ {k l}, LastStart A g k → LastStart A g l → k = l := fun {k l} a b => by
    rcases lt_trichotomy k l with c | c | c
    · exact absurd b.2.2.1 (a.2.2.2 l b.1 c)
    · exact c
    · exact absurd a.2.2.1 (b.2.2.2 k a.1 c)
  unfold together
  split_ifs with c
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ c.choose_spec, fun e => u c.choose_spec e⟩
  · exact ⟨fun e => by simp at e, fun e => absurd ⟨k, e⟩ c⟩

theorem measurable_together {Ω : Type} [MeasurableSpace Ω] {A : Ω → Algorithm}
    (hA : ∀ h, MeasurableSet {ω | A ω h}) (g : List Job) (k : ℕ) :
    MeasurableSet {ω | together (A ω) g = some k} := by
  simp only [together_eq, LastStart]
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((hA _).inter ?_))
  have e : {ω | ∀ j < g.length, k < j → ¬ A ω (g.take (j+1))} =
      ⋂ j, ⋂ (_ : j < g.length), ⋂ (_ : k < j), {ω | A ω (g.take (j+1))}ᶜ := by
    ext ω; simp
  exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (hA _).compl)

theorem together_completes {h : List Job} (H : Input h) {A : Algorithm} {i : ℕ}
    (c : Completes A h i) : TogetherCompletes (together A) h i := by
  obtain ⟨hi, h1, h2⟩ := c
  have st : ∀ j, Starts (together A) h j → A (h.take (j+1)) := fun j ⟨hj, e⟩ => by
    obtain ⟨m, hm, hjm, e', -, -⟩ := seen_release H hj
    rw [e', together_eq] at e
    have := e.2.2.1
    rwa [List.take_take, min_eq_left (by omega)] at this
  refine ⟨⟨hi, ?_⟩, fun j hj hr => ?_⟩
  · obtain ⟨m, hm, him, e, r, f⟩ := seen_release H hi
    have l : (h.take m).length = m := by simp [hm]
    rw [e, together_eq]
    refine ⟨by omega, ?_, ?_, fun j hj hij => ?_⟩
    · rw [l, release_take him, release_take (by omega), r]
    · rwa [List.take_take, min_eq_left (by omega)]
    · rw [l] at hj
      rw [List.take_take, min_eq_left (by omega)]
      exact h2 j (by omega) hij (by linarith [(f j (by omega)).1 hj])
  · by_contra! hlt
    have hij : i < j := by
      by_contra! hji
      linarith [release_mono H hji hi]
    exact h2 j hj.1 hij hlt (st j hj)

theorem measurable_togetherCompletes {Ω : Type} [MeasurableSpace Ω] {B : Ω → Together}
    (hB : ∀ g i, MeasurableSet {ω | B ω g = some i}) (h : List Job) (i : ℕ) :
    MeasurableSet {ω | TogetherCompletes (B ω) h i} := by
  have st : ∀ j, MeasurableSet {ω | Starts (B ω) h j} := fun j =>
    (MeasurableSet.const _).inter (hB _ _)
  have e : {ω | TogetherCompletes (B ω) h i} = {ω | Starts (B ω) h i} ∩
      ⋂ j, ({ω | Starts (B ω) h j}ᶜ ∪
        {_ω | release h i < release h j → release h i + 1 ≤ release h j}) := by
    ext ω
    simp only [TogetherCompletes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (st i).inter (MeasurableSet.iInter fun j => (st j).compl.union (MeasurableSet.const _))

theorem Competitive.together {c : ℝ} (hc : Competitive Input c) : TogetherCompetitive Input c := by
  have c0 : 0 ≤ c := by
    have := lower_bound c (IntervalScheduling.Competitive.distinct hc)
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  obtain ⟨Ω, _, μ, A, _, hA, H⟩ := hc
  have hB := fun g i => measurable_together hA g i
  refine ⟨Ω, _, μ, fun ω => UnitIntervals.together (A ω), ‹_›, hB, fun h Hh I hI =>
    (H h Hh I hI).trans (mul_le_mul_of_nonneg_left ?_ c0)⟩
  refine integral_mono (integrable_value hA h) ?_ fun ω => Finset.sum_le_sum fun i _ => ?_
  · exact integrable_finsetSum _ fun i _ =>
      ((integrable_const (weight h i)).indicator (measurable_togetherCompletes hB h i)).congr
        (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  · by_cases d : Completes (A ω) h i
    · rw [ite_eq_left d, ite_eq_left (together_completes Hh d)]
    · rw [ite_eq_right d]; split_ifs <;> simp [input_weight Hh i]

theorem TogetherCompetitive.stop {c : ℝ} (hc : TogetherCompetitive Input c) :
    TogetherStopCompetitive Input c := by
  obtain ⟨Ω, _, μ, B, _, hB, H⟩ := hc
  refine ⟨Ω, _, μ, B, fun _ g => release g (g.length - 1) + 1, ‹_›, hB,
    fun _ => measurable_const, fun h Hh I hI => ?_⟩
  have e : ∀ ω, togetherStopValue (B ω) (fun g => release g (g.length - 1) + 1) h =
      togetherValue (B ω) h := fun ω => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : TogetherStopCompletes (B ω) (fun g => release g (g.length - 1) + 1) h i ↔
        TogetherCompletes (B ω) h i := by
      refine ⟨fun c => c.1, fun c => ⟨c, fun j hj hij _ => Or.inl ?_⟩⟩
      obtain ⟨m, hm, hjm, e, r, -⟩ := seen_release Hh hj
      have l : (h.take m).length = m := by simp [hm]
      simp only [e, l]
      rw [release_take (by omega), r]; linarith
    simp only [this]
  simp only [e]
  exact H h Hh I hI

theorem TogetherStopCompetitive.distinct {c : ℝ} (hc : TogetherStopCompetitive Input c) :
    Competitive Distinct c := by
  obtain ⟨Ω, _, μ, B, S, _, hB, _, H⟩ := hc
  have nn : ∀ {h}, Input h → ∀ ω, 0 ≤ togetherStopValue (B ω) (S ω) h := fun Hh ω =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [input_weight Hh i]
  have c0 : 0 ≤ c := by
    have h1 : Input [((0:ℝ), (1:ℝ))] := by simp [Input]
    have h4 := H _ h1 {0} ⟨by simp, by simp⟩
    by_contra! hc
    have h3 := mul_nonpos_of_nonpos_of_nonneg hc.le (integral_nonneg (μ := μ) (nn h1))
    simp [weight] at h4
    linarith
  have hA : ∀ g : List Job, MeasurableSet {ω | B ω g = some (g.length - 1)} := fun g => hB g _
  refine ⟨Ω, _, μ, fun ω g => B ω g = some (g.length - 1), ‹_›, hA, fun h Hh I hI =>
    (H h Hh.1 I hI).trans (mul_le_mul_of_nonneg_left ?_ c0)⟩
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (nn Hh.1)) (integrable_value hA h)
    (Filter.Eventually.of_forall fun ω => Finset.sum_le_sum fun i _ => ?_)
  by_cases d : TogetherStopCompletes (B ω) (S ω) h i
  · have st : ∀ j < h.length, B ω (h.take (j+1)) = some ((h.take (j+1)).length - 1) →
        Starts (B ω) h j := fun j hj e => ⟨hj, by
      have l : (h.take (j+1)).length - 1 = j := by simp; omega
      rw [seen_distinct Hh hj, e, l]⟩
    have : Completes (fun g => B ω g = some (g.length - 1)) h i := by
      obtain ⟨⟨⟨hi, d1⟩, d2⟩, -⟩ := d
      refine ⟨hi, ?_, fun j hj hij hr hs => ?_⟩
      · have l : (h.take (i+1)).length - 1 = i := by simp; omega
        rw [seen_distinct Hh hi] at d1
        simp only [l, d1]
      · have lt : release h i < release h j := by
          have := List.pairwise_iff_getElem.1 Hh.2 i j hi hj hij
          simpa [release, hi, hj] using this
        linarith [d2 j (st j hj hs) lt]
    rw [ite_eq_left d, ite_eq_left this]
  · rw [ite_eq_right d]; split_ifs <;> simp [input_weight Hh.1 i]

theorem between {T : Set ℝ} (h1 : {c | Competitive Input c} ⊆ T)
    (h2 : T ⊆ {c | Competitive Distinct c}) : sInf T = ratio := by
  have low : BddBelow {c | Competitive Distinct c} := ⟨_, fun c h => lower_bound c h⟩
  refine le_antisymm (csInf_le_csInf (low.mono h2) ⟨_, below_two.1⟩ h1) ?_
  rw [← ratio_distinct]
  exact csInf_le_csInf low ⟨_, h1 below_two.1⟩ h2

/-- The best ratio stays the same if the algorithm sees all jobs with the same release time
together. -/
theorem ratio_together : sInf {c | TogetherCompetitive Input c} = ratio :=
  between (fun _ h => Competitive.together h) fun _ h => h.stop.distinct

/-- The best ratio also stays the same if such an algorithm may in addition stop the running
job at any time without starting another. -/
theorem ratio_together_stop : sInf {c | TogetherStopCompetitive Input c} = ratio :=
  between (fun _ h => (Competitive.together h).stop) fun _ h => h.distinct

/-! Small tests of the definitions. -/

/-- One job: the algorithm that starts everything completes it. -/
example : Completes (fun _ => True) [(0, 5)] 0 := ⟨by simp, trivial, fun j h1 h2 => by simp at h1; omega⟩

/-- One job that is stopped halfway is not completed, and one stopped at its end is. -/
example : ¬ StopCompletes (fun _ => True) (fun _ => 1/2) [(0, 5)] 0 := fun h => by
  have := h.2 0 (by simp) le_rfl (by simp [release])
  norm_num [release] at this
example : StopCompletes (fun _ => True) (fun _ => 1) [(0, 5)] 0 :=
  ⟨⟨by simp, trivial, fun j h1 h2 => by simp at h1; omega⟩, fun j _ _ _ => by simp [release]⟩

/-- Of two jobs released together, the one that is named is completed, and the other is not. -/
example : TogetherCompletes (fun _ => some 0) [(0, 5), (0, 3)] 0 ∧
    ¬ TogetherCompletes (fun _ => some 0) [(0, 5), (0, 3)] 1 :=
  ⟨⟨⟨by simp, rfl⟩, fun j hj hr => by have := hj.2; simp at this; subst this; linarith⟩,
    fun h => by have := h.1.2; simp at this⟩

/-- Two overlapping jobs do not fit in one schedule. -/
example : ¬ Schedule [(0, 1), (1/2, 1)] {0, 1} := fun h => by
  have := h.2 0 (by simp) 1 (by simp) (by simp)
  norm_num [release] at this

/-- Weights 2, 3, 2, where only the first and the last job fit together. -/
example : opt [(1, 2), (0, 3), (0, 2)] = 4 := by simp [opt]

end
end UnitIntervals

/-- info: 'UnitIntervals.below_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.below_two

/-- info: 'UnitIntervals.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.lower_bound

/-- info: 'UnitIntervals.approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.approximation

/-- info: 'UnitIntervals.ratio_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.ratio_distinct

/-- info: 'UnitIntervals.ratio_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.ratio_bounds

/-- info: 'UnitIntervals.ratio_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.ratio_stop

/-- info: 'UnitIntervals.ratio_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.ratio_together

/-- info: 'UnitIntervals.ratio_together_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.ratio_together_stop

/-- info: 'UnitIntervals.shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnitIntervals.shares

/-- info: 'IntervalScheduling.opt_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalScheduling.opt_greatest
