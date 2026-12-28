import ClockPaths
import Busy
import InverseClock

/-! Realize rank clocks as earliest physical arrival times in a point-queue network. -/

namespace Traffic.EqClocks

open Set

/-- Invert the vertex clocks to obtain a conserving flow. The piece rules give
service on each arc, and reachability witnesses that the labels are attained. -/
theorem equilibrium {G : Network} {U : G.V → ℝ → ℝ} {X : G.E → ℝ → ℝ}
    (hcont : ∀ v, ContinuousOn (U v) (Icc 0 1))
    (hm : ∀ v, StrictMonoOn (U v) (Icc 0 1))
    (hu : ∀ v, 0 ≤ U v 0)
    (hs : ∀ z ∈ Icc (0 : ℝ) 1, U G.src z = z / G.rate)
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, U G.dst z = z)
    (hx : ∀ e, X e 0 = 0)
    (htail : ∀ e, ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        0 ≤ X e b - X e a ∧ X e b - X e a ≤ c * (U (G.tail e) b - U (G.tail e) a))
    (hhead : ∀ e, ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        0 ≤ X e b - X e a ∧ X e b - X e a ≤ c * (U (G.head e) b - U (G.head e) a))
    (hdiv : ∀ z ∈ Icc (0 : ℝ) 1, G.div (fun e => X e z) = G.flux z)
    (hinit : ∀ e, U (G.head e) 0 ≤ U (G.tail e) 0 + G.delay e)
    (hpieces : ∀ e, PointQueue.Pieces (G.cap e) (G.delay e)
      (U (G.tail e)) (U (G.head e)) (X e) 0 1)
    (hreach : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, ClockPaths.Reach G U z v) :
    G.Equilibrium := by
  obtain ⟨A, B, hcons, hcurves⟩ :=
    InverseClock.exists_conserves hcont hm hu hs hd hx htail hhead hdiv
  have arc (e : G.E) : PointQueue.Arc (G.cap e) (G.delay e)
      (U (G.tail e)) (U (G.head e)) (X e) (A e) (B e) := by
    obtain ⟨⟨ca, ra, sa, ea⟩, ⟨cb, rb, sb, eb⟩⟩ := hcurves e
    exact ⟨G.capPos e, G.delayNN e, hm _, hcont _, hm _, hcont _, hu _, hu _,
      ca, cb, sa _ le_rfl, sb _ le_rfl,
      fun t ht => (ea t ht).trans (ea _ le_rfl).symm,
      fun t ht => (eb t ht).trans (eb _ le_rfl).symm,
      ra, rb, hpieces e, hinit e⟩
  refine ⟨A, B, U, fun e => (arc e).service, hcons, fun v => ⟨hcont v, hm v⟩,
    fun e => (arc e).startA, fun e => (arc e).endA, ?_⟩
  intro z h0 h1
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  have nonneg (v : G.V) : 0 ≤ U v z :=
    (hu v).trans ((hm v).monotoneOn (left_mem_Icc.mpr zero_le_one) hz h0)
  have label (e : G.E) : G.exitAt A B e (U (G.tail e) z) =
      max (U (G.head e) z) (U (G.tail e) z + G.delay e) :=
    (arc e).exitAt_label hz
  refine ⟨hs z hz, hd z hz, ?_, fun e =>
    ((arc e).rankA z hz).trans ((arc e).rankB z hz).symm⟩
  intro v
  constructor
  · -- Each edge in the clock witness realizes the head label exactly.
    induction hreach z hz v with
    | start =>
      rw [hs z hz]
      exact .start
    | @step e _ fits ih =>
      rw [← max_eq_left fits, ← label e]
      exact .step ih
  · -- FIFO propagates the lower bound along every physical route.
    intro t path
    induction path with
    | start => exact (hs z hz).le
    | @step e t _ ih =>
      calc
        U (G.head e) z ≤ G.exitAt A B e (U (G.tail e) z) := by
          rw [label e]
          exact le_max_left _ _
        _ ≤ G.exitAt A B e t :=
          (arc e).monotoneOn_exitAt (nonneg _) ((nonneg _).trans ih) ih

end Traffic.EqClocks

#print axioms Traffic.EqClocks.equilibrium
