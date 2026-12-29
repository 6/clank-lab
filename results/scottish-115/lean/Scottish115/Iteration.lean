import Scottish115.Limit
import Mathlib.Tactic.Positivity

/-! Choose a sequence by dependent recursion. A single finite-time sign may depend
on the stage and the initial point. The final orbit uses all integer times. -/

noncomputable section

open Filter Topology Metric

namespace Scottish115

private def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private theorem mesh_small {ε : ℝ} (hε : 0 < ε) : ∃ n, mesh n < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists

private def test (p q : S3) (n : ℕ) : Set S3 :=
  {x | mesh n ≤ dist x p ∧ mesh n ≤ dist x q}

private theorem compact_test (p q : S3) (n : ℕ) : IsCompact (test p q n) :=
  ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).isCompact

private structure Stage (p q : S3) (n : ℕ) where
  f : S3 ≃ₜ S3
  r : ℝ
  pos : 0 < r
  small : 10*r < mesh n
  good : Good p q f r

variable {p q : S3}

private def Successor {n : ℕ} (s : Stage p q n) (t : Stage p q (n+1)) : Prop :=
  t.r < s.r/2 ∧ D t.f s.f < 6*s.r ∧
    ∀ g : S3 ≃ₜ S3, D g t.f ≤ 12*t.r → ∀ x ∈ test p q n,
      ∃ (b : Bool) (N : ℕ), Hits g x b N (mesh n)

private theorem advance (step : Step) (n : ℕ) (s : Stage p q n) :
    ∃ t : Stage p q (n+1), Successor s t := by
  have hm : mesh n ≤ 1 := by
    unfold mesh
    exact div_le_self zero_le_one (by simp)
  have hfar (x) (hx : x ∈ test p q n) : 4*s.r ≤ dist x p ∧ 4*s.r ≤ dist x q := by
    have h : 4*s.r ≤ mesh n := by linarith [s.small, s.pos]
    exact ⟨h.trans hx.1, h.trans hx.2⟩
  obtain ⟨N, ρ, hρ, next⟩ :=
    step p q s.f s.r s.pos (by linarith [s.small]) s.good (test p q n)
      (compact_test p q n) hfar (mesh n) (mesh_pos n)
  obtain ⟨r, hr, hlt⟩ := exists_between
    (lt_min (half_pos s.pos) (lt_min (show 0 < ρ / 20 by linarith)
      (show 0 < mesh (n+1) / 10 by linarith [mesh_pos (n+1)])))
  obtain ⟨h, good, hd, robust⟩ := next r hr
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
  refine ⟨⟨h, r, hr, by linarith, good⟩, h₁, hd, ?_⟩
  intro g hg x hx
  change D g h ≤ 12*r at hg
  obtain ⟨b, hb⟩ := robust g (by linarith) x hx
  exact ⟨b, N, hb⟩

private theorem iterate_in_orbit {X : Type*} [MetricSpace X] (f : X ≃ₜ X)
    (x : X) (b : Bool) (j : ℕ) : (move f b)^[j] x ∈ fullOrbit f x := by
  cases b
  · exact ⟨j, Or.inr rfl⟩
  · exact ⟨j, Or.inl rfl⟩

theorem iteration (init : Initial) (step : Step) : SphereClaim := by
  intro p q
  obtain ⟨f, hf⟩ := init p q
  let start : Stage p q 0 := ⟨f, 1/20, by norm_num, by norm_num [mesh], hf⟩
  let s : ∀ n, Stage p q n := Nat.rec start (fun n t => (advance step n t).choose)
  have hs (n : ℕ) : Successor (s n) (s (n+1)) := (advance step n (s n)).choose_spec
  have small (ε : ℝ) (hε : 0 < ε) : ∃ n, (s n).r < ε := by
    obtain ⟨n, hn⟩ := mesh_small hε
    exact ⟨n, by linarith [(s n).pos, (s n).small]⟩
  obtain ⟨g, hg⟩ := controlled_limit (fun n => (s n).f) (fun n => (s n).r)
    (fun n => (s n).pos) small (fun n => (hs n).1) (fun n => (hs n).2.1)
  have fixed (x : S3) (path : ∀ n, ShortPath (s n).f x (s n).r) : g x = x := by
    by_contra hx
    obtain ⟨n, hn⟩ := small (dist (g x) x / 13) (by have := dist_pos.mpr hx; linarith)
    have hd : dist (g x) ((s n).f x) ≤ 12*(s n).r :=
      (move_dist_le _ _ true x).trans (hg n)
    linarith [dist_triangle (g x) ((s n).f x) x, (path n).endpoint]
  refine ⟨g, fixed p (fun n => (s n).good.2.1), fixed q (fun n => (s n).good.2.2), ?_⟩
  intro x xp xq
  refine dense_iff.mpr fun y ε hε => ?_
  obtain ⟨n, hn⟩ := mesh_small (lt_min hε (lt_min (dist_pos.mpr xp) (dist_pos.mpr xq)))
  obtain ⟨he, hd⟩ := lt_min_iff.mp hn
  obtain ⟨hp, hq⟩ := lt_min_iff.mp hd
  have hx : x ∈ test p q n := ⟨hp.le, hq.le⟩
  obtain ⟨b, N, hits⟩ := (hs n).2.2 g (hg (n+1)) x hx
  obtain ⟨j, _, hj⟩ := hits y
  exact ⟨_, mem_ball.mpr (hj.trans he), iterate_in_orbit g x b j⟩

end Scottish115
