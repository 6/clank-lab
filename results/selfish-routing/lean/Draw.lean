import Mass
import Screen

/-! Keep the outer choices independent of all offsets. Eligible sites
and their two offset labels must be fixed before the offsets are drawn. -/
namespace Traffic.V2
open Finset Law
open scoped Classical
noncomputable section

structure Draw (g : Grid) (β ι α : Type) [Fintype ι] [DecidableEq ι] where
  Q : Law β
  P : Law α
  path : β → (ι → α) → Walk g
  valid : ∀ b ∈ Q.S, ∀ x ∈ (P.iid ι).S, (path b x).Good

namespace Draw
variable {g : Grid} {β ι α : Type} [Fintype ι] [DecidableEq ι] (D : Draw g β ι α)

def dist := D.Q.joint (β := fun _ => ι → α) (fun _ => D.P.iid ι)

def mix : Mixture g where
  Ω := Σ _ : β, ι → α
  S := D.dist.S
  μ := D.dist.μ
  prob := D.dist.prob
  mass := D.dist.mass
  T y := D.path y.1 y.2
  good _ hy := D.valid _ (mem_sigma.mp hy).1 _ (mem_sigma.mp hy).2

lemma avg (f : Walk g → ℝ) :
    D.mix.mean f = D.Q.avg (fun b => (D.P.iid ι).avg (fun x => f (D.path b x))) :=
  D.Q.joint_avg (β := fun _ => ι → α) (fun _ => D.P.iid ι) (fun y => f (D.mix.T y))

lemma only_offsets (f : (ι → α) → ℝ) :
    D.dist.avg (fun y => f y.2) = (D.P.iid ι).avg f := by
  rw [dist, joint_avg]
  exact D.Q.const ((D.P.iid ι).avg f)

lemma one_offset (j : ι) (p : α → Prop) :
    D.dist.avg (fun y => flag (p (y.2 j))) = D.P.chance p :=
  (D.only_offsets (fun x => flag (p (x j)))).trans (D.P.marginal j (fun a => flag (p a)))

lemma budget {a w : ℝ} {p q r s : Prop} (hw : 0 ≤ w) (ha : 0 ≤ a)
    (h : ¬p → ¬q → ¬r → ¬s → 1 - a ≤ w) :
    1 - a ≤ w + flag p + flag q + flag r + flag s := by
  have hp := nn p
  have hq := nn q
  have hr := nn r
  have hs := nn s
  by_cases u : p
  · linarith [yes u]
  by_cases v : q
  · linarith [yes v]
  by_cases z : r
  · linarith [yes z]
  by_cases k : s
  · linarith [yes k]
  linarith [h u v z k]

theorem coverage (R : Screen ι α) (left bad : α → Prop)
    (here prev : Fin g.m → ι) (skip : β → Fin g.m → Prop)
    (w : β → (ι → α) → Fin g.m → ℝ) {U σ ξ t : ℝ} (hU : 0 ≤ U) (hξ : 0 ≤ ξ) (ht : 1 ≤ t)
    (hs : ∀ b ∈ D.Q.S, ∑ i, flag (skip b i) ≤ σ * g.m)
    (hw : ∀ b ∈ D.Q.S, ∀ x ∈ (D.P.iid ι).S, ∀ i, 0 ≤ w b x i)
    (total : ∀ b ∈ D.Q.S, ∀ x ∈ (D.P.iid ι).S, ∑ i, w b x i ≤ (D.path b x).kept)
    (high : ∀ b ∈ D.Q.S, ∀ x ∈ (D.P.iid ι).S, ∀ i,
      let T := D.path b x
      T.row T.count i ≤ U ∧ (¬left (x (here i)) → T.row T.count i ≤ 1))
    (width : ∀ b ∈ D.Q.S, ∀ x ∈ (D.P.iid ι).S, ∀ i, ¬skip b i →
      ¬bad (x (here i)) → ¬bad (x (prev i)) → R.ok {here i, prev i} 4 x →
      1 - ξ ≤ w b x i) :
    D.mix.sample.Covers (σ + ξ + (U * D.P.chance left + D.P.chance bad +
      D.P.chance bad + R.bound D.P t)) := by
  apply D.mix.covered (fun y => w y.1 y.2) (fun y i => flag (skip y.1 i))
    (fun y i => flag (left (y.2 (here i)))) (fun y i => flag (bad (y.2 (here i))))
    (fun y i => flag (bad (y.2 (prev i)))) (fun y i => flag (¬R.ok {here i,prev i} 4 y.2)) hU
  · exact fun y hy => total _ (mem_sigma.mp hy).1 _ (mem_sigma.mp hy).2
  · intro y hy i
    obtain ⟨hu,hl⟩ := high _ (mem_sigma.mp hy).1 _ (mem_sigma.mp hy).2 i
    apply max_le (mul_nonneg hU (nn _))
    by_cases h : left (y.2 (here i))
    · rw [yes h, mul_one]
      exact (sub_le_self _ zero_le_one).trans hu
    · rw [no h, mul_zero]
      exact sub_nonpos.mpr (hl h)
  · intro y hy i
    obtain ⟨hb,hx⟩ := mem_sigma.mp hy
    refine budget (hw _ hb _ hx i) hξ ?_
    exact fun h a c u => width _ hb _ hx i h a c (not_not.mp u)
  · exact fun y hy => hs _ (mem_sigma.mp hy).1
  · exact fun i => (D.one_offset (here i) left).le
  · exact fun i => (D.one_offset (here i) bad).le
  · exact fun i => (D.one_offset (prev i) bad).le
  · intro i
    have h : ({here i,prev i} : Finset ι).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact (D.only_offsets (fun x => flag (¬R.ok {here i,prev i} 4 x))).le.trans
      (R.loss D.P h ht)

end Draw
end
end Traffic.V2

#print axioms Traffic.V2.Draw.avg
#print axioms Traffic.V2.Draw.coverage
