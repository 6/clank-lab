import Flight.EdgeBudget
import Common.Chart

/-! # The departure alternatives

The ordered representation lets either endpoint be the common vertex. The
pair of targets is excluded, since its Kepler force is treated separately. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable {ι : Type} {i j k : ι ⊕ Bool}

def exterior : ι ⊕ Bool → Prop
  | .inl _ => True
  | .inr _ => False

def link (i j : ι ⊕ Bool) : Prop := i ≠ j ∧ (exterior i ∨ exterior j)

lemma link.symm (h : link i j) : link j i := ⟨h.1.symm,h.2.symm⟩

def ordinaryEdge (i j : ι ⊕ Bool) : Prop := exterior i ∧ exterior j

variable [Setting]

structure Snapshot (ι : Type) where
  x : ι ⊕ Bool → Space
  u : ι ⊕ Bool → Space
  center : Space

namespace Snapshot
variable (p : Snapshot ι)

def L (i j : ι ⊕ Bool) := p.x i - p.x j
def V (i j : ι ⊕ Bool) := p.u i - p.u j
def J (i j : ι ⊕ Bool) := area (p.L i j) (p.V i j)

lemma flip (i j : ι ⊕ Bool) : p.J i j = p.J j i := by
  simp only [J,L,V]
  rw [←area_neg,neg_sub,neg_sub]

/-- Parameters in order are the small O and F thresholds, the slow wedge,
length and velocity thresholds, then the two-edge product. -/
structure Safe (O F H D W Z : ℝ) : Prop where
  ordinary : ∀ i j, link i j → ordinaryEdge i j → O < p.J i j
  target : ∀ i j, link i j → ¬ordinaryEdge i j → F < p.J i j
  slow : ∀ i j, link i j → ordinaryEdge i j → p.J i j ≤ H →
    ‖p.V i j‖ ≤ W → D < ‖p.L i j‖
  joint : ∀ i j k, link i j → link i k → j ≠ k →
    (exterior j ∨ exterior k ∨ 1 ≤ ‖p.x i - p.center‖) → Z < p.J i j * p.J i k

def Separated (Z : ℝ) (i j : ι ⊕ Bool) : Prop :=
  ∀ k, link i k → j ≠ k → Z < p.J i j * p.J i k

variable {p} {O F H D W Z : ℝ}

lemma Safe.near (h : p.Safe O F H D W Z) (hl : link i j)
    (hf : ¬p.Separated Z i j) :
    exterior i ∧ ¬exterior j ∧ ‖p.x i - p.center‖ < 1 ∧
    ∃ k, link i k ∧ ¬exterior k ∧ p.J i j * p.J i k ≤ Z := by
  unfold Separated at hf
  push Not at hf
  obtain ⟨k,hk,hn,hs⟩ := hf
  have hu := mt (h.joint i j k hl hk hn) hs.not_gt
  simp only [not_or,not_le] at hu
  exact ⟨hl.2.resolve_right hu.1,hu.1,hu.2.2,k,hk,hu.2.1,hs⟩

lemma Safe.near_cost (h : p.Safe O F H D W Z) (hl : link i j)
    (hf : ¬p.Separated Z i j) (hp : 0 < F) :
    ¬ordinaryEdge i j ∧
    (∀ k, link i k → F < p.J i k) ∧ (∀ k, link j k → F < p.J j k) := by
  obtain ⟨-,hj,-,l,hl',hl'',hz⟩ := h.near hl hf
  have h₁ := h.target i j hl (fun e => hj e.2)
  have h₂ := h.target i l hl' (fun e => hl'' e.2)
  refine ⟨fun e => hj e.2,fun k hk => ?_,fun k hk => h.target j k hk fun e => hj e.1⟩
  by_cases he : ordinaryEdge i k
  · have hu := h.joint i j k hl hk (fun e => hj (e.symm ▸ he.2)) (.inr (.inl he.2))
    exact h₂.trans (lt_of_mul_lt_mul_left (hz.trans_lt hu) (hp.trans h₁).le)
  exact h.target i k hk he

lemma Safe.dichotomy (h : p.Safe O F H D W Z) (hl : link i j)
    (hc : ∀ l, ¬exterior l → ‖p.x l - p.center‖ ≤ 1) (hp : 0 < F) :
    (p.Separated Z i j ∧ p.Separated Z j i) ∨
    (¬ordinaryEdge i j ∧ ‖p.L i j‖ ≤ 2 ∧
      (∀ k, link i k → F < p.J i k) ∧ (∀ k, link j k → F < p.J j k)) := by
  have hnear {a b} (hab : link a b) (hf : ¬p.Separated Z a b) : ‖p.x a - p.x b‖ ≤ 2 := by
    obtain ⟨-,hn,hd,-⟩ := h.near hab hf
    have ht := norm_sub_le_norm_sub_add_norm_sub (p.x a) p.center (p.x b)
    rw [norm_sub_rev p.center] at ht
    linarith [hc b hn]
  by_cases hi : p.Separated Z i j
  · by_cases hj : p.Separated Z j i
    · exact .inl ⟨hi,hj⟩
    obtain ⟨h₀,h₁,h₂⟩ := h.near_cost hl.symm hj hp
    exact .inr ⟨fun e => h₀ e.symm, by rw [L,norm_sub_rev]; exact hnear hl.symm hj,h₂,h₁⟩
  obtain ⟨h₀,hs⟩ := h.near_cost hl hi hp
  exact .inr ⟨h₀,hnear hl hi,hs⟩

end Snapshot
end SixSeven.Flight
