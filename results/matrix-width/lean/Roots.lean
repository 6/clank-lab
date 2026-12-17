import Star
import Telescope

namespace Width.Star
open Finset GreedyRanks
open scoped Classical
noncomputable section

variable {m n : ℕ} (ξ : Fin m → List ℂ)

def C (b : V ξ → ℤ) (v : V ξ) :=
  2 * b v - ∑ w, if E ξ v w then b w else 0

def connected (a : V ξ → ℕ) : Prop :=
  ∀ S : Set (V ξ), (∃ v ∈ S, a v ≠ 0) → (∃ w ∉ S, a w ≠ 0) →
    ∃ v ∈ S, ∃ w ∉ S, a v ≠ 0 ∧ a w ≠ 0 ∧ E ξ v w

def fundamental (a : V ξ → ℕ) : Prop :=
  (∃ v, 0 < a v) ∧ connected ξ a ∧
    ∀ v, 2 * a v ≤ ∑ w, if E ξ v w then a w else 0

inductive Root : (V ξ → ℤ) → Prop
  | simple (i) : Root (fun j => if i = j then 1 else 0)
  | imag {a} : fundamental ξ a → Root (fun v => (a v : ℤ))
  | neg {b} : Root b → Root (-b)
  | reflect {b} (i) : Root b → Root (fun j => b j - if i = j then C ξ b i else 0)

def dot (l : V ξ → ℂ) (a : V ξ → ℕ) := ∑ v, l v * a v

def positive (l : V ξ → ℂ) (a : V ξ → ℕ) :=
  Root ξ (fun v => (a v : ℤ)) ∧ dot ξ l a = 0

/-- Twice p, to use only integers. -/
def twiceP (a : V ξ → ℕ) : ℤ :=
  2 - ∑ v, (a v : ℤ) * C ξ (fun w => (a w : ℤ)) v

def member (l : V ξ → ℂ) (a : V ξ → ℕ) :=
  positive ξ l a ∧
  ∀ t : ℕ, 2 ≤ t → ∀ b : Fin t → V ξ → ℕ,
    (∀ j, positive ξ l (b j)) → (∀ v, a v = ∑ j, b j v) →
    ∑ j, twiceP ξ (b j) < twiceP ξ a

theorem change_parameter {a : V ξ → ℕ} {l : V ξ → ℂ} (h : member ξ 0 a)
    (hl : dot ξ l a = 0) : member ξ l a := by
  refine ⟨⟨h.1.1,hl⟩,fun t ht b hb => h.2 t ht b (fun i => ?_)⟩
  exact ⟨(hb i).1,by simp [dot]⟩

variable {ξ} {A : Fin m → Challenge.MatrixN n} (h : Chains ξ A)
include h

theorem full (hn : 0 < n) : fundamental ξ (α ξ A) := by
  refine ⟨⟨none,hn⟩,?_,cartan h⟩
  have exit_edge (S : Set (V ξ)) (hne : ∃ v ∈ S, α ξ A v ≠ 0) (hs : none ∉ S) :
      ∃ v ∈ S, ∃ w ∉ S, E ξ v w := by
    obtain ⟨x,hx,_⟩ := hne
    obtain ⟨v,hv,hmax⟩ := exists_max_image (univ.filter (· ∈ S)) (α ξ A)
      ⟨x,mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hv' := (mem_filter.mp hv).2
    obtain ⟨w,e,_,hlt⟩ := up h v (by rintro rfl; contradiction)
    exact ⟨v,hv',w,fun hw => hlt.not_ge (hmax w (mem_filter.mpr ⟨mem_univ _,hw⟩)),symm ξ _ _ e⟩
  intro S hs ht
  by_cases hc : none ∈ S
  · obtain ⟨w,hw,v,hv,e⟩ := exit_edge Sᶜ ht (by simpa)
    exact ⟨v,by simpa using hv,w,hw,(pos h hn _).ne',(pos h hn _).ne',symm ξ _ _ e⟩
  · obtain ⟨v,hv,w,hw,e⟩ := exit_edge S hs hc
    exact ⟨v,hv,w,hw,(pos h hn _).ne',(pos h hn _).ne',e⟩

theorem trace_parameter : dot ξ (param ξ) (α ξ A) = -∑ i, (A i).trace := by
  unfold dot
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [param,α,neg_mul,sum_mul,← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ht := telescope (ξ i) (r (A i) (ξ i)) (h.len i) (h.stop i) (fun j hj => (h.drop i j hj).le)
  rw [h.start, neg_mul] at ht
  rw [h.tr]
  exact ht

end
end Width.Star
