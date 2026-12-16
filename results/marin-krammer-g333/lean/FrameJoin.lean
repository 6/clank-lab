import FrameLift

/- Restrict a lift of the actual concatenation
   to the two halves, including the common endpoint. -/
namespace Marin.Paths
open Set Rigidity
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 500000
local notation "M₀" => Mat (PowerSeries ℂ)

variable {r : Root} {m : ℂ} {x y z : X} {p : Path x y} {q : Path y z} {U : I → M₀}

private lemma restrictLift {f g : I → X} (h : FrameLift r m f U)
    (v : I → I) (hv : Continuous v) (inc : Monotone v) (e : ∀ s, f (v s) = g s) :
    FrameLift r m g (U ∘ v) := by
  intro B a b ab _ inside
  have sub : MapsTo f (Icc (v a) (v b)) B.dom := by
    intro t ht
    let π := Set.projIcc (0:ℝ) 1 zero_le_one
    have ct : Continuous (v ∘ π) := hv.comp continuous_projIcc
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (a:ℝ) ≤ b from ab) ct.continuousOn
      (show t ∈ Icc ((v ∘ π) a) ((v ∘ π) b) by simpa [π] using ht)
    have hs' : π s ∈ Icc a b := by
      simpa [π] using And.intro (monotone_projIcc (show (0:ℝ) ≤ 1 from zero_le_one) hs.1)
        (monotone_projIcc (show (0:ℝ) ≤ 1 from zero_le_one) hs.2)
    rw [← he,Function.comp_apply,e]
    exact inside hs'
  simp only [Function.comp_apply,h B _ _ (inc ab) le_top sub,e]

theorem lift_join (h : FrameLift r m (p.trans q) U) :
    ∃ V W, FrameLift r m p V ∧ FrameLift r m q W ∧ V 0 = U 0 ∧ W 0 = V 1 ∧ W 1 = U 1 := by
  let l : I → I := fun s => ⟨s/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
  let d : I → I := fun s => ⟨(s+1)/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
  have hl (s : I) : (p.trans q) (l s) = p s := by
    rw [Path.trans_apply,dif_pos (show (s:ℝ)/2 ≤ 1/2 by linarith [s.property.2])]
    apply congrArg p
    apply Subtype.ext
    dsimp [l]
    ring
  have hd (s : I) : (p.trans q) (d s) = q s := by
    rcases s.property.1.eq_or_lt with e|e
    · have z : s = 0 := Subtype.ext e.symm
      have f : d 0 = l 1 := by ext; norm_num [d,l]
      rw [z,f,hl,p.target,q.source]
    rw [Path.trans_apply,dif_neg (show ¬ ((s:ℝ)+1)/2 ≤ 1/2 by linarith)]
    apply congrArg q
    apply Subtype.ext
    dsimp [d]
    ring
  refine ⟨_,_,restrictLift h l (by unfold l; fun_prop) ?_ hl,
    restrictLift h d (by unfold d; fun_prop) ?_ hd,?_,?_,?_⟩
  · intro a b hab
    exact div_le_div_of_nonneg_right (show (a:ℝ) ≤ b from hab) (by norm_num : (0:ℝ) ≤ 2)
  · intro a b hab
    exact div_le_div_of_nonneg_right (add_le_add_right (show (a:ℝ) ≤ b from hab) 1) (by norm_num : (0:ℝ) ≤ 2)
  all_goals apply congrArg U; apply Subtype.ext; norm_num [l,d]

#print axioms lift_join
end
end Marin.Paths
