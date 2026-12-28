import Horizon

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Finset

theorem Via.mono {P Q : G.E → Prop} {v : G.V} (h : Via G P v)
    (sub : ∀ e, P e → Q e) : Via G Q v := by
  induction h with
  | start => exact .start
  | @step e _ he ih => exact .step ih (sub e he)

theorem div_add (G : Network) (f g : G.E → ℝ) (v : G.V) :
    G.div (fun e => f e + g e) v = G.div f v + G.div g v := by
  unfold Network.div
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

private theorem oneArc (G : Network) (e : G.E) (h : ℝ) (v : G.V) :
    G.div (fun i => if i = e then h else 0) v =
      (if v = G.tail e then h else 0) - (if v = G.head e then h else 0) := by
  unfold Network.div
  rw [sum_eq_single e]
  · simp only [ite_true, eq_comm]
  · intro i _ hi
    simp [hi]
  simp

/-- Stop on the first visit to S. Adding the current tail to S
in the recursive call ensures that the last edge is fresh. -/
private theorem firstHit {P : G.E → Prop} {v : G.V} {h : ℝ} (hh : 0 ≤ h)
    (path : Via G P v) (S : G.V → Prop) (hv : S v) :
    ∃ (w : G.V) (f : G.E → ℝ), S w ∧
      (∀ e, 0 ≤ f e ∧ f e ≤ h ∧ (f e ≠ 0 → P e ∧ ¬ S (G.tail e))) ∧
      ∀ u, G.div f u = (if u = G.src then h else 0) - (if u = w then h else 0) := by
  induction path generalizing S with
  | start =>
    exact ⟨_, fun _ => 0, hv, fun _ => ⟨le_rfl, hh, fun hn => (hn rfl).elim⟩,
      fun u => by simp [Network.div]⟩
  | @step e _ he ih =>
    by_cases t : S (G.tail e)
    · exact ih S t
    obtain ⟨w, f, sw, hf, hd⟩ := ih (fun u => S u ∨ u = G.tail e) (Or.inr rfl)
    rcases sw with sw | rfl
    · exact ⟨w, f, sw, fun i => ⟨(hf i).1, (hf i).2.1, fun hn =>
        ⟨((hf i).2.2 hn).1, fun hs => ((hf i).2.2 hn).2 (Or.inl hs)⟩⟩, hd⟩
    have hz : f e = 0 := by
      by_contra hn
      exact ((hf e).2.2 hn).2 (Or.inr rfl)
    refine ⟨_, fun i => f i + if i = e then h else 0, hv, ?_, ?_⟩
    · intro i
      by_cases hi : i = e
      · subst i
        simp only [hz, ite_true, zero_add]
        exact ⟨hh, le_rfl, fun _ => ⟨he, t⟩⟩
      simp only [ite_eq_right hi, add_zero]
      exact ⟨(hf i).1, (hf i).2.1, fun hn =>
        ⟨((hf i).2.2 hn).1, fun hs => ((hf i).2.2 hn).2 (Or.inl hs)⟩⟩
    intro u
    rw [div_add, hd, oneArc]
    ring

theorem packet {P : G.E → Prop} {h : ℝ} (hh : 0 ≤ h) (path : Via G P G.dst) :
    ∃ f : G.E → ℝ, (∀ e, 0 ≤ f e ∧ f e ≤ h ∧ (f e ≠ 0 → P e)) ∧
      ∀ v, G.div f v = G.flux h v := by
  obtain ⟨w, f, rfl, hf, hd⟩ := firstHit hh path (fun u => u = G.dst) rfl
  exact ⟨f, fun e => ⟨(hf e).1, (hf e).2.1, fun hn => ((hf e).2.2 hn).1⟩, hd⟩

end
end Traffic.Forever

#print axioms Traffic.Forever.Via.mono
#print axioms Traffic.Forever.div_add
#print axioms Traffic.Forever.packet
