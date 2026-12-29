import Scottish115.Tube
import Scottish115.Clock
import Scottish115.Stability

/-! Build the fast comparison and the conjugacy producing the next model. -/

noncomputable section
namespace Scottish115

variable {X Z : Type*} [MetricSpace X] [TopologicalSpace Z] {T : X ≃ₜ X} {P : ℝ}

def conjugate (T B : X ≃ₜ X) : X ≃ₜ X := B.trans (T.trans B.symm)

theorem Model.conjugate {f : S3 ≃ₜ S3} (hf : Model f) (B : S3 ≃ₜ S3) :
    Model (Scottish115.conjugate f B) := by
  obtain ⟨H, u, hu, h⟩ := hf
  refine ⟨H.trans B.symm, u, hu, fun z => ?_⟩
  simpa [Scottish115.conjugate] using h z

theorem move_conjugate (T B : X ≃ₜ X) (b : Bool) (x : X) :
    move (conjugate T B) b x = B.symm (move T b (B x)) := by cases b <;> rfl

namespace Tubes

variable (A : Tubes T P Z)

def Away (x : X) : Prop := ∀ s z, x ≠ A.ψ s z

theorem Away.outside {A : Tubes T P Z} {x : X} (h : A.Away x) : x ∈ A.outside := by
  rcases A.cover x with hx | ⟨s, z, he⟩
  · exact hx
  · exact (h s z he).elim

theorem Away.move {A : Tubes T P Z} {x : X} (h : A.Away x) (b : Bool) :
    A.Away (move T b x) := by
  intro s z he
  cases b
  · change T.symm x = _ at he
    exact h (s+1) z ((T.symm_apply_eq.mp he).trans (A.translate s z))
  · change T x = _ at he
    exact h (s-1) z (T.injective (by rw [he, A.translate, sub_add_cancel]))

def Fast (G : X ≃ₜ X) : Prop :=
  (∀ x, A.Away x → ∀ b, move G b x = move T b x) ∧
    ∀ s z b, move G b (A.ψ s z) = A.ψ (s + sign b * speed P (A.weight z)) z

def Slow (B : X ≃ₜ X) (a : ℝ) : Prop :=
  (∀ x ∈ A.outside, B x = x) ∧
    ∀ s z, Window P s → B (A.ψ s z) = A.ψ (clock P (A.weight z) a s) z

variable [CompactSpace X] [CompactSpace Z]

theorem make_fast (hP : 32 < P) : ∃ G : X ≃ₜ X, A.Fast G := by
  have hp : 0 < P := by linarith
  have hv : Continuous (fun z => speed P (A.weight z)) := by
    apply Continuous.inv₀
    · have hw := A.cont
      unfold slope
      fun_prop
    · exact fun z => (slope_pos hP (A.bounds z)).ne'
  obtain ⟨B, ext, tube⟩ := A.reparam hp (fun s z => s + speed P (A.weight z) - 1)
    ((continuous_fst.add (hv.comp continuous_snd)).sub continuous_const) (fun z _ _ h => sub_lt_sub_right (add_lt_add_left h _) _)
    (fun _ => by ring) (fun s z hz => by simp [hz, speed, slope])
  let G := B.trans T
  have forward (s : ℝ) (z : Z) : G (A.ψ s z) = A.ψ (s + speed P (A.weight z)) z := by
    obtain ⟨t, ht, hm⟩ := window_rep hp s
    change T (B _) = _
    rw [A.eq_time hm z, tube t z ht, A.translate, sub_add_cancel]
    exact (A.eq_time (hm.add _) z).symm
  refine ⟨G, ?_, ?_⟩
  · intro x hx b
    cases b
    · change G.symm x = T.symm x
      rw [Homeomorph.symm_apply_eq]
      change x = T (B (T.symm x))
      rw [ext (T.symm x) (hx.move false).outside, T.apply_symm_apply]
    · change T (B x) = T x
      rw [ext _ hx.outside]
  · intro s z b
    cases b
    · change G.symm _ = A.ψ (s + -1 * speed P (A.weight z)) z
      rw [Homeomorph.symm_apply_eq, forward]
      ring_nf
    · change G _ = A.ψ (s + 1 * speed P (A.weight z)) z
      rw [forward, one_mul]

theorem make_slow (hP : 32 < P) {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) :
    ∃ B : X ≃ₜ X, A.Slow B a := by
  have hw := A.cont
  exact A.reparam (by linarith) (fun s z => clock P (A.weight z) a s)
    (by unfold clock slope clamp; fun_prop)
    (fun z => clock_increasing hP (A.bounds z) ha)
    (fun z => clock_end hP _ ha ha') (fun s z hz => by simp [clock, slope, hz])

end Tubes
end Scottish115
