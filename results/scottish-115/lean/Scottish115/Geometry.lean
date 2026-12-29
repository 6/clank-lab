import Scottish115.Sampling
import Scottish115.Paths

/-! The finite construction from the two topological inputs. -/
noncomputable section
namespace Scottish115

private theorem big_enough {P δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hP : 8 + ((N:ℝ)+1)*8/δ < P) : ((N:ℝ)+1) * (8/(P-8)) < δ := by
  have hd : 0 < P-8 := by linarith [show 0 < ((N:ℝ)+1)*8/δ by positivity]
  rw [← mul_div_assoc, div_lt_iff₀ hd, mul_comm δ]
  exact (div_lt_iff₀ hδ).mp (by linarith)

theorem long_tubes_of_geometry (fibres : FibreMotion) (tubes : ThinTubes) : LongTubes := by
  intro p q f r hr _ good ε hε
  obtain ⟨U, a, k, hk, ha, rfl, dense⟩ := fibres f good.1 (ε/8) (by positivity)
  obtain ⟨c, hc⟩ := U.choose_paths good.2.1 good.2.2
  let η := min r (ε/4)
  have hη : 0 < η := lt_min hr (by positivity)
  obtain ⟨d, hd, hmod⟩ := U.modulus (by positivity : 0 < η/2)
  have control : U.Controls d (η/2) := hmod
  have hη' : η/2 ≤ r := by linarith [show η ≤ r from min_le_left _ _]
  obtain ⟨δ, hδ, hδ', paths⟩ := Motion.path_modulus c (by positivity : 0 < d/4)
  obtain ⟨ξ, hξ, adjust⟩ := U.tune_close (p := p) (q := q) (by positivity : 0 < d/8)
  obtain ⟨N, hn⟩ := U.long_segments p q hk ha hε (lt_min hξ (by positivity : 0 < d/2)) dense
  obtain ⟨Q, θ, hQ, hp, hθ, model, prim, sep, hits⟩ :=
    hn (max (8*(N:ℝ)+32) (8+((N:ℝ)+1)*8/δ))
  obtain ⟨hl, hs⟩ := max_lt_iff.mp hQ
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hθ
  obtain ⟨A, mp, mq, thin⟩ := tubes p q _ Q hp model prim sep
    (U.tune _ θ c) (d/8) (by positivity)
  have close (u : unitInterval) (z : Slice p q) :
      dist (A.ψ u.val z) (c z.1 u) < d/4 :=
    (dist_triangle _ _ _).trans_lt
      ((add_lt_add (thin u z) (adjust _ _ h₁ c z.1 u)).trans_eq (by ring))
  exact ⟨N, Q, U.R θ, A, hl, model, (control.close hd (by positivity) h₂).trans_le hη',
    hits, mp, mq, control.near hd hη' h₂ hc A close,
    control.slip hd hη hδ' paths A close (big_enough hδ N hs)⟩

end Scottish115
