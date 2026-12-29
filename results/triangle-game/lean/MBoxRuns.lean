import MBoxSound

/-!
# The boxes

`0 ≤ G` for `t ≥ 1/16`, and for `c ≥ 1/2`, `q ≥ 3/10`. `decide +kernel` lets Lean's kernel evaluate the checker;
it uses no axiom.
-/

namespace TheoremM

set_option maxRecDepth 100000

theorem box1 : run 45 524288 1048576 0 1048576 0 1048576 0 1048576 = true := by decide +kernel
theorem box2 : run 45 262144 524288 0 1048576 0 1048576 0 1048576 = true := by decide +kernel
theorem box3 : run 45 131072 262144 0 1048576 0 1048576 0 1048576 = true := by decide +kernel
theorem box4 : run 45 65536 131072 0 1048576 0 1048576 0 1048576 = true := by decide +kernel
theorem box5 : run 45 0 65536 524288 1048576 314572 1048576 0 1048576 = true := by decide +kernel

theorem G_boxes {t c q y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (hcon : 2 * (c * (1 - t) * (1 - t) * (y * (1 - c * (1 + q) / 2))) ≤ t * t)
    (h : 1 / 16 ≤ t ∨ (1 / 2 ≤ c ∧ 3 / 10 ≤ q)) : 0 ≤ G t c q y := by
  have o : R 1048576 = 1 := R_one
  have z : R 0 = 0 := by simp [R]
  have m : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → Mem v 0 1048576 := fun a b => ⟨by rwa [z], by rwa [o]⟩
  have a1 : R 524288 = 1 / 2 := by unfold R; norm_num
  have a2 : R 262144 = 1 / 4 := by unfold R; norm_num
  have a3 : R 131072 = 1 / 8 := by unfold R; norm_num
  have a4 : R 65536 = 1 / 16 := by unfold R; norm_num
  have a5 : R 314572 ≤ 3 / 10 := by unfold R; norm_num
  rcases le_total t (1 / 16) with b4 | b4
  · rcases h with h | ⟨hc, hq⟩
    · exact run_sound 45 box4 ⟨by rwa [a4], by rw [a3]; linarith⟩ (m c0.le c1) (m q0 q1) (m y0 y1) t0 t1 c0 c1
        q0 q1 y0 y1 hcon
    · exact run_sound 45 box5 ⟨by rwa [z], by rwa [a4]⟩ ⟨by rwa [a1], by rwa [o]⟩
        ⟨a5.trans hq, by rwa [o]⟩ (m y0 y1) t0 t1 c0 c1 q0 q1 y0 y1 hcon
  rcases le_total t (1 / 8) with b3 | b3
  · exact run_sound 45 box4 ⟨by rwa [a4], by rwa [a3]⟩ (m c0.le c1) (m q0 q1) (m y0 y1) t0 t1 c0 c1
      q0 q1 y0 y1 hcon
  rcases le_total t (1 / 4) with b2 | b2
  · exact run_sound 45 box3 ⟨by rwa [a3], by rwa [a2]⟩ (m c0.le c1) (m q0 q1) (m y0 y1) t0 t1 c0 c1
      q0 q1 y0 y1 hcon
  rcases le_total t (1 / 2) with b1 | b1
  · exact run_sound 45 box2 ⟨by rwa [a2], by rwa [a1]⟩ (m c0.le c1) (m q0 q1) (m y0 y1) t0 t1 c0 c1
      q0 q1 y0 y1 hcon
  · exact run_sound 45 box1 ⟨by rwa [a1], by rwa [o]⟩ (m c0.le c1) (m q0 q1) (m y0 y1) t0 t1 c0 c1
      q0 q1 y0 y1 hcon

end TheoremM
