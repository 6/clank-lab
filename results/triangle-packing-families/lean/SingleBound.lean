import TrianglePacking.Ripple

/-! Proposition 11, strict lower bound for the contact pattern.
Use the existing verified ripple algorithm with a finer input denominator.
The output is checked by kernel reduction. -/
namespace TrianglePacking

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem endpoint :
    rip 4166141288907 4000000000000 10000000000000000 720 5892185000000000 =
      some 14089621400647089 := by decide +kernel

theorem single_pattern {s : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s)
    (hp : Pattern 720 1 s u w e) : 1439.178437 < 1439 + s := by
  have hy : Y 0.178437 = (4166141288907 : ℝ) / (4000000000000 : ℕ) := by
    norm_num [Y]
  have h0 : z 0.178437 0 ≤ (5892185000000000 : ℝ) / (10000000000000000 : ℕ) := by
    norm_num [z]
  obtain ⟨hz, hv⟩ := rip_sound (by decide) (by decide) (by decide)
    (by norm_num) hy 720 0 _ _ h0 endpoint
  simp only [zero_add] at hv hz
  have ho : z 0.178437 720 < (3 - 0.178437) / 2 := hz.trans_lt (by norm_num)
  linarith [hp.excess_of_open hs le_rfl hv ho]

end TrianglePacking
