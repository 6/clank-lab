import Probe.Engine

open MeasureTheory
noncomputable section
namespace Probe


variable {D U W y u v : Density} {nL nR nM : ℕ} {L R B V K H F : ℝ}

/-- Zero centered heat for a nonnegative centered density leaves at
most a single energy. Its Lebesgue mass is zero. -/
private theorem at_point (hu : Regular u) (hs : 0 ≤ center B u)
    (hz : mass (center B u) = 0) : u =ᵐ[volume] 0 := by
  have hc := (integral_eq_zero_iff_of_nonneg hs (hu.center B)).mp hz
  have hb : ∀ᵐ e : ℝ ∂volume, e ≠ B := by
    rw [ae_iff]
    simp
  filter_upwards [hb, hc] with e he he'
  change (e - B) * u e = 0 at he'
  exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr he)

private theorem passive_zero (hu : Regular u) (hv : Regular v)
    (hs : 0 ≤ center B u) (ht : 0 ≤ center B (-v))
    (thermal : heat u - B * mass u + K = heat v - B * mass v + H)
    (hk : 0 ≤ K) (hh : H ≤ 0) :
    u =ᵐ[volume] 0 ∧ v =ᵐ[volume] 0 ∧ K = 0 ∧ H = 0 := by
  have nu : 0 ≤ mass (center B u) := integral_nonneg hs
  have nv : 0 ≤ mass (center B (-v)) := integral_nonneg ht
  have hnv : Regular (-v) := by
    rw [show -v = times (-1) v by funext e; simp [times]]
    exact hv.times (-1)
  have eq : mass (center B (-v)) = -mass (center B v) := by
    simp [mass, center, integral_neg]
  have ht' : mass (center B u) + K = -mass (center B (-v)) + H := by
    rw [eq, neg_neg, center_eq B hu, center_eq B hv]
    exact thermal
  have h₁ := at_point hu hs (by linarith)
  have h₂ := at_point hnv ht (by linarith)
  refine ⟨h₁, ?_, by linarith, by linarith⟩
  filter_upwards [h₂] with e he
  simpa using he

def occupation (L X : ℝ) : Density := fun e => fermi (L * (e-X))

/-- An ideal zero-temperature probe may use any convention at its step.
Passive neutral currents point into that probe. -/
theorem engine_zero (ports : Ports D U W nL nR nM)
    (hL : 0 < L) (hR : L < R)
    (lo : ∀ e, e < B → y e = 1) (hi : ∀ e, B < e → y e = 0)
    (hd : Regular (flow D (gap L 0 R V)))
    (hu : Regular (flow U (occupation L 0 - y)))
    (hw : Regular (flow W (y - occupation R V)))
    (_charge : mass (flow U (occupation L 0 - y)) = mass (flow W (y - occupation R V)))
    (thermal : heat (flow U (occupation L 0 - y)) - B * mass (flow U (occupation L 0 - y)) + K =
      heat (flow W (y - occupation R V)) - B * mass (flow W (y - occupation R V)) + H)
    (hk : 0 ≤ K) (hh : H ≤ 0) (hleak : 0 ≤ F)
    (hp : 0 < V * (mass (flow D (gap L 0 R V)) + mass (flow U (occupation L 0 - y)))) :
    Dominates L R V (budget nL nR)
      (mass (flow D (gap L 0 R V)) + mass (flow U (occupation L 0 - y)))
      (heat (flow D (gap L 0 R V)) + (heat (flow U (occupation L 0 - y)) + K) + F) := by
  have hs : 0 ≤ center B (flow U (occupation L 0 - y)) := by
    intro e
    simp only [center, flow, Pi.zero_apply, Pi.sub_apply, occupation]
    rcases lt_trichotomy e B with h | h | h
    · rw [lo e h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
        (mul_nonpos_of_nonneg_of_nonpos (ports.nu e) (sub_nonpos.mpr (unit_fermi _).2))
    · simp [h]
    · rw [hi e h, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (ports.nu e) (unit_fermi _).1)
  have ht : 0 ≤ center B (-flow W (y - occupation R V)) := by
    intro e
    simp only [center, flow, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply, occupation]
    rcases lt_trichotomy e B with h | h | h
    · rw [lo e h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
        (neg_nonpos.mpr (mul_nonneg (ports.nw e) (sub_nonneg.mpr (unit_fermi _).2)))
    · simp [h]
    · rw [hi e h]
      exact mul_nonneg (sub_nonneg.mpr h.le)
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (ports.nw e)
          (sub_nonpos.mpr (unit_fermi _).1)))
  obtain ⟨hz, _, hK, _⟩ := passive_zero hu hw hs ht thermal hk hh
  refine Replaces.efficiency ?_ hL hR hp hleak
  refine ⟨D, ports.direct, hd, ?_, ?_⟩
  · unfold mass
    rw [integral_congr_ae hz]
    simp
  · have h0 : heat (flow U (occupation L 0 - y)) = 0 := by
      have eq : (fun e => e * flow U (occupation L 0 - y) e) =ᵐ[volume] 0 := by
        filter_upwards [hz] with e he
        simp [he]
      unfold heat
      rw [integral_congr_ae eq]
      simp
    simp [h0, hK]

end Probe
