import Band

/-! Rounded log increments on a finite, equally spaced grid. -/

namespace Traffic.V2.LogWidth
noncomputable section
open Real Filter Set
open scoped Topology

/-- Width of cell `l` after rounding both log endpoints up to the ν mesh. -/
def W (τ ν : ℝ) (l : ℕ) : ℝ :=
  Band.roundedLog ν ((↑(l + 1) : ℝ) * τ) - Band.roundedLog ν ((l : ℝ) * τ)

private def gap (x : ℝ) : ℝ := log ((x + 1) / x)

private theorem lower {x : ℝ} (hx : 0 < x) : 1 / (x + 1) < gap x := by
  have h := log_lt_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
    (ne_of_lt ((div_lt_one (by positivity)).2 (by linarith)))
  have hx' : 0 < x + 1 := by positivity
  rw [log_div hx.ne' hx'.ne'] at h
  have he : 1 / (x + 1) = 1 - x / (x + 1) := by field_simp; ring
  unfold gap
  rw [log_div hx'.ne' hx.ne']
  linarith

private theorem upper {x : ℝ} (hx : 0 < x) : gap x ≤ 1 / x := by
  refine (log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)).trans_eq ?_
  field_simp
  ring

private theorem decreasing {x : ℝ} (hx : 0 < x) : gap (x + 1) < gap x := by
  apply log_lt_log (by positivity)
  exact (div_lt_div_iff₀ (by positivity) hx).2 (by nlinarith)

/-- Apply the tangent bound to the quotient of the two consecutive ratios.
After scaling by x, the bound is exactly the strict lower estimate for the next gap. -/
private theorem weighted {x : ℝ} (hx : 0 < x) :
    x * gap x < (x + 1) * gap (x + 1) := by
  have ha : 0 < (x + 1) / x := by positivity
  have hb : 0 < (x + 1 + 1) / (x + 1) := by positivity
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have hbnd : x * (gap x - gap (x + 1)) ≤ 1 / (x + 1 + 1) := by
    refine (mul_le_mul_of_nonneg_left h hx.le).trans_eq ?_
    field_simp
    ring
  linarith [lower (x := x + 1) (by positivity)]

private theorem rounded_limit (p : ℝ) :
    Tendsto (fun ν => Band.roundedLog ν p) (𝓝[>] (0 : ℝ)) (𝓝 (log p)) := by
  have hid : Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => log p) (𝓝[>] (0 : ℝ)) (𝓝 (log p)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc
    (show Tendsto (fun ν => log p + ν) _ _ by simpa using hc.add hid) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ν hν using (Band.roundedLog_bounds hν p).1
  · filter_upwards [self_mem_nhdsWithin] with ν hν using (Band.roundedLog_bounds hν p).2

private theorem width_limit {τ : ℝ} (hτ : 0 < τ) {l : ℕ} (hl : 0 < l) :
    Tendsto (fun ν => W τ ν l) (𝓝[>] (0 : ℝ)) (𝓝 (gap l)) := by
  have he : gap l = log ((↑(l + 1) : ℝ) * τ) - log ((l : ℝ) * τ) := by
    unfold gap
    rw [← log_div (by positivity) (by positivity), mul_div_mul_right _ _ hτ.ne',
      Nat.cast_succ]
  rw [he]
  exact (rounded_limit _).sub (rounded_limit _)

/-- One positive mesh threshold works for every cell from 1 through L,
including comparison with the following cell even at L. -/
theorem exists_mesh {τ : ℝ} (hτ : 0 < τ) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, 0 < ν → ν < ε → ∀ l : ℕ, 1 ≤ l → l ≤ L →
      1 / (2 * (l : ℝ)) ≤ W τ ν l ∧ W τ ν l ≤ 2 / (l : ℝ) ∧
      W τ ν (l + 1) ≤ W τ ν l ∧
      (l : ℝ) * W τ ν l ≤ (↑(l + 1) : ℝ) * W τ ν (l + 1) := by
  have hall : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ l ∈ Finset.Icc 1 L,
      1 / (2 * (l : ℝ)) ≤ W τ ν l ∧ W τ ν l ≤ 2 / (l : ℝ) ∧
      W τ ν (l + 1) ≤ W τ ν l ∧
      (l : ℝ) * W τ ν l ≤ (↑(l + 1) : ℝ) * W τ ν (l + 1) := by
    refine (eventually_all_finset _).mpr ?_
    intro l hl
    have hl1 := (Finset.mem_Icc.mp hl).1
    have hx1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl1
    have hx : 0 < (l : ℝ) := by linarith
    have hlow : 1 / (2 * (l : ℝ)) < gap l :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) (lower hx)
    have hupp : gap l < 2 / (l : ℝ) :=
      lt_of_le_of_lt (upper hx) (div_lt_div_of_pos_right (by norm_num) hx)
    have h := width_limit hτ (l := l) hl1
    have h' := width_limit hτ (Nat.succ_pos l)
    rw [Nat.cast_succ] at h' ⊢
    filter_upwards [h.eventually_const_lt hlow, h.eventually_lt_const hupp,
      h'.eventually_lt h (decreasing hx),
      (h.const_mul (l : ℝ)).eventually_lt (h'.const_mul ((l : ℝ) + 1)) (weighted hx)]
      with ν ha hb hc hd using ⟨le_of_lt ha, le_of_lt hb, hc.le, hd.le⟩
  obtain ⟨a, ε, ⟨ha, hε⟩, hsub⟩ := (eventually_nhdsWithin_iff.mp hall).exists_Ioo_subset
  refine ⟨ε, hε, ?_⟩
  intro ν hν hνε l hl hlL
  exact hsub (show ν ∈ Ioo a ε from ⟨ha.trans hν, hνε⟩) hν l (Finset.mem_Icc.mpr ⟨hl, hlL⟩)

end
end Traffic.V2.LogWidth

#print axioms Traffic.V2.LogWidth.exists_mesh
