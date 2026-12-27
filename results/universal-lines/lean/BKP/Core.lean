import BKP.Density
import BKP.Touch
import BKP.Stabilize
import BKP.CoreAux

/-! No family satisfies (★) together with the four-direction property. -/

open Set

open Matrix

namespace BKP

theorem core {l r : ℝ} (hlr : l < r) {a v : ℝ → V4}
    (ha : ContinuousOn a (Ioo l r)) (hv : ContinuousOn v (Ioo l r))
    (h4 : FourIndep (Ioo l r) v) (hstar : Star (Ioo l r) a v) : False := by
  classical
  -- smooth points and a chosen tangent at each
  let D : Set ℝ := {s | s ∈ Ioo l r ∧ ∃ k, SmoothAt v s k}
  let kf : ℝ → V4 := fun s => if h : ∃ k, SmoothAt v s k then Classical.choose h else 0
  have hkf : ∀ s ∈ D, SmoothAt v s (kf s) := by
    intro s hs
    have hks : kf s = Classical.choose hs.2 := by simp only [kf, hs.2, dite_true]
    rw [hks]
    exact Classical.choose_spec hs.2
  -- `S(s)` and `ℓ(u)`, in coordinates
  let f : ℝ → PlE := fun s => (det4B (v s) (kf s), det4L2 (a s) (v s) (kf s))
  let g : ℝ → PlE →ₗ[ℝ] ℝ := fun u => pairL (a u) (v u)
  have hgf : ∀ u s, g u (f s) = det4 (a u - a s) (v u) (v s) (kf s) := by
    intro u s
    simp only [g, f, pairL_apply, det4B_apply, det4L2_apply, det4_sub1]
  -- the spans of the `S(s)` stabilize on `(p, r)`
  obtain ⟨p, hlp, hpr, hJ⟩ := stabilize hlr D f g (by
    intro s hs u hu hsu
    rw [hgf, det4_swap23_neg]
    have := touch hv h4 hstar hs.1 hu hsu (hkf s hs)
    rw [phi] at this
    rw [this, neg_zero])
  -- a smooth point in `J = (p, r)`
  obtain ⟨s, hsJ, k₀, hk₀⟩ := smooth_dense hv h4 hlp hpr le_rfl
  have hsI : s ∈ Ioo l r := ⟨hlp.trans_lt hsJ.1, hsJ.2⟩
  have hsD : s ∈ D := ⟨hsI, k₀, hk₀⟩
  have hk := hkf s hsD
  obtain ⟨hkv, hkk⟩ := smooth_facts h4 hsI hk
  -- every `u ∈ (p, s)` with `k ∉ span (v u, v s)` gives a contradiction (`no_cross`)
  have hgood : ∀ u ∈ Ioo p s, ∃ α β : ℝ, kf s = α • v u + β • v s := by
    intro u hu
    by_contra hnot
    have huI : u ∈ Ioo l r := ⟨hlp.trans_lt hu.1, hu.2.trans hsI.2⟩
    have hind := indep_of_not_span h4 huI hsI (ne_of_lt hu.2) hnot
    have hφk : det4L (a s - a u) (v u) (v s) (kf s) = 0 := by
      have := hJ s hsD u ⟨hu.1, huI.2⟩ hsJ
      rw [hgf] at this
      rw [det4L_apply, det4_sub_comm, this, neg_zero]
    refine no_cross hv h4 hsI huI (ne_of_lt hu.2) hk hind (det4L (a s - a u) (v u) (v s))
      (det4_rep34 _ _ _) (det4_rep24 _ _ _) hφk
      ⟨min (s - u) (r - s), lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hsI.2), ?_, ?_⟩
    · intro x hx
      have hxu : u < x := by
        have := min_le_left (s - u) (r - s); linarith [hx.1]
      have hxI : x ∈ Ioo l r := ⟨huI.1.trans hxu, hx.2.trans hsI.2⟩
      exact (hstar u huI s hsI x hxI hu.2 (ne_of_gt hxu) (ne_of_lt hx.2)).1 hx.2
    · intro x hx
      have hxr : x < r := by
        have := min_le_right (s - u) (r - s); linarith [hx.2]
      have hxI : x ∈ Ioo l r := ⟨hsI.1.trans hx.1, hxr⟩
      exact (hstar u huI s hsI x hxI hu.2 (ne_of_gt (hu.2.trans hx.1)) (ne_of_gt hx.1)).2 hx.1
  -- two such `u` are impossible
  have hps : p < s := hsJ.1
  have hsr : s < r := hsI.2
  obtain ⟨α₁, β₁, e₁⟩ := hgood ((p + s) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨α₂, β₂, e₂⟩ := hgood ((p + 3 * s) / 4) ⟨by linarith, by linarith⟩
  exact two_span_false h4 (u₁ := (p + s) / 2) (u₂ := (p + 3 * s) / 4)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsI (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) hkv hkk e₁ e₂

end BKP
