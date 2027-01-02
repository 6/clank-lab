import Main.SevenScale

/-! A gap to rank eight excludes a second small binary. A third body
then has speed O(v) and must be at least c/v from the selected center.
This rules out an enlarged triple and controls the tidal integrand. -/

noncomputable section
namespace SixSeven.Seven.Scale
open NBody MeasureTheory Filter Set
open scoped Matrix.Norms.Elementwise Topology

set_option synthInstance.maxSize 4096

variable [Setting] {m : Fin 7 → ℝ} {hm : ∀ i, 0 < m i}
    {A B C δ c v : ℝ} {q u : Config (Fin 7)} {i j k : Fin 7}
    (s : Scale m A B C δ c v) (hp : Parameters hm A B C)
    (hα : α = 1) (g : Guard hm (len v) (B*v^2) q u) (hg : Gap (spin m q u) 8 δ)

private lemma two_small {J X Y : Mat} (h : Gap J 8 δ)
    (hr : (J - (X+Y)).rank ≤ 8) (hx : ‖X‖ < δ / 2) (hy : ‖Y‖ < δ / 2) : False := by
  have h' := (h _ hr).trans (norm_add_le X Y)
  linarith

include s hp in
private lemma tight_of_tiny (hij : i ≠ j) (hr : ‖q j - q i‖ < len v) : Tight A v q i j :=
  ⟨hij, hr.trans_le (le_mul_of_one_le_left (len_pos s.speed).le (by linarith [hp.size]))⟩

include s hp hα g in
private lemma selected (hij : i ≠ j) (hr : ‖q j - q i‖ ≤ enlarged A v)
    (hi : ∀ x, Tight A v q i x → x = j) (hj : ∀ x, Tight A v q j x → x = i) :
    ‖binary hm q u i j‖ < δ / 2 ∧
      ‖(massesAt hm i j).center (u i) (u j)‖ ≤ 3 * C * v := by
  have hs := hp.speed_cap s.speed
  by_cases ht : ‖q j - q i‖ < len v
  · refine ⟨s.tiny hp hα g hij ht,?_⟩
    have hu := hs.group g i j hij (ht.trans_le (by linarith [g.positive]))
    linarith [hs.1]
  have hui : ‖u i‖ ≤ C * v := by
    apply hs.single g
    intro x hx
    by_contra! h
    exact ht ((hi x (s.tight_of_tiny hp hx h)) ▸ h)
  have huj : ‖u j‖ ≤ C * v := by
    apply hs.single g
    intro x hx
    by_contra! h
    have hh : ‖q i - q j‖ < len v := (hj x (s.tight_of_tiny hp hx h)) ▸ h
    rw [norm_sub_rev] at hh
    exact ht hh
  have hrel : ‖u j - u i‖ ≤ 2 * C * v := by linarith [norm_sub_le (u j) (u i)]
  refine ⟨s.small_joint (massesAt hm i j) (mass_le hm j) (q i) (q j) (u i) (u j)
    (by linarith [s.short, norm_nonneg (q j - q i)]) (by linarith [hs.1]), ?_⟩
  rw [PairMass.center]
  exact (norm_add_le _ _).trans (by linarith [(massesAt hm i j).left_norm (u j - u i)])

include s hp hα g hg in
private lemma third_speed (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ x, Tight A v q i x → x = j) (hj : ∀ x, Tight A v q j x → x = i)
    (hb : ‖binary hm q u i j‖ < δ / 2) : ‖u k‖ ≤ C * v := by
  apply (hp.speed_cap s.speed).single g
  intro l hkl
  by_contra! h
  have ht := (s.tight_of_tiny hp hkl h).symm
  have hil : i ≠ l := by
    rintro rfl
    exact hjk (hi k ht).symm
  have hjl : j ≠ l := by
    rintro rfl
    exact hik (hj k ht).symm
  exact two_small hg (after_disjoint hm q u hij hkl hik hil hjk hjl) hb
    (s.tiny hp hα g hkl h)

include s hp hα g hg in
theorem third_body (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr : ‖q j - q i‖ ≤ enlarged A v)
    (hi : ∀ x, Tight A v q i x → x = j) (hj : ∀ x, Tight A v q j x → x = i) :
    c/v ≤ ‖q k - (massesAt hm i j).center (q i) (q j)‖ ∧
      ‖u k - (massesAt hm i j).center (u i) (u j)‖ ≤ 4 * C * v := by
  obtain ⟨hb,hu⟩ := s.selected hp hα g hij hr hi hj
  have hk := s.third_speed hp hα g hg hij hik hjk hi hj hb
  let p := massesAt hm i j
  have hv : ‖u k - p.center (u i) (u j)‖ ≤ 4 * C * v := by
    apply (norm_sub_le _ _).trans
    change ‖u k‖ + ‖(massesAt hm i j).center (u i) (u j)‖ ≤ _
    linarith
  refine ⟨le_of_not_gt fun h => ?_,hv⟩
  apply two_small hg (after_triple hm q u hij hik hjk) hb
  exact s.small_joint ⟨p.total,m k,p.total_pos,hm k⟩ (mass_le hm k)
    (p.center (q i) (q j)) (q k) (p.center (u i) (u j)) (u k) h.le hv

include s hp hα g hg in
theorem no_triple (hs : Safe hm A v q u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    enlarged A v < diameter q i j k := by
  by_contra! h
  obtain ⟨a,b,d,hab,had,hbd,h₁,h₂,ha,hb⟩ := select_pair hs (s.level hp) hij hik hjk h
  have ht := (s.third_body hp hα g hg hab had hbd h₁ ha hb).1
  have hh := ht.trans (center_far (massesAt hm a b) (q a) (q b) (q d))
  linarith only [hh,h₁,h₂,s.short]

include s hp hα g hg in
theorem hard_pair (hs : Safe hm A v q u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hb : binding hm q u i j ≤ -(v^2/2)) :
    c/v ≤ ‖q k - (massesAt hm i j).center (q i) (q j)‖ ∧
      ‖u k - (massesAt hm i j).center (u i) (u j)‖ ≤ 4 * C * v := by
  have h := (massesAt hm i j).hard_bound s.speed hb
  have ht : Tight A v q i j := ⟨hij, h.trans_lt (mul_lt_mul_of_pos_right
    ((hp.large i j).2.1.trans_lt (by linarith [hp.size])) (len_pos s.speed))⟩
  exact s.third_body hp hα g hg hij hik hjk (ht.2.le.trans (s.level hp))
    (ht.alone hs).1 (ht.alone hs).2

include s hp hα g hg in
theorem tide (hs : Safe hm A v q u) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hb : binding hm q u i j ≤ -(v^2/2)) :
    workTerm hm i j k v q u ≤ (4*C/c^4)/v := by
  obtain ⟨hr,hu⟩ := s.hard_pair hp hα g hg hs hij hik hjk hb
  have hv := s.speed
  have hc := s.radius
  let p := massesAt hm i j
  let r := ‖q k - p.center (q i) (q j)‖
  have hr' : 0 < r := (div_pos hc hv).trans_le hr
  change ‖u k - p.center (u i) (u j)‖ * r ^ (-(α+3)) / (v^2/len v^2) ≤ _
  rw [hα, Real.rpow_neg hr'.le, show (1:ℝ)+3 = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast, len_newton (show α = 1 from hα) hv]
  calc
    _ ≤ (4*C*v) * ((c/v)^4)⁻¹ / (v^2/((v^2)⁻¹)^2) := by
      have hC := hp.speed
      change c/v ≤ r at hr
      gcongr
    _ = _ := by field_simp

end SixSeven.Seven.Scale
