import Flight.Shift

/-! # The corrected graph in the moving frame -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (d : Triple n) (hm : ∀ i, 0 < m i)
    {c C v z H : ℝ} {q u : Config (Fin n)} {P : Space}

def offset (b : Bool) := -(arm d hm (.inr b)/(d.my hm).μ)

lemma offsets : offset d hm true < 0 ∧ 0 < offset d hm false := by
  simp only [offset,arm,PairMass.l,PairMass.r,neg_neg,neg_div,neg_lt_zero]
  exact ⟨div_pos (div_pos (d.my hm).ha (d.my hm).total_pos) (d.my hm).μ_pos,
    div_pos (div_pos (d.my hm).hb (d.my hm).total_pos) (d.my hm).μ_pos⟩

lemma offset_ne (b : Bool) : offset d hm b ≠ 0 := by
  cases b
  · exact (offsets d hm).2.ne'
  · exact (offsets d hm).1.ne

lemma target_eq (q u : Config (Fin n)) (P : Space) (i : d.Exterior) (b : Bool) :
    (snapshot d hm q P u).J (.inl i) (.inr b) =
    area (q i - d.cm hm q - arm d hm (.inr b) • d.y hm q)
      (u i - d.cm hm u - (arm d hm (.inr b)/(d.my hm).μ) • P) := by
  simp only [Snapshot.J, Snapshot.L, Snapshot.V, snapshot,corrected,initialU,
    node_eq d hm q (.inr b) (by simp [exterior]),node_eq d hm u (.inr b) (by simp [exterior]),
    show node d hm q (.inl i) = q i from rfl,show node d hm u (.inl i) = u i from rfl,
    show arm d hm (.inl i) = 0 from rfl,div_eq_mul_inv]
  congr 1 <;> module

theorem physical (hC : 0 < C) (hH : 0 ≤ H)
    (he : ConservedBounds m H q u) (ho : outgoing hm c C v d (q,u))
    (hb : Bin n v z) (ha : Allow n (d.my hm).μ C v z)
    (ht : InTube n v z (d.y hm q) P) (hp : ‖P‖ ≤ 2*‖d.p hm u‖) :
    Transport n (d.mass hm) (frameBound H C) (offset d hm) v z (snapshot d hm q P u)
      (shear ((d.my hm).μ * along (d.y hm q) P) (d.merged hm q,d.merged hm u),P) := by
  let t := (d.my hm).μ * along (d.y hm q) P
  have hμ := (d.my hm).μ_pos
  have ht' : |t| ≤ (d.my hm).μ*span n v z := by
    rw [show t = _ from rfl,abs_mul,abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left ht.time hμ.le
  obtain ⟨_,hu,hi⟩ := ho.2.2.2.2.2.2.1
  have hvel (i : d.Exterior) : ‖u i - d.cm hm u‖ ≤ 2*(C*v) := by
    rw [two_mul]; exact (norm_sub_le _ _).trans (add_le_add (hi i i.prop).2 hu)
  refine ⟨hb,in_frame d hm hb.large.le hC hH (ht'.trans ha.time) ha.cap he ho,ht.cap,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|_) (_|_) h <;> try contradiction
    · exact mul_neg_of_pos_of_neg (offsets d hm).2 (offsets d hm).1
    · exact mul_neg_of_neg_of_pos (offsets d hm).1 (offsets d hm).2
  · intro i j
    rw [Snapshot.flip,sep,shear_edge]
    simp only [vel,shear,Triple.merged,Snapshot.J,Snapshot.L,Snapshot.V,snapshot,
      node,corrected,arm,zero_smul,add_zero,area_shear]
  · intro i j
    refine (norm_sub_le _ _).trans (le_trans ?_ ha.cap)
    rw [two_mul]; exact add_le_add (hi j j.prop).2 (hi i i.prop).2
  · intro i j h₁ h₂
    rw [sep,shear_edge]
    simp only [Snapshot.L,Snapshot.V,snapshot,corrected,arm,node,zero_smul,add_zero] at h₁ h₂
    rw [norm_sub_rev] at h₁ h₂
    exact slow_edge hb.large.le h₂ h₁ ((mul_le_mul_of_nonneg_right ht'
      (Real.rpow_nonneg hb.toBase.pos.le _)).trans ha.slow)
  · intro i hx
    rw [sep,shear_edge]
    change 1 ≤ ‖q i - d.cm hm q‖ at hx
    have hl : ‖t • (u i - d.cm hm u)‖ ≤ 1/2 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul ht' ((hvel i).trans ha.cap) (norm_nonneg _)
        ((abs_nonneg _).trans ht')).trans ha.drift
    exact le_trans (by linarith : 1/2 ≤ ‖q i - d.cm hm q‖ - ‖t • (u i - d.cm hm u)‖)
      (norm_sub_norm_le _ _)
  · intro i b
    let k := arm d hm (.inr b)
    let w := u i - d.cm hm u
    have hw : ‖w - (k/(d.my hm).μ) • P‖ ≤ width v := by
      refine (norm_sub_le _ _).trans ((add_le_add (hvel i) ?_).trans ha.speed)
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hμ]
      exact mul_le_mul (div_le_div_of_nonneg_right (arm_le d hm _) hμ.le)
        (hp.trans (mul_le_mul_of_nonneg_left ho.2.2.2.2.2.2.2.2.2 (by norm_num)))
        (norm_nonneg _) (by positivity)
    constructor
    · change ‖w + -(k/(d.my hm).μ) • P‖ ≤ _
      rwa [neg_smul,←sub_eq_add_neg]
    intro e f he' hf
    rw [sep,shear_edge,target_eq]
    refine ((corrected_window (q i - d.cm hm q) w (d.y hm q) P (k := k) hμ ht.cap
      (wedge_area _ _)).2 e f he' hf).trans (add_le_add le_rfl ?_)
    exact (mul_le_of_le_one_left (by positivity) (arm_le d hm _)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left ht.perp (by norm_num)) hw (norm_nonneg _)
        (by unfold aperture; have := hb.toBase.pos; positivity)).trans ha.wedge)

end SixSeven.Flight.Twin
