import LocalMoment

/- Both errors are uniform distances to sets of continuous maps on the compact interval. -/
noncomputable section
open Set Metric
namespace KLPS

abbrev CI := C(↥I, ℝ)

def restriction (p : Poly) : CI := ⟨fun x => val p x, p.continuous.comp continuous_subtype_val⟩

def competitors (n : ℕ) (test : Fn → Prop) : Set CI :=
  {u | ∃ p : Poly, p.natDegree < n ∧ test (val p) ∧ restriction p = u}

lemma near_iff {f : Fn} {u : CI} (hu : ∀ x : ↥I, f x = u x) {p : Poly} {e : ℝ} :
    Near f p e ↔ dist u (restriction p) ≤ e := by
  constructor
  · intro h
    have he : 0 ≤ e := (abs_nonneg _).trans (h 0 (by norm_num [I]))
    apply (ContinuousMap.dist_le he).mpr
    intro x
    rw [Real.dist_eq, ← hu]
    exact h x x.property
  · intro h x hx
    have h' := (ContinuousMap.dist_apply_le_dist (f := u) (g := restriction p) ⟨x,hx⟩).trans h
    rw [Real.dist_eq, ← hu] at h'
    exact h'

lemma error_distance {n : ℕ} {test : Fn → Prop} {f : Fn} {u : CI}
    (hu : ∀ x : ↥I, f x = u x) (hn : 0 < n) (ht : test (val 0)) :
    sInf (bounds n test f) = infDist u (competitors n test) := by
  have hne : (competitors n test).Nonempty :=
    ⟨restriction 0, 0, by simpa using hn, ht, rfl⟩
  have hd : ∀ p : Poly, p.natDegree < n → test (val p) →
      dist u (restriction p) ∈ bounds n test f :=
    fun p hp h => ⟨p, hp, h, (near_iff hu).mpr le_rfl⟩
  apply le_antisymm
  · apply (le_infDist hne).mpr
    rintro _ ⟨p, hp, ht', rfl⟩
    apply csInf_le _ (hd p hp ht')
    refine ⟨0, ?_⟩
    rintro b ⟨P, _, _, h⟩
    exact dist_nonneg.trans ((near_iff hu).mp h)
  · refine le_csInf ⟨_, hd 0 (by simpa using hn) ht⟩ ?_
    rintro b ⟨p, hp, ht', h⟩
    exact (infDist_le_dist_of_mem (show restriction p ∈ competitors n test from
      ⟨p, hp, ht', rfl⟩)).trans ((near_iff hu).mp h)

variable {X : Type} [TopologicalSpace X] {F : X → Fn} {u : X → CI}

theorem con_continuous {q n : ℕ} (hn : q < n)
    (h : ∀ x (y : ↥I), F x y = u x y) (hu : Continuous u) :
    Continuous fun x => con q n (F x) := by
  have hz : Shape q (val 0) := by
    intro x hx
    rw [D_val q _ hx, map_zero]
    simp [val]
  simp_rw [con, fun x => error_distance (h x) (Nat.zero_le q |>.trans_lt hn) hz]
  exact (continuous_infDist_pt _).comp hu

theorem free_continuous {r n : ℕ} (hn : r < n)
    (h : ∀ x (y : ↥I), D r (F x) y = u x y) (hu : Continuous u) :
    Continuous fun x => free r n (F x) := by
  simp_rw [free, fun x => error_distance (test := fun _ => True)
    (h x) (Nat.sub_pos_of_lt hn) trivial]
  exact (continuous_infDist_pt _).comp hu

end KLPS

#print axioms KLPS.con_continuous
#print axioms KLPS.free_continuous
