import Letters
import Marks
import Moderate

namespace KPR
noncomputable section

theorem Moderate.bounded {u v : ℕ → ℝ} (hu : Moderate u) (p : ∀ n, 0 ≤ v n)
    (b : ∀ n, v n ≤ u n) : Moderate v := by
  obtain ⟨_,D,d,m⟩ := hu
  exact ⟨p,D,d,fun n => (b n).trans (m n)⟩

/-- One interval for all rows of all prefixes of the positive spelling. -/
theorem grid {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∃ (m : ℕ → ℕ) (R : ℕ → ℝ), Moderate (fun n => (m n : ℝ)) ∧
      Moderate R ∧ (∀ n, 0 < R n) ∧
      Moderate (fun n => ((shimizuWord k n).length : ℝ)) ∧
      ∀ n, ∀ p : List Letter, p <+: shimizuWord k n →
        ∀ u : ℝ, |u - (m n : ℝ) * h| ≤ 3*h → ∀ r,
          let M := wordMatrix h p
          (R n)⁻¹ ≤ |M r 0 * u + M r 1| ∧ |M r 0 * u + M r 1| ≤ R n := by
  obtain ⟨B,hB,bounds⟩ := shimizuWord_bounds hh hq hq'
  obtain ⟨K,hK,chooseMark⟩ := exists_marks_uniform.{0} h hh
  let N := fun n => (shimizuWord k n).length + 1
  let D := fun n : ℕ => B^(n+1)
  have b1 : 1 ≤ B := by linarith
  have md : Moderate D := ⟨fun n => by unfold D; positivity,B,b1,fun _ => le_rfl⟩
  have ml := md.bounded (v:=fun n => ((shimizuWord k n).length : ℝ))
    (fun _ => by positivity) (fun n => (bounds n).1)
  have mn : Moderate (fun n => (N n : ℝ)) := by
    simpa [N] using ml.add (Moderate.const zero_le_one)
  let R := fun n => K * D n * (N n : ℝ)
  have all (n : ℕ) : ∃ m : ℕ, m ≤ 20*N n ∧ ∀ p : List Letter, p <+: shimizuWord k n →
      ∀ u : ℝ, |u - (m : ℝ) * h| ≤ 3*h → ∀ r,
        let M := wordMatrix h p
        (R n)⁻¹ ≤ |M r 0 * u + M r 1| ∧ |M r 0 * u + M r 1| ≤ R n := by
    let A := fun i : Fin (N n) => wordMatrix h ((shimizuWord k n).take i.val)
    have d : 2 ≤ D n := hB.trans (le_self_pow₀ b1 (Nat.succ_ne_zero n))
    obtain ⟨m,hm,a⟩ := chooseMark (N:=N n) d (by unfold N; omega)
      (by simp) A (fun i => wordMatrix_det _ _) (fun i =>
        (bounds n).2.2.1 _ (List.take_prefix _ _))
    refine ⟨m,hm,?_⟩
    intro p hp u hu r
    have sz := hp.length_le
    let i : Fin (N n) := ⟨p.length, by unfold N; omega⟩
    have e : A i = wordMatrix h p := by
      change wordMatrix h ((shimizuWord k n).take p.length) = _
      obtain ⟨t,ht⟩ := hp
      rw [← ht,List.take_left]
    have t := a u hu i r
    rw [e] at t
    exact t
  choose m hm ha using all
  refine ⟨m,R,?_,((Moderate.const hK.le).mul md).mul mn,?_,ml,ha⟩
  · apply ((Moderate.const (show 0 ≤ (20:ℝ) by norm_num)).mul mn).bounded (fun _ => by positivity)
    intro n
    exact_mod_cast hm n
  intro n
  unfold R D N
  positivity

#print axioms grid
end
end KPR
