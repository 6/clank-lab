import EPattern.Cover
import EPattern.Separate

/-! The two patterns are equivalent exactly when the machine does not halt. -/

namespace EPattern
open List

theorem mem_language_name {p : Row} {w : W} :
    w ∈ language (name p) ↔ ∃ τ : V → W, ev τ p = w := by
  have key : ∀ σ : ℕ → W, subst σ (name p) = ev (fun v => σ (Encodable.encode v)) p := by
    intro σ
    simp only [subst, name, ev, flatMap_map]
    congr 1; funext s; cases s <;> rfl
  constructor
  · rintro ⟨σ, h⟩; exact ⟨_, (key σ).symm.trans h⟩
  · rintro ⟨τ, h⟩
    refine ⟨fun n => ((Encodable.decode n : Option V).map τ).getD [], (key _).trans ?_⟩
    have : (fun v : V => ((Encodable.decode (Encodable.encode v) : Option V).map τ).getD []) = τ := by
      funext v; rw [Encodable.encodek]; rfl
    rw [this, h]

theorem ev_join (τ : V → W) (L : ℕ) (rs : List Row) :
    ev τ (join L rs) = J L (rs.map (ev τ)) := by
  have : ∀ w : W, ev τ (w.map Sum.inl) = w := by
    intro w; induction w with
    | nil => rfl
    | cons a w ih => simp only [ev, map_cons, flatMap_cons, Sum.elim_inl] at ih ⊢; rw [ih]; rfl
  simp only [join, J, ev_flatMap, ev_append, this, flatMap_map]

theorem zle_ev {h : ℕ} {D : W} (hD : Zle (h + 4) D) (r : Row) :
    Zle ((h + 4) * r.length) (ev (wit D) r) := by
  induction r with
  | nil => exact zle_length []
  | cons t r ih =>
    have ht : Zle (h + 4) (Sum.elim (fun a => [a]) (wit D) t) := by
      rcases t with a | v
      · exact (zle_length _).mono (by simp)
      · simp only [Sum.elim_inr, wit]
        split
        · exact (zle_length _).mono (by simp)
        split
        · exact (zle_length _).mono (by simp)
        split
        · exact hD
        · exact (zle_length _).mono (by simp)
    have := ht.append ih
    simp only [length_cons, Nat.mul_add, Nat.mul_one]
    exact this.mono (by omega)

theorem tests_free (M : Machine) (c : Config) : ∀ t ∈ tests M c, t.1 = true ∨ t.2.1 = true := by
  intro t ht
  simp only [tests, mem_append, mem_singleton, mem_map, mem_flatMap, instrTests, branchTests,
    full] at ht
  aesop

/-- Deleting `z` never adds words. -/
theorem language_Q_subset (i : Machine × Config) : language (Q i) ⊆ language (P i) := by
  intro w hw
  obtain ⟨τ, rfl⟩ := mem_language_name.mp hw
  let τ' : V → W := fun v => if v = (14, 0, 0) then [] else τ v
  refine mem_language_name.mpr ⟨τ', ?_⟩
  rw [← ev_delete (τ := τ') (by simp [τ'])]
  refine ev_congr fun v hv => ite_eq_right ?_
  rintro rfl
  simp [vz, tk] at hv

theorem cover (i : Machine × Config) (h : ¬ Halts i.1 i.2) : language (P i) ⊆ language (Q i) := by
  intro w hw
  obtain ⟨σ, rfl⟩ := mem_language_name.mp hw
  obtain ⟨τ, hz, -, -, hτ⟩ := rows_cover (ts := tests i.1 i.2) rfl (by simp [tests])
    (tests_free _ _) (fun D hD => detect h hD) σ
  refine mem_language_name.mpr ⟨τ, ?_⟩
  rw [ev_delete hz, bigP_eq, ev_join, ev_join, map_congr_left hτ]

theorem separate (i : Machine × Config) (h : Halts i.1 i.2) :
    ∃ w, w ∈ language (P i) ∧ w ∉ language (Q i) := by
  obtain ⟨l, hl⟩ := h.hist
  refine ⟨ev (wit (data i.1.length l)) (bigP i), mem_language_name.mpr ⟨_, rfl⟩, ?_⟩
  intro hw
  obtain ⟨τ₀, e⟩ := mem_language_name.mp hw
  let τ : V → W := fun v => if v = (14, 0, 0) then [] else τ₀ v
  have hz : τ (14, 0, 0) = [] := by simp [τ]
  have e' : ev τ (bigP i) = ev (wit (data i.1.length l)) (bigP i) := by
    rw [← e, ← ev_delete hz]
    refine ev_congr fun v hv => ite_eq_right ?_
    rintro rfl
    simp [vz, tk] at hv
  rw [bigP_eq, ev_join, ev_join] at e'
  have hrows := align _ _ ?_ (by simp) e'.symm
  · refine separated (ts := tests i.1 i.2) (by simp [tests]) (data_clean hl) (honest hl) hz ?_
    intro r hr
    exact (map_inj_left.mp hrows r hr).symm
  · intro p hp hrep
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hp
    have h1 := zle_ev (data_zle hl) r _ hrep
    have h2 : r.length ≤ (rows (tests i.1 i.2)).flatten.length :=
      (sublist_flatten_of_mem hr).length_le
    have h3 := Nat.mul_le_mul_left (i.1.length + 4) h2
    simp only [bound] at h1
    omega

/-- The reduction. -/
theorem language_eq_iff (i : Machine × Config) :
    language (P i) = language (Q i) ↔ ¬ Halts i.1 i.2 := by
  constructor
  · intro e h
    obtain ⟨w, h1, h2⟩ := separate i h
    exact h2 (e ▸ h1)
  · exact fun h => (cover i h).antisymm (language_Q_subset i)

theorem P_ne_nil (i : Machine × Config) : P i ≠ [] := by
  simp [P, name, bigP_eq, join, rows, switchRows, sep]

theorem Q_ne_nil (i : Machine × Config) : Q i ≠ [] := by
  simp [Q, name, bigP_eq, join, rows, switchRows, sep, vz, tk]

end EPattern
