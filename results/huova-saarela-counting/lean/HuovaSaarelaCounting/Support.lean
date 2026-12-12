import HuovaSaarelaCounting.Endpoints

namespace HuovaSaarela

open scoped BigOperators

variable {α : Type}

theorem suffix_succ_append (h : ℕ) (w : List α) (a : α) :
    suffix (h + 1) (w ++ [a]) = suffix h w ++ [a] := by
  simp [suffix, List.reverse_append, List.take_succ_cons]

theorem suffix_ofFn_succ {h : ℕ} (e : Edge α h) :
    suffix h (List.ofFn e) = edgeEnd e := by
  rw [suffix, List.take_reverse, List.reverse_reverse, List.length_ofFn, edgeEnd]
  simp

open Classical in
/-- A single appended letter adds exactly the edge represented by the new
length-`h+1` suffix. -/
theorem append_edge {h : ℕ} (w : List α) (hw : h ≤ w.length) (a : α) :
    ∃ e : Edge α h, edgeStart e = suffix h w ∧ edgeEnd e = suffix h (w ++ [a]) ∧
      ∀ f, edgeCount (w ++ [a]) f = edgeCount w f + (if f = e then 1 else 0) := by
  let z := suffix (h + 1) (w ++ [a])
  have hz : z.length = h + 1 := by simp [z, hw]
  let e : Edge α h := fun i => z.get (Fin.cast hz.symm i)
  have he : List.ofFn e = z := by
    apply List.ext_getElem
    · simpa using hz.symm
    · intro i hi hj
      rw [List.getElem_ofFn]; rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [edgeStart, he, show z = suffix h w ++ [a] from suffix_succ_append h w a]
    rw [take_append_of_le (by simp [min_eq_left hw]), List.take_of_length_le (by simp)]
  · rw [← suffix_ofFn_succ, he]
    simp only [z, suffix, List.reverse_reverse, List.take_take, min_eq_left (Nat.le_succ h)]
  · intro f
    rw [edgeCount, factorCount_append_singleton _ _ _ (by simp)]
    have hh : z = List.ofFn f ↔ f = e := by
      rw [← he, eq_comm, List.ofFn_inj]
    simp only [List.length_ofFn, show suffix (h + 1) (w ++ [a]) = z from rfl, hh, edgeCount]

theorem connectedSupport_mono {h : ℕ} {s t : List α} {S T : Edge α h → Prop}
    (hsub : ∀ e, S e → T e) :
    Relation.ReflTransGen (SupportAdjacent S) s t →
    Relation.ReflTransGen (SupportAdjacent T) s t := by
  apply Relation.ReflTransGen.mono
  rintro u v ⟨e, he, huv⟩
  exact ⟨e, hsub e he, huv⟩

/-- A word visits every edge in its own positive support. -/
theorem positive_support_connected {h : ℕ} (w : List α) (hw : h ≤ w.length) :
    ConnectedSupport (h := h) (w.take h) (suffix h w) (fun e => 0 < edgeCount w e) := by
  classical
  let s := w.take h
  have hs : s.length = h := by simp [s, min_eq_left hw]
  have hpath (u : List α) :
      ConnectedSupport (h := h) s (suffix h (s ++ u)) (fun e => 0 < edgeCount (s ++ u) e) := by
    induction u using List.reverseRecOn with
    | nil =>
      rw [List.append_nil, suffix_eq_self hs.le]
      intro v hv
      rcases hv with rfl | ⟨e, he, _⟩
      · exact .refl
      · have hz : edgeCount s e = 0 := factorCount_eq_zero_of_lt (by simp [hs])
        omega
    | append_singleton u a ih =>
      rw [← List.append_assoc]
      obtain ⟨e, heS, heT, heC⟩ := append_edge (h := h) (s ++ u) (by simp [hs]) a
      have hsub (f : Edge α h) (hf : 0 < edgeCount (s ++ u) f) :
          0 < edgeCount (s ++ u ++ [a]) f := by rw [heC]; omega
      have heP : 0 < edgeCount (s ++ u ++ [a]) e := by rw [heC, ite_eq_left rfl]; omega
      have hre := connectedSupport_mono hsub (ih _ (Or.inl rfl))
      have hreach : Relation.ReflTransGen
          (SupportAdjacent (fun e => 0 < edgeCount (s ++ u ++ [a]) e))
          s (suffix h (s ++ u ++ [a])) := hre.tail ⟨e, heP, Or.inl ⟨heS, heT⟩⟩
      intro v hv
      rcases hv with rfl | ⟨f, hf, hv⟩
      · exact hreach
      · by_cases hfe : f = e
        · subst f
          rcases hv with hv | hv
          · rw [heS] at hv
            exact hv ▸ hre
          · rw [heT] at hv
            exact hv ▸ hreach
        · have hf' : 0 < edgeCount (s ++ u) f := by rw [heC, ite_eq_right hfe, add_zero] at hf; exact hf
          exact connectedSupport_mono hsub (ih v (Or.inr ⟨f, hf', hv⟩))
  simpa only [s, List.take_append_drop] using hpath (w.drop h)

/-- Necessity of the length, residue and threshold constraints, including the
marked-vertex condition from the literal root. -/
theorem longTest_of_strongPower [Fintype α] {h p : ℕ} (hp : 0 < p) {w : List α}
    (hlong : p * h < w.length) (H : StrongPower (h + 1) p w) :
    LongTest h p w := by
  obtain ⟨_, r, _, heq⟩ := H
  have hlen : w.length = p * r.length := (length_eq_of_equivalent (by omega) heq).trans
    (length_wordPower p r)
  have hr : h < r.length := by
    by_contra! hnot
    exact (not_lt_of_ge (hlen ▸ Nat.mul_le_mul_left p hnot)) hlong
  have hw : h ≤ w.length := (Nat.le_mul_of_pos_left h hp).trans hlong.le
  obtain ⟨hs, ht⟩ := endpoints_of_equivalent hw heq
  rw [take_wordPower hr.le hp] at hs
  rw [suffix_wordPower hr.le hp] at ht
  have hcount (e : Edge α h) : edgeCount w e =
      p * edgeCount r e + (p - 1) * seamCount (r.take h) (suffix h r) e :=
    (heq (List.ofFn e) (by simp) (by simp)).trans (edgeCount_wordPower hr.le hp e)
  unfold LongTest
  simp only [hs, ht]
  refine ⟨hlen ▸ dvd_mul_right p r.length, ?_, ?_⟩
  · intro e
    rw [hcount]
    exact ⟨by omega, by simp⟩
  · have hiff (e : Edge α h) :
        ((p - 1) * seamCount (r.take h) (suffix h r) e < edgeCount w e) ↔
          0 < edgeCount r e := by
      rw [hcount]
      constructor
      · intro hh
        by_contra! hz
        have hz' : edgeCount r e = 0 := by omega
        simp [hz'] at hh
      · intro hh
        have := Nat.mul_pos hp hh
        omega
    simp only [propext (hiff _)]
    exact positive_support_connected r hr.le

end HuovaSaarela
