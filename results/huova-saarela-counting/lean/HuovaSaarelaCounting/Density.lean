import HuovaSaarelaCounting.CappedTransfer
import Mathlib.Analysis.SpecificLimits.Basic

namespace HuovaSaarela

open Filter
open scoped Topology BigOperators

variable {α : Type}

theorem fullSupport_connected {h : ℕ} (s t : List α)
    (hs : s.length = h) (ht : t.length = h) :
    ConnectedSupport (h := h) s t (fun _ => True) := by
  have happend (u : List α) (a : α) :
      suffix h (u ++ [a]) = suffix h (suffix h u ++ [a]) := by
    cases h with
    | zero => simp [suffix]
    | succ d => simp [suffix, List.reverse_append, List.take_take]
  have hreach (u : List α) :
      Relation.ReflTransGen (SupportAdjacent (h := h) (fun _ => True))
        s (suffix h (s ++ u)) := by
    induction u using List.reverseRecOn with
    | nil =>
      simpa [suffix_eq_self hs.le] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen
          (SupportAdjacent (h := h) (fun _ => True)) s s)
    | append_singleton u a ih =>
      let v := suffix h (s ++ u)
      have hv : v.length = h := by simp [v, hs]
      have hword : (v ++ [a]).length = h + 1 := by simp [hv]
      let e : Edge α h := fun j => (v ++ [a]).get (Fin.cast hword.symm j)
      have he : List.ofFn e = v ++ [a] := by
        apply List.ext_getElem
        · simp [hword]
        · intro i hi hj
          rw [List.getElem_ofFn]; rfl
      have hstart : edgeStart e = v := by
        rw [edgeStart, he]
        simp [hv]
      have hend : edgeEnd e = suffix h (v ++ [a]) := by
        rw [edgeEnd, he, suffix, List.take_reverse, List.reverse_reverse, hword]
        simp
      rw [← List.append_assoc, happend]
      exact ih.tail ⟨e, trivial, Or.inl ⟨hstart, hend⟩⟩
  have htarget (v : List α) (hv : v.length = h) :
      Relation.ReflTransGen (SupportAdjacent (h := h) (fun _ => True)) s v := by
    have he : suffix h (s ++ v) = v := by
      simp [suffix, List.reverse_append, hv]
    simpa only [he] using hreach v
  intro v hv
  apply htarget
  rcases hv with rfl | ⟨e, _, he | he⟩
  · exact ht
  · rw [← he]; simp [edgeStart]
  · rw [← he]; simp [edgeEnd]

/-- Above the edge threshold, the connected-support test is automatic on
multiples of the exponent. -/
theorem longTest_iff_residue_of_high {h p : ℕ} {w : List α}
    (hlen : h ≤ w.length) (hdvd : p ∣ w.length) (high : ¬HasLowEdgeCount h p w) :
    LongTest h p w ↔ ResidueTest h p w := by
  have hgt (e : Edge α h) :
      (p - 1) * seamCount (w.take h) (suffix h w) e < edgeCount w e := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (seamCount_le (by simp) (by simp) e))
    exact Nat.lt_of_not_ge (fun he => high ⟨e, he⟩)
  constructor
  · intro H e
    exact (H.2.1 e).2
  · intro H
    refine ⟨hdvd, fun e => ⟨(hgt e).le, H e⟩, ?_⟩
    have he : (fun e : Edge α h => (p - 1) * seamCount (w.take h) (suffix h w) e <
        edgeCount w e) = fun _ => True := by
      funext e
      exact propext ⟨fun _ => trivial, fun _ => hgt e⟩
    rw [he]
    exact fullSupport_connected _ _ (by simp [min_eq_left hlen]) (by simp [min_eq_left hlen])

noncomputable def fractionOfWords (q : ℕ) (P : List (Fin q) → Prop) (L : ℕ) : ℝ :=
  (numberOfWords P L : ℝ) / (q : ℝ) ^ L

open Classical in
theorem fraction_eq_sum (q : ℕ) (P : List (Fin q) → Prop) (L : ℕ) :
    fractionOfWords q P L =
      (∑ w : Fin L → Fin q, if P (List.ofFn w) then (1 : ℝ) else 0) / (q : ℝ) ^ L := by
  unfold fractionOfWords numberOfWords
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]

/-- Disagreement only on an exceptional set bounds the difference of fractions. -/
theorem fraction_sandwich (q L : ℕ) (P R E : List (Fin q) → Prop)
    (H : ∀ w, w.length = L → ¬E w → (P w ↔ R w)) :
    fractionOfWords q R L - fractionOfWords q E L ≤ fractionOfWords q P L ∧
      fractionOfWords q P L ≤ fractionOfWords q R L + fractionOfWords q E L := by
  classical
  simp only [fraction_eq_sum, ← add_div, ← sub_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    apply Finset.sum_le_sum <;> intro w _
  · by_cases he : E (List.ofFn w)
    · simp [he]
      split <;> split <;> norm_num
    · simp [he, H _ List.length_ofFn he]
  · by_cases he : E (List.ofFn w)
    · simp [he]
      split <;> split <;> norm_num
    · simp [he, H _ List.length_ofFn he]

/-- Bookkeeping for the density proof after equidistribution and the
vanishing low-count event have been established. -/
theorem density_of_residue_limit {q h p : ℕ} (hp : 0 < p)
    (hmatch : ∀ w : List (Fin q), p * h < w.length →
      (StrongPower (h + 1) p w ↔ LongTest h p w))
    {c : ℝ}
    (hres : Tendsto (fun m : ℕ => fractionOfWords q (ResidueTest h p) (p * m))
      atTop (𝓝 c))
    (hrare : Tendsto (fun m : ℕ => fractionOfWords q (HasLowEdgeCount h p) (p * m))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (wordCount q (h + 1) p (p * m) : ℝ) / (q : ℝ) ^ (p * m))
      atTop (𝓝 c) := by
  have hcompare : ∀ᶠ m : ℕ in atTop, h + 1 ≤ m := eventually_ge_atTop (h + 1)
  have hbounds (m : ℕ) (hm : h + 1 ≤ m) :=
    fraction_sandwich q (p * m) (StrongPower (h + 1) p) (ResidueTest h p)
      (HasLowEdgeCount h p) fun w hw he => by
        have hlong : p * h < w.length := hw ▸ Nat.mul_lt_mul_of_pos_left (by omega) hp
        have hh : h ≤ w.length := (Nat.le_mul_of_pos_left h hp).trans hlong.le
        have hdvd : p ∣ w.length := hw ▸ dvd_mul_right p m
        exact (hmatch w hlong).trans (longTest_iff_residue_of_high hh hdvd he)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
  · simpa using hres.sub hrare
  · simpa using hres.add hrare
  · filter_upwards [hcompare] with m hm using (hbounds m hm).1
  · filter_upwards [hcompare] with m hm using (hbounds m hm).2

end HuovaSaarela
