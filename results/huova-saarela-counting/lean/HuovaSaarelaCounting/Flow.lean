import HuovaSaarelaCounting.Support

namespace HuovaSaarela

open scoped BigOperators

variable {α : Type} [Fintype α]

open Classical in
noncomputable def delta (u v : List α) : ℤ := if u = v then 1 else 0

noncomputable def edgeDivergence {h : ℕ} (f : Edge α h → ℤ) (v : List α) : ℤ :=
  ∑ e, f e * (delta (edgeStart e) v - delta (edgeEnd e) v)

theorem divergence_add {h : ℕ} (f g : Edge α h → ℤ) (v : List α) :
    edgeDivergence (fun e => f e + g e) v = edgeDivergence f v + edgeDivergence g v := by
  simp only [edgeDivergence, add_mul, Finset.sum_add_distrib]

theorem divergence_mul {h : ℕ} (c : ℤ) (f : Edge α h → ℤ) (v : List α) :
    edgeDivergence (fun e => c * f e) v = c * edgeDivergence f v := by
  simp only [edgeDivergence, mul_assoc, Finset.mul_sum]

/-- Each visit contributes one exit and one entry. Their difference telescopes
to the two marked endpoints. -/
theorem divergence_edgeCount {h : ℕ} (w v : List α) (hw : h ≤ w.length) :
    edgeDivergence (fun e : Edge α h => (edgeCount w e : ℤ)) v =
      delta (w.take h) v - delta (suffix h w) v := by
  classical
  let s := w.take h
  have hs : s.length = h := by simp [s, hw]
  have hdiv (u : List α) :
      edgeDivergence (fun e : Edge α h => (edgeCount (s ++ u) e : ℤ)) v =
        delta s v - delta (suffix h (s ++ u)) v := by
    induction u using List.reverseRecOn with
    | nil =>
      have hzero (e : Edge α h) : edgeCount s e = 0 := factorCount_eq_zero_of_lt (by simp [hs])
      simp [suffix_eq_self hs.le, hzero, edgeDivergence]
    | append_singleton u a ih =>
      rw [← List.append_assoc]
      obtain ⟨e, hS, hT, hC⟩ := append_edge (h := h) (s ++ u) (by simp [hs]) a
      have hcast (f : Edge α h) : (edgeCount (s ++ u ++ [a]) f : ℤ) =
          (edgeCount (s ++ u) f : ℤ) + (if f = e then 1 else 0) := by
        rw [hC, Nat.cast_add]
        congr 1
        split <;> simp
      have hchange : edgeDivergence (fun f : Edge α h => if f = e then 1 else 0) v =
          delta (edgeStart e) v - delta (edgeEnd e) v := by
        unfold edgeDivergence
        simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [show (fun f : Edge α h => (edgeCount (s ++ u ++ [a]) f : ℤ)) = _ from funext hcast,
        divergence_add, ih, hchange, hS, hT]
      abel
  simpa only [s, List.take_append_drop] using hdiv (w.drop h)

theorem divergence_seamCount {h : ℕ} {s t : List α}
    (hs : s.length = h) (ht : t.length = h) (v : List α) :
    edgeDivergence (fun e : Edge α h => (seamCount s t e : ℤ)) v =
      delta t v - delta s v := by
  unfold seamCount
  rw [divergence_edgeCount _ _ (by simp [ht]), take_append_of_le ht.ge,
    List.take_of_length_le ht.le, suffix_append_of_le _ hs.ge, suffix_eq_self hs.le]

/-- The precise directed Euler realization needed by the reverse implication.
A zero flow may be realized by one vertex, spelling the starting length-`h` word. -/
def DirectedEulerRealization (α : Type) [Fintype α] (h : ℕ) : Prop :=
  ∀ (s t : List α), s.length = h → t.length = h → ∀ (f : Edge α h → ℕ),
    (∀ v, edgeDivergence (fun e => (f e : ℤ)) v = delta s v - delta t v) →
    ConnectedSupport s t (fun e => 0 < f e) →
    ∃ r : List α, h ≤ r.length ∧ r.take h = s ∧ suffix h r = t ∧
      ∀ e, edgeCount r e = f e

/-- The residue and threshold constraints cut out an integer root flow. Its
balance and literal power equivalence follow from directed Euler realization. -/
theorem strongPower_of_longTest {h p : ℕ} (Euler : DirectedEulerRealization α h)
    (hp : 0 < p) {w : List α} (hlong : p * h < w.length) (H : LongTest h p w) :
    StrongPower (h + 1) p w := by
  have hw : h ≤ w.length := (Nat.le_mul_of_pos_left h hp).trans hlong.le
  let s := w.take h
  let t := suffix h w
  have hs : s.length = h := by simp [s, hw]
  have ht : t.length = h := by simp [t, hw]
  let c (e : Edge α h) := (p - 1) * seamCount s t e
  let f (e : Edge α h) := (edgeCount w e - c e) / p
  have hsplit (e : Edge α h) : edgeCount w e = p * f e + c e := by
    obtain ⟨hle, hmod⟩ := H.2.1 e
    change c e ≤ edgeCount w e at hle
    change edgeCount w e % p = c e % p at hmod
    have he := Nat.div_add_mod (edgeCount w e) p
    have hc := Nat.div_add_mod (c e) p
    have hnet : edgeCount w e - c e = p * (edgeCount w e / p - c e / p) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    change edgeCount w e = p * ((edgeCount w e - c e) / p) + c e
    rw [hnet, Nat.mul_div_cancel_left _ hp, ← hnet, Nat.sub_add_cancel hle]
  have hcast (e : Edge α h) : (edgeCount w e : ℤ) =
      (p : ℤ) * (f e : ℤ) + (p - 1 : ℤ) * (seamCount s t e : ℤ) := by
    rw [hsplit]
    push_cast [c, Nat.cast_sub hp]
    rfl
  have hfdiv (v : List α) : edgeDivergence (fun e => (f e : ℤ)) v = delta s v - delta t v := by
    have he := divergence_edgeCount w v hw
    change _ = delta s v - delta t v at he
    simp only [hcast, divergence_add, divergence_mul, divergence_seamCount hs ht] at he
    have hpos : 0 < (p : ℤ) := by exact_mod_cast hp
    nlinarith
  have hfconn : ConnectedSupport s t (fun e => 0 < f e) := by
    have hiff (e : Edge α h) : (0 < f e) ↔ c e < edgeCount w e := by
      rw [hsplit e]
      constructor
      · intro he
        have := Nat.mul_pos hp he
        omega
      · intro he
        by_contra! hz
        have hz' : f e = 0 := by omega
        simp [hz'] at he
    simp only [propext (hiff _)]
    exact H.2.2
  obtain ⟨r, hr, hrS, hrT, hrC⟩ := Euler s t hs ht f hfdiv hfconn
  have hequiv : AbelianEquivalent (h + 1) w (wordPower p r) := by
    apply equivalent_of_suffix_and_edgeCount
    · rw [suffix_wordPower hr hp, hrT]
    · intro e
      rw [edgeCount_wordPower hr hp, hrC, hrS, hrT]
      exact hsplit e
  have hlen : w.length = p * r.length := (length_eq_of_equivalent (by omega) hequiv).trans
    (length_wordPower p r)
  refine ⟨by intro he; simp [he] at hlong, r,
    ?_, hequiv⟩
  intro he
  have hw0 : w.length = 0 := by simpa [he] using hlen
  omega

end HuovaSaarela
