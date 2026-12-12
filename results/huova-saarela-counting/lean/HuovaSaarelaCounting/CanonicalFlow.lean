import HuovaSaarelaCounting.ResidueWalk

namespace HuovaSaarela.ResidueWalk

open scoped BigOperators

/-- A balanced flow on the graph of a map that sends every vertex to one root
after a fixed number of steps is determined by its total mass. -/
theorem zero_of_balanced_reset {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (T : V → V) (g : V → R) (N : ℕ) (r : V)
    (hreset : ∀ v, (List.replicate N ()).foldl (fun v _ => T v) v = r)
    (hbal : ∀ v, g v = ∑ u, if T u = v then g u else 0)
    (hmass : ∑ v, g v = 0) : g = 0 := by
  have hmove (J : V → R) : (∑ v, g v * J v) = ∑ u, g u * J (T u) := by
    calc
      _ = ∑ v, ∑ u, (if T u = v then g u * J v else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hbal v, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : T u = v <;> simp [h]
      _ = ∑ u, g u * J (T u) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hiter (n : ℕ) (J : V → R) :
      (∑ v, g v * J v) =
        ∑ u, g u * J ((List.replicate n ()).foldl (fun v _ => T v) u) := by
    induction n generalizing J with
    | zero => simp
    | succ n ih =>
      have hn := ih J
      rw [hmove (fun u => J ((List.replicate n ()).foldl (fun v _ => T v) u))] at hn
      simpa only [List.replicate_succ, List.foldl_cons] using hn
  funext v
  have hz := hiter N (fun u => if u = v then 1 else 0)
  simp only [hreset, ← Finset.sum_mul, hmass, zero_mul] at hz
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Pi.zero_apply] using hz

theorem sum_edgeCount {α : Type} [Fintype α] {h : ℕ} (w : List α) (hw : h ≤ w.length) :
    (∑ e : Edge α h, edgeCount w e) = w.length - h := by
  classical
  let s := w.take h
  have hs : s.length = h := by simp [s, hw]
  have hsum (u : List α) : (∑ e : Edge α h, edgeCount (s ++ u) e) = u.length := by
    induction u using List.reverseRecOn with
    | nil =>
      have hz (e : Edge α h) : edgeCount s e = 0 := factorCount_eq_zero_of_lt (by simp [hs])
      simp [hz]
    | append_singleton u a ih =>
      rw [← List.append_assoc]
      obtain ⟨e, _, _, he⟩ := append_edge (h := h) (s ++ u) (by simp [hs]) a
      simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih,
        List.length_append, List.length_singleton]
  simpa only [s, List.take_append_drop, List.length_drop] using hsum (w.drop h)

variable {h q p : ℕ} [NeZero q] [NeZero p]

noncomputable def discrepancy (w : List (Fin q)) (e : Edge (Fin q) h) : ZMod p :=
  (edgeCount w e : ZMod p) + (seamCount (w.take h) (suffix h w) e : ZMod p)

def shift (v : Vertex h q) : Vertex h q := Fin.tail (Fin.snoc v 0 : Edge (Fin q) h)

omit [NeZero p] in
theorem shift_reset (v : Vertex h q) :
    (List.replicate h ()).foldl (fun u _ => shift u) v = root := by
  have hrel (n : ℕ) (v : Vertex h q) (r : Counters h q 1) :
      (List.replicate n ()).foldl (fun u _ => shift u) v =
        (run step (v, r) (List.replicate n 0)).1 := by
    induction n generalizing v r with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      change _ = (run step (shift v, r + increment (Fin.snoc v 0))
        (List.replicate n 0)).1
      exact ih _ _
  rw [hrel h v 0, run_reset]

omit [NeZero p] in
theorem sum_canonical (g : Edge (Fin q) h → ZMod p)
    (hz : ∀ e : FreeEdge h q, g e.val = 0) (J : Edge (Fin q) h → ZMod p) :
    (∑ e, g e * J e) = ∑ u : Vertex h q, g (Fin.snoc u 0) * J (Fin.snoc u 0) := by
  classical
  let E := Fin.snocEquiv (fun _ : Fin (h + 1) => Fin q)
  rw [← E.sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (0 : Fin q)]
  · rfl
  · intro a _ ha
    change g (Fin.snoc u a) * J (Fin.snoc u a) = 0
    rw [hz ⟨Fin.snoc u a, by simpa only [Fin.snoc_last] using ha⟩, zero_mul]
  · simp

omit [NeZero p] [NeZero q] in
theorem discrepancy_mass (w : List (Fin q)) (hlen : h ≤ w.length) (hdvd : p ∣ w.length) :
    ∑ e : Edge (Fin q) h, discrepancy (p := p) w e = 0 := by
  have hs : (w.take h).length = h := by simp [hlen]
  have ht : (suffix h w).length = h := by simp [hlen]
  rw [show (∑ e : Edge (Fin q) h, discrepancy (p := p) w e) =
      ((∑ e : Edge (Fin q) h, edgeCount w e) +
       (∑ e : Edge (Fin q) h, seamCount (w.take h) (suffix h w) e) : ℕ) from by
    simp only [discrepancy, Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib]]
  simp only [seamCount, sum_edgeCount w hlen,
    sum_edgeCount _ (by simp [ht] : h ≤ (suffix h w ++ w.take h).length),
    List.length_append, ht, hs, Nat.add_sub_cancel_left, Nat.sub_add_cancel hlen]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

omit [NeZero p] [NeZero q] in
theorem discrepancy_balance (w : List (Fin q)) (hlen : h ≤ w.length) (v : List (Fin q)) :
    ∑ e : Edge (Fin q) h, discrepancy (p := p) w e *
      ((delta (edgeStart e) v : ZMod p) - (delta (edgeEnd e) v : ZMod p)) = 0 := by
  have hs : (w.take h).length = h := by simp [hlen]
  have ht : (suffix h w).length = h := by simp [hlen]
  have hz : edgeDivergence (fun e : Edge (Fin q) h =>
      (edgeCount w e : ℤ) + (seamCount (w.take h) (suffix h w) e : ℤ)) v = 0 := by
    rw [divergence_add, divergence_edgeCount _ _ hlen, divergence_seamCount hs ht]
    abel
  have hcast (a : ℤ) : Int.castRingHom (ZMod p) a = (a : ZMod p) := rfl
  simpa only [edgeDivergence, map_sum, map_mul, map_add, map_sub, map_zero,
    hcast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_zero, discrepancy] using
    congrArg (Int.castRingHom (ZMod p)) hz

omit [NeZero p] in
theorem discrepancy_zero_of_free (w : List (Fin q)) (hlen : h ≤ w.length)
    (hdvd : p ∣ w.length) (hz : ∀ e : FreeEdge h q, discrepancy (p := p) w e.val = 0) :
    ∀ e : Edge (Fin q) h, discrepancy (p := p) w e = 0 := by
  classical
  let g (u : Vertex h q) := discrepancy (p := p) w (Fin.snoc u 0)
  have hmass := discrepancy_mass (p := p) w hlen hdvd
  have hm := sum_canonical (discrepancy (h := h) (p := p) w) hz (fun _ => 1)
  simp only [mul_one] at hm
  have hbal (v : Vertex h q) : g v = ∑ u, if shift u = v then g u else 0 := by
    have H := discrepancy_balance (h := h) (p := p) w hlen (List.ofFn v)
    rw [sum_canonical _ hz] at H
    change ∑ u : Vertex h q, g u *
      ((delta (edgeStart (Fin.snoc u 0)) (List.ofFn v) : ZMod p) -
       (delta (edgeEnd (Fin.snoc u 0)) (List.ofFn v) : ZMod p)) = 0 at H
    have hS (u : Vertex h q) : edgeStart (Fin.snoc u 0 : Edge (Fin q) h) = List.ofFn u := by
      rw [edgeStart, ofFn_snoc, take_append_of_le (by simp), List.take_of_length_le (by simp)]
    have hT (u : Vertex h q) : edgeEnd (Fin.snoc u 0 : Edge (Fin q) h) =
        List.ofFn (shift u) := by
      rw [shift, ofFn_tail_snoc, ← ofFn_snoc, suffix_ofFn_succ]
    simp only [hS, hT, delta, List.ofFn_inj, Int.cast_ite, Int.cast_one, Int.cast_zero,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_eq_zero] at H
    exact H
  have hg : g = 0 := zero_of_balanced_reset shift g h root shift_reset hbal (hm.symm.trans hmass)
  intro e
  by_cases he : e (Fin.last h) = 0
  · have heq : (Fin.snoc (Fin.init e) 0 : Edge (Fin q) h) = e := by
      conv_rhs => rw [← Fin.snoc_init_self e, he]
    rw [← heq]
    exact congrFun hg (Fin.init e)
  · exact hz ⟨e, he⟩

/-- At lengths divisible by the exponent, the free residues determine the
entire seam-corrected residue test, including over composite moduli. -/
theorem residueTest_iff_free (w : List (Fin q)) (hlen : h ≤ w.length) (hdvd : p ∣ w.length) :
    ResidueTest h p w ↔ ∀ e : FreeEdge h q, discrepancy (p := p) w e.val = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have he (e : Edge (Fin q) h) : edgeCount w e % p =
      ((p - 1) * seamCount (w.take h) (suffix h w) e) % p ↔ discrepancy (p := p) w e = 0 := by
    rw [← ZMod.natCast_eq_natCast_iff', discrepancy, Nat.cast_mul, Nat.cast_sub hp]
    simp only [ZMod.natCast_self, Nat.cast_one, zero_sub, neg_mul, one_mul, eq_neg_iff_add_eq_zero]
  constructor
  · intro H e
    exact (he e.val).1 (H e.val)
  · intro H e
    exact (he e).2 (discrepancy_zero_of_free w hlen hdvd H e)

end HuovaSaarela.ResidueWalk
