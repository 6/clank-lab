import HuovaSaarelaCounting.Density

namespace HuovaSaarela

open Filter
open scoped Topology BigOperators

variable {α : Type}

/-- Occurrences internal to either part of a concatenation survive. -/
theorem factorCount_append_ge (u l r : List α) :
    factorCount u l + factorCount u r ≤ factorCount u (l ++ r) := by
  classical
  induction l with
  | nil => simp [factorCount]
  | cons a l ih =>
    simp only [List.cons_append, factorCount]
    by_cases he : (a :: l).take u.length = u
    · have hlen := congrArg List.length he
      simp only [List.length_take] at hlen
      have hle : u.length ≤ (a :: l).length := by omega
      have htake : (a :: (l ++ r)).take u.length = u := by
        change ((a :: l) ++ r).take u.length = u
        rw [List.take_append, Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil, he]
      simp only [ite_eq_left he, ite_eq_left htake]
      omega
    · simp only [ite_eq_right he, zero_add]
      split <;> omega

theorem factorCount_le_of_mem_flatten {u l : List α} {chunks : List (List α)}
    (hm : l ∈ chunks) : factorCount u l ≤ factorCount u chunks.flatten := by
  induction chunks with
  | nil => simp at hm
  | cons v vs ih =>
    rw [List.flatten_cons]
    have hb := factorCount_append_ge u v vs.flatten
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := ih hm
      omega

@[simp] theorem length_wordPower (b : ℕ) (u : List α) :
    (wordPower b u).length = b * u.length := by
  induction b with
  | zero => simp [wordPower]
  | succ b ih =>
    simp only [wordPower, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem le_factorCount_wordPower (u : List α) (hu : u ≠ []) (b : ℕ) :
    b ≤ factorCount u (wordPower b u) := by
  classical
  have hone : 1 ≤ factorCount u u := by
    cases u with
    | nil => contradiction
    | cons a u =>
      conv_rhs => rw [factorCount]
      rw [List.take_length, ite_eq_left rfl]
      omega
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    change b + 1 ≤ factorCount u (u ++ wordPower b u)
    have hb := factorCount_append_ge u u (wordPower b u)
    omega

/-- Split a fixed-length word into disjoint full blocks and a remainder. If
the word contains at most `B` copies of `u`, none of the full blocks can be
the literal block made of `B+1` copies of `u`. -/
theorem few_occurrence_count_le (q : ℕ) (u : List (Fin q)) (hu : u ≠ []) (B m r : ℕ) :
    let d := (B + 1) * u.length
    numberOfWords (fun w => factorCount u w ≤ B) (m * d + r) ≤
      (q ^ d - 1) ^ m * q ^ r := by
  classical
  let d := (B + 1) * u.length
  change numberOfWords (fun w => factorCount u w ≤ B) (m * d + r) ≤
      (q ^ d - 1) ^ m * q ^ r
  let pattern := wordPower (B + 1) u
  have hlen : pattern.length = d := length_wordPower _ _
  let pat : Fin d → Fin q := fun i => pattern.get (Fin.cast hlen.symm i)
  have hpat : List.ofFn pat = pattern := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  let good := Finset.univ.filter (fun w : Fin (m * d + r) → Fin q =>
    factorCount u (List.ofFn w) ≤ B)
  let blocks (w : Fin (m * d + r) → Fin q) (i : Fin m) (j : Fin d) :=
    w (Fin.castAdd r (finProdFinEquiv (i, j)))
  let rest (w : Fin (m * d + r) → Fin q) (i : Fin r) :=
    w (Fin.natAdd (m * d) i)
  have hgroup (w : Fin (m * d + r) → Fin q) :
      List.ofFn w = (List.ofFn fun i => List.ofFn (blocks w i)).flatten ++ List.ofFn (rest w) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := w), List.ofFn_fin_append]
    rw [List.ofFn_mul]
    simp only [blocks, rest, finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm d, Nat.add_comm]
  have havoid (w : good) (i : Fin m) : blocks w.val i ≠ pat := by
    intro hh
    have hlow : factorCount u (List.ofFn w.val) ≤ B := (Finset.mem_filter.mp w.property).2
    have hm : pattern ∈ List.ofFn (fun j => List.ofFn (blocks w.val j)) :=
      List.mem_ofFn.mpr ⟨i, by rw [hh, hpat]⟩
    have hblock := factorCount_le_of_mem_flatten (u := u) hm
    have happ := factorCount_append_ge u
      (List.ofFn fun j => List.ofFn (blocks w.val j)).flatten (List.ofFn (rest w.val))
    have hbig : B + 1 ≤ factorCount u pattern := le_factorCount_wordPower u hu _
    rw [hgroup] at hlow
    omega
  let split : good → (Fin m → {a : Fin d → Fin q // a ≠ pat}) × (Fin r → Fin q) :=
    fun w => (fun i => ⟨blocks w.val i, havoid w i⟩, rest w.val)
  have hinj : Function.Injective split := by
    intro w v he
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      exact congrArg (fun x : (Fin m → {a : Fin d → Fin q // a ≠ pat}) ×
        (Fin r → Fin q) => (x.1 i).val k) he
    · intro j
      exact congrArg (fun x : (Fin m → {a : Fin d → Fin q // a ≠ pat}) ×
        (Fin r → Fin q) => x.2 j) he
  have hcard := Fintype.card_le_of_injective split hinj
  have hav : Fintype.card {a : Fin d → Fin q // a ≠ pat} = q ^ d - 1 := by
    rw [Fintype.card_subtype_compl (fun a => a = pat), Fintype.card_subtype_eq,
      Fintype.card_pi_const, Fintype.card_fin]
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi_const, hav,
    Fintype.card_pi_const, Fintype.card_fin] at hcard
  simpa [good, numberOfWords] using hcard

/-- For a nonempty fixed factor, the fraction of words with bounded count
tends to zero. The exponential bound uses disjoint repeated-factor blocks. -/
theorem few_occurrence_fraction_tendsto {q : ℕ} (hq : 0 < q)
    (u : List (Fin q)) (hu : u ≠ []) (B : ℕ) :
    Tendsto (fun L => fractionOfWords q (fun w => factorCount u w ≤ B) L)
      atTop (𝓝 0) := by
  let d := (B + 1) * u.length
  have hd : 0 < d := Nat.mul_pos (by omega) (List.length_pos_iff.mpr hu)
  have hqpow : 0 < q ^ d := pow_pos hq _
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  let a := ((q : ℝ) ^ d - 1) / (q : ℝ) ^ d
  have hqone : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr (one_le_pow₀ hqone))
    (by positivity)
  have ha1 : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hbound (L : ℕ) :
      fractionOfWords q (fun w => factorCount u w ≤ B) L ≤ a ^ (L / d) := by
    have hcount := few_occurrence_count_le q u hu B (L / d) (L % d)
    have hlen : L / d * d + L % d = L := by simpa [Nat.mul_comm] using Nat.div_add_mod L d
    change numberOfWords (fun w => factorCount u w ≤ B) (L / d * d + L % d) ≤ _ at hcount
    rw [hlen] at hcount
    calc
      _ ≤ (((q ^ d - 1) ^ (L / d) * q ^ (L % d) : ℕ) : ℝ) / (q : ℝ) ^ L :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
      _ = a ^ (L / d) := by
        have hden : (q : ℝ) ^ L =
            ((q : ℝ) ^ d) ^ (L / d) * (q : ℝ) ^ (L % d) := by
          conv_lhs => rw [← hlen, pow_add, Nat.mul_comm (L / d) d, pow_mul]
        rw [hden]
        push_cast [Nat.cast_sub (Nat.succ_le_of_lt hqpow)]
        rw [mul_div_mul_right _ _ (pow_ne_zero _ hqreal.ne'), ← div_pow]
  exact squeeze_zero (fun _ => by unfold fractionOfWords; positivity) hbound
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp
      (Nat.tendsto_div_const_atTop hd.ne'))

/-- The union of the low-count events over all edges also has vanishing share. -/
theorem low_edge_fraction_tendsto {q : ℕ} (hq : 0 < q) (h p : ℕ) :
    Tendsto (fun L => fractionOfWords q (HasLowEdgeCount h p) L) atTop (𝓝 0) := by
  classical
  let g (e : Edge (Fin q) h) (L : ℕ) :=
    fractionOfWords q (fun w => edgeCount w e ≤ (p - 1) * h) L
  have hge (e : Edge (Fin q) h) : Tendsto (g e) atTop (𝓝 0) :=
    few_occurrence_fraction_tendsto hq (List.ofFn e) (by simp) _
  have hsum : Tendsto (fun L => ∑ e, g e L) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun e _ => hge e)
  apply squeeze_zero (g := fun L => ∑ e, g e L)
  · intro L
    unfold fractionOfWords
    positivity
  · intro L
    simp only [g, fraction_eq_sum, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    split
    · rename_i hw
      obtain ⟨e, he⟩ := hw
      have hsingle := Finset.single_le_sum (f := fun z : Edge (Fin q) h =>
        @ite ℝ (edgeCount (List.ofFn w) z ≤ (p - 1) * h) (Classical.propDecidable _) 1 0)
        (fun i _ => by split <;> positivity) (Finset.mem_univ e)
      simpa only [ite_eq_left he] using hsingle
    · exact Finset.sum_nonneg fun i _ => by split <;> positivity
  · exact hsum

end HuovaSaarela
