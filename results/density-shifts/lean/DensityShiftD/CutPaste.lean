import DensityShiftD.Defs

/-!
# The cut-and-paste step in `ℤ^d`
-/

namespace DensityShiftD

variable {d : ℕ}

/-- The box `[o, o+w)^d`. -/
def InBox (o : ℤ) (w : ℕ) (c : Fin d → ℤ) : Prop := ∀ i, o ≤ c i ∧ c i < o + w

/-- `k` independent disjointness tests across the boundary of a box of side `w`. -/
structure Family (S : Set (Config d)) (w : ℕ) (ι : Type) where
  o : ℤ
  Z : (ι → Bool) → (ι → Bool) → Config d
  inside : ∀ x y y' c, InBox o w c → Z x y c = Z x y' c
  outside : ∀ x x' y c, ¬ InBox o w c → Z x y c = Z x' y c
  mem : ∀ x, Z x (fun i => !(x i)) ∈ S
  not_mem : ∀ x y i, x i = true → y i = true → Z x y ∉ S

/-- What the construction has to supply: families with arbitrarily many tests per unit of
boundary. -/
def Inputs (S : Set (Config d)) : Prop :=
  ∀ C : ℕ, ∃ (w : ℕ) (ι : Type) (_ : Fintype ι), C * w ^ (d - 1) < Fintype.card ι ∧
    Nonempty (Family S w ι)

/-- The cells of the inner boundary of the box. -/
def ring (d : ℕ) (o : ℤ) (w : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d × Bool)).biUnion fun q => Fintype.piFinset
    (Function.update (fun _ => Finset.Ico o (o + w)) q.1 {if q.2 then o else o + w - 1})

lemma card_ring_le (d : ℕ) (o : ℤ) (w : ℕ) : (ring d o w).card ≤ 2 * d * w ^ (d - 1) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ q : Fin d × Bool, (Fintype.piFinset (Function.update
      (fun _ : Fin d => Finset.Ico o (o + w)) q.1
        {if q.2 then o else o + w - 1})).card = w ^ (d - 1) := by
    intro q
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q.1)]
    rw [Finset.prod_congr rfl (g := fun _ => w)]
    · simp [Finset.card_erase_of_mem]
    · intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp
  rw [Finset.sum_congr rfl fun q _ => h q]
  simp [Fintype.card_prod]; ring_nf; rfl

lemma mem_ring {o : ℤ} {w : ℕ} {c : Fin d → ℤ} (hc : InBox o w c) {i : Fin d}
    (hi : c i = o ∨ c i = o + w - 1) : c ∈ ring d o w := by
  classical
  unfold ring
  rw [Finset.mem_biUnion]
  refine ⟨(i, decide (c i = o)), Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Finset.mem_singleton]
    by_cases h : c j = o
    · simp [h]
    · simpa [h] using hi
  · rw [Function.update_of_ne hj, Finset.mem_Ico]; exact hc j

theorem not_sofic_of_inputs {S : Set (Config d)} (hS : Inputs S) : ¬ IsSofic S := by
  classical
  rintro ⟨B, hB, H, π, rfl⟩
  have := Fintype.ofFinite B
  obtain ⟨w, ι, _, hk, ⟨F⟩⟩ := hS (2 * d * Fintype.card B)
  choose Y hH hπ using F.mem
  let g : (ι → Bool) → (ring d F.o w → B) := fun x p => Y x p.1
  have hcard : Fintype.card (ring d F.o w → B) < Fintype.card (ι → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    calc Fintype.card B ^ (ring d F.o w).card
        ≤ (2 ^ Fintype.card B) ^ (ring d F.o w).card :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ ≤ (2 ^ Fintype.card B) ^ (2 * d * w ^ (d - 1)) :=
          Nat.pow_le_pow_right (by positivity) (card_ring_le d F.o w)
      _ = 2 ^ (2 * d * Fintype.card B * w ^ (d - 1)) := by rw [← pow_mul]; ring_nf
      _ < _ := Nat.pow_lt_pow_right (by norm_num) hk
  obtain ⟨x, x', hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  -- the pasted configuration is always in the shift
  have paste : ∀ x x', g x = g x' → F.Z x (fun i => !(x' i)) ∈
      {x | ∃ y : (Fin d → ℤ) → B,
        (∀ (i : Fin d) (z : Fin d → ℤ), H i (y z) (y (z + Pi.single i 1))) ∧
        x = fun c => π (y c)} := by
    intro x x' hg
    have hr : ∀ p ∈ ring d F.o w, Y x p = Y x' p := fun p hp => congrFun hg ⟨p, hp⟩
    refine ⟨fun c => if InBox F.o w c then Y x c else Y x' c, ?_, ?_⟩
    · intro i z
      have hs : ∀ j, j ≠ i → (z + Pi.single i 1 : Fin d → ℤ) j = z j := fun j hj => by
        simp [Pi.single_eq_of_ne hj]
      have hi : (z + Pi.single i 1 : Fin d → ℤ) i = z i + 1 := by simp
      by_cases h1 : InBox F.o w z <;> by_cases h2 : InBox F.o w (z + Pi.single i 1) <;>
        simp only [h1, h2, ite_true, ite_false]
      · exact hH x i z
      · have : z i = F.o + w - 1 := by
          by_contra hc
          refine h2 fun j => ?_
          by_cases hj : j = i
          · subst hj; have := h1 j; rw [hi]; omega
          · rw [hs j hj]; exact h1 j
        rw [hr _ (mem_ring h1 (Or.inr this))]; exact hH x' i z
      · have : (z + Pi.single i 1 : Fin d → ℤ) i = F.o := by
          by_contra hc
          refine h1 fun j => ?_
          by_cases hj : j = i
          · subst hj; have := h2 j; rw [hi] at this hc; omega
          · rw [← hs j hj]; exact h2 j
        rw [hr _ (mem_ring h2 (Or.inl this))]; exact hH x' i z
      · exact hH x' i z
    · funext c
      by_cases h : InBox F.o w c
      · simp only [h, ite_true]
        rw [F.inside x _ (fun i => !(x i)) c h]; exact congrFun (hπ x) c
      · simp only [h, ite_false]
        rw [F.outside x x' _ c h]; exact congrFun (hπ x') c
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  cases hx : x i <;> cases hx' : x' i
  · exact hi (hx.trans hx'.symm)
  · exact F.not_mem x' (fun i => !(x i)) i hx' (by simp [hx]) (paste x' x hg.symm)
  · exact F.not_mem x (fun i => !(x' i)) i hx (by simp [hx']) (paste x x' hg)
  · exact hi (hx.trans hx'.symm)

end DensityShiftD
