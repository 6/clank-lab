import DensityShift.Defs

/-!
# The cut-and-paste step
-/

namespace DensityShift

/-- The box `[o, o+w)²`. -/
def InBox (o : ℤ) (w : ℕ) (c : ℤ × ℤ) : Prop :=
  o ≤ c.1 ∧ c.1 < o + w ∧ o ≤ c.2 ∧ c.2 < o + w

/-- `k` independent disjointness tests across the boundary of a box of side `w`. -/
structure Family (S : Set Config) (w : ℕ) (ι : Type) where
  o : ℤ
  Z : (ι → Bool) → (ι → Bool) → Config
  inside : ∀ x y y' c, InBox o w c → Z x y c = Z x y' c
  outside : ∀ x x' y c, ¬ InBox o w c → Z x y c = Z x' y c
  mem : ∀ x, Z x (fun i => !(x i)) ∈ S
  not_mem : ∀ x y i, x i = true → y i = true → Z x y ∉ S

/-- What the construction has to supply: families with arbitrarily many tests per unit of
boundary. -/
def Inputs (S : Set Config) : Prop :=
  ∀ C : ℕ, ∃ (w : ℕ) (ι : Type) (_ : Fintype ι), C * w < Fintype.card ι ∧
    Nonempty (Family S w ι)

/-- The cells of the inner boundary of the box. -/
def ringCell (o : ℤ) (w : ℕ) : Fin 4 × Fin w → ℤ × ℤ := fun p =>
  match p.1 with
  | 0 => (o + (p.2 : ℕ), o)
  | 1 => (o + (p.2 : ℕ), o + w - 1)
  | 2 => (o, o + (p.2 : ℕ))
  | 3 => (o + w - 1, o + (p.2 : ℕ))

lemma ring_agree {B : Type} {o : ℤ} {w : ℕ} {y y' : ℤ × ℤ → B}
    (h : ∀ p, y (ringCell o w p) = y' (ringCell o w p)) {c : ℤ × ℤ} (hc : InBox o w c)
    (hb : c.1 = o ∨ c.1 = o + w - 1 ∨ c.2 = o ∨ c.2 = o + w - 1) : y c = y' c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at h1 h2 h3 h4 hb
  rcases hb with hb | hb | hb | hb
  · have := h (2, ⟨(c2 - o).toNat, by omega⟩)
    simp only [ringCell] at this
    rwa [show ((c2 - o).toNat : ℤ) = c2 - o by omega, add_sub_cancel, ← hb] at this
  · have := h (3, ⟨(c2 - o).toNat, by omega⟩)
    simp only [ringCell] at this
    rwa [show ((c2 - o).toNat : ℤ) = c2 - o by omega, add_sub_cancel, ← hb] at this
  · have := h (0, ⟨(c1 - o).toNat, by omega⟩)
    simp only [ringCell] at this
    rwa [show ((c1 - o).toNat : ℤ) = c1 - o by omega, add_sub_cancel, ← hb] at this
  · have := h (1, ⟨(c1 - o).toNat, by omega⟩)
    simp only [ringCell] at this
    rwa [show ((c1 - o).toNat : ℤ) = c1 - o by omega, add_sub_cancel, ← hb] at this

theorem not_sofic_of_inputs {S : Set Config} (hS : Inputs S) : ¬ IsSofic S := by
  classical
  rintro ⟨B, hB, H, V, π, rfl⟩
  have := Fintype.ofFinite B
  obtain ⟨w, ι, _, hk, ⟨F⟩⟩ := hS (4 * Fintype.card B)
  choose Y hH hV hπ using F.mem
  let g : (ι → Bool) → (Fin 4 × Fin w → B) := fun x p => Y x (ringCell F.o w p)
  have hcard : Fintype.card (Fin 4 × Fin w → B) < Fintype.card (ι → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc Fintype.card B ^ (4 * w) ≤ (2 ^ Fintype.card B) ^ (4 * w) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (4 * Fintype.card B * w) := by rw [← pow_mul]; ring_nf
      _ < _ := Nat.pow_lt_pow_right (by norm_num) hk
  obtain ⟨x, x', hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  -- the pasted configuration is always in the shift
  have paste : ∀ x x', g x = g x' → F.Z x (fun i => !(x' i)) ∈
      {x | ∃ y : ℤ × ℤ → B, (∀ i j : ℤ, H (y (i, j)) (y (i + 1, j))) ∧
        (∀ i j : ℤ, V (y (i, j)) (y (i, j + 1))) ∧ x = fun c => π (y c)} := by
    intro x x' hg
    have hr : ∀ p, Y x (ringCell F.o w p) = Y x' (ringCell F.o w p) := fun p => congrFun hg p
    refine ⟨fun c => if InBox F.o w c then Y x c else Y x' c, ?_, ?_, ?_⟩
    · intro i j
      by_cases h1 : InBox F.o w (i, j) <;> by_cases h2 : InBox F.o w (i + 1, j) <;>
        simp only [h1, h2, ite_true, ite_false]
      · exact hH x i j
      · rw [ring_agree hr h1 (by unfold InBox at *; simp only at *; omega)]; exact hH x' i j
      · rw [ring_agree hr h2 (by unfold InBox at *; simp only at *; omega)]; exact hH x' i j
      · exact hH x' i j
    · intro i j
      by_cases h1 : InBox F.o w (i, j) <;> by_cases h2 : InBox F.o w (i, j + 1) <;>
        simp only [h1, h2, ite_true, ite_false]
      · exact hV x i j
      · rw [ring_agree hr h1 (by unfold InBox at *; simp only at *; omega)]; exact hV x' i j
      · rw [ring_agree hr h2 (by unfold InBox at *; simp only at *; omega)]; exact hV x' i j
      · exact hV x' i j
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

/-- The reduction: the construction is the only thing left to supply. -/
theorem main_of_inputs (h : ∀ a : ℝ, 1 < a → a < 2 → Inputs (densityShift a)) :
    ∀ a : ℝ, 1 < a → a < 2 → ¬ IsSofic (densityShift a) :=
  fun a h1 h2 => not_sofic_of_inputs (h a h1 h2)

end DensityShift
