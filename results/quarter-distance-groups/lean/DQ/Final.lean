import DQ.Finite

/-! Drápal's conjecture and its failure at order 64. -/
namespace DQ

/-- The set `Fin n` with a given group structure. -/
def Car {n : ℕ} (_ : Group (Fin n)) : Type := Fin n
instance {n : ℕ} (A : Group (Fin n)) : Group (Car A) := A
instance {n : ℕ} (A : Group (Fin n)) : Finite (Car A) := inferInstanceAs (Finite (Fin n))

/-- The number of places in which two multiplication tables on `Fin n` differ. -/
def dist {n : ℕ} (A B : Group (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => A.mul p.1 p.2 ≠ B.mul p.1 p.2).card

/-- Isomorphic group structures. -/
def Iso {n : ℕ} (A B : Group (Fin n)) : Prop := Nonempty (Car A ≃* Car B)

/-- Two isomorphism types are at quarter distance: they have tables on one set that differ in exactly `n²/4` places. -/
def Quarter {n : ℕ} (A B : Group (Fin n)) : Prop := ∃ A' B', Iso A A' ∧ Iso B B' ∧ 4 * dist A' B' = n ^ 2

/-- **Drápal's conjecture**: for every power of two `n`, any two groups of order `n` are joined by a chain of groups of order `n`
in which neighbours are isomorphic or at quarter distance. -/
def DrapalConjecture : Prop :=
  ∀ k : ℕ, ∀ A B : Group (Fin (2 ^ k)), Relation.ReflTransGen (fun X Y => Iso X Y ∨ Quarter X Y) A B

theorem dl_dist {n : ℕ} (A B : Group (Fin n)) (σ : Car A → Car B) (hσ : ∀ x : Fin n, σ x = x) :
    dl σ = (dist A B : ℝ) / (n:ℝ) ^ 2 := by
  classical
  have c : (Nat.card (Car A) : ℝ) = n := by
    have : Nat.card (Car A) = n := by show Nat.card (Fin n) = n; simp
    rw [this]
  have av : ∀ f : Fin n → ℝ, avg (α := Car A) f = (∑ x : Fin n, f x) / n := by
    intro f; unfold avg; rw [c]; congr 1
    exact Finset.sum_congr (Finset.ext fun a =>
      iff_of_true (@Finset.mem_univ (Car A) (Fintype.ofFinite _) a) (Finset.mem_univ (α := Fin n) a)) fun _ _ => rfl
  let D : Fin n → Fin n → ℝ := fun x y => if A.mul x y ≠ B.mul x y then 1 else 0
  have key : ∀ x y : Fin n, ind (B.mul (σ x) (σ y) ≠ σ (A.mul x y)) = D x y := by
    intro x y
    have : (B.mul (σ x) (σ y) ≠ σ (A.mul x y)) ↔ A.mul x y ≠ B.mul x y := by
      rw [hσ x, hσ y, hσ (A.mul x y)]; exact ne_comm
    by_cases h : A.mul x y ≠ B.mul x y
    · rw [ind_t (this.2 h)]; exact (if_pos h).symm
    · rw [ind_f fun q => h (this.1 q)]; exact (if_neg h).symm
  have e : dl σ = avg (α := Car A) fun x => avg (α := Car A) fun y => D x y := by
    unfold dl; congr 1; funext x; congr 1; funext y; exact key x y
  have e2 : (fun x : Car A => avg (α := Car A) fun y => D x y) = fun x : Fin n => (∑ y : Fin n, D x y) / n := by
    funext x; exact av (D x)
  rw [e, e2, av, ← Finset.sum_div, div_div, ← pow_two]
  congr 1
  unfold dist
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast; rfl

/-- `A` is one of the six groups. -/
def Six (A : Group (Fin 64)) : Prop := ∃ j : Fin 6, Nonempty (K j ≃* Car A)

/-- **The six are isolated**: a group of order 64 with a table that differs from a table of one of the six in at most a quarter of the
places is itself one of the six. -/
theorem six_isolated {A B : Group (Fin 64)} (hA : Six A) (h : 4 * dist A B ≤ 64 ^ 2) : Six B := by
  obtain ⟨k, ⟨f⟩⟩ := hA
  let ι : Car A ≃ Car B := Equiv.refl (Fin 64)
  let σ : K k ≃ Car B := f.toEquiv.trans ι
  by_cases hn : Nonempty (K k ≃* Car B)
  · exact ⟨k, hn⟩
  have d1 : dl σ = dl ι := by
    unfold dl
    rw [← avg_equiv f.toEquiv]
    congr 1; funext x
    rw [← avg_equiv f.toEquiv]
    congr 1; funext y
    show ind (ι (f x) * ι (f y) ≠ ι (f (x * y))) = ind (ι (f x) * ι (f y) ≠ ι (f x * f y))
    rw [map_mul]
  have d2 := dl_dist A B ι fun _ => rfl
  have d3 : (4 * dist A B : ℝ) ≤ 64 ^ 2 := by exact_mod_cast h
  have hd : dl σ ≤ 1/4 := by rw [d1, d2]; push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
  have card : Nat.card (K k) = 2 ^ 6 := by rw [card_K]; norm_num
  obtain ⟨-, H⟩ := theoremA card σ hd (not_nonempty_iff.1 hn)
  have fin : ∀ (S : Subgroup (K k)) (a h : K k) (m : ℤ), (IsC σ S a h m ∨ ∃ b, IsD σ S a b h m) → Six B := by
    intro S a h m H
    have sm := m_small pow8 H
    have pre : ∃ e i, Pre σ m h e i := by
      rcases H with H | ⟨b, H⟩
      · exact H.pre
      · exact H.pre
    obtain ⟨e, i, P⟩ := pre
    have : ∃ M : ℕ, m = M ∧ (M = 1 ∨ M = 2 ∨ M = 4) := by
      rcases sm with r | r | r
      · exact ⟨1, by rw [r]; rfl, by norm_num⟩
      · exact ⟨2, by rw [r]; rfl, by norm_num⟩
      · exact ⟨4, by rw [r]; rfl, by norm_num⟩
    obtain ⟨M, rfl, hM⟩ := this
    exact closed k σ hM P
  rcases H with ⟨S, a, h, m, H⟩ | ⟨S, a, b, h, m, H⟩
  · exact fin S a h m (Or.inl H)
  · exact fin S a h m (Or.inr ⟨b, H⟩)

theorem six_iso {A B : Group (Fin 64)} (hA : Six A) (h : Iso A B) : Six B := by
  obtain ⟨j, ⟨f⟩⟩ := hA; obtain ⟨g⟩ := h; exact ⟨j, ⟨f.trans g⟩⟩

theorem iso_symm {n : ℕ} {A B : Group (Fin n)} (h : Iso A B) : Iso B A := by obtain ⟨g⟩ := h; exact ⟨g.symm⟩

/-- No chain of quarter-distance steps leaves the six. -/
theorem six_closed {A B : Group (Fin 64)} (hA : Six A)
    (h : Relation.ReflTransGen (fun X Y => Iso X Y ∨ Quarter X Y) A B) : Six B := by
  induction h with
  | refl => exact hA
  | tail _ h ih =>
    rcases h with h | ⟨A', B', h1, h2, h3⟩
    · exact six_iso ih h
    · exact six_iso (six_isolated (six_iso ih h1) h3.le) (iso_symm h2)

/-- The cyclic group of order 64 on `Fin 64`. -/
@[reducible] def cyc : Group (Fin 64) := inferInstanceAs (Group (Multiplicative (ZMod 64)))

theorem cyc_not_six : ¬ Six cyc := by
  rintro ⟨j, ⟨f⟩⟩
  have cm : ∀ x y : Car cyc, x * y = y * x := fun x y => mul_comm (G := Multiplicative (ZMod 64)) x y
  have : (mk 1 (by norm_num) * mk 2 (by norm_num) : K j) = mk 2 (by norm_num) * mk 1 (by norm_num) := by
    apply f.injective; rw [map_mul, map_mul, cm]
  have := congrArg vl this
  rw [vl_mul, vl_mul, vl_mk, vl_mk] at this
  have nc : ∀ j : Fin 6, mu j 1 2 ≠ mu j 2 1 := by decide +kernel
  exact nc j this

/-- **Drápal's conjecture is false**, at order 64. -/
theorem not_drapal : ¬ DrapalConjecture := by
  intro h
  have A : Six (inferInstanceAs (Group (K 0))) := ⟨0, ⟨MulEquiv.refl (K 0)⟩⟩
  exact cyc_not_six (six_closed A (h 6 _ _))

end DQ
