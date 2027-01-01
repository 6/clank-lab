import DQ.Twist

/-! The data of a construction as a map to `{0,1} × ℤ`, common to the cyclic and the dihedral case. -/
namespace DQ
universe u

/-- `x ∈ b^(e x) a^(i x) S`, and `σ` carries the twisted product to the product of `T`. -/
structure Pre {G T : Type*} [Group G] [Group T] (σ : G → T) (m : ℤ) (h : G) (e : G → ℕ) (i : G → ℤ) : Prop where
  m1 : 1 ≤ m
  e2 : ∀ x, e x < 2
  iW : ∀ x, W m (i x)
  em : ∀ x y, e (x * y) = (e x + e y) % 2
  im : ∀ x y, 2 * m ∣ i (x * y) - (if e y = 1 then i y - i x else i x + i y)
  top : ∃ x, e x = 0 ∧ i x = 1
  h1 : h ≠ 1
  eh : e h = 0
  ih : i h = 0
  hc : ∀ x, e x = 0 → h * x = x * h
  hi : ∀ x, e x = 1 → h * x * h = x
  tw : ∀ x y, σ x * σ y = σ (x * y * h ^ sg m (if e y = 1 then i y - i x else i x + i y))

theorem W_unique {m i j : ℤ} (hi : W m i) (hj : W m j) (h : 2 * m ∣ i - j) : i = j := by
  obtain ⟨c, hc⟩ := h
  have a := hi.1; have b := hi.2; have a' := hj.1; have b' := hj.2
  have : c = 0 := by
    have h1 : c < 1 := by by_contra k; push Not at k; nlinarith
    have h2 : -1 < c := by by_contra k; push Not at k; nlinarith
    omega
  rw [this] at hc; linarith

section
variable {G T : Type u} [Group G] [Finite G] [Group T] {σ : G → T} {S : Subgroup G} {a h : G} {m : ℤ}

theorem IsC.pre (H : IsC σ S a h m) : ∃ e i, Pre σ m h e i := by
  haveI := H.nor
  have ex : ∀ x, ∃ i, W m i ∧ ∃ s ∈ S, x = a ^ i * s := by
    intro x
    obtain ⟨k, s, hs, rfl⟩ := H.cov x
    obtain ⟨i, q, hi, rfl⟩ := W_red H.m1 k
    exact ⟨i, hi, _, S.mul_mem ((H.ak (2 * m * q)).2 ⟨q, rfl⟩) hs, by rw [zpow_add, mul_assoc]⟩
  choose i iW s sS e using ex
  have uq : ∀ x j, ∀ t ∈ S, x = a ^ j * t → 2 * m ∣ i x - j := by
    intro x j t ht hx
    rw [← H.ak]
    have : a ^ (i x - j) = t * (s x)⁻¹ := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hx, eq_mul_inv_iff_mul_eq]; exact (e x).symm
    rw [this]; exact S.mul_mem ht (S.inv_mem (sS x))
  have w0 : W m 0 := ⟨by linarith [H.m1], by linarith [H.m1]⟩
  have w1 : W m 1 := ⟨by linarith [H.m1], H.m1⟩
  refine ⟨fun _ => 0, i, H.m1, fun _ => by norm_num, iW, fun _ _ => rfl, ?_, ⟨a, rfl, ?_⟩, H.h1, rfl, ?_, fun x _ => H.hc x,
    fun x h => by simp at h, ?_⟩
  · intro x y
    obtain ⟨m1, e1⟩ := split_mul (a := a) H.nor (i x) (i y) (sS x) (sS y)
    rw [if_neg (by norm_num)]
    exact uq _ _ _ m1 (by rw [← e1, ← e x, ← e y])
  · exact W_unique (iW a) w1 (uq a 1 1 S.one_mem (by simp))
  · exact W_unique (iW h) w0 (uq h 0 h H.hS (by simp))
  · intro x y
    have := H.tw (i x) (i y) (iW x) (iW y) (s x) (sS x) (s y) (sS y)
    rw [← e x, ← e y] at this
    rw [if_neg (by norm_num)]; exact this

theorem IsD.pre {b : G} (H : IsD σ S a b h m) : ∃ e i, Pre σ m h e i := by
  haveI := H.nor
  have red : ∀ k : ℤ, ∀ s ∈ S, ∃ i, W m i ∧ ∃ s' ∈ S, a ^ k * s = a ^ i * s' := by
    intro k s hs
    obtain ⟨i, q, hi, rfl⟩ := W_red H.m1 k
    exact ⟨i, hi, _, S.mul_mem ((H.ak (2 * m * q)).2 ⟨q, rfl⟩) hs, by rw [zpow_add, mul_assoc]⟩
  have ex : ∀ x, ∃ e, e < 2 ∧ ∃ i, W m i ∧ ∃ s ∈ S, x = b ^ e * (a ^ i * s) := by
    intro x
    obtain ⟨k, s, hs, h⟩ := H.cov x
    obtain ⟨i, hi, s', hs', e⟩ := red k s hs
    rw [e] at h
    rcases h with h | h
    · exact ⟨0, by norm_num, i, hi, s', hs', by rw [pow_zero, one_mul]; exact h⟩
    · exact ⟨1, by norm_num, i, hi, s', hs', by rw [pow_one]; exact h⟩
  choose e e2 i iW s sS ee using ex
  -- in the quotient
  let q : G → G ⧸ S := fun x => (x : G ⧸ S)
  have q1 : ∀ x, x ∈ S ↔ q x = 1 := fun x => (QuotientGroup.eq_one_iff x).symm
  have qm : ∀ x y, q (x * y) = q x * q y := fun _ _ => rfl
  have qz : ∀ x (k : ℤ), q (x ^ k) = q x ^ k := fun _ _ => rfl
  have qi : ∀ x, q x⁻¹ = (q x)⁻¹ := fun _ => rfl
  have bb : q b * q b = 1 := by rw [← qm]; exact (q1 _).1 H.bb
  have bi : (q b)⁻¹ = q b := inv_eq_of_mul_eq_one_left bb
  have ba : q b * q a * (q b)⁻¹ = (q a)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← qi, ← qm, ← qm, ← qm]; exact (q1 _).1 H.ba
  have ab : ∀ k : ℤ, q a ^ k * q b = q b * q a ^ (-k) := by
    intro k
    have := conj_zpow (a := q b) (b := q a) (i := -k)
    rw [ba, inv_zpow, zpow_neg, inv_inv] at this
    rw [this, zpow_neg, inv_mul_cancel_right]
  have qe : ∀ x, q x = q b ^ e x * q a ^ i x := by
    intro x; conv_lhs => rw [ee x]
    show q b ^ e x * (q a ^ i x * q (s x)) = _
    rw [(q1 _).1 (sS x), mul_one]
  have ak : ∀ k : ℤ, q a ^ k = 1 ↔ 2 * m ∣ k := by intro k; rw [← qz, ← q1, H.ak]
  have bk : ∀ k : ℤ, q b * q a ^ k ≠ 1 := by intro k; rw [← qz, ← qm, Ne, ← q1]; exact H.bk k
  have uq : ∀ x f j, f < 2 → q x = q b ^ f * q a ^ j → e x = f ∧ 2 * m ∣ i x - j := by
    intro x f j hf hx
    rw [qe x] at hx
    have he := e2 x
    have two : ∀ n, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
    rcases two _ he with h | h <;> rcases two _ hf with h' | h' <;> rw [h, h'] at hx <;> simp only [pow_zero, pow_one, one_mul] at hx
    · refine ⟨by rw [h, h'], ?_⟩
      rw [← ak, zpow_sub, hx, mul_inv_cancel]
    · exfalso; apply bk (j - i x); rw [zpow_sub, ← mul_assoc, ← hx, mul_inv_cancel]
    · exfalso; apply bk (i x - j); rw [zpow_sub, ← mul_assoc, hx, mul_inv_cancel]
    · refine ⟨by rw [h, h'], ?_⟩
      rw [← ak, zpow_sub, mul_left_cancel hx, mul_inv_cancel]
  have w0 : W m 0 := ⟨by linarith [H.m1], by linarith [H.m1]⟩
  have w1 : W m 1 := ⟨by linarith [H.m1], H.m1⟩
  have key : ∀ x y, e (x * y) = (e x + e y) % 2 ∧ 2 * m ∣ i (x * y) - (if e y = 1 then i y - i x else i x + i y) := by
    intro x y
    refine uq _ _ _ (Nat.mod_lt _ (by norm_num)) ?_
    rw [qm, qe x, qe y]
    have two : ∀ n, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
    rcases two _ (e2 y) with h' | h' <;> rw [h']
    · rw [if_neg (by norm_num), add_zero, Nat.mod_eq_of_lt (e2 x), pow_zero, one_mul, mul_assoc, zpow_add]
    · rw [if_pos rfl, pow_one, mul_assoc, ← mul_assoc (q a ^ i x), ab, mul_assoc (q b), ← zpow_add, ← mul_assoc,
        ← sub_eq_neg_add]; congr 1
      rcases two _ (e2 x) with h | h <;> rw [h]
      · simp
      · rw [pow_one, bb]; simp
  have ea := uq a 0 1 (by norm_num) (by simp)
  have eh := uq h 0 0 (by norm_num) (by rw [pow_zero, one_mul, zpow_zero]; exact (q1 h).1 H.hS)
  refine ⟨e, i, H.m1, e2, iW, fun x y => (key x y).1, fun x y => (key x y).2, ⟨a, ea.1, W_unique (iW a) w1 ea.2⟩, H.h1, eh.1,
    W_unique (iW h) w0 eh.2, ?_, ?_, ?_⟩
  · intro x hx
    have := ee x
    rw [hx, pow_zero, one_mul] at this
    rw [this]; exact ((Commute.zpow_right H.ha (i x)).mul_right (H.hs _ (sS x))).eq
  · intro x hx
    have := ee x
    rw [hx, pow_one] at this
    have c : h * (a ^ i x * s x) = a ^ i x * s x * h := ((Commute.zpow_right H.ha (i x)).mul_right (H.hs _ (sS x))).eq
    generalize a ^ i x * s x = y at this c
    calc h * x * h = b * (b⁻¹ * h * b) * (y * h) := by rw [this]; group
      _ = x := by rw [H.hb, ← c, this]; group
  · intro x y
    have two : ∀ n, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
    have ex := ee x
    have ey := ee y
    rcases two _ (e2 x) with h | h <;> rcases two _ (e2 y) with h' | h' <;> rw [h] at ex <;> rw [h'] at ey ⊢ <;>
      simp only [pow_zero, pow_one, one_mul] at ex ey
    · have := H.t00 _ _ (iW x) (iW y) _ (sS x) _ (sS y)
      rw [← ex, ← ey] at this; rw [if_neg (by norm_num)]; exact this
    · have := H.t01 _ _ (iW x) (iW y) _ (sS x) _ (sS y)
      rw [← ex, ← ey] at this; rw [if_pos rfl]; exact this
    · have := H.t10 _ _ (iW x) (iW y) _ (sS x) _ (sS y)
      rw [← ex, ← ey] at this; rw [if_neg (by norm_num)]; exact this
    · have := H.t11 _ _ (iW x) (iW y) _ (sS x) _ (sS y)
      rw [← ex, ← ey] at this; rw [if_pos rfl]; exact this

end

/-- If `x^8 = 1` throughout then `m` is 1, 2 or 4. -/
theorem m_small {G T : Type*} [Group G] [Group T] {σ : G → T} {S : Subgroup G} {a h : G} {m : ℤ} (ex : ∀ x : G, x ^ 8 = 1)
    (H : IsC σ S a h m ∨ ∃ b, IsD σ S a b h m) : m = 1 ∨ m = 2 ∨ m = 4 := by
  have : 1 ≤ m ∧ 2 * m ∣ 8 := by
    have e8 : a ^ (8:ℤ) ∈ S := by
      have := ex a; rw [← zpow_natCast] at this
      rw [show a ^ (8:ℤ) = 1 from this]; exact S.one_mem
    rcases H with H | ⟨b, H⟩
    · exact ⟨H.m1, (H.ak 8).1 e8⟩
    · exact ⟨H.m1, (H.ak 8).1 e8⟩
  obtain ⟨h1, h2⟩ := this
  have := Int.le_of_dvd (by norm_num) h2
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · subst r; norm_num at h2
  · exact Or.inr (Or.inr r)

end DQ
