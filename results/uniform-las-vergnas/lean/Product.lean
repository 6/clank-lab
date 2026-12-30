import Core
namespace LV
local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩
variable {n : Nat} {A : Board n} (w : Weight)

theorem regular (h : Regular A) : Regular (join A w) where
  bound := by
    rintro ⟨u,v⟩
    change A.size u + A.size v ≤ n+n
    exact Nat.add_le_add (h.bound _) (h.bound _)
  inward := by
    rintro ⟨u,v⟩ (x|x) hx <;> simp [join] at * <;>
      have := h.inward _ _ hx <;> omega
  outward := by
    rintro ⟨u,v⟩ (x|x) hx <;> simp [join] at * <;>
      have := h.outward _ _ hx <;> omega
  twice := by
    rintro ⟨u,v⟩ (x|x) (y|y) hxy hx hy <;> simp [join] at *
    · rw [h.twice _ _ _ hxy hx hy]; omega
    · rw [h.outward _ _ hx, h.outward _ _ hy]; omega
    · rw [h.twice _ _ _ hxy hx hy]; omega
  trans := by
    rintro (x|x) (y|y) (z|z) hxy hyz <;> simp [join] at * <;>
      exact h.trans _ _ _ hxy hyz
  swap := by
    rintro ⟨u,v⟩ (x|x) (y|y) hx hy <;> simp [join] at *
    · rw [h.swap _ _ _ hx hy]
    · rw [h.outward _ _ hy]; have := h.inward _ _ hx; omega
    · rw [h.outward _ _ hy]; have := h.inward _ _ hx; omega
    · rw [h.swap _ _ _ hx hy]
  inside := by
    rintro ⟨u,v⟩ hs
    change 0 < A.size u + A.size v at hs
    by_cases hu : 0 < A.size u
    · obtain ⟨x,hx⟩ := h.inside u hu
      exact ⟨.inl x,hx⟩
    · obtain ⟨x,hx⟩ := h.inside v (by omega)
      exact ⟨.inr x,hx⟩
  outside := by
    rintro ⟨u,v⟩ hs
    change A.size u + A.size v < n+n at hs
    by_cases hu : A.size u < n
    · obtain ⟨x,hx⟩ := h.outside u hu
      exact ⟨.inl x,hx⟩
    · obtain ⟨x,hx⟩ := h.outside v (by omega)
      exact ⟨.inr x,hx⟩

theorem gp_cancel (a b c k : Bool) (h : GP a b c) :
    GP (a ^^ k) (b ^^ k) (c ^^ k) := by
  unfold GP at *
  grind

theorem revGP {a b c : Bool} (h : GP a b c) : GP c b a := by
  unfold GP at *
  grind

private theorem rearrange (p q r s t u a b c d : Bool)
    (h : GP (p ^^ q) (r ^^ s) (t ^^ u)) :
    GP (a ^^ p ^^ b ^^ (c ^^ q ^^ d)) (a ^^ r ^^ b ^^ (c ^^ s ^^ d))
       (a ^^ t ^^ b ^^ (c ^^ u ^^ d)) := by
  have H := gp_cancel _ _ _ (a ^^ b ^^ c ^^ d) h
  ac_nf at H ⊢

theorem productGP (h : Flag A) : Grassmann (join A w) := by
  rintro ⟨u,v⟩ (x|x) (y|y) (z|z) (t|t) hxy hyz hzt hx hy hz ht <;>
    simp only [join, pair, Bool.false_eq_true] at *
  · have hxz := h.trans _ _ _ hxy hyz
    have hyt := h.trans _ _ _ hyz hzt
    have hxt := h.trans _ _ _ hxz hzt
    rw [h.twice _ _ _ hxy hx hy, h.twice _ _ _ hzt hz ht, h.twice _ _ _ hxz hx hz,
        h.twice _ _ _ hyt hy ht, h.twice _ _ _ hxt hx ht, h.twice _ _ _ hyz hy hz]
    exact rearrange _ _ _ _ _ _ _ _ _ _ (h.gp u x y z t hxy hyz hzt hx hy hz ht)
  · have hxz := h.trans _ _ _ hxy hyz
    rw [h.twice _ _ _ hxy hx hy, h.twice _ _ _ hxz hx hz, h.twice _ _ _ hyz hy hz,
        h.outward _ _ hx, h.outward _ _ hy, h.outward _ _ hz]
    have H := gp_cancel _ _ _ (w (A.size u+2) (A.size v) ^^ A.f v ^^
      w (A.size u+1) (A.size (A.ins v t)) ^^ A.f (A.ins v t))
      (h.adj u x y z hxy hyz hx hy hz)
    unfold pair one at H
    ac_nf at H ⊢
  · rw [h.outward _ _ hx, h.outward _ _ hy, h.outward _ _ hz, h.outward _ _ ht]
    right; ac_rfl
  · have hyt := h.trans _ _ _ hyz hzt
    rw [h.twice _ _ _ hyz hy hz, h.twice _ _ _ hyt hy ht, h.twice _ _ _ hzt hz ht,
        h.outward _ _ hy, h.outward _ _ hz, h.outward _ _ ht]
    have H := gp_cancel _ _ _ (w (A.size u) (A.size v+2) ^^ A.f u ^^
      w (A.size (A.ins u x)) (A.size v+1) ^^ A.f (A.ins u x))
      (revGP (h.adj v y z t hyz hzt hy hz ht))
    unfold pair one at H
    ac_nf at H ⊢
  · have hxz := h.trans _ _ _ hxy hyz
    have hyt := h.trans _ _ _ hyz hzt
    have hxt := h.trans _ _ _ hxz hzt
    rw [h.twice _ _ _ hxy hx hy, h.twice _ _ _ hzt hz ht, h.twice _ _ _ hxz hx hz,
        h.twice _ _ _ hyt hy ht, h.twice _ _ _ hxt hx ht, h.twice _ _ _ hyz hy hz]
    have H := gp_cancel _ _ _ (w (A.size u) (A.size v+2) ^^ A.f u ^^
      w (A.size u) (A.size v+2) ^^ A.f u)
      (h.gp v x y z t hxy hyz hzt hx hy hz ht)
    unfold pair at H
    ac_nf at H ⊢

theorem productAdj (h : Flag A) : Adjacent (join A w) := by
  rintro ⟨u,v⟩ (x|x) (y|y) (z|z) hxy hyz hx hy hz <;>
    simp only [join, pair, one, Bool.false_eq_true] at *
  · have hxz := h.trans _ _ _ hxy hyz
    rw [h.twice _ _ _ hxy hx hy, h.twice _ _ _ hxz hx hz, h.twice _ _ _ hyz hy hz,
        h.outward _ _ hx, h.outward _ _ hy, h.outward _ _ hz]
    exact rearrange _ _ _ _ _ _ _ _ _ _ (h.adj u x y z hxy hyz hx hy hz)
  · rw [h.outward _ _ hx, h.outward _ _ hy]
    right; ac_rfl
  · rw [h.outward _ _ hy, h.outward _ _ hz]
    left; ac_rfl
  · have hxz := h.trans _ _ _ hxy hyz
    rw [h.twice _ _ _ hxy hx hy, h.twice _ _ _ hxz hx hz, h.twice _ _ _ hyz hy hz,
        h.outward _ _ hx, h.outward _ _ hy, h.outward _ _ hz]
    have H := gp_cancel _ _ _ (w (A.size u) (A.size v+2) ^^ A.f u ^^
      w (A.size u) (A.size v+1) ^^ A.f u) (h.adj v x y z hxy hyz hx hy hz)
    unfold pair one at H
    ac_nf at H ⊢

theorem products (A : Board n) (u : Weight) (h : Flag A) : Flag (join A u) :=
  ⟨regular u h.toRegular, productGP u h, productAdj u h⟩

#print axioms products
end LV
