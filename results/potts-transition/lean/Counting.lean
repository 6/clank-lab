import Union

/- Count adaptive descriptions directly by
   their first letter. The length decreases by at most 41 on a skip. -/
namespace Potts

variable {d q N : Nat} {t : Odds}
abbrev Event (d q : Nat) := State d q → Prop

/-- The terminal predicate records the description's two counts. -/
inductive Search (d q : Nat) (done : Nat → Nat → Event d q → Prop) :
    Nat → Nat → Nat → Event d q → Prop where
  | stop {a b E} : done a b E → Search d q done 0 a b E
  | fork {r a b E} (short skip : List (Event d q)) :
      short.length ≤ 2*d → skip.length ≤ (2*d)^43 →
      (∀ f, E f → ∃ F ∈ short ++ skip, F f) →
      (∀ F ∈ short, Search d q done r (a+1) b F) →
      (∀ F ∈ skip, Search d q done (r-40) a (b+1) F) →
      Search d q done (r+1) a b E

private theorem splitMass {E : Event d q} (X Y : List (Event d q))
    (h : ∀ f, E f → ∃ F ∈ X ++ Y, F f) :
    mass d q t N E ≤ mass d q t N (fun f => ∃ F ∈ X, F f) +
      mass d q t N (fun f => ∃ F ∈ Y, F f) := by
  unfold mass
  induction worlds d q N with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    have he := h f
    simp only [List.mem_append] at he
    split <;> split <;> split <;> grind

private theorem shortSum {X U A Z m d r : Nat} (hd : 0 < d) (hm : m ≤ 2*d)
    (h : 1000^r * (A*(100*(2*d))) * X ≤ m * (999^r * (U*99) * Z)) :
    999 * (1000^(r+1) * A * X) ≤ 990 * (999^(r+1) * U * Z) := by
  have h' := Nat.le_trans h (Nat.mul_le_mul_right _ hm)
  apply Nat.le_of_mul_le_mul_left (c := 100*(2*d)) _ (by omega)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (999*1000) h') _)
  · apply Nat.le_of_eq
    rw [Nat.pow_succ]
    ac_rfl
  · apply Nat.le_of_eq
    rw [Nat.pow_succ]
    rw [show 990 = 10*99 by decide, show 1000 = 100*10 by decide]
    ac_rfl

/- A step uses 990 of the 999 units at a fork.
   The only other children are skips, costing at most 41 letters. -/
def SkipFits (d D : Nat) : Prop :=
  ∀ j : Nat, j ≤ 41 → (999 * 1000^j) * (2*d)^43 ≤ (9 * 999^j) * D

theorem fits_of_price {d D : Nat} (h : 1000 * (2*d)^43 ≤ D)
    (ht : ∀ {j : Nat}, j ≤ 41 → 1000^j ≤ 2*999^j) : SkipFits d D := by
  intro j hj
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 999 (ht hj)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc 999, ← Nat.mul_assoc (9*_), Nat.mul_right_comm 9]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

private theorem skipSum {X U A Z m D d r : Nat} (hm : m ≤ (2*d)^43)
    (hp : 0 < D) (hf : SkipFits d D)
    (h : 1000^(r-40) * (A*D) * X ≤ m * (999^(r-40) * U * Z)) :
    999 * (1000^(r+1) * A * X) ≤ 9 * (999^(r+1) * U * Z) := by
  let j := r+1-(r-40)
  have he : r+1 = r-40+j := by unfold j; omega
  have hj := Nat.le_trans (Nat.mul_le_mul_left _ hm) (hf j (by unfold j; omega))
  apply Nat.le_of_mul_le_mul_left (c := D) _ hp
  rw [he, Nat.pow_add, Nat.pow_add]
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (999*1000^j) h) _)
  · apply Nat.le_of_eq
    ac_rfl
  · rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
    apply Nat.le_of_eq
    ac_rfl

theorem countSearchAt {D M r a b : Nat} {E : Event d q}
    {done : Nat → Nat → Event d q → Prop} (hd : 0 < d)
    (hskip : SkipFits d D)
    (pay : ∀ a b F, done a b F →
      (100*(2*d))^a * D^b * mass d q t N F ≤
        99^a * M)
    (w : Search d q done r a b E) :
    1000^r * ((100*(2*d))^a * D^b) * mass d q t N E ≤
      999^r * 99^a * M := by
  induction w with
  | stop h => simpa using pay _ _ _ h
  | @fork r a b E xs ys hx hy hc _ _ ix iy =>
    have sx := unionBound (t := t) (N := N) xs (fun f => ∃ F ∈ xs, F f) id _ _
      (fun _ _ _ h => h) ix
    have sy := unionBound (t := t) (N := N) ys (fun f => ∃ F ∈ ys, F f) id _ _
      (fun _ _ _ h => h) iy
    simp only [Nat.pow_succ _ a, Nat.mul_right_comm _ (100*(2*d)) (D^b)] at sx
    simp only [Nat.pow_succ _ b, ← Nat.mul_assoc ((100*(2*d))^a) _ D] at sy
    have wx := shortSum hd hx sx
    have hdpos : 0 < D := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
      (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (hskip 0 (by decide)))
    have wy := skipSum hy hdpos hskip sy
    have hz := Nat.mul_le_mul_left (1000^(r+1) * ((100*(2*d))^a * D^b))
      (splitMass (t := t) (N := N) xs ys hc)
    rw [Nat.mul_add] at hz
    omega

theorem countSearch {r a b : Nat} {E : Event d q}
    {done : Nat → Nat → Event d q → Prop} (hd : 0 < d)
    (hskip : 1000 * (2*d)^43 ≤ 2^(d/125000))
    (ht : ∀ {j : Nat}, j ≤ 41 → 1000^j ≤ 2*999^j)
    (pay : ∀ a b F, done a b F →
      (100*(2*d))^a * (2^(d/125000))^b * mass d q t N F ≤
        99^a * mass d q t N (fun _ => True))
    (w : Search d q done r a b E) :
    1000^r * ((100*(2*d))^a * (2^(d/125000))^b) * mass d q t N E ≤
      999^r * 99^a * mass d q t N (fun _ => True) :=
  countSearchAt hd (fits_of_price hskip ht) pay w
end Potts
