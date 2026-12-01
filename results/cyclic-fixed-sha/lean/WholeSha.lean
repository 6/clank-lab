/-! Counting lemmas for the whole primary Tate–Shafarevich group (the paper's
Section 6, Theorem 9 and Corollary 10). Core Lean only; Theorem 9 itself is
not formalized.

* `pow_p_step`: if `x = 1 + p^i a` with `i ≥ 1` and `p = 2m + 1` odd, then
  `x^p - 1 = p^(i+1) a u` with `u ≡ 1 (mod p)`. Iterated, this gives
  `v_p(q^(p^j) - 1) = v_p(q - 1) + j`. That is the count of `p^(v-1)` places
  over `q` in the `n`-th cyclotomic layer. The paper applies the same binomial
  computation to matrices; that case is not formalized here.
* `pow_p_iter`: the iterated form.
* `multiplicity_dvd` and `multiplicity_realized`: the two directions of
  Corollary 10. They show that the multiplicities of `Z/p^a` that occur as sums
  of local contributions `2 p^(v-1)` with `v ≥ a` are exactly the multiples of
  `2 p^(a-1)`. -/

namespace WholeSha

/-- `geom x n = 1 + x + ... + x^(n-1)`. -/
def geom (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => x ^ n + geom x n

/-- `tri n = n (n - 1) / 2`. -/
def tri : Nat → Int
  | 0 => 0
  | n + 1 => tri n + n

theorem pow_sub_one_eq (x : Int) (n : Nat) : x ^ n - 1 = (x - 1) * geom x n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, Int.pow_succ]
    have : x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) := by grind
    rw [this, ih]; grind

/-- `x^n ≡ 1 + n (x - 1) (mod (x - 1)^2)`. -/
theorem pow_mod_sq (x : Int) (n : Nat) :
    (x - 1) ^ 2 ∣ x ^ n - 1 - n * (x - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * x + n, ?_⟩
    have e : x ^ (n + 1) - 1 - ((n + 1 : Nat) : Int) * (x - 1)
        = (x ^ n - 1 - n * (x - 1)) * x + n * (x - 1) ^ 2 := by
      simp only [Int.pow_succ]; push_cast; grind
    rw [e, hc]; grind

/-- `geom x n ≡ n + tri n (x - 1) (mod (x - 1)^2)`. -/
theorem geom_mod_sq (x : Int) (n : Nat) :
    (x - 1) ^ 2 ∣ geom x n - n - tri n * (x - 1) := by
  induction n with
  | zero => simp [geom, tri]
  | succ n ih =>
    have h := Int.dvd_add ih (pow_mod_sq x n)
    have e : geom x (n + 1) - ((n + 1 : Nat) : Int) - tri (n + 1) * (x - 1)
        = (geom x n - n - tri n * (x - 1)) + (x ^ n - 1 - n * (x - 1)) := by
      simp only [geom, tri]; push_cast; grind
    rw [e]; exact h

theorem tri_odd (m : Nat) : tri (2 * m + 1) = (2 * m + 1 : Int) * m := by
  have : ∀ n : Nat, 2 * tri n = (n : Int) * (n - 1) := by
    intro n
    induction n with
    | zero => simp [tri]
    | succ n ih => simp only [tri]; push_cast; grind
  have h := this (2 * m + 1)
  push_cast at h
  grind

/-- The lifting step. If `x - 1 = p^i a` with `i ≥ 1` and `p = 2m + 1`, then
`x^p - 1 = p^(i+1) a u` with `p ∣ u - 1`. -/
theorem pow_p_step (m i : Nat) (hi : 1 ≤ i) (x a : Int)
    (hx : x - 1 = (2 * m + 1 : Int) ^ i * a) :
    ∃ u : Int, x ^ (2 * m + 1) - 1 = (2 * m + 1 : Int) ^ (i + 1) * a * u ∧
      (2 * m + 1 : Int) ∣ u - 1 := by
  obtain ⟨r, hr⟩ := geom_mod_sq x (2 * m + 1)
  rw [tri_odd] at hr
  have hp : (2 * m + 1 : Int) ^ i = (2 * m + 1) * (2 * m + 1) ^ (i - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Int.pow_succ]; grind
  -- `geom = p (1 + (x - 1) m + p^(2i-1) a^2 r)`.
  let u : Int := 1 + (x - 1) * m + (2 * m + 1) ^ (i - 1) * (x - 1) * a * r
  refine ⟨u, ?_, ?_⟩
  · rw [pow_sub_one_eq]
    have hg : geom x (2 * m + 1) = (2 * m + 1 : Int) * u := by
      have e2 : (x - 1) ^ 2 = (x - 1) * ((2 * m + 1 : Int) ^ i * a) := by
        rw [Int.pow_succ, Int.pow_one, hx]
      have : geom x (2 * m + 1) = (2 * m + 1 : Int) + (2 * m + 1) * m * (x - 1)
          + (x - 1) ^ 2 * r := by
        push_cast at hr; grind
      rw [this, e2, hp]; simp only [u]; grind
    rw [hg, hx, Int.pow_succ]; grind
  · refine ⟨m * (2 * m + 1) ^ (i - 1) * a + (2 * m + 1) ^ (i - 1) * (2 * m + 1) ^ (i - 1) * a * a * r, ?_⟩
    simp only [u]; rw [hx, hp]; grind

/-- Iterated: if `x - 1 = p^v a` with `v ≥ 1`, `p = 2m + 1`, then for every `j`
`x^(p^j) - 1 = p^(v+j) a u` with `p ∣ u - 1`. When `p` is prime and `p ∤ a`,
this says `v_p(x^(p^j) - 1) = v + j`. -/
theorem pow_p_iter (m v : Nat) (hv : 1 ≤ v) (x a : Int)
    (hx : x - 1 = (2 * m + 1 : Int) ^ v * a) (j : Nat) :
    ∃ u : Int, x ^ ((2 * m + 1) ^ j) - 1 = (2 * m + 1 : Int) ^ (v + j) * a * u ∧
      (2 * m + 1 : Int) ∣ u - 1 := by
  induction j with
  | zero => exact ⟨1, by rw [Nat.pow_zero, Int.pow_one, hx]; simp, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, hu1⟩ := ih
    obtain ⟨w, hw, hw1⟩ := pow_p_step m (v + j) (by omega) (x ^ ((2 * m + 1) ^ j)) (a * u)
      (by rw [hu, Int.mul_assoc])
    refine ⟨u * w, ?_, ?_⟩
    · rw [Nat.pow_succ, Int.pow_mul, hw]; grind
    · obtain ⟨c, hc⟩ := hu1
      obtain ⟨d, hd⟩ := hw1
      exact ⟨c * w + d, by grind⟩

/-- A local contribution: a tame prime with `v = v_p(q - 1)` and inertia
exponent `k ≤ v` contributes `2 p^(v-1)` copies of `Z/p^k`. -/
def contribution (p v : Nat) : Nat := 2 * p ^ (v - 1)

/-- Corollary 10, "only if": a sum of contributions with every `v ≥ a ≥ 1` is a
multiple of `2 p^(a-1)`. -/
theorem multiplicity_dvd (p a : Nat) (vs : List Nat) (h : ∀ v ∈ vs, a ≤ v) :
    2 * p ^ (a - 1) ∣ (vs.map (contribution p)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.dvd_add ?_ (ih (fun w hw => h w (List.mem_cons_of_mem v hw)))
    have hv : a ≤ v := h v (List.mem_cons_self ..)
    refine Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (by omega))

/-- Corollary 10, "if": `c · 2 p^(a-1)` is the sum of `c` contributions with
`v = a`. -/
theorem multiplicity_realized (p a c : Nat) :
    ((List.replicate c a).map (contribution p)).sum = c * (2 * p ^ (a - 1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, contribution]
    grind

#print axioms WholeSha.pow_p_step
#print axioms WholeSha.pow_p_iter
#print axioms WholeSha.multiplicity_dvd
#print axioms WholeSha.multiplicity_realized

end WholeSha
