import Thermal


namespace Potts
open SliceFinite

private def trialColors : List (Fin 3) := List.finRange 3
private theorem trialColors_eq : trialColors = [0, 1, 2] := by decide

private def trialColor (a : Fin 3) : Nat := if a = 0 then 4 else 1

private noncomputable def trialEnum {α : Type} (keys : List α) : List (α → Fin 3) :=
  assignments trialColors (fun _ => 0) keys

private def trialWeight {α : Type} (keys : List α) (s : α → Fin 3) : Nat :=
  (keys.map fun x => trialColor (s x)).prod

private theorem prod_const {α : Type} (xs : List α) (a : Nat) :
    (xs.map fun _ => a).prod = a ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.pow_succ, Nat.mul_comm]

private theorem prod_mul_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x * g x).prod = (xs.map f).prod * (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private theorem trialWeight_sum {α : Type} {keys : List α} (hk : keys.Nodup) :
    ((trialEnum keys).map (trialWeight keys)).sum = 6 ^ keys.length := by
  have hc : (trialColors.map trialColor).sum = 6 := by decide
  unfold trialEnum trialWeight
  rw [sum_prod_assignments hk, hc, prod_const]

/-- Each pinned site replaces a factor 6 in the total weight by the weight of its color. -/
private theorem trial_pins {α : Type} {keys pins rest : List α}
    (hk : keys.Nodup) (hp : keys.Perm (pins ++ rest))
    (hd : ∀ x ∈ rest, x ∉ pins) (a : Fin 3) :
    6 ^ pins.length * ((trialEnum keys).map fun s =>
      trialWeight keys s * (pins.map fun x => if s x = a then 1 else 0).prod).sum =
      trialColor a ^ pins.length * 6 ^ keys.length := by
  classical
  let f (x : α) (b : Fin 3) := trialColor b * (if x ∈ pins then if b = a then 1 else 0 else 1)
  have hterm (s : α → Fin 3) :
      trialWeight keys s * (pins.map fun x => if s x = a then 1 else 0).prod =
        (keys.map fun x => f x (s x)).prod := by
    unfold trialWeight
    rw [(hp.map (fun x => trialColor (s x))).prod_nat,
      (hp.map (fun x => f x (s x))).prod_nat]
    simp only [List.map_append, List.prod_append]
    have hleft : pins.map (fun x => f x (s x)) =
        pins.map (fun x => trialColor (s x) * (if s x = a then 1 else 0)) := by
      apply List.map_congr_left
      intro x hx
      simp [f, hx]
    have hright : rest.map (fun x => f x (s x)) =
        rest.map (fun x => trialColor (s x)) := by
      apply List.map_congr_left
      intro x hx
      simp [f, hd x hx]
    rw [hleft, hright, prod_mul_map]
    ac_rfl
  have hc : (trialColors.map trialColor).sum = 6 := by decide
  have ha : (trialColors.map fun b => trialColor b * (if b = a then 1 else 0)).sum =
      trialColor a := by
    have cases_a : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases_a with rfl | rfl | rfl <;> decide
  simp only [hterm, trialEnum, sum_prod_assignments hk]
  rw [(hp.map (fun x => (trialColors.map (f x)).sum)).prod_nat, List.map_append,
    List.prod_append]
  have hleft : pins.map (fun x => (trialColors.map (f x)).sum) =
      pins.map (fun _ => trialColor a) := by
    apply List.map_congr_left
    intro x hx
    simpa [f, hx] using ha
  have hright : rest.map (fun x => (trialColors.map (f x)).sum) =
      rest.map (fun _ => 6) := by
    apply List.map_congr_left
    intro x hx
    simpa [f, hd x hx] using hc
  rw [hleft, hright, prod_const, prod_const, hp.length_eq, List.length_append, Nat.pow_add]
  ac_rfl

private theorem trial_site {α : Type} {keys : List α} (hk : keys.Nodup)
    {x : α} (hx : x ∈ keys) :
    3 * ((trialEnum keys).map fun s =>
      trialWeight keys s * (if s x = 0 then 1 else 0)).sum = 2 * 6 ^ keys.length := by
  classical
  have hp := List.perm_cons_erase hx
  have hn := List.nodup_cons.mp (hp.nodup_iff.mp hk)
  have h := trial_pins (pins := [x]) hk hp
    (fun z hz hnz => hn.1 (by simpa [(List.mem_singleton.mp hnz)] using hz)) 0
  simp [trialColor] at h
  omega

private theorem trial_pair_color {α : Type} {keys : List α} (hk : keys.Nodup)
    {x y : α} (hx : x ∈ keys) (hy : y ∈ keys) (hxy : x ≠ y) (a : Fin 3) :
    36 * ((trialEnum keys).map fun s => trialWeight keys s *
      (if s x = a ∧ s y = a then 1 else 0)).sum =
      trialColor a ^ 2 * 6 ^ keys.length := by
  classical
  have hp := List.perm_cons_erase hx
  have hy' := (List.mem_erase_of_ne hxy.symm).mpr hy
  have hp' := hp.trans ((List.perm_cons_erase hy').cons x)
  have hn := List.nodup_cons.mp (hp'.nodup_iff.mp hk)
  have hn' := List.nodup_cons.mp hn.2
  have hrest : ∀ z ∈ (keys.erase x).erase y, z ∉ [x, y] := by
    intro z hz hh
    simp at hh
    rcases hh with rfl | rfl
    · exact hn.1 (List.mem_cons_of_mem _ hz)
    · exact hn'.1 hz
  have h := trial_pins (pins := [x,y]) hk hp' hrest a
  have he (s : α → Fin 3) :
      (if s x = a then 1 else 0) * (if s y = a then 1 else 0) =
        (if s x = a ∧ s y = a then 1 else 0) := by
    by_cases hx : s x = a <;> by_cases hy : s y = a <;> simp [hx, hy]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one,
    List.length_cons, List.length_nil, he] using h

private theorem trial_pair {α : Type} {keys : List α} (hk : keys.Nodup)
    {x y : α} (hx : x ∈ keys) (hy : y ∈ keys) (hxy : x ≠ y) :
    2 * ((trialEnum keys).map fun s =>
      trialWeight keys s * (if s x = s y then 1 else 0)).sum = 6 ^ keys.length := by
  have h0 := trial_pair_color hk hx hy hxy 0
  have h1 := trial_pair_color hk hx hy hxy 1
  have h2 := trial_pair_color hk hx hy hxy 2
  have he (s : α → Fin 3) :
      (if s x = s y then 1 else 0) =
        (if s x = 0 ∧ s y = 0 then 1 else 0) +
        (if s x = 1 ∧ s y = 1 then 1 else 0) +
        (if s x = 2 ∧ s y = 2 then 1 else 0) := by
    have hc (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hc (s x) with h | h | h <;> rcases hc (s y) with k | k | k <;>
      rw [h, k] <;> decide
  simp only [he, Nat.mul_add, sum_add]
  change 36 * _ = 16 * 6 ^ keys.length at h0
  change 36 * _ = 1 * 6 ^ keys.length at h1 h2
  omega


private theorem vectors_mem_of_coords_trial {α : Type} {xs : List α} {d : Nat}
    (x : Fin d → α) (hx : ∀ i, x i ∈ xs) : x ∈ vectors xs d := by
  induction d with
  | zero =>
    have h : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [vectors, h]
  | succ d ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨x 0, hx 0, List.mem_map.mpr ⟨fun i => x i.succ, ih _ (fun i => hx i.succ), ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem wrap_mem_cube_trial {d : Nat} (N : Nat) (x : V d) :
    wrap N x ∈ cube d N := by
  apply vectors_mem_of_coords_trial
  intro i
  let k := (x i + (N : Int)) % ((2 * N + 1 : Nat) : Int)
  have hm : 0 < ((2 * N + 1 : Nat) : Int) := by omega
  have hlo : 0 ≤ k := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have hhi : k < ((2 * N + 1 : Nat) : Int) := Int.emod_lt_of_pos _ hm
  have hcast := Int.toNat_of_nonneg hlo
  exact List.mem_map.mpr ⟨k.toNat, List.mem_range.mpr (by omega),
    by change (k.toNat : Int) - N = k - N; rw [hcast]⟩

private theorem trial_edge_ne {d N : Nat} (hN : 0 < N) {x : V d}
    (hx : x ∈ cube d N) (i : Fin d) : x ≠ wrap N (step x i 1) := by
  intro h
  have hw := congrFun (wrapCube hx) i
  have he := congrFun h i
  simp only [wrap, step, eq_self, ↓reduceIte] at he hw
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    (show (x i + 1 + N) % ((2 * N + 1 : Nat) : Int) =
      (x i + N) % ((2 * N + 1 : Nat) : Int) by omega)
  rw [show x i + 1 + (N : Int) - (x i + N) = 1 by omega,
    Int.emod_eq_of_lt (by decide : (0 : Int) ≤ 1) (by omega)] at hm
  omega

private theorem trial_edges_length (d N : Nat) : (edges d N).length = d * (cube d N).length := by
  simp [edges, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private def trialZeros {α : Type} (keys : List α) (s : α → Fin 3) : Nat :=
  (keys.filter fun x => s x == 0).length

private theorem trialWeight_eq {α : Type} (keys : List α) (s : α → Fin 3) :
    trialWeight keys s = 4 ^ trialZeros keys s := by
  simpa only [trialWeight, trialColor, trialZeros, beq_iff_eq, Nat.one_pow, Nat.mul_one]
    using prod_indicator keys (fun x => s x == 0) 4 1

private theorem trial_boltz {d N : Nat} (t : Odds) (s : V d → Fin 3) :
    boltz t N s = (t.u + t.v) ^ energy N s * t.v ^ ((edges d N).length - energy N s) := by
  unfold boltz spinFactor
  simpa only [energy, beq_iff_eq] using
    prod_indicator (edges d N) (fun e => s e.1 == s (wrap N (step e.1 e.2 1))) (t.u + t.v) t.v

private theorem scaled_count {α β : Type} (xs : List α) (ss : List β)
    (w : β → Nat) (p : β → α → Bool) (k C : Nat)
    (h : ∀ x ∈ xs, k * (ss.map fun s => w s * (if p s x then 1 else 0)).sum = C) :
    k * (ss.map fun s => w s * (xs.filter (p s)).length).sum = xs.length * C := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    have hcount (s : β) : ((x :: xs).filter (p s)).length =
        (if p s x then 1 else 0) + (xs.filter (p s)).length := by
      cases hh : p s x <;> simp [hh, Nat.add_comm]
    simp only [hcount, Nat.mul_add, sum_add, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.add_comm]

/-- Repeat each assignment according to its product-trial weight. -/
private noncomputable def trials {α : Type} (keys : List α) : List (α → Fin 3) :=
  (trialEnum keys).flatMap fun s => List.replicate (trialWeight keys s) s

private theorem trials_sum {α : Type} (keys : List α) (f : (α → Fin 3) → Nat) :
    ((trials keys).map f).sum =
    ((trialEnum keys).map (fun s => trialWeight keys s * f s)).sum := by
  rw [trials, sum_flatMap]
  simp [List.sum_replicate_nat]

private theorem trials_length {α : Type} {keys : List α} (hk : keys.Nodup) :
    (trials keys).length = 6 ^ keys.length := by
  simpa [List.map_const', List.sum_replicate_nat] using
    (trials_sum keys (fun _ => 1)).trans (by simpa using trialWeight_sum hk)

private theorem trials_zeros {α : Type} {keys : List α} (hk : keys.Nodup) :
    3 * ((trials keys).map (trialZeros keys)).sum = 2 * keys.length * (trials keys).length := by
  rw [trials_sum, trials_length hk]
  calc
    _ = keys.length * (2 * 6 ^ keys.length) :=
      scaled_count keys (trialEnum keys) (trialWeight keys) (fun s x => s x == 0)
        3 (2 * 6 ^ keys.length) (fun x hx => by simpa only [beq_iff_eq] using trial_site hk hx)
    _ = _ := by ac_rfl

private theorem trials_energy {d N : Nat} (hN : 0 < N) :
    2 * ((trials (cube d N)).map (energy N)).sum =
      (edges d N).length * (trials (cube d N)).length := by
  rw [trials_sum, trials_length (cubeNodup d N)]
  apply scaled_count (edges d N) (trialEnum (cube d N)) (trialWeight (cube d N))
    (fun s e => s e.1 == s (wrap N (step e.1 e.2 1))) 2 (6 ^ (cube d N).length)
  intro e he
  have hx := (mem_edges e).mp he
  simpa only [beq_iff_eq] using trial_pair (cubeNodup d N) hx
    (wrap_mem_cube_trial N (step e.1 e.2 1)) (trial_edge_ne hN hx e.2)

private theorem prod_pow_map {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    (xs.map fun x => a ^ f x).prod = a ^ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.pow_add]

private theorem sum_sub_count {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) :
    (xs.map fun x => n - f x).sum + (xs.map f).sum = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := Nat.sub_add_cancel (h x (List.mem_cons_self ..))
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega


private theorem trial_pow_four (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [Nat.pow_mul]

/-- The product trial with one-site weights 4, 1 and 1 gives a finite-volume lower bound. -/
theorem trial_lower {d N : Nat} (hN : 0 < N) (t : Odds) :
    let V := (cube d N).length
    let m := d * V
    3^(6*V) * (t.u+t.v)^(3*m) * t.v^(3*m) ≤
      2^(2*V) * (part d 3 t N (by decide))^6 := by
  intro V m
  let keys := cube d N
  let ss := trials keys
  let W := ss.length
  let P := part d 3 t N (by decide)
  let a := t.u + t.v
  let b := t.v
  let f (s : Potts.V d → Fin 3) := boltz t N s * 4 ^ (V - trialZeros keys s)
  let xs := ss.map f
  let E := (ss.map (energy N)).sum
  let D := (ss.map fun s => m - energy N s).sum
  let R := (ss.map fun s => V - trialZeros keys s).sum
  have hk := cubeNodup d N
  have hW : W = 6 ^ V := trials_length hk
  have hWpos : 0 < W := hW ▸ Nat.pow_pos (by decide)
  have hm : (edges d N).length = m := trial_edges_length d N
  have hxs : xs.length = W := List.length_map f
  -- The correction in f cancels the repetition weight and leaves a common factor.
  have hsum : xs.sum = 4 ^ V * P := by
    change ((trials keys).map f).sum = _
    rw [trials_sum]
    have hterm (s : Potts.V d → Fin 3) :
        trialWeight keys s * f s = 4 ^ V * boltz t N s := by
      have hz : trialZeros keys s ≤ V := List.length_filter_le ..
      dsimp only [f]
      rw [trialWeight_eq, Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le hz]
      ac_rfl
    simp only [hterm, sum_mul]
    rfl
  have hE : 6 * E = 3 * (m * W) := by
    have h : 2 * E = m * W := by simpa only [hm] using trials_energy (d := d) hN
    omega
  have hD : 6 * D = 3 * (m * W) := by
    have hle (s : Potts.V d → Fin 3) : energy N s ≤ m :=
      hm ▸ List.length_filter_le ..
    have h : D + E = m * W := sum_sub_count ss (energy N) m (fun s _ => hle s)
    omega
  have hR : 6 * R = 2 * (V * W) := by
    let Z := (ss.map (trialZeros keys)).sum
    have hz : 3 * Z = 2 * (V * W) := by
      simpa only [Nat.mul_assoc] using trials_zeros hk
    have h : R + Z = V * W :=
      sum_sub_count ss (trialZeros keys) V (fun _ _ => List.length_filter_le ..)
    omega
  have hprod : xs.prod = a ^ E * b ^ D * 4 ^ R := by
    have hterm (s : Potts.V d → Fin 3) :
        f s = a ^ energy N s * b ^ (m - energy N s) * 4 ^ (V - trialZeros keys s) := by
      simp only [f, trial_boltz, hm, a, b]
    have hf : xs = ss.map (fun s => a ^ energy N s * b ^ (m - energy N s) *
        4 ^ (V - trialZeros keys s)) := List.map_congr_left (fun s _ => hterm s)
    rw [hf]
    simp only [prod_mul_map, prod_pow_map, E, D, R]
  let G := a ^ (3 * m) * b ^ (3 * m) * 4 ^ (2 * V)
  have hprod6 : xs.prod ^ 6 = G ^ W := by
    rw [hprod]
    simp only [G, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ 6, hE, hD, hR, Nat.mul_assoc]
  -- Raising to the power W lets natMean use the integer-scaled trial averages.
  have hbound : W ^ 6 * G ≤ (4 ^ V * P) ^ 6 := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hWpos)).mp
    calc
      (W ^ 6 * G) ^ W = (W ^ W * xs.prod) ^ 6 := by
        rw [Nat.mul_pow (W ^ 6) G, Nat.mul_pow (W ^ W) xs.prod, hprod6,
          ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 6 W]
      _ ≤ (xs.sum ^ W) ^ 6 := Nat.pow_le_pow_left (by simpa only [hxs] using natMean xs) 6
      _ = ((4 ^ V * P) ^ 6) ^ W := by rw [hsum, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm W 6]
  have hleft : W ^ 6 * G = 2 ^ (10 * V) * (3 ^ (6 * V) * a ^ (3 * m) * b ^ (3 * m)) := by
    have h6 : (6 : Nat) ^ (V * 6) = 2 ^ (6 * V) * 3 ^ (6 * V) := by
      rw [Nat.mul_comm V 6]
      exact Nat.mul_pow 2 3 _
    have h2 : (2 : Nat) ^ (6 * V) * 2 ^ (2 * (2 * V)) = 2 ^ (10 * V) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hW, ← Nat.pow_mul, h6]
    simp only [G, trial_pow_four]
    calc
      _ = (2 ^ (6 * V) * 2 ^ (2 * (2 * V))) *
          (3 ^ (6 * V) * a ^ (3 * m) * b ^ (3 * m)) := by ac_rfl
      _ = _ := by rw [h2]
  have hright : (4 ^ V * P) ^ 6 = 2 ^ (10 * V) * (2 ^ (2 * V) * P ^ 6) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, trial_pow_four,
      ← Nat.mul_assoc (2 ^ (10 * V)), ← Nat.pow_add]
    rw [show 2 * (V * 6) = 10 * V + 2 * V by omega]
  rw [hleft, hright] at hbound
  exact Nat.le_of_mul_le_mul_left hbound (Nat.pow_pos (by decide))

#print axioms trial_lower

end Potts
