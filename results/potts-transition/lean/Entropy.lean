import Thermal


namespace Potts
open SliceFinite

private theorem assignments_length {α β : Type} (values : List β) (base : α → β)
    (keys : List α) : (assignments values base keys).length = values.length ^ keys.length := by
  induction keys with
  | nil => simp [assignments]
  | cons key keys ih =>
    simp only [assignments, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate_nat, List.length_cons, Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem ensemble_length {d q N : Nat} (hq : 0 < q) :
    (ensemble d q N hq).length = q ^ (cube d N).length := by
  simp only [ensemble, assignments_length, List.length_finRange]

private theorem edges_length (d N : Nat) : (edges d N).length = d * (cube d N).length := by
  simp only [edges, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate_nat, Nat.mul_comm]

theorem energy_le {d q N : Nat} (s : V d → Fin q) :
    energy N s ≤ d * (cube d N).length := by
  rw [← edges_length]
  exact List.length_filter_le _ _

theorem boltz_eq {d q N : Nat} (t : Odds) (s : V d → Fin q) :
    boltz t N s = (t.u + t.v) ^ energy N s *
      t.v ^ (d * (cube d N).length - energy N s) := by
  unfold boltz
  change ((edges d N).map fun e =>
    if s e.1 = s (wrap N (step e.1 e.2 1)) then t.u + t.v else t.v).prod = _
  simpa only [beq_iff_eq, energy, edges_length] using
    (prod_indicator (edges d N) (fun e => s e.1 == s (wrap N (step e.1 e.2 1)))
      (t.u + t.v) t.v)

private theorem le_sum_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons, List.sum_cons] at *
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- A constant spin contributes one factor of `t.u + t.v` for every outgoing bond. -/
theorem constant_lower {d q N : Nat} (hq : 0 < q) (t : Odds) :
    (t.u + t.v) ^ (d * (cube d N).length) ≤ part d q t N hq := by
  let color : Fin q := ⟨0, hq⟩
  let s : V d → Fin q := fun _ => color
  have hs : s ∈ ensemble d q N hq := (mem_spins color).2 (fun _ _ => rfl)
  have hw : boltz t N s = (t.u + t.v) ^ (d * (cube d N).length) := by
    have hf : spinFactor t N s = fun _ => t.u + t.v := by
      funext e
      simp only [spinFactor, s, ↓reduceIte]
    simp only [boltz, hf, List.map_const', List.prod_replicate_nat, edges_length]
  rw [← hw]
  exact le_sum_of_mem (List.mem_map_of_mem hs)

private theorem sum_replicated {α : Type} (xs : List α) (weight val : α → Nat)
    (f : Nat → Nat) :
    ((xs.flatMap fun x => List.replicate (weight x) (val x)).map f).sum =
      (xs.map fun x => weight x * f (val x)).sum := by
  rw [sum_flatMap]
  simp only [List.map_replicate, List.sum_replicate_nat]

private theorem complement_prod (A v m : Nat) (es : List Nat)
    (hle : ∀ e ∈ es, e ≤ m) :
    es.sum ≤ m * es.length ∧
      (es.map fun e => A ^ (m - e) * v ^ e).prod =
        A ^ (m * es.length - es.sum) * v ^ es.sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hle e (by simp)
    have ⟨hs, hp⟩ := ih (fun x hx => hle x (List.mem_cons_of_mem e hx))
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons, hp]
    have hsplit : m * (es.length + 1) - (e + es.sum) =
        (m - e) + (m * es.length - es.sum) := by
      rw [Nat.mul_succ]
      omega
    constructor
    · rw [Nat.mul_succ]
      omega
    · rw [hsplit, Nat.pow_add, Nat.pow_add]
      ac_rfl

private theorem transfer_exponent {A v i j k l : Nat} (hv : v ≤ A)
    (hik : i ≤ k) (hs : i + j = k + l) :
    A ^ i * v ^ j ≤ A ^ k * v ^ l := by
  have hj : j = (k - i) + l := by omega
  calc
    A ^ i * v ^ j = (A ^ i * v ^ l) * v ^ (k - i) := by
      rw [hj, Nat.pow_add]
      ac_rfl
    _ ≤ (A ^ i * v ^ l) * A ^ (k - i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = A ^ k * v ^ l := by
      calc
        _ = A ^ (i + (k - i)) * v ^ l := by rw [Nat.pow_add]; ac_rfl
        _ = _ := by rw [Nat.add_sub_of_le hik]

/-- The partition function is bounded by the number of spin assignments and the
Boltzmann-weighted upper bound on the fraction of agreeing bonds. -/
theorem entropy_upper {d q N a b : Nat} (hq : 0 < q) (t : Odds) (hb : 0 < b)
    (ha : a ≤ b)
    (he : b * thermal d q t N hq ≤ a * (d * (cube d N).length) * part d q t N hq) :
    let V := (cube d N).length
    let m := d * V
    (part d q t N hq) ^ b ≤
      q ^ (b * V) * (t.u + t.v) ^ (a * m) * t.v ^ ((b - a) * m) := by
  dsimp only
  let volume := (cube d N).length
  let m := d * volume
  let P := part d q t N hq
  let T := thermal d q t N hq
  let A := t.u + t.v
  let spins := ensemble d q N hq
  -- Each spin contributes its energy with multiplicity equal to its Boltzmann weight.
  let es := spins.flatMap fun s => List.replicate (boltz t N s) (energy N s)
  let xs := es.map fun e => A ^ (m - e) * t.v ^ e
  change P ^ b ≤ q ^ (b * volume) * A ^ (a * m) * t.v ^ ((b - a) * m)
  change b * T ≤ a * m * P at he
  have hA : 0 < A := Nat.lt_of_lt_of_le t.hv (Nat.le_add_left _ _)
  by_cases hzero : P = 0
  · rw [hzero, Nat.zero_pow hb]
    exact Nat.zero_le _
  have hP : 0 < P := Nat.pos_of_ne_zero hzero
  have hlen : es.length = P := by
    simp only [es, List.length_flatMap, List.length_replicate, spins, P, part]
  have henergy : es.sum = T := by
    calc
      es.sum = (es.map id).sum := by simp only [List.map_id_fun, id_eq]
      _ = T := sum_replicated spins (boltz t N) (energy N) id
  have hbound : ∀ e ∈ es, e ≤ m := by
    intro e he'
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp he'
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    exact energy_le s
  have hsum : xs.sum = q ^ volume * (A ^ m * t.v ^ m) := by
    change (es.map fun e => A ^ (m - e) * t.v ^ e).sum = _
    rw [sum_replicated]
    have hterm (s : V d → Fin q) :
        boltz t N s * (A ^ (m - energy N s) * t.v ^ energy N s) = A ^ m * t.v ^ m := by
      rw [boltz_eq]
      change (A ^ energy N s * t.v ^ (m - energy N s)) *
        (A ^ (m - energy N s) * t.v ^ energy N s) = _
      calc
        _ = A ^ (energy N s + (m - energy N s)) *
            t.v ^ (energy N s + (m - energy N s)) := by
          simp only [Nat.pow_add]
          ac_rfl
        _ = _ := by rw [Nat.add_sub_of_le (energy_le s)]
    simp only [hterm, List.map_const', List.sum_replicate_nat, spins, ensemble_length, volume]
  have ⟨hT, hprod⟩ := complement_prod A t.v m es hbound
  rw [hlen, henergy] at hT hprod
  have hxlen : xs.length = P := by simpa only [xs, List.length_map] using hlen
  have hmean := natMean xs
  rw [hxlen, hsum] at hmean
  change P ^ P * (es.map fun e => A ^ (m - e) * t.v ^ e).prod ≤ _ at hmean
  rw [hprod] at hmean
  have hfactor :
      (q ^ volume * (A ^ m * t.v ^ m)) ^ P =
        (A ^ (m * P - T) * t.v ^ T) * (q ^ (volume * P) * (A ^ T * t.v ^ (m * P - T))) := by
    simp only [Nat.mul_pow, ← Nat.pow_mul]
    calc
      _ = q ^ (volume * P) * (A ^ (m * P - T + T) * t.v ^ (m * P - T + T)) := by
        rw [Nat.sub_add_cancel hT]
      _ = _ := by simp only [Nat.pow_add]; ac_rfl
  rw [hfactor, Nat.mul_comm (P ^ P)] at hmean
  have hcancel : P ^ P ≤ q ^ (volume * P) * (A ^ T * t.v ^ (m * P - T)) :=
    Nat.le_of_mul_le_mul_left hmean (Nat.mul_pos (Nat.pow_pos hA) (Nat.pow_pos t.hv))
  have htotal : b * T + b * (m * P - T) = a * m * P + (b - a) * m * P := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hT, ← Nat.add_mul, ← Nat.add_mul,
      Nat.add_sub_of_le ha]
    exact (Nat.mul_assoc b m P).symm
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hP)).mp
  calc
    (P ^ b) ^ P = (P ^ P) ^ b := by
      simp only [← Nat.pow_mul, Nat.mul_comm b P]
    _ ≤ (q ^ (volume * P) * (A ^ T * t.v ^ (m * P - T))) ^ b :=
      Nat.pow_le_pow_left hcancel b
    _ = q ^ (b * volume * P) * (A ^ (b * T) * t.v ^ (b * (m * P - T))) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ q ^ (b * volume * P) * (A ^ (a * m * P) * t.v ^ ((b - a) * m * P)) :=
      Nat.mul_le_mul_left _ (transfer_exponent (Nat.le_add_left _ _) he htotal)
    _ = (q ^ (b * volume) * A ^ (a * m) * t.v ^ ((b - a) * m)) ^ P := by
      simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

end Potts
