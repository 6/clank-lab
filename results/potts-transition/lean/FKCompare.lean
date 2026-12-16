/- Finite Potts estimates. -/
import Route

namespace Potts.FK

open scoped Classical

variable {α : Type} [DecidableEq α]

/-- Set one edge to the given value. -/
def setBit (key : α) (value : Bool) (a : α → Bool) : α → Bool :=
  fun i => if i = key then value else a i

@[simp] theorem setBit_same (key : α) (value : Bool) (a : α → Bool) :
    setBit key value a key = value := by
  simp [setBit]

@[simp] theorem setBit_other {key i : α} (h : i ≠ key) (value : Bool) (a : α → Bool) :
    setBit key value a i = a i := by
  simp [setBit, h]

/-- Assign each listed edge a Boolean and set every other edge to false. -/
def configs : List α → List (α → Bool)
  | [] => [fun _ => false]
  | key :: keys => [false, true].flatMap fun value =>
      (configs keys).map (setBit key value)

noncomputable def total (keys : List α) (w : (α → Bool) → Nat) : Nat :=
  ((configs keys).map w).sum

theorem mem_configs {keys : List α} {a : α → Bool} :
    a ∈ configs keys ↔ ∀ i, i ∉ keys → a i = false := by
  induction keys generalizing a with
  | nil =>
    simp only [configs, List.mem_singleton, List.not_mem_nil]
    exact ⟨fun h i _ => congrFun h i, fun h => funext fun i => h i (by simp)⟩
  | cons key keys ih =>
    constructor
    · intro ha i hi
      rcases List.mem_flatMap.mp ha with ⟨value, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨b, hb, rfl⟩
      have hk : i ≠ key := fun h => hi (List.mem_cons.mpr (Or.inl h))
      have ht : i ∉ keys := fun h => hi (List.mem_cons.mpr (Or.inr h))
      rw [setBit_other hk]
      exact ih.mp hb i ht
    · intro ha
      apply List.mem_flatMap.mpr
      refine ⟨a key, ?_, List.mem_map.mpr ⟨setBit key false a, ?_, ?_⟩⟩
      · cases a key <;> simp
      · apply ih.mpr
        intro i hi
        by_cases hk : i = key
        · simp [hk]
        · rw [setBit_other hk]
          exact ha i (by simp [hk, hi])
      · funext i
        by_cases hk : i = key
        · simp [hk]
        · simp [hk]

theorem configs_nodup {keys : List α} (h : keys.Nodup) : (configs keys).Nodup := by
  induction keys with
  | nil => simp [configs]
  | cons key keys ih =>
    obtain ⟨fresh, htail⟩ := List.nodup_cons.mp h
    have injectiveOn (value : Bool) (a b : α → Bool)
        (ha : a ∈ configs keys) (hb : b ∈ configs keys)
        (hab : setBit key value a = setBit key value b) : a = b := by
      funext i
      by_cases hk : i = key
      · subst i
        rw [mem_configs.mp ha key fresh, mem_configs.mp hb key fresh]
      · simpa only [setBit_other hk] using congrFun hab i
    have branch (value : Bool) : ((configs keys).map (setBit key value)).Nodup := by
      apply List.pairwise_map.mpr
      refine (ih htail).imp_of_mem ?_
      intro a b ha hb hab he
      exact hab (injectiveOn value a b ha hb he)
    simp only [configs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.nodup_append.mpr
    refine ⟨branch false, branch true, ?_⟩
    intro a ha b hb hab
    obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
    have hbit := congrFun hab key
    simp at hbit

private theorem total_cons (key : α) (keys : List α) (w : (α → Bool) → Nat) :
    total (key :: keys) w =
      total keys (fun a => w (setBit key false a) + w (setBit key true a)) := by
  simp only [total, configs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.sum_append, List.map_map, Function.comp_def]
  induction configs keys with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ac_rfl

-- The two mixed products share the same upper bound.
private theorem add_le_add_of_mul_le_mul {p q r s : Nat}
    (hp : p ≤ r) (hq : q ≤ r) (hprod : p * q ≤ r * s) :
    p + q ≤ r + s := by
  by_cases hr : r = 0
  · omega
  have hp' : p + (r - p) = r := Nat.add_sub_of_le hp
  have hq' : q + (r - q) = r := Nat.add_sub_of_le hq
  have hbalance : r * p + r * q + (r - p) * (r - q) = r * r + p * q := by
    calc
      _ = p * (q + (r - q)) + r * q + (r - p) * (r - q) := by
        rw [hq', Nat.mul_comm r p]
      _ = (p + (r - p)) * (r - q) + r * q + p * q := by
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
      _ = r * r + p * q := by rw [hp', ← Nat.mul_add, Nat.sub_add_cancel hq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
  rw [Nat.mul_add, Nat.mul_add]
  omega

private theorem twoPoint {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : Nat}
    (h₀₀ : a₀ * b₀ ≤ c₀ * d₀) (h₀₁ : a₀ * b₁ ≤ c₀ * d₁)
    (h₁₀ : a₁ * b₀ ≤ c₀ * d₁) (h₁₁ : a₁ * b₁ ≤ c₁ * d₁) :
    (a₀ + a₁) * (b₀ + b₁) ≤ (c₀ + c₁) * (d₀ + d₁) := by
  have hprod : (a₀ * b₁) * (a₁ * b₀) ≤ (c₀ * d₁) * (c₁ * d₀) := calc
    _ = (a₀ * b₀) * (a₁ * b₁) := by ac_rfl
    _ ≤ (c₀ * d₀) * (c₁ * d₁) := Nat.mul_le_mul h₀₀ h₁₁
    _ = _ := by ac_rfl
  have hmix := add_le_add_of_mul_le_mul h₀₁ h₁₀ hprod
  simp only [Nat.mul_add, Nat.add_mul]
  omega

private theorem and_setBit (key : α) (x y : Bool) (a b : α → Bool) :
    (fun i => setBit key x a i && setBit key y b i) =
      setBit key (x && y) (fun i => a i && b i) := by
  funext i
  by_cases h : i = key
  · simp [h]
  · simp [h]

private theorem or_setBit (key : α) (x y : Bool) (a b : α → Bool) :
    (fun i => setBit key x a i || setBit key y b i) =
      setBit key (x || y) (fun i => a i || b i) := by
  funext i
  by_cases h : i = key
  · simp [h]
  · simp [h]

/-- The four functions inequality for finite Boolean assignments. -/
theorem four_functions (keys : List α) (f g u v : (α → Bool) → Nat)
    (h : ∀ a b, f a * g b ≤ u (fun i => a i && b i) * v (fun i => a i || b i)) :
    total keys f * total keys g ≤ total keys u * total keys v := by
  induction keys generalizing f g u v with
  | nil =>
    simpa [total, configs] using h (fun _ => false) (fun _ => false)
  | cons key keys ih =>
    simp only [total_cons]
    apply ih
    intro a b
    have step (x y : Bool) :
        f (setBit key x a) * g (setBit key y b) ≤
          u (setBit key (x && y) (fun i => a i && b i)) *
          v (setBit key (x || y) (fun i => a i || b i)) := by
      simpa only [and_setBit, or_setBit] using h (setBit key x a) (setBit key y b)
    exact twoPoint (step false false) (step false true) (step true false) (step true true)

/-- Holley comparison in cross-multiplied form. This also covers zero weights. -/
theorem holley (keys : List α) (lo hi : (α → Bool) → Nat)
    (h : ∀ a b, lo a * hi b ≤ lo (fun i => a i && b i) * hi (fun i => a i || b i))
    (E : (α → Bool) → Prop)
    (hE : ∀ a b, (∀ i, a i = true → b i = true) → E a → E b) :
    total keys (fun a => if E a then lo a else 0) * total keys hi ≤
      total keys lo * total keys (fun a => if E a then hi a else 0) := by
  apply four_functions
  intro a b
  by_cases ha : E a
  · have hj := hE a (fun i => a i || b i) (by intro i hai; simp [hai]) ha
    simpa only [ite_eq_left ha, ite_eq_left hj] using h a b
  · simp [ha]

end Potts.FK
