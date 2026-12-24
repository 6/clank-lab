/-
  HypercubeGonality.lean
  Complete, dependency-free Lean 4 proof of the van Dobben de Bruyn–Gijswijt
  Hypercube Divisorial Gonality Conjecture (arXiv:1407.7055, Alco 2020):

    For every n ≥ 1, the divisorial gonality of the n-dimensional hypercube Q_n
    is exactly 2^(n - 1).

  Proof outline:
  1. Upper bound (≤ 2^(n-1)): place 1 chip on every even-weight vertex of Q_n.
  2. Edge isoperimetric inequality (Lemma 2): for every S ⊆ V(Q_n),
       |∂S| ≥ min(2|S|, 2^(n-1), 2(2^n - |S|)),
     proved by elementary linear integer induction on n.
     Corollary: if |∂S| < 2^(n-1), then 4|S| < 2^n or 4|S| > 3 * 2^n.
  3. Weighted burning closure (Lemma 3): for every n ≥ 1 and
     c : V(Q_n) → Nat with ∑ c < 2^(n-1), there exists q with c(q) = 0 whose
     Dhar burning closure satisfies 4 |B(c, q)| > 3 * 2^n.
     Proved by induction on n (split Q_n into two Q_{n-1} halves, pick the half
     with < 2^(n-2) chips, lift its closure of size > 3/8 * 2^n > 1/4 * 2^n,
     and apply the cut dichotomy).
  4. Maximum-script representative (unnumbered step in Section 3): if D is
     effective of degree < 2^(n-1) with positive rank, then the pointwise
     maximum F of median-0 effective firing scripts yields D* = D - ΔF ≥ 0
     linearly equivalent to D of the same degree in which every empty vertex q
     has 4 |B(D*, q)| < 2^n.
  5. Combining Lemma 3 and the maximum-script step gives a contradiction, hence
     gon(Q_n) = 2^(n-1) (Theorem 1).
-/

namespace HypercubeGonality

/-! ## 1. Vertices, adjacency, and sums on Q_n -/

/-- Vertices of the n-dimensional hypercube Q_n = {0, 1}^n. -/
abbrev Vertex (n : Nat) := Fin n → Bool

/-- Prepend a Boolean coordinate to a vertex in Q_n to obtain a vertex in Q_{n+1}. -/
def vcons {n : Nat} (b : Bool) (x : Vertex n) : Vertex (n + 1) :=
  Fin.cases b x

@[simp] theorem vcons_zero {n : Nat} (b : Bool) (x : Vertex n) :
    vcons b x 0 = b := rfl

@[simp] theorem vcons_succ {n : Nat} (b : Bool) (x : Vertex n) (i : Fin n) :
    vcons b x i.succ = x i := rfl

theorem vertex_eta {n : Nat} (v : Vertex (n + 1)) :
    v = vcons (v 0) (fun i => v i.succ) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro i; rfl

/-- Decidable equality on Vertex n. -/
def vertEqb : {n : Nat} → Vertex n → Vertex n → Bool
  | 0, _, _ => true
  | _ + 1, u, v => (u 0 == v 0) && vertEqb (fun i => u i.succ) (fun i => v i.succ)

theorem vertEqb_iff : ∀ {n : Nat} (u v : Vertex n), vertEqb u v = true ↔ u = v
  | 0, u, v => by
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; rfl
  | n + 1, u, v => by
    simp only [vertEqb, Bool.and_eq_true, beq_iff_eq]
    rw [vertEqb_iff]
    constructor
    · rintro ⟨h0, htl⟩
      funext j
      refine Fin.cases h0 ?_ j
      intro i
      exact congrFun htl i
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

instance instDecidableEqVertex {n : Nat} : DecidableEq (Vertex n) := fun u v =>
  if h : vertEqb u v = true then
    isTrue ((vertEqb_iff u v).mp h)
  else
    isFalse (fun heq => h ((vertEqb_iff u v).mpr heq))

/-- Flip coordinate i of vertex v. -/
def flip {n : Nat} (v : Vertex n) (i : Fin n) : Vertex n :=
  fun j => if j = i then !v i else v j

/-- Adjacency in Q_n: u and v differ in exactly one coordinate. -/
def adj {n : Nat} (u v : Vertex n) : Prop :=
  ∃ i : Fin n, v = flip u i

theorem flip_flip {n : Nat} (v : Vertex n) (i : Fin n) : flip (flip v i) i = v := by
  funext j
  simp only [flip]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flip_ne {n : Nat} (v : Vertex n) (i : Fin n) : flip v i ≠ v := by
  intro h
  have h1 : flip v i i = v i := congrFun h i
  simp [flip] at h1

theorem flip_inj {n : Nat} (v : Vertex n) {i j : Fin n} (h : flip v i = flip v j) : i = j := by
  apply Classical.byContradiction
  intro hij
  have h1 : flip v i i = flip v j i := congrFun h i
  simp [flip, hij] at h1

theorem adj_symm {n : Nat} {u v : Vertex n} : adj u v ↔ adj v u := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (flip_flip u i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (flip_flip v i).symm⟩

theorem adj_irrefl {n : Nat} (v : Vertex n) : ¬ adj v v := by
  rintro ⟨i, h⟩
  exact flip_ne v i h.symm

theorem flip_vcons_zero {n : Nat} (b : Bool) (x : Vertex n) :
    flip (vcons b x) 0 = vcons (!b) x := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [flip]
  · intro i
    simp [flip, Fin.succ_ne_zero]

theorem flip_vcons_succ {n : Nat} (b : Bool) (x : Vertex n) (i : Fin n) :
    flip (vcons b x) i.succ = vcons b (flip x i) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [flip, hne]
  · intro k
    simp [flip, Fin.succ_inj]

/-- Sum of a Nat-valued function over Fin n. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinNat n (fun i => f i.succ)

/-- Sum of an Int-valued function over Fin n. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinInt n (fun i => f i.succ)

/-- Sum of a Nat-valued function over all 2^n vertices of Q_n. -/
def sumCubeNat : (n : Nat) → (Vertex n → Nat) → Nat
  | 0, f => f (fun i => i.elim0)
  | n + 1, f =>
      sumCubeNat n (fun x => f (vcons false x)) +
      sumCubeNat n (fun x => f (vcons true x))

/-- Sum of an Int-valued function over all 2^n vertices of Q_n. -/
def sumCubeInt : (n : Nat) → (Vertex n → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | n + 1, f =>
      sumCubeInt n (fun x => f (vcons false x)) +
      sumCubeInt n (fun x => f (vcons true x))

/-- Explicit enumeration of all 2^n vertices of Q_n. -/
def allVerts : (n : Nat) → List (Vertex n)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
      (allVerts n).map (vcons false) ++ (allVerts n).map (vcons true)

theorem mem_allVerts {n : Nat} (v : Vertex n) : v ∈ allVerts n := by
  induction n with
  | zero =>
    simp only [allVerts, List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    rw [vertex_eta v, allVerts, List.mem_append]
    cases v 0
    · left
      exact List.mem_map.mpr ⟨fun i => v i.succ, ih _, rfl⟩
    · right
      exact List.mem_map.mpr ⟨fun i => v i.succ, ih _, rfl⟩

theorem length_allVerts (n : Nat) : (allVerts n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allVerts, ih, Nat.pow_succ, Nat.mul_two]

theorem vcons_inj {n : Nat} (b : Bool) {x y : Vertex n} (h : vcons b x = vcons b y) : x = y := by
  funext i
  have := congrFun h i.succ
  simpa using this

theorem nodup_allVerts (n : Nat) : (allVerts n).Nodup := by
  induction n with
  | zero => simp [allVerts]
  | succ n ih =>
    simp only [allVerts, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp fun hne heq => hne (vcons_inj false heq))
    · exact List.pairwise_map.mpr (ih.imp fun hne heq => hne (vcons_inj true heq))
    · intro u hu v hv heq
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, _, rfl⟩
      have h0 : vcons false x 0 = vcons true y 0 := congrFun heq 0
      simp at h0

/-! ### Basic sum lemmas -/

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, h 0, ih (fun i => h i.succ)]

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, h 0, ih (fun i => h i.succ)]

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, ih]
    omega

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, ih]
    omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, ih]
    omega

theorem sumFinInt_neg {n : Nat} (f : Fin n → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, ih]
    omega

theorem sumFinInt_zero {n : Nat} : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinInt, ih]

theorem sumFinInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFinInt]
    exact Int.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sumFinInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFinInt n (fun i => (f i : Int)) = (sumFinNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, sumFinNat, ih]
    omega

theorem sumFinInt_single {n : Nat} (i₀ : Fin n) (c : Int) :
    sumFinInt n (fun i => if i = i₀ then c else 0) = c := by
  induction n with
  | zero => exact i₀.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i₀
    · simp only [sumFinInt, ↓reduceIte]
      have h0 : sumFinInt n (fun i => if i.succ = (0 : Fin (n + 1)) then c else 0) = 0 := by
        rw [sumFinInt_congr (g := fun _ => 0) (fun i => by simp [Fin.succ_ne_zero])]
        exact sumFinInt_zero
      omega
    · intro k
      simp only [sumFinInt]
      have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [hne, ↓reduceIte, Int.zero_add]
      rw [sumFinInt_congr (g := fun i => if i = k then c else 0) (fun i => by simp [Fin.succ_inj])]
      exact ih k

theorem sumFinInt_const {n : Nat} (c : Int) :
    sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt, ih]
    have h1 : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul]
      simp
    omega

theorem sumFinInt_ge_single {n : Nat} (f : Fin n → Int) (hnn : ∀ i, 0 ≤ f i) (i₀ : Fin n) :
    f i₀ ≤ sumFinInt n f := by
  have h1 : sumFinInt n (fun i => if i = i₀ then f i₀ else 0) ≤ sumFinInt n f := by
    apply sumFinInt_le
    intro i
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, hnn i]
  rwa [sumFinInt_single] at h1

theorem sumCubeNat_congr {n : Nat} {f g : Vertex n → Nat} (h : ∀ v, f v = g v) :
    sumCubeNat n f = sumCubeNat n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCubeNat]
    rw [ih (fun x => h (vcons false x)), ih (fun x => h (vcons true x))]

theorem sumCubeInt_congr {n : Nat} {f g : Vertex n → Int} (h : ∀ v, f v = g v) :
    sumCubeInt n f = sumCubeInt n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCubeInt]
    rw [ih (fun x => h (vcons false x)), ih (fun x => h (vcons true x))]

theorem sumCubeNat_add {n : Nat} (f g : Vertex n → Nat) :
    sumCubeNat n (fun v => f v + g v) = sumCubeNat n f + sumCubeNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeNat, ih]
    omega

theorem sumCubeNat_le {n : Nat} {f g : Vertex n → Nat} (h : ∀ v, f v ≤ g v) :
    sumCubeNat n f ≤ sumCubeNat n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCubeNat]
    exact Nat.add_le_add (ih (fun x => h _)) (ih (fun x => h _))

theorem sumCubeInt_add {n : Nat} (f g : Vertex n → Int) :
    sumCubeInt n (fun v => f v + g v) = sumCubeInt n f + sumCubeInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeInt, ih]
    omega

theorem sumCubeInt_sub {n : Nat} (f g : Vertex n → Int) :
    sumCubeInt n (fun v => f v - g v) = sumCubeInt n f - sumCubeInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeInt, ih]
    omega

theorem sumCubeInt_zero {n : Nat} : sumCubeInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumCubeInt, ih]

theorem sumCubeInt_le {n : Nat} {f g : Vertex n → Int} (h : ∀ v, f v ≤ g v) :
    sumCubeInt n f ≤ sumCubeInt n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCubeInt]
    exact Int.add_le_add (ih (fun x => h _)) (ih (fun x => h _))

theorem sumCubeInt_ofNat {n : Nat} (f : Vertex n → Nat) :
    sumCubeInt n (fun v => (f v : Int)) = (sumCubeNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeInt, sumCubeNat, ih]
    omega

theorem sumCubeNat_sumFinNat {n m : Nat} (f : Vertex n → Fin m → Nat) :
    sumCubeNat n (fun u => sumFinNat m (fun i => f u i)) =
    sumFinNat m (fun i => sumCubeNat n (fun u => f u i)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    clear f
    induction n with
    | zero => rfl
    | succ n ih => simp [sumCubeNat, ih]
  | succ m ih =>
    simp only [sumFinNat]
    rw [sumCubeNat_add, ih]

theorem sumCubeInt_sumFinInt {n m : Nat} (f : Vertex n → Fin m → Int) :
    sumCubeInt n (fun u => sumFinInt m (fun i => f u i)) =
    sumFinInt m (fun i => sumCubeInt n (fun u => f u i)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    exact sumCubeInt_zero
  | succ m ih =>
    simp only [sumFinInt]
    rw [sumCubeInt_add, ih]

/-- Invariance of sumCubeNat under flipping coordinate i. -/
theorem sumCubeNat_flip {n : Nat} (f : Vertex n → Nat) (i : Fin n) :
    sumCubeNat n (fun v => f (flip v i)) = sumCubeNat n f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [sumCubeNat]
      have h1 : sumCubeNat n (fun x => f (flip (vcons false x) 0)) =
          sumCubeNat n (fun x => f (vcons true x)) :=
        sumCubeNat_congr (fun x => by rw [flip_vcons_zero]; rfl)
      have h2 : sumCubeNat n (fun x => f (flip (vcons true x) 0)) =
          sumCubeNat n (fun x => f (vcons false x)) :=
        sumCubeNat_congr (fun x => by rw [flip_vcons_zero]; rfl)
      rw [h1, h2]
      exact Nat.add_comm _ _
    · intro k
      simp only [sumCubeNat]
      have h1 : sumCubeNat n (fun x => f (flip (vcons false x) k.succ)) =
          sumCubeNat n (fun x => f (vcons false (flip x k))) :=
        sumCubeNat_congr (fun x => by rw [flip_vcons_succ])
      have h2 : sumCubeNat n (fun x => f (flip (vcons true x) k.succ)) =
          sumCubeNat n (fun x => f (vcons true (flip x k))) :=
        sumCubeNat_congr (fun x => by rw [flip_vcons_succ])
      rw [h1, h2, ih (fun x => f (vcons false x)) k, ih (fun x => f (vcons true x)) k]

/-- Invariance of sumCubeInt under flipping coordinate i. -/
theorem sumCubeInt_flip {n : Nat} (f : Vertex n → Int) (i : Fin n) :
    sumCubeInt n (fun v => f (flip v i)) = sumCubeInt n f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [sumCubeInt]
      have h1 : sumCubeInt n (fun x => f (flip (vcons false x) 0)) =
          sumCubeInt n (fun x => f (vcons true x)) :=
        sumCubeInt_congr (fun x => by rw [flip_vcons_zero]; rfl)
      have h2 : sumCubeInt n (fun x => f (flip (vcons true x) 0)) =
          sumCubeInt n (fun x => f (vcons false x)) :=
        sumCubeInt_congr (fun x => by rw [flip_vcons_zero]; rfl)
      rw [h1, h2]
      exact Int.add_comm _ _
    · intro k
      simp only [sumCubeInt]
      have h1 : sumCubeInt n (fun x => f (flip (vcons false x) k.succ)) =
          sumCubeInt n (fun x => f (vcons false (flip x k))) :=
        sumCubeInt_congr (fun x => by rw [flip_vcons_succ])
      have h2 : sumCubeInt n (fun x => f (flip (vcons true x) k.succ)) =
          sumCubeInt n (fun x => f (vcons true (flip x k))) :=
        sumCubeInt_congr (fun x => by rw [flip_vcons_succ])
      rw [h1, h2, ih (fun x => f (vcons false x)) k, ih (fun x => f (vcons true x)) k]

theorem sumCubeInt_ge_single {n : Nat} (f : Vertex n → Int) (hnn : ∀ v, 0 ≤ f v) (v₀ : Vertex n) :
    f v₀ ≤ sumCubeInt n f := by
  induction n with
  | zero =>
    have hv : v₀ = (fun i => i.elim0) := by funext i; exact i.elim0
    subst hv; exact Int.le_refl _
  | succ n ih =>
    have hnn_sum : ∀ (g : Vertex n → Int), (∀ x, 0 ≤ g x) → 0 ≤ sumCubeInt n g := by
      intro g hg
      calc (0 : Int) = sumCubeInt n (fun _ => 0) := sumCubeInt_zero.symm
        _ ≤ sumCubeInt n g := sumCubeInt_le hg
    rw [vertex_eta v₀, sumCubeInt]
    cases v₀ 0
    · have h1 := ih (fun x => f (vcons false x)) (fun x => hnn _) (fun i => v₀ i.succ)
      have h2 := hnn_sum (fun x => f (vcons true x)) (fun x => hnn _)
      omega
    · have h1 := hnn_sum (fun x => f (vcons false x)) (fun x => hnn _)
      have h2 := ih (fun x => f (vcons true x)) (fun x => hnn _) (fun i => v₀ i.succ)
      omega

theorem sumCubeInt_eq_list_sum {n : Nat} (f : Vertex n → Int) :
    sumCubeInt n f = ((allVerts n).map f).sum := by
  induction n with
  | zero => simp [sumCubeInt, allVerts]
  | succ n ih =>
    simp only [sumCubeInt, allVerts, List.map_append, List.sum_append, List.map_map]
    rw [ih (fun x => f (vcons false x)), ih (fun x => f (vcons true x))]
    rfl

theorem sumCubeNat_eq_list_sum {n : Nat} (f : Vertex n → Nat) :
    sumCubeNat n f = ((allVerts n).map f).sum := by
  induction n with
  | zero => simp [sumCubeNat, allVerts]
  | succ n ih =>
    simp only [sumCubeNat, allVerts, List.map_append, List.sum_append, List.map_map]
    rw [ih (fun x => f (vcons false x)), ih (fun x => f (vcons true x))]
    rfl

/-! ### Cardinality of subsets of Q_n -/

def cardCube {n : Nat} (S : Vertex n → Bool) : Nat :=
  sumCubeNat n (fun v => if S v then 1 else 0)

theorem cardCube_true (n : Nat) : cardCube (n := n) (fun _ => true) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cardCube, sumCubeNat, ↓reduceIte] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_two]

theorem cardCube_false (n : Nat) : cardCube (n := n) (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cardCube, sumCubeNat] at ih ⊢
    rw [ih]

theorem cardCube_le (n : Nat) (S : Vertex n → Bool) : cardCube S ≤ 2 ^ n := by
  rw [← cardCube_true n]
  exact sumCubeNat_le (fun v => by cases S v <;> simp)

theorem cardCube_compl {n : Nat} (S : Vertex n → Bool) :
    cardCube S + cardCube (fun v => !S v) = 2 ^ n := by
  rw [cardCube, cardCube, ← sumCubeNat_add, ← cardCube_true n, cardCube]
  apply sumCubeNat_congr
  intro v; cases S v <;> rfl

theorem cardCube_mono {n : Nat} {S T : Vertex n → Bool}
    (h : ∀ v, S v = true → T v = true) : cardCube S ≤ cardCube T := by
  apply sumCubeNat_le
  intro v
  cases hs : S v
  · simp
  · simp [h v hs]

theorem cardCube_union_le {n : Nat} (S T : Vertex n → Bool) :
    cardCube (fun v => S v || T v) ≤ cardCube S + cardCube T := by
  rw [cardCube, cardCube, cardCube, ← sumCubeNat_add]
  apply sumCubeNat_le
  intro v
  cases S v <;> cases T v <;> simp

theorem exists_of_cardCube_pos {n : Nat} {S : Vertex n → Bool} (h : cardCube S > 0) :
    ∃ v : Vertex n, S v = true := by
  induction n with
  | zero =>
    simp only [cardCube, sumCubeNat] at h
    refine ⟨fun i => i.elim0, ?_⟩
    cases hs : S (fun i => i.elim0)
    · simp [hs] at h
    · rfl
  | succ n ih =>
    simp only [cardCube, sumCubeNat] at h
    by_cases h0 : cardCube (fun x => S (vcons false x)) > 0
    · rcases ih h0 with ⟨x, hx⟩
      exact ⟨vcons false x, hx⟩
    · have h1 : cardCube (fun x => S (vcons true x)) > 0 := by
        simp only [cardCube] at h0 ⊢; omega
      rcases ih h1 with ⟨x, hx⟩
      exact ⟨vcons true x, hx⟩

theorem cardCube_strict_lt {n : Nat} {S T : Vertex n → Bool}
    (hsub : ∀ v, S v = true → T v = true)
    (v₀ : Vertex n) (hs : S v₀ = false) (ht : T v₀ = true) :
    cardCube S < cardCube T := by
  induction n with
  | zero =>
    have hv : v₀ = (fun i => i.elim0) := by funext i; exact i.elim0
    subst hv
    simp [cardCube, sumCubeNat, hs, ht]
  | succ n ih =>
    rw [vertex_eta v₀] at hs ht
    simp only [cardCube, sumCubeNat]
    cases hb : v₀ 0
    · rw [hb] at hs ht
      have hlt := ih (S := fun x => S (vcons false x)) (T := fun x => T (vcons false x))
        (fun x hx => hsub _ hx) (fun i => v₀ i.succ) hs ht
      have hle := cardCube_mono (S := fun x => S (vcons true x))
        (T := fun x => T (vcons true x)) (fun x hx => hsub _ hx)
      simp only [cardCube] at hlt hle
      omega
    · rw [hb] at hs ht
      have hle := cardCube_mono (S := fun x => S (vcons false x))
        (T := fun x => T (vcons false x)) (fun x hx => hsub _ hx)
      have hlt := ih (S := fun x => S (vcons true x)) (T := fun x => T (vcons true x))
        (fun x hx => hsub _ hx) (fun i => v₀ i.succ) hs ht
      simp only [cardCube] at hlt hle
      omega

/-! ## 2. Edge boundary and Lemma 2 (Edge Isoperimetric Inequality) -/

/-- Number of neighbors of u that lie in S. -/
def inDeg {n : Nat} (S : Vertex n → Bool) (u : Vertex n) : Nat :=
  sumFinNat n (fun i => if S (flip u i) then 1 else 0)

/-- Number of edges between S and V \ S. -/
def bdy {n : Nat} (S : Vertex n → Bool) : Nat :=
  sumCubeNat n (fun u => if S u then sumFinNat n (fun i => if !S (flip u i) then 1 else 0) else 0)

theorem sumFinNat_zero {n : Nat} : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinNat, ih]

theorem bdy_eq_outside_inDeg {n : Nat} (S : Vertex n → Bool) :
    bdy S = sumCubeNat n (fun u => if !S u then inDeg S u else 0) := by
  have h1 : bdy S = sumFinNat n (fun i => sumCubeNat n (fun u => if S u && !S (flip u i) then 1 else 0)) := by
    rw [bdy, ← sumCubeNat_sumFinNat]
    apply sumCubeNat_congr
    intro u
    cases S u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact sumFinNat_zero.symm
    · simp
  have h2 : sumCubeNat n (fun u => if !S u then inDeg S u else 0) =
      sumFinNat n (fun i => sumCubeNat n (fun u => if !S u && S (flip u i) then 1 else 0)) := by
    rw [← sumCubeNat_sumFinNat]
    apply sumCubeNat_congr
    intro u
    cases S u
    · simp [inDeg]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact sumFinNat_zero.symm
  rw [h1, h2]
  apply sumFinNat_congr
  intro i
  rw [← sumCubeNat_flip (fun u => if !S u && S (flip u i) then 1 else 0) i]
  apply sumCubeNat_congr
  intro u
  rw [flip_flip]
  cases S u <;> cases S (flip u i) <;> rfl

theorem bdy_compl {n : Nat} (S : Vertex n → Bool) :
    bdy (fun v => !S v) = bdy S := by
  rw [bdy_eq_outside_inDeg]
  unfold bdy inDeg
  apply sumCubeNat_congr
  intro u
  simp [Bool.not_not]

theorem bdy_succ {n : Nat} (S : Vertex (n + 1) → Bool) :
    bdy S =
      bdy (fun x => S (vcons false x)) +
      bdy (fun x => S (vcons true x)) +
      cardCube (fun x => S (vcons false x) != S (vcons true x)) := by
  unfold bdy
  simp only [sumCubeNat, sumFinNat]
  have hsplit : ∀ (b : Bool),
      sumCubeNat n (fun x =>
        if S (vcons b x) then
          (if !S (flip (vcons b x) 0) then 1 else 0) +
          sumFinNat n (fun i => if !S (flip (vcons b x) i.succ) then 1 else 0)
        else 0) =
      sumCubeNat n (fun x => if S (vcons b x) && !S (vcons (!b) x) then 1 else 0) +
      sumCubeNat n (fun x =>
        if S (vcons b x) then
          sumFinNat n (fun i => if !S (vcons b (flip x i)) then 1 else 0)
        else 0) := by
    intro b
    rw [← sumCubeNat_add]
    apply sumCubeNat_congr
    intro x
    rw [flip_vcons_zero]
    rw [sumFinNat_congr (fun i => by rw [flip_vcons_succ])]
    cases S (vcons b x) <;> cases S (vcons (!b) x) <;> simp
  rw [hsplit false, hsplit true]
  simp only [Bool.not_false, Bool.not_true]
  have hcross :
      sumCubeNat n (fun x => if S (vcons false x) && !S (vcons true x) then 1 else 0) +
      sumCubeNat n (fun x => if S (vcons true x) && !S (vcons false x) then 1 else 0) =
      cardCube (fun x => S (vcons false x) != S (vcons true x)) := by
    rw [← sumCubeNat_add, cardCube]
    apply sumCubeNat_congr
    intro x
    cases S (vcons false x) <;> cases S (vcons true x) <;> rfl
  omega

theorem symmDiff_ge_sub {n : Nat} (A B : Vertex n → Bool) :
    cardCube A ≤ cardCube B + cardCube (fun x => A x != B x) := by
  rw [cardCube, cardCube, cardCube, ← sumCubeNat_add]
  apply sumCubeNat_le
  intro x
  cases A x <;> cases B x <;> simp

/-- Piecewise-linear lower bound g_n(k) = min(2k, 2^(n-1), 2(2^n - k)). -/
def isoBound (n k : Nat) : Nat :=
  min (2 * k) (min (2 ^ (n - 1)) (2 * (2 ^ n - k)))

theorem isoBound_symm (n k : Nat) (hk : k ≤ 2 ^ n) :
    isoBound n (2 ^ n - k) = isoBound n k := by
  unfold isoBound
  have h : 2 ^ n - (2 ^ n - k) = k := Nat.sub_sub_self hk
  rw [h]
  omega

/-- Purely integer arithmetic step for Lemma 2 (for n ≥ 2, i.e., step from n to n+1). -/
theorem isoBound_step {n a b : Nat} (hn : n ≥ 2)
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hab : a ≥ b) (hsum : a + b ≤ 2 ^ n) :
    isoBound n a + isoBound n b + (a - b) ≥ isoBound (n + 1) (a + b) := by
  unfold isoBound
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv => lhs; rw [this]
    simp [Nat.pow_add]; omega
  have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv => lhs; rw [this]
    simp [Nat.pow_succ]; omega
  have hpow2 : 2 ^ (n + 1) = 8 * 2 ^ (n - 2) := by
    rw [Nat.pow_succ, hpow]; omega
  have hpow3 : 2 ^ (n + 1 - 1) = 4 * 2 ^ (n - 2) := by
    simpa using hpow
  rw [hpow] at ha hb hsum ⊢
  rw [hpow1, hpow2, hpow3]
  generalize 2 ^ (n - 2) = M at ha hb hsum ⊢
  omega

/-- Lemma 2 (Edge Isoperimetric Inequality on Q_n):
    for every n ≥ 1 and S ⊆ V(Q_n), |∂S| ≥ min(2|S|, 2^(n-1), 2(2^n - |S|)). -/
theorem edge_isoperimetric (n : Nat) (hn : n ≥ 1) (S : Vertex n → Bool) :
    bdy S ≥ isoBound n (cardCube S) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case n = 1
      unfold bdy isoBound cardCube
      simp only [sumCubeNat, sumFinNat, flip_vcons_zero]
      cases h0 : S (vcons false (fun i => i.elim0)) <;>
      cases h1 : S (vcons true (fun i => i.elim0)) <;>
      simp [h0, h1]
    | succ k =>
      cases k with
      | zero =>
        -- Base case n = 2 (direct check of all 16 subsets)
        have h2 : ∀ (b00 b01 b10 b11 : Bool),
            let S' : Vertex 2 → Bool := fun v =>
              match v 0, v 1 with
              | false, false => b00
              | false, true  => b01
              | true,  false => b10
              | true,  true  => b11
            bdy S' ≥ isoBound 2 (cardCube S') := by
          intro b00 b01 b10 b11
          cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> decide
        have hS : S = fun v =>
            match v 0, v 1 with
            | false, false => S (vcons false (vcons false (fun i => i.elim0)))
            | false, true  => S (vcons false (vcons true (fun i => i.elim0)))
            | true,  false => S (vcons true (vcons false (fun i => i.elim0)))
            | true,  true  => S (vcons true (vcons true (fun i => i.elim0))) := by
          funext v
          have hv : v = vcons (v 0) (vcons (v 1) (fun i => i.elim0)) := by
            funext j
            refine Fin.cases ?_ ?_ j
            · rfl
            · intro j1
              refine Fin.cases ?_ ?_ j1
              · rfl
              · intro j2; exact j2.elim0
          conv => lhs; rw [hv]
          cases v 0 <;> cases v 1 <;> rfl
        rw [hS]
        exact h2 _ _ _ _
      | succ r =>
        -- Inductive step: n = r + 2 ≥ 2 -> n + 1 = r + 3
        let n := r + 2
        have hn2 : n ≥ 2 := by omega
        have hn1 : n ≥ 1 := by omega
        -- WLOG |S| ≤ 2^n by replacing S with !S if needed
        suffices hmain : ∀ (T : Vertex (n + 1) → Bool),
            cardCube T ≤ 2 ^ n → bdy T ≥ isoBound (n + 1) (cardCube T) by
          by_cases hle : cardCube S ≤ 2 ^ n
          · exact hmain S hle
          · have hcompl : cardCube S + cardCube (fun v => !S v) = 2 ^ (n + 1) :=
              cardCube_compl S
            have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
            have hle' : cardCube (fun v => !S v) ≤ 2 ^ n := by omega
            have h1 := hmain (fun v => !S v) hle'
            rw [bdy_compl] at h1
            have h2 : cardCube (fun v => !S v) = 2 ^ (n + 1) - cardCube S := by omega
            rw [h2, isoBound_symm (n + 1) (cardCube S) (cardCube_le (n + 1) S)] at h1
            exact h1
        intro T hTle
        let T0 : Vertex n → Bool := fun x => T (vcons false x)
        let T1 : Vertex n → Bool := fun x => T (vcons true x)
        have hcardT : cardCube T = cardCube T0 + cardCube T1 := rfl
        have hbdyT : bdy T = bdy T0 + bdy T1 + cardCube (fun x => T0 x != T1 x) := bdy_succ T
        have ih0 : bdy T0 ≥ isoBound n (cardCube T0) := ih hn1 T0
        have ih1 : bdy T1 ≥ isoBound n (cardCube T1) := ih hn1 T1
        have hsd0 : cardCube T0 ≤ cardCube T1 + cardCube (fun x => T0 x != T1 x) := symmDiff_ge_sub T0 T1
        have hsd1 : cardCube T1 ≤ cardCube T0 + cardCube (fun x => T1 x != T0 x) := symmDiff_ge_sub T1 T0
        have hsd_eq : cardCube (fun x => T1 x != T0 x) = cardCube (fun x => T0 x != T1 x) := by
          unfold cardCube
          apply sumCubeNat_congr; intro x
          have hcomm : (T1 x != T0 x) = (T0 x != T1 x) :=
            (show ∀ a b : Bool, (a != b) = (b != a) by decide) (T1 x) (T0 x)
          simp only [hcomm]
        rw [hsd_eq] at hsd1
        have ha : cardCube T0 ≤ 2 ^ n := cardCube_le n T0
        have hb : cardCube T1 ≤ 2 ^ n := cardCube_le n T1
        by_cases hcmp : cardCube T0 ≥ cardCube T1
        · have hstep := isoBound_step hn2 ha hb hcmp (by omega)
          rw [hbdyT, hcardT]; omega
        · have hcmp' : cardCube T1 ≥ cardCube T0 := by omega
          have hstep := isoBound_step hn2 hb ha hcmp' (by omega)
          rw [hbdyT, hcardT, Nat.add_comm (cardCube T0) (cardCube T1)]
          omega

/-- Corollary (Cut Dichotomy): if |∂S| < 2^(n-1), then 4|S| < 2^n or 4|S| > 3 * 2^n. -/
theorem cut_dichotomy {n : Nat} (hn : n ≥ 1) {S : Vertex n → Bool}
    (hb : bdy S < 2 ^ (n - 1)) :
    4 * cardCube S < 2 ^ n ∨ 4 * cardCube S > 3 * 2 ^ n := by
  have hiso := edge_isoperimetric n hn S
  unfold isoBound at hiso
  have hle := cardCube_le n S
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]; omega
  omega

/-! ## 3. Dhar's burning closure and Lemma 3 (Weighted Burning Closure) -/

/-- One synchronous step of Dhar's burning algorithm. -/
def burnStep {n : Nat} (c : Vertex n → Nat) (B : Vertex n → Bool) : Vertex n → Bool :=
  fun v => B v || decide (inDeg B v > c v)

/-- k steps of Dhar's burning starting from {q}. -/
def burnIter {n : Nat} (c : Vertex n → Nat) (q : Vertex n) : Nat → (Vertex n → Bool)
  | 0 => fun v => decide (v = q)
  | k + 1 => burnStep c (burnIter c q k)

/-- The Dhar burning closure B(c, q) on Q_n (stabilizes within 2^n steps). -/
def burnClosure {n : Nat} (c : Vertex n → Nat) (q : Vertex n) : Vertex n → Bool :=
  burnIter c q (2 ^ n)

theorem burnIter_mono_step {n : Nat} (c : Vertex n → Nat) (q : Vertex n) (k : Nat) (v : Vertex n) :
    burnIter c q k v = true → burnIter c q (k + 1) v = true := by
  intro h
  simp [burnIter, burnStep, h]

theorem burnIter_self {n : Nat} (c : Vertex n → Nat) (q : Vertex n) (k : Nat) :
    burnIter c q k q = true := by
  induction k with
  | zero => simp [burnIter]
  | succ k ih => exact burnIter_mono_step c q k q ih

theorem burnClosure_self {n : Nat} (c : Vertex n → Nat) (q : Vertex n) :
    burnClosure c q q = true :=
  burnIter_self c q (2 ^ n)

theorem burnIter_stationary {n : Nat} (c : Vertex n → Nat) (q : Vertex n) (k : Nat)
    (h : burnIter c q (k + 1) = burnIter c q k) (m : Nat) :
    burnIter c q (k + m) = burnIter c q k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change burnStep c (burnIter c q (k + m)) = burnIter c q k
    rw [ih]
    exact h

/-- Dhar's burning reaches a fixed point within at most 2^n steps. -/
theorem burnClosure_fixed {n : Nat} (c : Vertex n → Nat) (q : Vertex n) :
    burnStep c (burnClosure c q) = burnClosure c q := by
  apply Classical.byContradiction
  intro hne
  have hgrow : ∀ k ≤ 2 ^ n, cardCube (burnIter c q k) ≥ k + 1 := by
    intro k hk
    induction k with
    | zero =>
      have hpos : cardCube (burnIter c q 0) > 0 := by
        have hq : burnIter c q 0 q = true := burnIter_self c q 0
        have h1 : cardCube (fun _ => false) < cardCube (burnIter c q 0) :=
          cardCube_strict_lt (fun _ h => by simp at h) q rfl hq
        rw [cardCube_false] at h1
        exact h1
      omega
    | succ k ih =>
      have ihk := ih (by omega)
      by_cases heq : burnIter c q (k + 1) = burnIter c q k
      · have hstat : burnIter c q (2 ^ n) = burnIter c q k := by
          have : 2 ^ n = k + (2 ^ n - k) := by omega
          rw [this]
          exact burnIter_stationary c q k heq (2 ^ n - k)
        have : burnStep c (burnClosure c q) = burnClosure c q := by
          unfold burnClosure
          rw [hstat]
          exact heq
        exact absurd this hne
      · have hex : ∃ v, burnIter c q k v = false ∧ burnIter c q (k + 1) v = true := by
          apply Classical.byContradiction
          intro hall
          apply heq
          funext v
          cases hkv : burnIter c q k v
          · cases hk1v : burnIter c q (k + 1) v
            · rfl
            · exfalso; exact hall ⟨v, hkv, hk1v⟩
          · exact burnIter_mono_step c q k v hkv
        rcases hex with ⟨v, hv0, hv1⟩
        have hlt := cardCube_strict_lt (burnIter_mono_step c q k) v hv0 hv1
        omega
  have hfull : cardCube (burnClosure c q) ≥ 2 ^ n + 1 := hgrow (2 ^ n) (Nat.le_refl _)
  have hle := cardCube_le n (burnClosure c q)
  omega

/-- Every unburned vertex v outside B(c, q) satisfies deg_B(v) ≤ c(v). -/
theorem burnClosure_unburned_le {n : Nat} (c : Vertex n → Nat) (q : Vertex n)
    {v : Vertex n} (hv : burnClosure c q v = false) :
    inDeg (burnClosure c q) v ≤ c v := by
  have hfix := congrFun (burnClosure_fixed c q) v
  simp only [burnStep, hv, Bool.false_or] at hfix
  apply Classical.byContradiction
  intro hgt
  have h1 : inDeg (burnClosure c q) v > c v := by omega
  simp [h1] at hfix

/-- Minimality characterization: any subset U containing q with deg_U(v) ≤ c(v)
    for all v ∉ U contains the entire burning closure B(c, q). -/
theorem burnClosure_minimal {n : Nat} (c : Vertex n → Nat) (q : Vertex n)
    (U : Vertex n → Bool) (hq : U q = true)
    (hwall : ∀ v, U v = false → inDeg U v ≤ c v) :
    ∀ v, burnClosure c q v = true → U v = true := by
  have hiter : ∀ k v, burnIter c q k v = true → U v = true := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [burnIter, decide_eq_true_eq] at hv
      subst hv; exact hq
    | succ k ih =>
      intro v hv
      simp only [burnIter, burnStep, Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with hv | hgt
      · exact ih v hv
      · apply Classical.byContradiction
        intro hnu
        have hfalse : U v = false := by cases hu : U v <;> simp_all
        have hdeg_le : inDeg (burnIter c q k) v ≤ inDeg U v := by
          unfold inDeg
          apply sumFinNat_le
          intro i
          cases hb : burnIter c q k (flip v i)
          · simp
          · simp [ih _ hb]
        have hw := hwall v hfalse
        omega
  exact hiter (2 ^ n)

/-- Boundary of the burning closure is at most total chips. -/
theorem bdy_burnClosure_le {n : Nat} (c : Vertex n → Nat) (q : Vertex n) :
    bdy (burnClosure c q) ≤ sumCubeNat n c := by
  rw [bdy_eq_outside_inDeg]
  apply sumCubeNat_le
  intro v
  cases hv : burnClosure c q v
  · simp only [Bool.not_false, ↓reduceIte]
    exact burnClosure_unburned_le c q hv
  · simp

/-- Subgraph monotonicity: burning inside a codimension-1 face H_b ⊆ Q_{n+1}
    is contained in burning inside Q_{n+1}. -/
theorem burnClosure_subcube_le {n : Nat} (c : Vertex (n + 1) → Nat) (b : Bool) (q : Vertex n) :
    cardCube (burnClosure (fun x => c (vcons b x)) q) ≤
    cardCube (burnClosure c (vcons b q)) := by
  let U : Vertex n → Bool := fun x => burnClosure c (vcons b q) (vcons b x)
  have hsub : ∀ x, burnClosure (fun x => c (vcons b x)) q x = true → U x = true := by
    apply burnClosure_minimal
    · exact burnClosure_self c (vcons b q)
    · intro x hx
      have hwall := burnClosure_unburned_le c (vcons b q) hx
      have hdeg : inDeg U x ≤ inDeg (burnClosure c (vcons b q)) (vcons b x) := by
        unfold inDeg
        simp only [sumFinNat]
        have heq : sumFinNat n (fun i => if U (flip x i) then 1 else 0) =
            sumFinNat n (fun i => if burnClosure c (vcons b q) (flip (vcons b x) i.succ) then 1 else 0) := by
          apply sumFinNat_congr
          intro i
          rw [flip_vcons_succ]
        rw [heq]
        omega
      omega
  have h1 : cardCube (burnClosure (fun x => c (vcons b x)) q) ≤ cardCube U :=
    cardCube_mono hsub
  have h2 : cardCube U ≤ cardCube (burnClosure c (vcons b q)) := by
    cases b
    · change cardCube (fun x => burnClosure c (vcons false q) (vcons false x)) ≤
        cardCube (fun x => burnClosure c (vcons false q) (vcons false x)) +
        cardCube (fun x => burnClosure c (vcons false q) (vcons true x))
      omega
    · change cardCube (fun x => burnClosure c (vcons true q) (vcons true x)) ≤
        cardCube (fun x => burnClosure c (vcons true q) (vcons false x)) +
        cardCube (fun x => burnClosure c (vcons true q) (vcons true x))
      omega
  exact Nat.le_trans h1 h2

/-- Lemma 3 (Weighted Burning Closure):
    For every n ≥ 1 and chip configuration c : V(Q_n) → Nat with total chips < 2^(n-1),
    there exists an empty vertex q (c q = 0) whose Dhar burning closure satisfies
    4 * |B(c, q)| > 3 * 2^n. -/
theorem weighted_burning_closure (n : Nat) (hn : n ≥ 1) (c : Vertex n → Nat)
    (hdeg : sumCubeNat n c < 2 ^ (n - 1)) :
    ∃ q : Vertex n, c q = 0 ∧ 4 * cardCube (burnClosure c q) > 3 * 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case n = 1: sumCubeNat 1 c < 1 => c = 0 everywhere
      have h0 : c (vcons false (fun i => i.elim0)) = 0 ∧
                c (vcons true (fun i => i.elim0)) = 0 := by
        simp only [sumCubeNat] at hdeg
        omega
      refine ⟨vcons false (fun i => i.elim0), h0.1, ?_⟩
      have hc : c = fun _ => 0 := by
        funext v
        have hv : v = vcons (v 0) (fun i => i.elim0) := by
          funext j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro j1; exact j1.elim0
        rw [hv]
        cases v 0
        · exact h0.1
        · exact h0.2
      rw [hc]
      decide
    | succ k =>
      -- Inductive step: m = k + 1 ≥ 1 -> m + 1 = k + 2
      have hm1 : k + 1 ≥ 1 := by omega
      let c0 : Vertex (k + 1) → Nat := fun x => c (vcons false x)
      let c1 : Vertex (k + 1) → Nat := fun x => c (vcons true x)
      have hsum : sumCubeNat (k + 1) c0 + sumCubeNat (k + 1) c1 = sumCubeNat (k + 1 + 1) c := rfl
      have hpow_half : 2 ^ (k + 1 + 1 - 1) = 2 ^ (k + 1 - 1) + 2 ^ (k + 1 - 1) := by
        have h1 : k + 1 + 1 - 1 = k + 1 := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2, Nat.pow_succ]; omega
      have hhalf : ∃ b : Bool, sumCubeNat (k + 1) (fun x => c (vcons b x)) < 2 ^ (k + 1 - 1) := by
        by_cases h0 : sumCubeNat (k + 1) c0 < 2 ^ (k + 1 - 1)
        · exact ⟨false, h0⟩
        · exact ⟨true, by change sumCubeNat (k + 1) c1 < 2 ^ (k + 1 - 1); omega⟩
      rcases hhalf with ⟨b, hbdeg⟩
      rcases ih hm1 (fun x => c (vcons b x)) hbdeg with ⟨q0, hq0_zero, hq0_big⟩
      let q : Vertex (k + 2) := vcons b q0
      refine ⟨q, hq0_zero, ?_⟩
      have hlift : cardCube (burnClosure (fun x => c (vcons b x)) q0) ≤
          cardCube (burnClosure c q) :=
        burnClosure_subcube_le c b q0
      have hbdy : bdy (burnClosure c q) < 2 ^ (k + 2 - 1) :=
        Nat.lt_of_le_of_lt (bdy_burnClosure_le c q) hdeg
      have hdich := cut_dichotomy (n := k + 2) (by omega) hbdy
      have hpow_n : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      omega

/-! ## 4. Divisors, Laplacian, Rank, and the Maximum-Script Step (Section 3) -/

/-- An integral divisor on Q_n. -/
abbrev Divisor (n : Nat) := Vertex n → Int

/-- A divisor is effective if D(v) ≥ 0 for every vertex v. -/
def Effective {n : Nat} (D : Divisor n) : Prop :=
  ∀ v : Vertex n, D v ≥ 0

/-- The degree of a divisor is the sum of its values over all vertices. -/
def deg {n : Nat} (D : Divisor n) : Int :=
  sumCubeInt n D

/-- The graph Laplacian on Q_n: (Δ f)(u) = ∑_{i=1}^n (f(u) - f(flip u i)). -/
def lap {n : Nat} (f : Vertex n → Int) (u : Vertex n) : Int :=
  sumFinInt n (fun i => f u - f (flip u i))

/-- Linear equivalence of divisors: D' = D - Δ f for some firing script f : V → Z. -/
def LinearEquiv {n : Nat} (D D' : Divisor n) : Prop :=
  ∃ f : Vertex n → Int, ∀ v, D' v = D v - lap f v

/-- The unit divisor concentrated at q. -/
def delta {n : Nat} (q : Vertex n) : Divisor n :=
  fun v => if v = q then 1 else 0

/-- Positive Baker–Norine rank r(D) ≥ 1: for every vertex q, D - δ_q is
    linearly equivalent to an effective divisor. -/
def HasPositiveRank {n : Nat} (D : Divisor n) : Prop :=
  ∀ q : Vertex n, ∃ E : Divisor n, Effective E ∧ LinearEquiv (fun v => D v - delta q v) E

theorem sumCubeInt_single {n : Nat} (c : Vertex n) (h : Vertex n → Int) :
    sumCubeInt n (fun u => if u = c then h u else 0) = h c := by
  induction n with
  | zero =>
    have hc : c = (fun i => i.elim0) := by funext i; exact i.elim0
    subst hc; simp [sumCubeInt]
  | succ m ihm =>
    simp only [sumCubeInt]
    rw [vertex_eta c]
    cases c 0
    · have h1 : sumCubeInt m (fun x => if vcons false x = vcons false (fun i => c i.succ) then h (vcons false x) else 0) =
          h (vcons false (fun i => c i.succ)) := by
        rw [sumCubeInt_congr (g := fun x => if x = (fun i => c i.succ) then h (vcons false x) else 0) (fun x => by
          by_cases hx : x = (fun i => c i.succ)
          · subst hx; simp
          · have hne : vcons false x ≠ vcons false (fun i => c i.succ) := fun heq => hx (vcons_inj false heq)
            simp [hx, hne])]
        exact ihm (fun i => c i.succ) (fun x => h (vcons false x))
      have h2 : sumCubeInt m (fun x => if vcons true x = vcons false (fun i => c i.succ) then h (vcons true x) else 0) = 0 := by
        rw [sumCubeInt_congr (g := fun _ => 0) (fun x => by
          have hne : vcons true x ≠ vcons false (fun i => c i.succ) := by
            intro heq; have h0 := congrFun heq 0; simp at h0
          simp [hne])]
        exact sumCubeInt_zero
      rw [h1, h2]; omega
    · have h1 : sumCubeInt m (fun x => if vcons false x = vcons true (fun i => c i.succ) then h (vcons false x) else 0) = 0 := by
        rw [sumCubeInt_congr (g := fun _ => 0) (fun x => by
          have hne : vcons false x ≠ vcons true (fun i => c i.succ) := by
            intro heq; have h0 := congrFun heq 0; simp at h0
          simp [hne])]
        exact sumCubeInt_zero
      have h2 : sumCubeInt m (fun x => if vcons true x = vcons true (fun i => c i.succ) then h (vcons true x) else 0) =
          h (vcons true (fun i => c i.succ)) := by
        rw [sumCubeInt_congr (g := fun x => if x = (fun i => c i.succ) then h (vcons true x) else 0) (fun x => by
          by_cases hx : x = (fun i => c i.succ)
          · subst hx; simp
          · have hne : vcons true x ≠ vcons true (fun i => c i.succ) := fun heq => hx (vcons_inj true heq)
            simp [hx, hne])]
        exact ihm (fun i => c i.succ) (fun x => h (vcons true x))
      rw [h1, h2]; omega

theorem lap_eq_deg_mul_sub {n : Nat} (f : Vertex n → Int) (u : Vertex n) :
    lap f u = (n : Int) * f u - sumFinInt n (fun i => f (flip u i)) := by
  unfold lap
  rw [sumFinInt_sub, sumFinInt_const]

/-- Every effective divisor of degree 1 is delta q for some vertex q. -/
theorem effective_deg_one_eq_delta {n : Nat} {D' : Divisor n}
    (hEff : Effective D') (hdeg : deg D' = 1) :
    ∃ q : Vertex n, D' = delta q := by
  have hex : ∃ q : Vertex n, D' q ≥ 1 := by
    apply Classical.byContradiction
    intro hnone
    have hzero : ∀ v, D' v = 0 := by
      intro v
      have h1 := hEff v
      have h2 : ¬ (D' v ≥ 1) := fun h => hnone ⟨v, h⟩
      omega
    have h0 : deg D' = 0 := by
      unfold deg; rw [sumCubeInt_congr hzero]; exact sumCubeInt_zero
    omega
  rcases hex with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hsum_pair : ∀ (v : Vertex n), v ≠ q → D' v + D' q ≤ deg D' := by
    intro v hvq
    have hle : sumCubeInt n (fun u => (if u = v then D' u else 0) + (if u = q then D' u else 0)) ≤ deg D' := by
      unfold deg
      apply sumCubeInt_le
      intro u
      by_cases huv : u = v
      · subst huv; simp [hvq]
      · by_cases huq : u = q
        · subst huq; simp [huv]
        · simp [huv, huq, hEff u]
    rw [sumCubeInt_add, sumCubeInt_single v D', sumCubeInt_single q D'] at hle
    exact hle
  have hqle : D' q ≤ 1 := by
    have := sumCubeInt_ge_single D' hEff q
    unfold deg at hdeg; omega
  funext v
  by_cases hvq : v = q
  · subst hvq; simp only [delta, ↓reduceIte]; omega
  · have := hsum_pair v hvq
    have := hEff v
    simp only [delta, hvq, ↓reduceIte]; omega

/-- Equivalence of HasPositiveRank with Baker–Norine rank(D) ≥ 1 over all Div_+^1(Q_n). -/
theorem hasPositiveRank_iff_div1 {n : Nat} (D : Divisor n) :
    HasPositiveRank D ↔
    ∀ D' : Divisor n, Effective D' → deg D' = 1 →
      ∃ E : Divisor n, Effective E ∧ LinearEquiv (fun v => D v - D' v) E := by
  constructor
  · intro h D' hEff hdeg
    rcases effective_deg_one_eq_delta hEff hdeg with ⟨q, rfl⟩
    exact h q
  · intro h q
    have hEff : Effective (delta q) := by
      intro v; unfold delta; split <;> omega
    have hdeg : deg (delta q) = 1 := by
      unfold deg delta
      exact sumCubeInt_single q (fun _ => 1)
    exact h (delta q) hEff hdeg

theorem lap_add {n : Nat} (f g : Vertex n → Int) (u : Vertex n) :
    lap (fun v => f v + g v) u = lap f u + lap g u := by
  unfold lap
  rw [← sumFinInt_add]
  apply sumFinInt_congr; intro i; dsimp only; omega

theorem lap_sub {n : Nat} (f g : Vertex n → Int) (u : Vertex n) :
    lap (fun v => f v - g v) u = lap f u - lap g u := by
  unfold lap
  rw [← sumFinInt_sub]
  apply sumFinInt_congr; intro i; dsimp only; omega

theorem lap_sub_const {n : Nat} (f : Vertex n → Int) (c : Int) (u : Vertex n) :
    lap (fun v => f v - c) u = lap f u := by
  unfold lap
  apply sumFinInt_congr; intro i; dsimp only; omega

theorem lap_zero {n : Nat} (u : Vertex n) : lap (n := n) (fun _ => 0) u = 0 := by
  unfold lap
  simp only [Int.sub_self]
  exact sumFinInt_zero

theorem sumCubeInt_lap {n : Nat} (f : Vertex n → Int) :
    sumCubeInt n (lap f) = 0 := by
  unfold lap
  rw [sumCubeInt_sumFinInt]
  rw [sumFinInt_congr (g := fun _ => 0) (fun i => by
    rw [sumCubeInt_sub, sumCubeInt_flip]
    exact Int.sub_self _)]
  exact sumFinInt_zero

theorem deg_eq_of_linearEquiv {n : Nat} {D D' : Divisor n} (h : LinearEquiv D D') :
    deg D' = deg D := by
  rcases h with ⟨f, hf⟩
  unfold deg
  rw [sumCubeInt_congr hf, sumCubeInt_sub, sumCubeInt_lap]
  omega

/-- Cut-sum identity for the Laplacian:
    ∑_{u ∈ S} (Δ f)(u) = ∑_{u ∈ S, i : flip u i ∉ S} (f(u) - f(flip u i)). -/
theorem sumCubeInt_lap_on_subset {n : Nat} (S : Vertex n → Bool) (f : Vertex n → Int) :
    sumCubeInt n (fun u => if S u then lap f u else 0) =
    sumCubeInt n (fun u => if S u then sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) else 0) := by
  have hL : sumCubeInt n (fun u => if S u then lap f u else 0) =
      sumFinInt n (fun i => sumCubeInt n (fun u => if S u then f u - f (flip u i) else 0)) := by
    rw [← sumCubeInt_sumFinInt]
    apply sumCubeInt_congr
    intro u
    cases S u
    · simp [sumFinInt_zero]
    · rfl
  have hR : sumCubeInt n (fun u => if S u then sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) else 0) =
      sumFinInt n (fun i => sumCubeInt n (fun u => if S u && !S (flip u i) then f u - f (flip u i) else 0)) := by
    rw [← sumCubeInt_sumFinInt]
    apply sumCubeInt_congr
    intro u
    cases S u
    · simp [sumFinInt_zero]
    · simp
  rw [hL, hR]
  apply sumFinInt_congr
  intro i
  have hdiff : sumCubeInt n (fun u => if S u then f u - f (flip u i) else 0) -
      sumCubeInt n (fun u => if S u && !S (flip u i) then f u - f (flip u i) else 0) =
      sumCubeInt n (fun u => if S u && S (flip u i) then f u - f (flip u i) else 0) := by
    rw [← sumCubeInt_sub]
    apply sumCubeInt_congr
    intro u
    cases S u <;> cases S (flip u i) <;> simp
  have hzero : sumCubeInt n (fun u => if S u && S (flip u i) then f u - f (flip u i) else 0) = 0 := by
    have hflip := sumCubeInt_flip (fun u => if S u && S (flip u i) then f u - f (flip u i) else 0) i
    have hadd : sumCubeInt n (fun u =>
        (if S (flip u i) && S (flip (flip u i) i) then f (flip u i) - f (flip (flip u i) i) else 0) +
        (if S u && S (flip u i) then f u - f (flip u i) else 0)) = 0 := by
      rw [sumCubeInt_congr (g := fun _ => 0) (fun u => by
        rw [flip_flip]
        cases S u <;> cases S (flip u i) <;> simp; omega)]
      exact sumCubeInt_zero
    rw [sumCubeInt_add, hflip] at hadd
    omega
  omega

/-- Level-set edge boundary bound: if D ≥ 0 and D - Δ f ≥ 0, then for every
    threshold t : Int, the upper level set S_t = {f ≥ t} has |∂ S_t| ≤ deg(D). -/
theorem level_set_bdy_le {n : Nat} {D : Divisor n} (hEff : Effective D)
    {f : Vertex n → Int} (hfeff : ∀ v, D v - lap f v ≥ 0) (t : Int) :
    (bdy (fun v => decide (f v ≥ t)) : Int) ≤ deg D := by
  let S : Vertex n → Bool := fun v => decide (f v ≥ t)
  have h1 : (bdy S : Int) ≤
      sumCubeInt n (fun u => if S u then sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) else 0) := by
    unfold bdy
    rw [← sumCubeInt_ofNat]
    apply sumCubeInt_le
    intro u
    cases hsu : S u
    · simp
    · simp only [↓reduceIte]
      rw [← sumFinInt_ofNat]
      apply sumFinInt_le
      intro i
      cases hsf : S (flip u i)
      · simp only [Bool.not_false, ↓reduceIte]
        have hu : f u ≥ t := by simpa [S] using hsu
        have hf : ¬ (f (flip u i) ≥ t) := by simpa [S] using hsf
        omega
      · simp
  have h2 : sumCubeInt n (fun u => if S u then lap f u else 0) ≤ deg D := by
    unfold deg
    apply sumCubeInt_le
    intro u
    cases S u
    · simp [hEff u]
    · simp only [↓reduceIte]
      have := hfeff u; omega
  rw [← sumCubeInt_lap_on_subset] at h1
  exact Int.le_trans h1 h2

/-- Adjacent jump bound: if D ≥ 0 and D - Δ f ≥ 0, then for every u and i,
    f u - f (flip u i) ≤ deg D. -/
theorem adj_diff_le_deg {n : Nat} {D : Divisor n} (hEff : Effective D)
    {f : Vertex n → Int} (hfeff : ∀ v, D v - lap f v ≥ 0) (u₀ : Vertex n) (i₀ : Fin n) :
    f u₀ - f (flip u₀ i₀) ≤ deg D := by
  by_cases hcmp : f u₀ ≤ f (flip u₀ i₀)
  · have hdeg0 : 0 ≤ deg D := by
      calc (0 : Int) = sumCubeInt n (fun _ => 0) := sumCubeInt_zero.symm
        _ ≤ sumCubeInt n D := sumCubeInt_le hEff
    omega
  · let t := f u₀
    let S : Vertex n → Bool := fun v => decide (f v ≥ t)
    have hsu0 : S u₀ = true := by simp [S, t]
    have hsf0 : S (flip u₀ i₀) = false := by
      simp only [S, t, decide_eq_false_iff_not]; omega
    let g : Vertex n → Int := fun u =>
      if S u then sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) else 0
    have hgnn : ∀ u, 0 ≤ g u := by
      intro u
      simp only [g]
      cases hsu : S u
      · simp
      · simp only [↓reduceIte]
        calc (0 : Int) = sumFinInt n (fun _ => 0) := sumFinInt_zero.symm
          _ ≤ sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) := by
            apply sumFinInt_le
            intro i
            cases hsf : S (flip u i)
            · simp only [Bool.not_false, ↓reduceIte]
              have hu : f u ≥ t := by simpa [S] using hsu
              have hf : ¬ (f (flip u i) ≥ t) := by simpa [S] using hsf
              omega
            · simp
    have hinner : f u₀ - f (flip u₀ i₀) ≤ g u₀ := by
      simp only [g, hsu0, ↓reduceIte]
      have hterm := sumFinInt_ge_single
        (fun i => if !S (flip u₀ i) then f u₀ - f (flip u₀ i) else 0)
        (fun i => by
          cases hsf : S (flip u₀ i)
          · simp only [Bool.not_false, ↓reduceIte]
            have hf : ¬ (f (flip u₀ i) ≥ t) := by simpa [S] using hsf
            omega
          · simp)
        i₀
      simpa [hsf0] using hterm
    have houter : g u₀ ≤ sumCubeInt n g := sumCubeInt_ge_single g hgnn u₀
    have hbound : sumCubeInt n g ≤ deg D := by
      change sumCubeInt n (fun u => if S u then sumFinInt n (fun i => if !S (flip u i) then f u - f (flip u i) else 0) else 0) ≤ deg D
      rw [← sumCubeInt_lap_on_subset]
      unfold deg
      apply sumCubeInt_le
      intro u
      cases S u
      · simp [hEff u]
      · simp only [↓reduceIte]; have := hfeff u; omega
    omega

/-- A normalized effective firing script for D on Q_n. -/
def NormScript {n : Nat} (D : Divisor n) (f : Vertex n → Int) : Prop :=
  (∀ v, D v - lap f v ≥ 0) ∧
  4 * cardCube (fun v => decide (f v > 0)) < 2 ^ n ∧
  4 * cardCube (fun v => decide (f v < 0)) < 2 ^ n

theorem normScript_zero {n : Nat} {D : Divisor n} (hEff : Effective D) :
    NormScript D (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v; rw [lap_zero]; have := hEff v; omega
  · have h : cardCube (n := n) (fun _ => decide ((0 : Int) > 0)) = 0 := by
      simpa using cardCube_false n
    have hpos : 2 ^ n > 0 := Nat.pow_pos (by omega)
    dsimp only; rw [h]; omega
  · have h : cardCube (n := n) (fun _ => decide ((0 : Int) < 0)) = 0 := by
      simpa using cardCube_false n
    have hpos : 2 ^ n > 0 := Nat.pow_pos (by omega)
    dsimp only; rw [h]; omega

/-- Helper: every function f : Vertex n → Int attains a minimum and maximum on Q_n. -/
theorem exists_bounds_on_cube {n : Nat} (f : Vertex n → Int) :
    ∃ lo hi : Int, ∀ v : Vertex n, lo ≤ f v ∧ f v ≤ hi := by
  induction n with
  | zero =>
    refine ⟨f (fun i => i.elim0), f (fun i => i.elim0), fun v => ?_⟩
    have hv : v = (fun i => i.elim0) := by funext i; exact i.elim0
    subst hv; omega
  | succ n ih =>
    rcases ih (fun x => f (vcons false x)) with ⟨lo0, hi0, h0⟩
    rcases ih (fun x => f (vcons true x)) with ⟨lo1, hi1, h1⟩
    refine ⟨min lo0 lo1, max hi0 hi1, fun v => ?_⟩
    rw [vertex_eta v]
    cases v 0
    · have := h0 (fun i => v i.succ); omega
    · have := h1 (fun i => v i.succ); omega

/-- Median normalization: if deg D < 2^(n-1) and D - Δ f ≥ 0, then some
    constant shift f - m is a NormScript for D. -/
theorem exists_median_norm {n : Nat} (hn : n ≥ 1) {D : Divisor n} (hEff : Effective D)
    (hdeg : deg D < 2 ^ (n - 1)) {f : Vertex n → Int} (hfeff : ∀ v, D v - lap f v ≥ 0) :
    ∃ m : Int, NormScript D (fun v => f v - m) := by
  rcases exists_bounds_on_cube f with ⟨lo, hi, hbounds⟩
  have hP_lo : 4 * cardCube (fun v => decide (f v ≥ lo)) > 3 * 2 ^ n := by
    have heq : cardCube (fun v => decide (f v ≥ lo)) = 2 ^ n := by
      rw [← cardCube_true n]
      apply sumCubeNat_congr
      intro v; have := (hbounds v).1; simp [this]
    have hpos : 2 ^ n > 0 := Nat.pow_pos (by omega)
    omega
  have hP_hi1 : ¬ (4 * cardCube (fun v => decide (f v ≥ hi + 1)) > 3 * 2 ^ n) := by
    have heq : cardCube (fun v => decide (f v ≥ hi + 1)) = 0 := by
      rw [← cardCube_false n]
      apply sumCubeNat_congr
      intro v; have := (hbounds v).2
      have : ¬ (f v ≥ hi + 1) := by omega
      simp [this]
    omega
  have hfind : ∀ (k : Nat) (a : Int),
      4 * cardCube (fun v => decide (f v ≥ a)) > 3 * 2 ^ n →
      ¬ (4 * cardCube (fun v => decide (f v ≥ a + k)) > 3 * 2 ^ n) →
      ∃ m : Int, 4 * cardCube (fun v => decide (f v ≥ m)) > 3 * 2 ^ n ∧
                 ¬ (4 * cardCube (fun v => decide (f v ≥ m + 1)) > 3 * 2 ^ n) := by
    intro k
    induction k with
    | zero =>
      intro a ha hna; exact absurd ha (by simpa using hna)
    | succ k ih =>
      intro a ha hna
      by_cases ha1 : 4 * cardCube (fun v => decide (f v ≥ a + 1)) > 3 * 2 ^ n
      · apply ih (a + 1) ha1
        have heq : a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) := by omega
        rwa [heq]
      · exact ⟨a, ha, ha1⟩
  have hlo_le : lo ≤ hi := by
    have := hbounds (fun _ => false); omega
  let K : Nat := (hi + 1 - lo).toNat
  have hK : lo + (K : Int) = hi + 1 := by omega
  rcases hfind K lo hP_lo (by rwa [hK]) with ⟨m, hm, hm1⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · intro v; rw [lap_sub_const]; exact hfeff v
  · have heq : cardCube (fun v => decide (f v - m > 0)) =
        cardCube (fun v => decide (f v ≥ m + 1)) := by
      unfold cardCube
      apply sumCubeNat_congr; intro v
      by_cases h : f v ≥ m + 1 <;> simp [h] <;> omega
    rw [heq]
    have hbdy : (bdy (fun v => decide (f v ≥ m + 1)) : Int) ≤ deg D :=
      level_set_bdy_le hEff hfeff (m + 1)
    have hbdy' : bdy (fun v => decide (f v ≥ m + 1)) < 2 ^ (n - 1) := by
      have hcast : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
      omega
    rcases cut_dichotomy hn hbdy' with hlt | hgt
    · exact hlt
    · exact absurd hgt hm1
  · have heq : cardCube (fun v => decide (f v - m < 0)) =
        cardCube (fun v => !decide (f v ≥ m)) := by
      unfold cardCube
      apply sumCubeNat_congr; intro v
      by_cases h : f v ≥ m <;> simp [h] <;> omega
    rw [heq]
    have hcompl := cardCube_compl (fun v => decide (f v ≥ m))
    omega

/-- Pointwise max preserves NormScript. -/
theorem normScript_max {n : Nat} (hn : n ≥ 1) {D : Divisor n} (hEff : Effective D)
    (hdeg : deg D < 2 ^ (n - 1)) {f g : Vertex n → Int}
    (hf : NormScript D f) (hg : NormScript D g) :
    NormScript D (fun v => max (f v) (g v)) := by
  let h : Vertex n → Int := fun v => max (f v) (g v)
  have hheff : ∀ v, D v - lap h v ≥ 0 := by
    intro v
    by_cases hfg : f v ≥ g v
    · have hhv : h v = f v := by simp only [h]; omega
      have hlap : lap h v ≤ lap f v := by
        unfold lap
        apply sumFinInt_le; intro i
        have hnbr : f (flip v i) ≤ h (flip v i) := by simp only [h]; omega
        omega
      have := hf.1 v; omega
    · have hhv : h v = g v := by simp only [h]; omega
      have hlap : lap h v ≤ lap g v := by
        unfold lap
        apply sumFinInt_le; intro i
        have hnbr : g (flip v i) ≤ h (flip v i) := by simp only [h]; omega
        omega
      have := hg.1 v; omega
  refine ⟨hheff, ?_, ?_⟩
  · have hunion : cardCube (fun v => decide (h v > 0)) ≤
        cardCube (fun v => decide (f v > 0)) + cardCube (fun v => decide (g v > 0)) := by
      have heq : (fun v => decide (h v > 0)) =
          (fun v => decide (f v > 0) || decide (g v > 0)) := by
        funext v
        by_cases h1 : f v > 0 <;> by_cases h2 : g v > 0 <;> simp [h, h1, h2] <;> omega
      rw [heq]
      exact cardCube_union_le _ _
    have hbdy : (bdy (fun v => decide (h v ≥ 1)) : Int) ≤ deg D :=
      level_set_bdy_le hEff hheff 1
    have hbdy' : bdy (fun v => decide (h v ≥ 1)) < 2 ^ (n - 1) := by
      have hcast : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
      omega
    have hgt1 : cardCube (fun v => decide (h v > 0)) = cardCube (fun v => decide (h v ≥ 1)) := by
      unfold cardCube
      apply sumCubeNat_congr; intro v
      by_cases hx : h v ≥ 1 <;> simp [hx] <;> omega
    rcases cut_dichotomy hn hbdy' with hlt | hgt
    · dsimp only [h] at hgt1; rw [hgt1]; exact hlt
    · rw [← hgt1] at hgt
      have := hf.2.1; have := hg.2.1; omega
  · have hsub : cardCube (fun v => decide (h v < 0)) ≤ cardCube (fun v => decide (f v < 0)) := by
      apply cardCube_mono
      intro v hv
      simp only [h, decide_eq_true_eq] at hv ⊢
      omega
    dsimp only [h] at hsub ⊢
    have := hf.2.2; omega

/-- Every normalized script has a zero vertex, hence is uniformly bounded above by n * deg(D). -/
theorem normScript_bounded {n : Nat} {D : Divisor n} (hEff : Effective D)
    {f : Vertex n → Int} (hf : NormScript D f) (v : Vertex n) :
    f v ≤ (n : Int) * deg D := by
  have hzero_ex : ∃ v0 : Vertex n, f v0 = 0 := by
    have hne : cardCube (fun u => decide (f u ≠ 0)) ≤
        cardCube (fun u => decide (f u > 0)) + cardCube (fun u => decide (f u < 0)) := by
      have heq : (fun u => decide (f u ≠ 0)) =
          (fun u => decide (f u > 0) || decide (f u < 0)) := by
        funext u
        by_cases h1 : f u > 0 <;> by_cases h2 : f u < 0 <;> simp [h1, h2] <;> omega
      rw [heq]
      exact cardCube_union_le _ _
    have hcompl := cardCube_compl (fun u => decide (f u ≠ 0))
    have hpos : 2 ^ n > 0 := Nat.pow_pos (by omega)
    have hgt0 : cardCube (fun u => !decide (f u ≠ 0)) > 0 := by
      have := hf.2.1; have := hf.2.2; omega
    rcases exists_of_cardCube_pos hgt0 with ⟨v0, hv0⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hv0
    exact ⟨v0, hv0⟩
  rcases hzero_ex with ⟨v0, hv0⟩
  let prefixVert (k : Nat) : Vertex n := fun i => if i.val < k then v i else v0 i
  have hstep : ∀ k ≤ n, f (prefixVert k) ≤ (k : Int) * deg D := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : prefixVert 0 = v0 := by funext i; simp [prefixVert]
      rw [heq, hv0]; simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      let idx : Fin n := ⟨k, by omega⟩
      by_cases hsame : v idx = v0 idx
      · have heq : prefixVert (k + 1) = prefixVert k := by
          funext i
          simp only [prefixVert]
          by_cases hlt : i.val < k
          · have hlt1 : i.val < k + 1 := by omega
            simp [hlt, hlt1]
          · by_cases heqi : i.val = k
            · have hi : i = idx := Fin.ext heqi
              subst hi
              have hlt1 : k < k + 1 := by omega
              simp [hlt, hsame]
            · have hlt1 : ¬ (i.val < k + 1) := by omega
              simp [hlt, hlt1]
        rw [heq]
        have hdeg0 : 0 ≤ deg D := by
          calc (0 : Int) = sumCubeInt n (fun _ => 0) := sumCubeInt_zero.symm
            _ ≤ sumCubeInt n D := sumCubeInt_le hEff
        have hmul : ((k + 1 : Nat) : Int) * deg D = (k : Int) * deg D + deg D := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
      · have hflip : prefixVert k = flip (prefixVert (k + 1)) idx := by
          funext i
          simp only [prefixVert, flip]
          by_cases heqi : i = idx
          · subst heqi
            have hlt1 : idx.val < k + 1 := by simp [idx]
            have hlt0 : ¬ (idx.val < k) := by simp [idx]
            simp only [↓reduceIte, hlt1, hlt0]
            cases hv1 : v idx <;> cases hv2 : v0 idx <;> simp_all
          · have hne : i.val ≠ k := fun h => heqi (Fin.ext h)
            have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp [heqi, hiff]
        have hadj := adj_diff_le_deg hEff hf.1 (prefixVert (k + 1)) idx
        rw [← hflip] at hadj
        have hmul : ((k + 1 : Nat) : Int) * deg D = (k : Int) * deg D + deg D := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
  have hfinal : prefixVert n = v := by
    funext i; simp [prefixVert, i.isLt]
  rw [← hfinal]
  exact hstep n (Nat.le_refl n)

/-- Existence of a pointwise-maximum normalized effective firing script F ∈ ℱ(D). -/
theorem exists_max_norm_script {n : Nat} (hn : n ≥ 1) {D : Divisor n} (hEff : Effective D)
    (hdeg : deg D < 2 ^ (n - 1)) :
    ∃ F : Vertex n → Int, NormScript D F ∧ ∀ g : Vertex n → Int, NormScript D g → ∀ v, g v ≤ F v := by
  let B : Int := (n : Int) * deg D
  have hBnn : 0 ≤ B := by
    have hdeg0 : 0 ≤ deg D := by
      calc (0 : Int) = sumCubeInt n (fun _ => 0) := sumCubeInt_zero.symm
        _ ≤ sumCubeInt n D := sumCubeInt_le hEff
    exact Int.mul_nonneg (Int.natCast_nonneg n) hdeg0
  have hmax_at : ∀ u : Vertex n,
      ∃ f : Vertex n → Int, NormScript D f ∧ ∀ g : Vertex n → Int, NormScript D g → g u ≤ f u := by
    intro u
    have hgen : ∀ (m : Nat) (a : Int),
        (∀ g, NormScript D g → g u ≤ a + (m : Int)) →
        (∃ f, NormScript D f ∧ f u ≥ a) →
        ∃ f, NormScript D f ∧ ∀ g, NormScript D g → g u ≤ f u := by
      intro m
      induction m with
      | zero =>
        intro a hub hex
        rcases hex with ⟨f, hf, hfa⟩
        exact ⟨f, hf, fun g hg => by have := hub g hg; omega⟩
      | succ m ihm =>
        intro a hub hex
        by_cases htop : ∃ f, NormScript D f ∧ f u ≥ a + ((m + 1 : Nat) : Int)
        · rcases htop with ⟨f, hf, hfa⟩
          exact ⟨f, hf, fun g hg => by have := hub g hg; omega⟩
        · apply ihm a
          · intro g hg
            have hle := hub g hg
            apply Classical.byContradiction
            intro hgt
            exact htop ⟨g, hg, by omega⟩
          · exact hex
    exact hgen B.toNat 0 (fun g hg => by
      have hb := normScript_bounded hEff hg u
      have hbt : (B.toNat : Int) = B := by omega
      dsimp only [B] at hbt ⊢
      omega) ⟨fun _ => 0, normScript_zero hEff, by dsimp only; omega⟩
  have hfold : ∀ (L : List (Vertex n)),
      ∃ F : Vertex n → Int, NormScript D F ∧ ∀ u ∈ L, ∀ g, NormScript D g → g u ≤ F u := by
    intro L
    induction L with
    | nil =>
      exact ⟨fun _ => 0, normScript_zero hEff, fun _ h => by simp at h⟩
    | cons u rest ih =>
      rcases ih with ⟨F1, hF1, hdom1⟩
      rcases hmax_at u with ⟨Fu, hFu, hdomu⟩
      refine ⟨fun v => max (F1 v) (Fu v), normScript_max hn hEff hdeg hF1 hFu, ?_⟩
      intro w hw g hg
      rcases List.mem_cons.mp hw with rfl | hrest
      · have := hdomu g hg; dsimp only; omega
      · have := hdom1 w hrest g hg; dsimp only; omega
  rcases hfold (allVerts n) with ⟨F, hF, hdom⟩
  exact ⟨F, hF, fun g hg v => hdom v (mem_allVerts v) g hg⟩

/-- Maximum-script representative (unnumbered step in Section 3):
    If D ≥ 0 has deg(D) < 2^(n-1) and HasPositiveRank D, then there exists
    c : V(Q_n) → Nat linearly equivalent to D with ∑ c = deg(D) < 2^(n-1)
    such that EVERY empty vertex q (c q = 0) has 4 * |B(c, q)| < 2^n. -/
theorem canonical_small_closures {n : Nat} (hn : n ≥ 1) {D : Divisor n}
    (hEff : Effective D) (hdeg : deg D < 2 ^ (n - 1)) (hRank : HasPositiveRank D) :
    ∃ c : Vertex n → Nat,
      LinearEquiv D (fun v => (c v : Int)) ∧
      (sumCubeNat n c : Int) = deg D ∧
      sumCubeNat n c < 2 ^ (n - 1) ∧
      ∀ q : Vertex n, c q = 0 → 4 * cardCube (burnClosure c q) < 2 ^ n := by
  rcases exists_max_norm_script hn hEff hdeg with ⟨F, hF, hFmax⟩
  let Dstar : Divisor n := fun v => D v - lap F v
  have hDstar_eff : Effective Dstar := hF.1
  have hDstar_deg : deg Dstar = deg D := by
    unfold deg Dstar
    rw [sumCubeInt_sub, sumCubeInt_lap]; omega
  let c : Vertex n → Nat := fun v => (Dstar v).toNat
  have hc_cast : ∀ v, (c v : Int) = Dstar v := by
    intro v; have := hDstar_eff v; simp [c]; omega
  have hc_equiv : LinearEquiv D (fun v => (c v : Int)) :=
    ⟨F, fun v => hc_cast v⟩
  have h1 : (sumCubeNat n c : Int) = deg Dstar := by
    rw [← sumCubeInt_ofNat]
    exact sumCubeInt_congr hc_cast
  have hc_deg : (sumCubeNat n c : Int) = deg D := by
    rw [h1, hDstar_deg]
  have hc_sum : sumCubeNat n c < 2 ^ (n - 1) := by
    have hcast : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
    omega
  refine ⟨c, hc_equiv, hc_deg, hc_sum, ?_⟩
  intro q hcq
  have hDq0 : Dstar q = 0 := by
    have := hc_cast q; omega
  rcases hRank q with ⟨E, hEeff, ⟨h0, hh0⟩⟩
  have hh0_eff : ∀ v, D v - lap h0 v ≥ delta q v := by
    intro v
    have h1 := hh0 v
    have h2 := hEeff v
    dsimp only at h1
    omega
  have hh0_nn : ∀ v, D v - lap h0 v ≥ 0 := by
    intro v
    have h1 := hh0_eff v
    unfold delta at h1
    split at h1 <;> omega
  rcases exists_median_norm hn hEff hdeg hh0_nn with ⟨m, hm⟩
  let g : Vertex n → Int := fun v => h0 v - m
  have hg_ge : ∀ v, D v - lap g v ≥ delta q v := by
    intro v; simp only [g]; rw [lap_sub_const]; exact hh0_eff v
  have hg_le_F : ∀ v, g v ≤ F v := hFmax g hm
  let k : Vertex n → Int := fun v => F v - g v
  have hk_nn : ∀ v, k v ≥ 0 := fun v => by have := hg_le_F v; simp [k]; omega
  have hDk : ∀ v, Dstar v + lap k v ≥ delta q v := by
    intro v
    have hlapk : lap k v = lap F v - lap g v := lap_sub F g v
    have := hg_ge v
    simp only [Dstar]
    omega
  let U : Vertex n → Bool := fun v => decide (k v > 0)
  have hU_sub_union : cardCube U ≤
      cardCube (fun v => decide (g v < 0)) + cardCube (fun v => decide (F v > 0)) := by
    have hmono : cardCube U ≤ cardCube (fun v => decide (g v < 0) || decide (F v > 0)) := by
      apply cardCube_mono
      intro v hv
      simp only [U, k, decide_eq_true_eq] at hv
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    exact Nat.le_trans hmono (cardCube_union_le _ _)
  have hwall : ∀ v, U v = false → inDeg U v ≤ c v := by
    intro v hv
    have hkv0 : k v = 0 := by
      have h1 : ¬ (k v > 0) := by simpa [U] using hv
      have h2 := hk_nn v
      omega
    have hneg_lap : (inDeg U v : Int) ≤ -lap k v := by
      unfold inDeg lap
      rw [← sumFinInt_ofNat, ← sumFinInt_neg]
      apply sumFinInt_le
      intro i
      cases hu : U (flip v i)
      · simp only [Bool.false_eq_true, ↓reduceIte, hkv0]
        have := hk_nn (flip v i); omega
      · simp only [↓reduceIte, hkv0]
        have hpos : k (flip v i) > 0 := by simpa [U] using hu
        omega
    have hDv := hDk v
    have hdv_nn : delta q v ≥ 0 := by unfold delta; split <;> omega
    have hc_v := hc_cast v
    omega
  have hbdyU : bdy U < 2 ^ (n - 1) := by
    have hle : bdy U ≤ sumCubeNat n c := by
      rw [bdy_eq_outside_inDeg]
      apply sumCubeNat_le
      intro v
      cases hv : U v
      · simp only [Bool.not_false, ↓reduceIte]; exact hwall v hv
      · simp
    exact Nat.lt_of_le_of_lt hle hc_sum
  have hU_small : 4 * cardCube U < 2 ^ n := by
    rcases cut_dichotomy hn hbdyU with hlt | hgt
    · exact hlt
    · have hgm : 4 * cardCube (fun v => decide (g v < 0)) < 2 ^ n := hm.2.2
      have hFp : 4 * cardCube (fun v => decide (F v > 0)) < 2 ^ n := hF.2.1
      omega
  have hqU : U q = true := by
    apply Classical.byContradiction
    intro hnq
    have hqf : U q = false := by cases hu : U q <;> simp_all
    have hkq0 : k q = 0 := by
      have h1 : ¬ (k q > 0) := by simpa [U] using hqf
      have h2 := hk_nn q
      omega
    have hlap_le : lap k q ≤ 0 := by
      unfold lap
      calc sumFinInt n (fun i => k q - k (flip q i))
          ≤ sumFinInt n (fun _ => 0) := by
            apply sumFinInt_le; intro i
            have := hk_nn (flip q i); omega
        _ = 0 := sumFinInt_zero
    have h1 := hDk q
    simp only [delta, ↓reduceIte, hDq0] at h1
    omega
  have hB_sub_U : cardCube (burnClosure c q) ≤ cardCube U :=
    cardCube_mono (burnClosure_minimal c q U hqU hwall)
  omega

/-! ## 5. Main Theorems: van Dobben de Bruyn–Gijswijt Conjecture (2014) -/

/-- Parity (mod 2 Hamming weight) of a vertex in Q_n. -/
def parity : {n : Nat} → Vertex n → Bool
  | 0, _ => false
  | _ + 1, v => xor (v 0) (parity (fun i => v i.succ))

theorem parity_vcons {n : Nat} (b : Bool) (x : Vertex n) :
    parity (vcons b x) = xor b (parity x) := rfl

theorem parity_flip {n : Nat} (v : Vertex n) (i : Fin n) :
    parity (flip v i) = !parity v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [vertex_eta v]
    refine Fin.cases ?_ ?_ i
    · rw [flip_vcons_zero, parity_vcons, parity_vcons]
      cases v 0 <;> cases parity (fun j => v j.succ) <;> rfl
    · intro k
      rw [flip_vcons_succ, parity_vcons, parity_vcons, ih]
      cases v 0 <;> cases parity (fun j => v j.succ) <;> rfl

theorem cardCube_even (n : Nat) (hn : n ≥ 1) :
    cardCube (n := n) (fun v => !parity v) = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hbi : cardCube (n := m + 1) (fun v => !parity v) =
        cardCube (n := m + 1) (fun v => parity v) := by
      unfold cardCube
      rw [← sumCubeNat_flip (fun v => if parity v then 1 else 0) 0]
      apply sumCubeNat_congr
      intro v
      rw [parity_flip]
    have hcompl := cardCube_compl (fun v : Vertex (m + 1) => !parity v)
    have hnot : cardCube (fun v : Vertex (m + 1) => !!parity v) =
        cardCube (fun v : Vertex (m + 1) => parity v) := by
      apply sumCubeNat_congr; intro v; simp
    rw [hnot, ← hbi] at hcompl
    simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

/-- Upper bound: placing 1 chip on every even-weight vertex gives an effective
    divisor of degree 2^(n-1) with positive rank. -/
theorem hypercube_gonality_upper (n : Nat) (hn : n ≥ 1) :
    ∃ D : Divisor n, Effective D ∧ deg D = 2 ^ (n - 1) ∧ HasPositiveRank D := by
  let D : Divisor n := fun v => if !parity v then 1 else 0
  have hEff : Effective D := by
    intro v; simp only [D]; split <;> omega
  have hdeg : deg D = 2 ^ (n - 1) := by
    have h1 : deg D = (cardCube (n := n) (fun v => !parity v) : Int) := by
      unfold deg cardCube D
      rw [← sumCubeInt_ofNat]
      apply sumCubeInt_congr
      intro v; dsimp only; by_cases hp : (!parity v) = true <;> simp [hp]
    rw [h1, cardCube_even n hn]
    simp
  refine ⟨D, hEff, hdeg, ?_⟩
  intro q
  cases hpar : parity q
  · refine ⟨fun v => D v - delta q v, ?_, ⟨fun _ => 0, fun v => by rw [lap_zero]; omega⟩⟩
    intro v
    by_cases hvq : v = q
    · subst hvq; simp [D, delta, hpar]
    · simp only [D, delta, hvq, ↓reduceIte]; split <;> omega
  · let f : Vertex n → Int := fun v => -delta q v
    let E : Divisor n := fun v => (D v - delta q v) - lap f v
    refine ⟨E, ?_, ⟨f, fun _ => rfl⟩⟩
    intro v
    simp only [E]
    by_cases hvq : v = q
    · subst hvq
      have hlap : lap f v = -(n : Int) := by
        unfold lap f delta
        rw [sumFinInt_congr (g := fun _ => -1) (fun i => by
          have hne : flip v i ≠ v := flip_ne v i
          simp [hne])]
        rw [sumFinInt_const]
        omega
      rw [hlap]
      simp only [D, delta, hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases hadj : ∃ i : Fin n, flip v i = q
      · rcases hadj with ⟨i0, hi0⟩
        have hparv : parity v = false := by
          have hpf := parity_flip v i0
          rw [hi0, hpar] at hpf
          cases hp : parity v
          · rfl
          · rw [hp] at hpf; simp at hpf
        have hlap : lap f v = 1 := by
          unfold lap f delta
          rw [sumFinInt_congr (g := fun i => if i = i0 then 1 else 0) (fun i => by
            have hiff : flip v i = q ↔ i = i0 := by
              constructor
              · intro h; exact flip_inj v (h.trans hi0.symm)
              · intro h; subst h; exact hi0
            by_cases hi : i = i0
            · subst hi; simp [hvq, hi0]
            · have hne : flip v i ≠ q := fun h => hi (hiff.mp h)
              simp [hvq, hne, hi])]
          exact sumFinInt_single i0 1
        rw [hlap]
        simp [D, delta, hvq, hparv]
      · have hlap : lap f v = 0 := by
          unfold lap f delta
          rw [sumFinInt_congr (g := fun _ => 0) (fun i => by
            have hne : flip v i ≠ q := fun h => hadj ⟨i, h⟩
            simp [hvq, hne])]
          exact sumFinInt_zero
        rw [hlap]
        simp only [D, delta, hvq, ↓reduceIte]
        split <;> omega

/-- Lower bound (for ANY divisor D, effective or not):
    if HasPositiveRank D on Q_n (n ≥ 1), then deg(D) ≥ 2^(n-1). -/
theorem hypercube_gonality_lower (n : Nat) (hn : n ≥ 1) (D : Divisor n)
    (hRank : HasPositiveRank D) : deg D ≥ 2 ^ (n - 1) := by
  apply Classical.byContradiction
  intro hlt
  have hdeg : deg D < 2 ^ (n - 1) := by omega
  let q0 : Vertex n := fun _ => false
  rcases hRank q0 with ⟨E0, hE0eff, ⟨f0, hf0⟩⟩
  let D' : Divisor n := fun v => E0 v + delta q0 v
  have hD'_eff : Effective D' := by
    intro v; simp only [D', delta]; have := hE0eff v; split <;> omega
  have hD'_equiv : LinearEquiv D D' :=
    ⟨f0, fun v => by have h := hf0 v; dsimp only [D'] at h ⊢; omega⟩
  have hD'_deg : deg D' < 2 ^ (n - 1) := by
    rw [deg_eq_of_linearEquiv hD'_equiv]; exact hdeg
  have hD'_rank : HasPositiveRank D' := by
    intro q
    rcases hRank q with ⟨E, hEeff, ⟨f, hf⟩⟩
    refine ⟨E, hEeff, ⟨fun v => f v - f0 v, fun v => ?_⟩⟩
    have h1 := hf v
    have h2 := hf0 v
    have hlap := lap_sub f f0 v
    dsimp only [D'] at h1 h2 ⊢
    omega
  rcases canonical_small_closures hn hD'_eff hD'_deg hD'_rank with ⟨c, _, _, hcsum, hcsmall⟩
  rcases weighted_burning_closure n hn c hcsum with ⟨q, hcq, hcbig⟩
  have hsmall := hcsmall q hcq
  omega

/-- Main Theorem: The divisorial gonality of the n-dimensional hypercube Q_n
    is exactly 2^(n-1) for every n ≥ 1 (settling van Dobben de Bruyn–Gijswijt, 2014). -/
theorem van_dobben_de_bruyn_gijswijt_hypercube_gonality (n : Nat) (hn : n ≥ 1) :
    (∃ D : Divisor n, Effective D ∧ deg D = 2 ^ (n - 1) ∧ HasPositiveRank D) ∧
    (∀ D : Divisor n, HasPositiveRank D → deg D ≥ 2 ^ (n - 1)) :=
  ⟨hypercube_gonality_upper n hn, hypercube_gonality_lower n hn⟩

end HypercubeGonality

#print axioms HypercubeGonality.van_dobben_de_bruyn_gijswijt_hypercube_gonality
