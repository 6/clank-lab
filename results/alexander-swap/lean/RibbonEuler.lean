import Std

/-!
Finite permutation orbits and Euler's upper bound `V + F ≤ E + 2` for connected
finite ribbon graphs. Used to verify that splitting a spherical diagram at a
nugatory crossing produces two spherical diagrams.
-/
namespace Ribbon

inductive RTC (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (a : Nat) : RTC R a a
  | step {a b c : Nat} : R a b → RTC R b c → RTC R a c

theorem rtc_trans {R : Nat → Nat → Prop} {a b c : Nat}
    (h1 : RTC R a b) (h2 : RTC R b c) : RTC R a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact .step hab (ih h2)

theorem rtc_single {R : Nat → Nat → Prop} {a b : Nat} (h : R a b) : RTC R a b :=
  .step h (.refl b)

def SameOrbit (f : Nat → Nat) (a b : Nat) : Prop :=
  ∃ k : Nat, Nat.repeat f k a = b

theorem sameOrbit_refl (f : Nat → Nat) (a : Nat) : SameOrbit f a a :=
  ⟨0, rfl⟩

theorem repeat_add (f : Nat → Nat) (m n a : Nat) :
    Nat.repeat f (m + n) a = Nat.repeat f m (Nat.repeat f n a) := by
  induction m with
  | zero => simp [Nat.repeat]
  | succ m ih =>
    rw [Nat.succ_add]
    simp [Nat.repeat, ih]

theorem sameOrbit_trans {f : Nat → Nat} {a b c : Nat}
    (h1 : SameOrbit f a b) (h2 : SameOrbit f b c) : SameOrbit f a c := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k2 + k1, repeat_add f k2 k1 a⟩

theorem repeat_mem {S : List Nat} {f : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S) {a : Nat} (ha : a ∈ S) (k : Nat) :
    Nat.repeat f k a ∈ S := by
  induction k with
  | zero => exact ha
  | succ k ih => exact hf _ ih

theorem pigeonhole_list {l S : List Nat} (hsub : ∀ x ∈ l, x ∈ S) (hlen : S.length < l.length) :
    ∃ i j, i < j ∧ j < l.length ∧ l[i]? = l[j]? := by
  induction l generalizing S with
  | nil => simp at hlen
  | cons x xs ih =>
    by_cases hmem : x ∈ xs
    · obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, ?_⟩
      simp [hxj, hj]
    · have hxs_sub : ∀ y ∈ xs, y ∈ S.erase x := by
        intro y hy
        have hyS := hsub y (List.mem_cons_of_mem x hy)
        have hne : y ≠ x := fun h => hmem (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr hyS
      have hxS : x ∈ S := hsub x (List.mem_cons_self ..)
      have hpos : 0 < S.length := List.length_pos_of_mem hxS
      have hlen' : (S.erase x).length < xs.length := by
        have := List.length_erase_of_mem hxS
        simp at hlen
        omega
      obtain ⟨i, j, hij, hj, heq⟩ := ih hxs_sub hlen'
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, by simpa using heq⟩

theorem repeat_periodic {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S)
    (hfg : ∀ x ∈ S, g (f x) = x)
    {a : Nat} (ha : a ∈ S) :
    ∃ m > 0, Nat.repeat f m a = a := by
  let l := (List.range (S.length + 1)).map (fun k => Nat.repeat f k a)
  have hsub : ∀ x ∈ l, x ∈ S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact repeat_mem hf ha k
  have hlen : S.length < l.length := by simp [l]
  obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_list hsub hlen
  have hi_lt : i < S.length + 1 := by simp [l] at hj; omega
  have hj_lt : j < S.length + 1 := by simp [l] at hj; omega
  have heq' : Nat.repeat f i a = Nat.repeat f j a := by
    have h1 : l[i]? = some (Nat.repeat f i a) := by simp [l, hi_lt]
    have h2 : l[j]? = some (Nat.repeat f j a) := by simp [l, hj_lt]
    rw [h1, h2] at heq
    exact Option.some.inj heq
  refine ⟨j - i, by omega, ?_⟩
  have hcancel : ∀ n x y, x ∈ S → y ∈ S → Nat.repeat f n x = Nat.repeat f n y → x = y := by
    intro n
    induction n with
    | zero => intro x y _ _ h; exact h
    | succ n ih =>
      intro x y hx hy h
      have hinj : Nat.repeat f n x = Nat.repeat f n y := by
        have := congrArg g h
        simp only [Nat.repeat] at this
        rwa [hfg _ (repeat_mem hf hx n), hfg _ (repeat_mem hf hy n)] at this
      exact ih x y hx hy hinj
  have hsplit : Nat.repeat f j a = Nat.repeat f i (Nat.repeat f (j - i) a) := by
    rw [← repeat_add, show i + (j - i) = j by omega]
  rw [hsplit] at heq'
  exact (hcancel i a (Nat.repeat f (j - i) a) ha (repeat_mem hf ha (j - i)) heq').symm

theorem sameOrbit_symm {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S)
    (hfg : ∀ x ∈ S, g (f x) = x)
    {a b : Nat} (ha : a ∈ S) (h : SameOrbit f a b) : SameOrbit f b a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm, hper⟩ := repeat_periodic hf hfg ha
  have hmul : ∀ q, Nat.repeat f (q * m) a = a := by
    intro q
    induction q with
    | zero => simp [Nat.repeat]
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, repeat_add, ih, hper]
  let q := k / m + 1
  have hge : k ≤ q * m := by
    have := Nat.lt_div_mul_add (a := k) hm
    dsimp [q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨q * m - k, ?_⟩
  rw [← repeat_add, show q * m - k + k = q * m by omega, hmul q]

theorem sameOrbit_inv_iff {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S) (hg : ∀ x ∈ S, g x ∈ S)
    (hfg : ∀ x ∈ S, g (f x) = x) (hgf : ∀ x ∈ S, f (g x) = x)
    {a b : Nat} (ha : a ∈ S) (hb : b ∈ S) :
    SameOrbit g a b ↔ SameOrbit f a b := by
  have step : ∀ (f' g' : Nat → Nat), (∀ x ∈ S, f' x ∈ S) → (∀ x ∈ S, g' x ∈ S) →
      (∀ x ∈ S, g' (f' x) = x) → (∀ x ∈ S, f' (g' x) = x) →
      ∀ x ∈ S, ∀ y ∈ S, SameOrbit g' x y → SameOrbit f' x y := by
    intro f' g' hf' hg' hfg' hgf' x hx y _ h
    obtain ⟨k, rfl⟩ := h
    have back : SameOrbit f' (Nat.repeat g' k x) x := by
      refine ⟨k, ?_⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        change Nat.repeat f' (k + 1) (g' (Nat.repeat g' k x)) = x
        rw [repeat_add]
        change Nat.repeat f' k (f' (g' (Nat.repeat g' k x))) = x
        rw [hgf' _ (repeat_mem hg' hx k)]
        exact ih (repeat_mem hg' hx k)
    exact sameOrbit_symm hf' hfg' (repeat_mem hg' hx k) back
  exact ⟨step f g hf hg hfg hgf a ha b hb, step g f hg hf hgf hfg a ha b hb⟩

theorem min_nat {P : Nat → Prop} (hex : ∃ k, P k) : ∃ p, P p ∧ ∀ j < p, ¬ P j := by
  obtain ⟨k, hk⟩ := hex
  suffices h : ∀ n, (∃ m ≤ n, P m) → ∃ p, P p ∧ ∀ j < p, ¬ P j from h k ⟨k, Nat.le_refl k, hk⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨m, hm, hpm⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨0, hpm, fun _ hj => by omega⟩
  | succ n ih =>
    rintro ⟨m, hm, hpm⟩
    by_cases hle : ∃ m' ≤ n, P m'
    · exact ih hle
    · refine ⟨n + 1, ?_, fun j hj => fun hpj => hle ⟨j, by omega, hpj⟩⟩
      have hm_eq : m = n + 1 := by
        by_cases hlt : m ≤ n
        · exact (hle ⟨m, hlt, hpm⟩).elim
        · omega
      rwa [← hm_eq]

theorem le_of_inj {a b : Nat} (p : Nat → Nat)
    (hp : ∀ i < a, p i < b)
    (hinj : ∀ i < a, ∀ j < a, p i = p j → i = j) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have hlt' : b < a := Nat.lt_of_not_ge hlt
  let l := (List.range a).map p
  have hsub : ∀ x ∈ l, x ∈ List.range b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hp i (List.mem_range.mp hi))
  have hlen : (List.range b).length < l.length := by simp [l, hlt']
  obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_list hsub hlen
  have hi_lt : i < a := by simp [l] at hj; omega
  have hj_lt : j < a := by simp [l] at hj; omega
  have heq' : p i = p j := by
    have h1' : l[i]? = some (p i) := by simp [l, hi_lt]
    have h2' : l[j]? = some (p j) := by simp [l, hj_lt]
    rw [h1', h2'] at heq
    exact Option.some.inj heq
  have := hinj i hi_lt j hj_lt heq'
  omega

/-- `HasOrbits S f k` says that `f` has exactly `k` orbits on `S`. -/
def HasOrbits (S : List Nat) (f : Nat → Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat,
    (∀ x ∈ S, c x < k) ∧
    (∀ j < k, ∃ x ∈ S, c x = j) ∧
    (∀ x ∈ S, ∀ y ∈ S, c x = c y ↔ SameOrbit f x y)

theorem hasOrbits_unique {S : List Nat} {f : Nat → Nat} {k1 k2 : Nat}
    (h1 : HasOrbits S f k1) (h2 : HasOrbits S f k2) : k1 = k2 := by
  obtain ⟨c1, hb1, hs1, he1⟩ := h1
  obtain ⟨c2, hb2, hs2, he2⟩ := h2
  let φ : Nat → Nat := fun i =>
    if h : i < k1 then c2 (Classical.choose (hs1 i h)) else 0
  let ψ : Nat → Nat := fun j =>
    if h : j < k2 then c1 (Classical.choose (hs2 j h)) else 0
  have h12 : ∀ i < k1, ψ (φ i) = i := by
    intro i hi
    have hspec1 := Classical.choose_spec (hs1 i hi)
    have hlt2 : c2 (Classical.choose (hs1 i hi)) < k2 := hb2 _ hspec1.1
    simp only [φ, ψ, dite_eq_left hi, dite_eq_left hlt2]
    have hspec2 := Classical.choose_spec (hs2 (c2 (Classical.choose (hs1 i hi))) hlt2)
    have horb : SameOrbit f (Classical.choose (hs2 _ hlt2)) (Classical.choose (hs1 i hi)) :=
      (he2 _ hspec2.1 _ hspec1.1).mp hspec2.2
    rw [(he1 _ hspec2.1 _ hspec1.1).mpr horb, hspec1.2]
  have h21 : ∀ j < k2, φ (ψ j) = j := by
    intro j hj
    have hspec2 := Classical.choose_spec (hs2 j hj)
    have hlt1 : c1 (Classical.choose (hs2 j hj)) < k1 := hb1 _ hspec2.1
    simp only [φ, ψ, dite_eq_left hj, dite_eq_left hlt1]
    have hspec1 := Classical.choose_spec (hs1 (c1 (Classical.choose (hs2 j hj))) hlt1)
    have horb : SameOrbit f (Classical.choose (hs1 _ hlt1)) (Classical.choose (hs2 j hj)) :=
      (he1 _ hspec1.1 _ hspec2.1).mp hspec1.2
    rw [(he2 _ hspec1.1 _ hspec2.1).mpr horb, hspec2.2]
  have hle1 : k1 ≤ k2 := le_of_inj φ
    (fun i hi => by simp only [φ, dite_eq_left hi]; exact hb2 _ (Classical.choose_spec (hs1 i hi)).1)
    (fun i hi j hj heq => by have := congrArg ψ heq; rwa [h12 i hi, h12 j hj] at this)
  have hle2 : k2 ≤ k1 := le_of_inj ψ
    (fun j hj => by simp only [ψ, dite_eq_left hj]; exact hb1 _ (Classical.choose_spec (hs2 j hj)).1)
    (fun i hi j hj heq => by have := congrArg φ heq; rwa [h21 i hi, h21 j hj] at this)
  omega

theorem hasOrbits_exists {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S) (hfg : ∀ x ∈ S, g (f x) = x) :
    ∃ k, HasOrbits S f k := by
  classical
  suffices h : ∀ L : List Nat, (∀ x ∈ L, x ∈ S) →
      ∃ k, ∃ c : Nat → Nat,
        (∀ x ∈ L, c x < k) ∧
        (∀ j < k, ∃ x ∈ L, c x = j) ∧
        (∀ x ∈ L, ∀ y ∈ L, c x = c y ↔ SameOrbit f x y) by
    obtain ⟨k, c, h1, h2, h3⟩ := h S (fun _ hx => hx)
    exact ⟨k, c, h1, h2, h3⟩
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨0, fun _ => 0, by simp, by simp, by simp⟩
  | cons a L ih =>
    intro hsub
    have haS : a ∈ S := hsub a (List.mem_cons_self ..)
    obtain ⟨k, c, hb, hs, he⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem a hx))
    by_cases hex : ∃ y ∈ L, SameOrbit f a y
    · obtain ⟨y0, hy0, horb0⟩ := hex
      refine ⟨k, fun x => if x = a then c y0 else c x, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [hxa, hb y0 hy0]
        · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          simp [hxa, hb x hxL]
      · intro j hj
        obtain ⟨x, hxL, hcx⟩ := hs j hj
        refine ⟨x, List.mem_cons_of_mem a hxL, ?_⟩
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte]
          rw [← (he x hxL y0 hy0).mpr horb0, hcx]
        · simp [hxa, hcx]
      · intro x hx z hz
        by_cases hxa : x = a <;> by_cases hza : z = a
        · subst hxa; subst hza; simp [sameOrbit_refl]
        · subst hxa
          have hzL : z ∈ L := (List.mem_cons.mp hz).resolve_left hza
          simp only [↓reduceIte, hza, he y0 hy0 z hzL]
          exact ⟨fun h => sameOrbit_trans horb0 h,
                 fun h => sameOrbit_trans (sameOrbit_symm hf hfg haS horb0) h⟩
        · subst hza
          have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          simp only [↓reduceIte, hxa, he x hxL y0 hy0]
          exact ⟨fun h => sameOrbit_trans h (sameOrbit_symm hf hfg haS horb0),
                 fun h => sameOrbit_trans h horb0⟩
        · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          have hzL : z ∈ L := (List.mem_cons.mp hz).resolve_left hza
          simp [hxa, hza, he x hxL z hzL]
    · refine ⟨k + 1, fun x => if x = a then k else c x, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          simp only [ite_eq_right hxa]
          have := hb x hxL; omega
      · intro j hj
        by_cases hjk : j = k
        · exact ⟨a, List.mem_cons_self .., by simp [hjk]⟩
        · obtain ⟨x, hxL, hcx⟩ := hs j (by omega)
          have hxa : x ≠ a := fun h => hex ⟨x, hxL, h ▸ sameOrbit_refl f a⟩
          exact ⟨x, List.mem_cons_of_mem a hxL, by simp [hxa, hcx]⟩
      · intro x hx z hz
        by_cases hxa : x = a <;> by_cases hza : z = a
        · subst hxa; subst hza; simp [sameOrbit_refl]
        · subst hxa
          have hzL : z ∈ L := (List.mem_cons.mp hz).resolve_left hza
          have hlt := hb z hzL
          simp only [↓reduceIte, ite_eq_right hza]
          exact ⟨fun h => by omega, fun h => (hex ⟨z, hzL, h⟩).elim⟩
        · subst hza
          have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          have hlt := hb x hxL
          simp only [ite_eq_right hxa, ↓reduceIte]
          exact ⟨fun h => by omega, fun h => (hex ⟨x, hxL, sameOrbit_symm hf hfg (hsub x hx) h⟩).elim⟩
        · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          have hzL : z ∈ L := (List.mem_cons.mp hz).resolve_left hza
          simp [hxa, hza, he x hxL z hzL]

/-- Connected finite ribbon graph on a nodup list of darts. -/
structure Graph where
  darts : List Nat
  nodup : darts.Nodup
  nonempty : darts ≠ []
  mate : Nat → Nat
  rot : Nat → Nat
  rotInv : Nat → Nat
  mate_mem : ∀ x ∈ darts, mate x ∈ darts
  mate_inv : ∀ x ∈ darts, mate (mate x) = x
  mate_ne : ∀ x ∈ darts, mate x ≠ x
  rot_mem : ∀ x ∈ darts, rot x ∈ darts
  rotInv_mem : ∀ x ∈ darts, rotInv x ∈ darts
  rot_left : ∀ x ∈ darts, rotInv (rot x) = x
  rot_right : ∀ x ∈ darts, rot (rotInv x) = x
  conn : ∀ a ∈ darts, ∀ b ∈ darts,
    RTC (fun u v => u ∈ darts ∧ (v = mate u ∨ v = rot u)) a b

def Graph.face (G : Graph) (x : Nat) : Nat := G.rotInv (G.mate x)
def Graph.faceInv (G : Graph) (x : Nat) : Nat := G.mate (G.rot x)

theorem Graph.face_mem (G : Graph) {x : Nat} (hx : x ∈ G.darts) : G.face x ∈ G.darts :=
  G.rotInv_mem _ (G.mate_mem x hx)

theorem Graph.faceInv_mem (G : Graph) {x : Nat} (hx : x ∈ G.darts) : G.faceInv x ∈ G.darts :=
  G.mate_mem _ (G.rot_mem x hx)

theorem Graph.face_left (G : Graph) {x : Nat} (hx : x ∈ G.darts) : G.faceInv (G.face x) = x := by
  simp only [Graph.face, Graph.faceInv]
  rw [G.rot_right _ (G.mate_mem x hx), G.mate_inv x hx]

theorem Graph.face_right (G : Graph) {x : Nat} (hx : x ∈ G.darts) : G.face (G.faceInv x) = x := by
  simp only [Graph.face, Graph.faceInv]
  rw [G.mate_inv _ (G.rot_mem x hx), G.rot_left x hx]

theorem Graph.even_length (G : Graph) : ∃ E, G.darts.length = 2 * E ∧ 0 < E := by
  suffices h : ∀ n (L : List Nat), L.length = n → L.Nodup → (∀ x ∈ L, G.mate x ∈ L) →
      (∀ x ∈ L, G.mate (G.mate x) = x) → (∀ x ∈ L, G.mate x ≠ x) →
      ∃ E, L.length = 2 * E by
    obtain ⟨E, hE⟩ := h G.darts.length G.darts rfl G.nodup G.mate_mem G.mate_inv G.mate_ne
    refine ⟨E, hE, ?_⟩
    cases h0 : G.darts with
    | nil => exact (G.nonempty h0).elim
    | cons _ _ => rw [h0] at hE; simp at hE; omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hnd hmem hinv hne
    cases L with
    | nil => exact ⟨0, rfl⟩
    | cons a rest =>
      have ha : a ∈ a :: rest := List.mem_cons_self ..
      have hb : G.mate a ∈ a :: rest := hmem a ha
      have hab : G.mate a ≠ a := hne a ha
      have hb_rest : G.mate a ∈ rest := (List.mem_cons.mp hb).resolve_left hab
      let L' := rest.erase (G.mate a)
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have ha_nmem : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd' : L'.Nodup := hnd_rest.erase (G.mate a)
      have hpos : 0 < rest.length := List.length_pos_of_mem hb_rest
      have hlen' : L'.length < n := by
        have hlen_er := List.length_erase_of_mem hb_rest
        have : L'.length = rest.length - 1 := hlen_er
        simp only [List.length_cons] at hlen
        omega
      have hmem' : ∀ x ∈ L', G.mate x ∈ L' := by
        intro x hx
        have hx_rest : x ∈ rest := List.mem_of_mem_erase hx
        have hx_ne_b : x ≠ G.mate a := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd_rest) hx
        have hx_ne_a : x ≠ a := fun h => ha_nmem (h ▸ hx_rest)
        have hmx_in : G.mate x ∈ a :: rest := hmem x (List.mem_cons_of_mem a hx_rest)
        have hmx_ne_a : G.mate x ≠ a := fun h => hx_ne_b (by
          rw [← hinv x (List.mem_cons_of_mem a hx_rest), h])
        have hmx_ne_b : G.mate x ≠ G.mate a := fun h => hx_ne_a (by
          have := congrArg G.mate h
          rwa [hinv x (List.mem_cons_of_mem a hx_rest), hinv a ha] at this)
        exact (List.mem_erase_of_ne hmx_ne_b).mpr ((List.mem_cons.mp hmx_in).resolve_left hmx_ne_a)
      obtain ⟨E', hE'⟩ := ih L'.length hlen' L' rfl hnd' hmem'
        (fun x hx => hinv x (List.mem_cons_of_mem a (List.mem_of_mem_erase hx)))
        (fun x hx => hne x (List.mem_cons_of_mem a (List.mem_of_mem_erase hx)))
      have hlen_er := List.length_erase_of_mem hb_rest
      refine ⟨E' + 1, ?_⟩
      simp only [List.length_cons]
      have : L'.length = rest.length - 1 := hlen_er
      omega

private theorem mem_erase2_iff {S : List Nat} (hnd : S.Nodup) {a b x : Nat} :
    x ∈ (S.erase a).erase b ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
  have hnd1 : (S.erase a).Nodup := hnd.erase a
  constructor
  · intro hx
    have hxb : x ≠ b := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hx)
    have hx1 : x ∈ S.erase a := List.mem_of_mem_erase hx
    have hxa : x ≠ a := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hx1)
    exact ⟨List.mem_of_mem_erase hx1, hxa, hxb⟩
  · rintro ⟨hx, hxa, hxb⟩
    exact (List.mem_erase_of_ne hxb).mpr ((List.mem_erase_of_ne hxa).mpr hx)

private theorem length_erase2 {S : List Nat} {a b : Nat}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ((S.erase a).erase b).length + 2 = S.length := by
  have hb1 : b ∈ S.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have h1 := List.length_erase_of_mem ha
  have h2 := List.length_erase_of_mem hb1
  have hp1 : 0 < S.length := List.length_pos_of_mem ha
  have hp2 : 0 < (S.erase a).length := List.length_pos_of_mem hb1
  omega

/-- Skip `{a, b}` in a bijection `f` on `S`. -/
private def skip2 (f : Nat → Nat) (a b : Nat) (x : Nat) : Nat :=
  let y := f x
  if y == a || y == b then
    let z := f y
    if z == a || z == b then f z else z
  else y

private theorem skip2_props {S : List Nat} (hnd : S.Nodup) {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S)
    (hfg : ∀ x ∈ S, g (f x) = x) (hgf : ∀ x ∈ S, f (g x) = x)
    {a b : Nat} (ha : a ∈ S) (hb : b ∈ S)
    (hno1a : f a ≠ a) (hno1b : f b ≠ b)
    (hno2 : ¬ (f a = b ∧ f b = a)) :
    let S' := (S.erase a).erase b
    (∀ x ∈ S', skip2 f a b x ∈ S') ∧
    (∀ x ∈ S', skip2 g a b (skip2 f a b x) = x) ∧
    (∀ x ∈ S', ∀ y ∈ S', SameOrbit (skip2 f a b) x y ↔ SameOrbit f x y) ∧
    (∀ z ∈ S, ∃ x ∈ S', SameOrbit f z x) := by
  have finj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := fun x hx y hy h => by
    have := congrArg g h; rwa [hfg x hx, hfg y hy] at this
  have hgn1a : g a ≠ a := fun h => hno1a (by have := congrArg f h; rw [hgf a ha] at this; exact this.symm)
  have hgn1b : g b ≠ b := fun h => hno1b (by have := congrArg f h; rw [hgf b hb] at this; exact this.symm)
  have hgn2 : ¬ (g a = b ∧ g b = a) := fun ⟨h1, h2⟩ =>
    hno2 ⟨by have := congrArg f h2; rw [hgf b hb] at this; exact this.symm,
          by have := congrArg f h1; rw [hgf a ha] at this; exact this.symm⟩
  have step_mem : ∀ (f' g' : Nat → Nat),
      (∀ x ∈ S, f' x ∈ S) → (∀ x ∈ S, g' (f' x) = x) →
      f' a ≠ a → f' b ≠ b → ¬ (f' a = b ∧ f' b = a) →
      ∀ x ∈ (S.erase a).erase b, skip2 f' a b x ∈ (S.erase a).erase b := by
    intro f' g' hf' hfg' hn1a hn1b hn2 x hx
    have ⟨hxS, hxa, hxb⟩ := (mem_erase2_iff hnd).mp hx
    have inj' : ∀ u ∈ S, ∀ v ∈ S, f' u = f' v → u = v := fun u hu v hv h => by
      have := congrArg g' h; rwa [hfg' u hu, hfg' v hv] at this
    rw [mem_erase2_iff hnd]
    unfold skip2
    by_cases h1 : (f' x == a || f' x == b) = true
    · simp only [h1, ↓reduceIte]
      have hy : f' x = a ∨ f' x = b := by simpa using h1
      by_cases h2 : (f' (f' x) == a || f' (f' x) == b) = true
      · simp only [h2, ↓reduceIte]
        have hz : f' (f' x) = a ∨ f' (f' x) = b := by simpa using h2
        refine ⟨hf' _ (hf' _ (hf' _ hxS)), ?_, ?_⟩
        · intro heq
          rcases hy with hya | hyb <;> rcases hz with hza | hzb
          · rw [hya] at hza; exact hn1a hza
          · have hzb' : f' (f' x) = b := hzb; rw [hya] at hzb; rw [hzb'] at heq; exact hn2 ⟨hzb, heq⟩
          · have hza' : f' (f' x) = a := hza; rw [hyb] at hza; rw [hza'] at heq; exact hn1a heq
          · rw [hyb] at hzb; exact hn1b hzb
        · intro heq
          rcases hy with hya | hyb <;> rcases hz with hza | hzb
          · rw [hya] at hza; exact hn1a hza
          · have hzb' : f' (f' x) = b := hzb; rw [hya] at hzb; rw [hzb'] at heq; exact hn1b heq
          · have hza' : f' (f' x) = a := hza; rw [hyb] at hza; rw [hza'] at heq; exact hn2 ⟨heq, hza⟩
          · rw [hyb] at hzb; exact hn1b hzb
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hne : f' (f' x) ≠ a ∧ f' (f' x) ≠ b := by simpa using h2
        exact ⟨hf' _ (hf' _ hxS), hne.1, hne.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hne : f' x ≠ a ∧ f' x ≠ b := by simpa using h1
      exact ⟨hf' _ hxS, hne.1, hne.2⟩
  have hmem_f := step_mem f g hf hfg hno1a hno1b hno2
  have hinv_fg : ∀ x ∈ (S.erase a).erase b, skip2 g a b (skip2 f a b x) = x := by
    intro x hx
    have ⟨hxS, hxa, hxb⟩ := (mem_erase2_iff hnd).mp hx
    unfold skip2
    by_cases h1 : (f x == a || f x == b) = true
    · simp only [h1, ↓reduceIte]
      have hy : f x = a ∨ f x = b := by simpa using h1
      by_cases h2 : (f (f x) == a || f (f x) == b) = true
      · simp only [h2, ↓reduceIte]
        have hz : f (f x) = a ∨ f (f x) = b := by simpa using h2
        have hgf3 : g (f (f (f x))) = f (f x) := hfg _ (hf _ (hf _ hxS))
        have hgf2 : g (f (f x)) = f x := hfg _ (hf _ hxS)
        have hgf1 : g (f x) = x := hfg _ hxS
        simp [hgf3, h2, hgf2, h1, hgf1]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hgf2 : g (f (f x)) = f x := hfg _ (hf _ hxS)
        have hgf1 : g (f x) = x := hfg _ hxS
        have hne : (x == a || x == b) = false := by simp [hxa, hxb]
        simp [hgf2, h1, hgf1, hne]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hgf1 : g (f x) = x := hfg _ hxS
      have hne : (x == a || x == b) = false := by simp [hxa, hxb]
      simp [hgf1, hne]
  have skip2_orb : ∀ u, SameOrbit f u (skip2 f a b u) := by
    intro u
    unfold skip2
    by_cases h1 : (f u == a || f u == b) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (f (f u) == a || f (f u) == b) = true
      · simp only [h2, ↓reduceIte]; exact ⟨3, rfl⟩
      · have h2f : (f (f u) == a || f (f u) == b) = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte]; exact ⟨2, rfl⟩
    · have h1f : (f u == a || f u == b) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact ⟨1, rfl⟩
  have hsame : ∀ x ∈ (S.erase a).erase b, ∀ y ∈ (S.erase a).erase b,
      SameOrbit (skip2 f a b) x y ↔ SameOrbit f x y := by
    intro x hx y hy
    constructor
    · rintro ⟨k, hk⟩
      rw [← hk]
      clear hk y hy
      induction k with
      | zero => exact sameOrbit_refl f x
      | succ k ih => exact sameOrbit_trans ih (skip2_orb _)
    · rintro ⟨k, rfl⟩
      -- Walk k steps of f, collapsing steps that land in {a, b}
      have walk : ∀ n u, u ∈ (S.erase a).erase b →
          Nat.repeat f n u ∈ (S.erase a).erase b →
          SameOrbit (skip2 f a b) u (Nat.repeat f n u) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro u hu hres
          cases n with
          | zero => exact sameOrbit_refl _ u
          | succ n' =>
            have hfu_eq : Nat.repeat f (n' + 1) u = Nat.repeat f n' (f u) := by
              rw [show n' + 1 = n' + 1 from rfl, repeat_add]; rfl
            by_cases h1 : (f u == a || f u == b) = true
            · cases n' with
              | zero =>
                have ⟨_, hne1, hne2⟩ := (mem_erase2_iff hnd).mp hres
                simp [Nat.repeat] at hne1 hne2
                have : f u = a ∨ f u = b := by simpa using h1
                rcases this with h | h <;> contradiction
              | succ n'' =>
                by_cases h2 : (f (f u) == a || f (f u) == b) = true
                · cases n'' with
                  | zero =>
                    have ⟨_, hne1, hne2⟩ := (mem_erase2_iff hnd).mp hres
                    simp [Nat.repeat] at hne1 hne2
                    have : f (f u) = a ∨ f (f u) = b := by simpa using h2
                    rcases this with h | h <;> contradiction
                  | succ n''' =>
                    have hsk : skip2 f a b u = f (f (f u)) := by simp [skip2, h1, h2]
                    have hrew : Nat.repeat f (n''' + 3) u = Nat.repeat f n''' (skip2 f a b u) := by
                      rw [hsk, show n''' + 3 = n''' + 3 from rfl, repeat_add]; rfl
                    rw [hrew] at hres ⊢
                    exact sameOrbit_trans ⟨1, rfl⟩ (ih n''' (by omega) _ (hmem_f u hu) hres)
                · have hsk : skip2 f a b u = f (f u) := by simp [skip2, h1, h2]
                  have hrew : Nat.repeat f (n'' + 2) u = Nat.repeat f n'' (skip2 f a b u) := by
                    rw [hsk, repeat_add]; rfl
                  rw [hrew] at hres ⊢
                  exact sameOrbit_trans ⟨1, rfl⟩ (ih n'' (by omega) _ (hmem_f u hu) hres)
            · have hsk : skip2 f a b u = f u := by simp [skip2, h1]
              rw [hfu_eq, ← hsk] at hres ⊢
              exact sameOrbit_trans ⟨1, rfl⟩ (ih n' (by omega) _ (hmem_f u hu) hres)
      exact walk k x hx hy
  have hhit : ∀ z ∈ S, ∃ x ∈ (S.erase a).erase b, SameOrbit f z x := by
    intro z hz
    by_cases hza : z = a
    · rw [hza]
      by_cases hfa : f a = b
      · refine ⟨f b, (mem_erase2_iff hnd).mpr ⟨hf b hb, ?_, hno1b⟩, ⟨2, by simp [Nat.repeat, hfa]⟩⟩
        intro hfb; exact hno2 ⟨hfa, hfb⟩
      · exact ⟨f a, (mem_erase2_iff hnd).mpr ⟨hf a ha, hno1a, hfa⟩, ⟨1, rfl⟩⟩
    · by_cases hzb : z = b
      · rw [hzb]
        by_cases hfb : f b = a
        · refine ⟨f a, (mem_erase2_iff hnd).mpr ⟨hf a ha, hno1a, ?_⟩, ⟨2, by simp [Nat.repeat, hfb]⟩⟩
          intro hfa; exact hno2 ⟨hfa, hfb⟩
        · exact ⟨f b, (mem_erase2_iff hnd).mpr ⟨hf b hb, hfb, hno1b⟩, ⟨1, rfl⟩⟩
      · exact ⟨z, (mem_erase2_iff hnd).mpr ⟨hz, hza, hzb⟩, sameOrbit_refl f z⟩
  exact ⟨hmem_f, hinv_fg, hsame, hhit⟩

private theorem hasOrbits_of_skip {S S' : List Nat} {f f' : Nat → Nat} {k : Nat}
    (hsub : ∀ x ∈ S', x ∈ S)
    (heq : ∀ x ∈ S', ∀ y ∈ S', SameOrbit f' x y ↔ SameOrbit f x y)
    (hhit : ∀ z ∈ S, ∃ x ∈ S', SameOrbit f z x)
    (h : HasOrbits S f k) : HasOrbits S' f' k := by
  obtain ⟨c, hb, hs, he⟩ := h
  refine ⟨c, fun x hx => hb x (hsub x hx), ?_, ?_⟩
  · intro j hj
    obtain ⟨z, hz, hcz⟩ := hs j hj
    obtain ⟨x, hx, hzx⟩ := hhit z hz
    exact ⟨x, hx, ((he z hz x (hsub x hx)).mpr hzx).symm.trans hcz⟩
  · intro x hx y hy
    exact (he x (hsub x hx) y (hsub y hy)).trans (heq x hx y hy).symm

/-- Multiplying a bijection by a transposition `(a b)` of elements in different orbits
merges their two orbits into one, lowering the orbit count by 1. -/
private theorem hasOrbits_merge_swap {S : List Nat} {f g : Nat → Nat} {a b : Nat} {V : Nat}
    (hf : ∀ x ∈ S, f x ∈ S) (hfg : ∀ x ∈ S, g (f x) = x)
    (ha : a ∈ S) (hb : b ∈ S) (hdiff : ¬ SameOrbit f a b)
    (hV : HasOrbits S f V) :
    let sw := fun x => if x == a then b else if x == b then a else x
    0 < V ∧ HasOrbits S (fun x => f (sw x)) (V - 1) := by
  intro sw
  have hab : a ≠ b := fun h => hdiff (h ▸ sameOrbit_refl f a)
  have hsw_mem : ∀ x ∈ S, sw x ∈ S := by
    intro x hx; simp only [sw]
    split; exact hb; split; exact ha; exact hx
  have hsw_inv : ∀ x, sw (sw x) = x := by
    intro x; simp only [sw]
    by_cases hxa : x = a
    · subst hxa; simp [hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp
      · simp [hxa, hxb]
  let f1 := fun x => f (sw x)
  let g1 := fun x => sw (g x)
  have hf1 : ∀ x ∈ S, f1 x ∈ S := fun x hx => hf _ (hsw_mem x hx)
  have hf1g1 : ∀ x ∈ S, g1 (f1 x) = x := fun x hx => by
    simp only [f1, g1]; rw [hfg _ (hsw_mem x hx), hsw_inv]
  -- Key orbit relation: SameOrbit f1 x y ↔ SameOrbit f x y ∨ (x in a's orbit ∧ y in b's) ∨ (x in b's ∧ y in a's)
  have orb_ab : SameOrbit f1 a b := by
    obtain ⟨m, hm, hper⟩ := repeat_periodic hf hfg hb
    -- Walk f from f b = f1 a until returning to b
    have walk : ∀ k, (∀ j, 0 < j → j ≤ k → Nat.repeat f j b ≠ b) →
        Nat.repeat f1 k (f b) = Nat.repeat f (k + 1) b := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.repeat]
      | succ k ih =>
        intro hne
        have hprev := ih (fun j hj1 hj2 => hne j hj1 (by omega))
        rw [show Nat.repeat f1 (k + 1) (f b) = f1 (Nat.repeat f1 k (f b)) from rfl, hprev]
        have hnb : Nat.repeat f (k + 1) b ≠ b := hne (k + 1) (by omega) (by omega)
        have hna : Nat.repeat f (k + 1) b ≠ a := fun heq =>
          hdiff (sameOrbit_symm hf hfg hb ⟨k + 1, heq⟩)
        have hsw_id : sw (Nat.repeat f (k + 1) b) = Nat.repeat f (k + 1) b := by
          simp [sw, hna, hnb]
        simp only [f1, hsw_id]
        rfl
    -- Find smallest positive period p of b under f
    obtain ⟨p, ⟨hp_pos, hp_eq⟩, hp_min_raw⟩ := min_nat (P := fun p => 0 < p ∧ Nat.repeat f p b = b) ⟨m, hm, hper⟩
    have hp_min : ∀ j, 0 < j → j < p → Nat.repeat f j b ≠ b := fun j hj1 hj2 heq =>
      hp_min_raw j hj2 ⟨hj1, heq⟩
    have hfb : f1 a = f b := by simp [f1, sw]
    refine ⟨p, ?_⟩
    have h1 : Nat.repeat f1 p a = Nat.repeat f1 (p - 1) (f1 a) := by
      rw [show p = (p - 1) + 1 by omega, repeat_add]; rfl
    rw [h1, hfb, walk (p - 1) (fun j hj1 hj2 => hp_min j hj1 (by omega))]
    rw [show p - 1 + 1 = p by omega, hp_eq]
  have step_f_to_f1 : ∀ x ∈ S, SameOrbit f1 x (f x) ∨ (SameOrbit f1 x a ∧ SameOrbit f1 (f x) b) ∨
      (SameOrbit f1 x b ∧ SameOrbit f1 (f x) a) := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa]
      have hba : SameOrbit f1 b a := sameOrbit_symm hf1 hf1g1 ha orb_ab
      exact .inr (.inl ⟨sameOrbit_refl f1 a,
        sameOrbit_symm hf1 hf1g1 hb ⟨1, by simp [Nat.repeat, f1, sw, hab.symm]⟩⟩)
    · by_cases hxb : x = b
      · rw [hxb]
        exact .inr (.inr ⟨sameOrbit_refl f1 b,
          sameOrbit_symm hf1 hf1g1 ha ⟨1, by simp [Nat.repeat, f1, sw]⟩⟩)
      · exact .inl ⟨1, by simp [Nat.repeat, f1, sw, hxa, hxb]⟩
  have hmerge : ∀ x ∈ S, ∀ y ∈ S, SameOrbit f1 x y ↔
      SameOrbit f x y ∨ (SameOrbit f x a ∧ SameOrbit f y b) ∨ (SameOrbit f x b ∧ SameOrbit f y a) := by
    intro x hx y hy
    have f_implies_f1 : ∀ u ∈ S, ∀ v ∈ S, SameOrbit f u v → SameOrbit f1 u v := by
      intro u hu v _ h
      obtain ⟨k, rfl⟩ := h
      induction k with
      | zero => exact sameOrbit_refl f1 u
      | succ k ih =>
        have hmem_k := repeat_mem hf hu k
        have hba : SameOrbit f1 b a := sameOrbit_symm hf1 hf1g1 ha orb_ab
        rcases step_f_to_f1 _ hmem_k with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact sameOrbit_trans (ih hmem_k) h1
        · exact sameOrbit_trans (ih hmem_k) (sameOrbit_trans h1 (sameOrbit_trans orb_ab (sameOrbit_symm hf1 hf1g1 (hf _ hmem_k) h2)))
        · exact sameOrbit_trans (ih hmem_k) (sameOrbit_trans h1 (sameOrbit_trans hba (sameOrbit_symm hf1 hf1g1 (hf _ hmem_k) h2)))
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact .inl (sameOrbit_refl f x)
      | succ k ih =>
        have hmem_k := repeat_mem hf1 hx k
        have ih' := ih hmem_k
        let u := Nat.repeat f1 k x
        have step_u : SameOrbit f u (f1 u) ∨
            (SameOrbit f u a ∧ SameOrbit f (f1 u) b) ∨
            (SameOrbit f u b ∧ SameOrbit f (f1 u) a) := by
          by_cases hua : u = a
          · rw [hua]
            exact .inr (.inl ⟨sameOrbit_refl f a, sameOrbit_symm hf hfg hb ⟨1, by simp [Nat.repeat, f1, sw]⟩⟩)
          · by_cases hub : u = b
            · rw [hub]
              exact .inr (.inr ⟨sameOrbit_refl f b, sameOrbit_symm hf hfg ha ⟨1, by simp [Nat.repeat, f1, sw, hab.symm]⟩⟩)
            · exact .inl ⟨1, by simp [Nat.repeat, f1, sw, hua, hub]⟩
        have hsym : ∀ {p q}, p ∈ S → SameOrbit f p q → SameOrbit f q p :=
          fun hp h => sameOrbit_symm hf hfg hp h
        have hf1u : f1 u ∈ S := hf1 u hmem_k
        rcases ih' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases step_u with s | ⟨s1, s2⟩ | ⟨s1, s2⟩
        · exact .inl (sameOrbit_trans h s)
        · exact .inr (.inl ⟨sameOrbit_trans h s1, s2⟩)
        · exact .inr (.inr ⟨sameOrbit_trans h s1, s2⟩)
        · exact .inr (.inl ⟨h1, sameOrbit_trans (hsym hmem_k s) h2⟩)
        · exact (hdiff (sameOrbit_trans (hsym hmem_k s1) h2)).elim
        · exact .inl (sameOrbit_trans h1 (hsym hf1u s2))
        · exact .inr (.inr ⟨h1, sameOrbit_trans (hsym hmem_k s) h2⟩)
        · exact .inl (sameOrbit_trans h1 (hsym hf1u s2))
        · exact (hdiff (sameOrbit_trans (hsym hmem_k h2) s1)).elim
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact f_implies_f1 x hx y hy h
      · exact sameOrbit_trans (f_implies_f1 x hx a ha h1)
          (sameOrbit_trans orb_ab (sameOrbit_symm hf1 hf1g1 hy (f_implies_f1 y hy b hb h2)))
      · exact sameOrbit_trans (f_implies_f1 x hx b hb h1)
          (sameOrbit_trans (sameOrbit_symm hf1 hf1g1 ha orb_ab)
            (sameOrbit_symm hf1 hf1g1 hy (f_implies_f1 y hy a ha h2)))
  -- Now recolor V → V - 1 by collapsing c b onto c a
  obtain ⟨c, hb_c, hs_c, he_c⟩ := hV
  have hca_lt : c a < V := hb_c a ha
  have hcb_lt : c b < V := hb_c b hb
  have hcab : c a ≠ c b := fun h => hdiff ((he_c a ha b hb).mp h)
  have hV_ge2 : 2 ≤ V := by omega
  -- Swap c b to V - 1 first, then map V - 1 to the image of c a
  let top := V - 1
  let perm : Nat → Nat := fun j =>
    if j == c b then top else if j == top then c b else j
  have hperm_lt : ∀ j < V, perm j < V := by
    intro j hj; simp only [perm]; split; omega; split; omega; exact hj
  have hperm_inv : ∀ j, perm (perm j) = j := by
    intro j; simp only [perm]
    by_cases h1 : j = c b
    · subst h1; by_cases h2 : c b = top <;> simp [h2]
    · by_cases h2 : j = top
      · subst h2; simp [h1]
      · simp [h1, h2]
  let a' := perm (c a)
  have ha'_lt : a' < top := by
    have hlt := hperm_lt (c a) hca_lt
    have hne : a' ≠ top := by
      intro heq
      have := congrArg perm heq
      rw [hperm_inv] at this
      have hpt : perm top = c b := by
        simp only [perm]
        by_cases h : top = c b <;> simp [h]
      rw [hpt] at this
      exact hcab this
    omega
  let c1 : Nat → Nat := fun x =>
    let p := perm (c x)
    if p == top then a' else p
  refine ⟨by omega, c1, ?_, ?_, ?_⟩
  · intro x hx
    simp only [c1]
    have hp := hperm_lt (c x) (hb_c x hx)
    by_cases htop : perm (c x) = top
    · simp only [htop, beq_self_eq_true, ↓reduceIte]; exact ha'_lt
    · have hbf : (perm (c x) == top) = false := beq_false_of_ne htop
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      omega
  · intro j hj
    have hjV : j < V := by omega
    obtain ⟨x, hx, hcx⟩ := hs_c (perm j) (hperm_lt j hjV)
    refine ⟨x, hx, ?_⟩
    simp only [c1, hcx, hperm_inv]
    have hne : j ≠ top := by omega
    simp [hne]
  · intro x hx y hy
    rw [hmerge x hx y hy]
    simp only [c1]
    have hpx_top : perm (c x) = top ↔ c x = c b := by
      constructor
      · intro h; have := congrArg perm h; rw [hperm_inv] at this
        have hpt : perm top = c b := by simp only [perm]; by_cases h0 : top = c b <;> simp [h0]
        rwa [hpt] at this
      · intro h; rw [h]; simp [perm]
    have hpy_top : perm (c y) = top ↔ c y = c b := by
      constructor
      · intro h; have := congrArg perm h; rw [hperm_inv] at this
        have hpt : perm top = c b := by simp only [perm]; by_cases h0 : top = c b <;> simp [h0]
        rwa [hpt] at this
      · intro h; rw [h]; simp [perm]
    have hpx_a : perm (c x) = a' ↔ c x = c a := by
      constructor
      · intro h; have := congrArg perm h; rwa [hperm_inv, hperm_inv] at this
      · intro h; rw [h]
    have hpy_a : perm (c y) = a' ↔ c y = c a := by
      constructor
      · intro h; have := congrArg perm h; rwa [hperm_inv, hperm_inv] at this
      · intro h; rw [h]
    have hpx_py : perm (c x) = perm (c y) ↔ c x = c y := by
      constructor
      · intro h; have := congrArg perm h; rwa [hperm_inv, hperm_inv] at this
      · intro h; rw [h]
    rw [← he_c x hx y hy, ← he_c x hx a ha, ← he_c y hy b hb, ← he_c x hx b hb, ← he_c y hy a ha]
    by_cases hx1 : perm (c x) = top <;> by_cases hy1 : perm (c y) = top
    · simp only [hx1, hy1, beq_self_eq_true, ↓reduceIte, true_iff]
      exact .inl ((hpx_top.mp hx1).trans (hpy_top.mp hy1).symm)
    · simp only [hx1, hy1, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
      rw [eq_comm, hpy_a]
      have hxb := hpx_top.mp hx1
      have hyb : c y ≠ c b := fun h => hy1 (hpy_top.mpr h)
      constructor
      · intro h; exact .inr (.inr ⟨hxb, h⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨_, h2⟩)
        · exact (hyb (h.symm.trans hxb)).elim
        · exact (hyb h2).elim
        · exact h2
    · simp only [hx1, hy1, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
      rw [hpx_a]
      have hyb := hpy_top.mp hy1
      have hxb : c x ≠ c b := fun h => hx1 (hpx_top.mpr h)
      constructor
      · intro h; exact .inr (.inl ⟨h, hyb⟩)
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact (hxb (h.trans hyb)).elim
        · exact h1
        · exact (hxb h1).elim
    · simp only [hx1, hy1, beq_iff_eq, ↓reduceIte, hpx_py]
      have hxb : c x ≠ c b := fun h => hx1 (hpx_top.mpr h)
      have hyb : c y ≠ c b := fun h => hy1 (hpy_top.mpr h)
      constructor
      · intro h; exact .inl h
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h
        · exact (hyb h2).elim
        · exact (hxb h1).elim

/-- Euler's upper bound for every connected finite ribbon graph: `V + F ≤ E + 2`. -/
theorem euler_le_two (G : Graph) (V F : Nat)
    (hV : HasOrbits G.darts G.rot V) (hF : HasOrbits G.darts G.face F) :
    V + F ≤ G.darts.length / 2 + 2 := by
  suffices h : ∀ m (G : Graph) (V F : Nat), G.darts.length = m →
      HasOrbits G.darts G.rot V → HasOrbits G.darts G.face F →
      V + F ≤ G.darts.length / 2 + 2 from h G.darts.length G V F rfl hV hF
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G V F hlen hV hF
    obtain ⟨E, hE, hEpos⟩ := G.even_length
    have hm : m = 2 * E := hlen.symm.trans hE
    -- Base case: E = 1 (2 darts)
    by_cases hE1 : E = 1
    · have hlen2 : G.darts.length = 2 := by omega
      cases hd : G.darts with
      | nil => rw [hd] at hlen2; simp at hlen2
      | cons a rest =>
        cases rest with
        | nil => rw [hd] at hlen2; simp at hlen2
        | cons b rest' =>
          cases rest' with
          | cons _ _ => rw [hd] at hlen2; simp at hlen2
          | nil =>
            have ha : a ∈ G.darts := by rw [hd]; simp
            have hb : b ∈ G.darts := by rw [hd]; simp
            have hab : a ≠ b := by
              have := G.nodup; rw [hd] at this; exact fun h => (List.nodup_cons.mp this).1 (by simp [h])
            have hma : G.mate a = b := by
              have hm_in := G.mate_mem a ha
              rw [hd] at hm_in
              rcases List.mem_cons.mp hm_in with h | h
              · exact (G.mate_ne a ha h).elim
              · exact List.mem_singleton.mp h
            have hmb : G.mate b = a := by rw [← hma, G.mate_inv a ha]
            have hra : G.rot a = a ∨ G.rot a = b := by
              have h := G.rot_mem a ha; rw [hd] at h; simpa using h
            rcases hra with hra | hra
            · have hrb : G.rot b = b := by
                have h := G.rot_mem b hb; rw [hd] at h
                rcases List.mem_cons.mp h with h1 | h1
                · have := congrArg G.rotInv (h1.trans hra.symm)
                  rw [G.rot_left b hb, G.rot_left a ha] at this
                  exact (hab this.symm).elim
                · exact List.mem_singleton.mp h1
              have hria : G.rotInv a = a := by have := congrArg G.rotInv hra; rw [G.rot_left a ha] at this; exact this.symm
              have hrib : G.rotInv b = b := by have := congrArg G.rotInv hrb; rw [G.rot_left b hb] at this; exact this.symm
              have hV2 : HasOrbits G.darts G.rot 2 := by
                refine ⟨fun x => if x == a then 0 else 1, ?_, ?_, ?_⟩
                · intro x _; by_cases hxa : x = a <;> simp [hxa]
                · intro j hj
                  by_cases h0 : j = 0
                  · exact ⟨a, ha, by simp [h0]⟩
                  · exact ⟨b, hb, by simp [hab.symm]; omega⟩
                · intro x hx y hy
                  rw [hd] at hx hy
                  rcases List.mem_cons.mp hx with hxa | hxb <;>
                  rcases List.mem_cons.mp hy with hya | hyb
                  · rw [hxa, hya]; simp [sameOrbit_refl]
                  · rw [hxa, List.mem_singleton.mp hyb]
                    have hbf : (b == a) = false := beq_false_of_ne hab.symm
                    simp only [beq_self_eq_true, hbf, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by omega, fun ⟨k, hk⟩ => by
                      have hfix : ∀ n, Nat.repeat G.rot n a = a := by
                        intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, hra]
                      exact (hab ((hfix k).symm.trans hk)).elim⟩
                  · rw [List.mem_singleton.mp hxb, hya]
                    have hbf : (b == a) = false := beq_false_of_ne hab.symm
                    simp only [hbf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by omega, fun ⟨k, hk⟩ => by
                      have hfix : ∀ n, Nat.repeat G.rot n b = b := by
                        intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, hrb]
                      exact (hab.symm ((hfix k).symm.trans hk)).elim⟩
                  · rw [List.mem_singleton.mp hxb, List.mem_singleton.mp hyb]
                    simp [sameOrbit_refl]
              have hF1 : HasOrbits G.darts G.face 1 := by
                refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun j hj => ⟨a, ha, (Nat.lt_one_iff.mp hj).symm⟩, ?_⟩
                intro x hx y hy
                simp only [true_iff]
                have hfa : G.face a = b := by simp [Graph.face, hma, hrib]
                have hfb : G.face b = a := by simp [Graph.face, hmb, hria]
                rw [hd] at hx hy
                rcases List.mem_cons.mp hx with hxa | hxb <;>
                rcases List.mem_cons.mp hy with hya | hyb
                · rw [hxa, hya]; exact sameOrbit_refl _ a
                · rw [hxa, List.mem_singleton.mp hyb]; exact ⟨1, hfa⟩
                · rw [List.mem_singleton.mp hxb, hya]; exact ⟨1, hfb⟩
                · rw [List.mem_singleton.mp hxb, List.mem_singleton.mp hyb]; exact sameOrbit_refl _ b
              have hVeq := hasOrbits_unique hV hV2
              have hFeq := hasOrbits_unique hF hF1
              simp only [List.length_cons, List.length_nil]
              omega
            · have hrb : G.rot b = a := by
                have h := G.rot_mem b hb; rw [hd] at h
                rcases List.mem_cons.mp h with h1 | h1
                · exact h1
                · have h1' := List.mem_singleton.mp h1
                  have := congrArg G.rotInv (hra.trans h1'.symm)
                  rw [G.rot_left a ha, G.rot_left b hb] at this
                  exact (hab this).elim
              have hria : G.rotInv a = b := by have := congrArg G.rotInv hrb; rw [G.rot_left b hb] at this; exact this.symm
              have hrib : G.rotInv b = a := by have := congrArg G.rotInv hra; rw [G.rot_left a ha] at this; exact this.symm
              have hV1 : HasOrbits G.darts G.rot 1 := by
                refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun j hj => ⟨a, ha, (Nat.lt_one_iff.mp hj).symm⟩, ?_⟩
                intro x hx y hy
                simp only [true_iff]
                rw [hd] at hx hy
                rcases List.mem_cons.mp hx with hxa | hxb <;>
                rcases List.mem_cons.mp hy with hya | hyb
                · rw [hxa, hya]; exact sameOrbit_refl _ a
                · rw [hxa, List.mem_singleton.mp hyb]; exact ⟨1, hra⟩
                · rw [List.mem_singleton.mp hxb, hya]; exact ⟨1, hrb⟩
                · rw [List.mem_singleton.mp hxb, List.mem_singleton.mp hyb]; exact sameOrbit_refl _ b
              have hF2 : HasOrbits G.darts G.face 2 := by
                have hfa : G.face a = a := by simp [Graph.face, hma, hrib]
                have hfb : G.face b = b := by simp [Graph.face, hmb, hria]
                refine ⟨fun x => if x == a then 0 else 1, ?_, ?_, ?_⟩
                · intro x _; by_cases hxa : x = a <;> simp [hxa]
                · intro j hj
                  by_cases h0 : j = 0
                  · exact ⟨a, ha, by simp [h0]⟩
                  · exact ⟨b, hb, by simp [hab.symm]; omega⟩
                · intro x hx y hy
                  rw [hd] at hx hy
                  rcases List.mem_cons.mp hx with hxa | hxb <;>
                  rcases List.mem_cons.mp hy with hya | hyb
                  · rw [hxa, hya]; simp [sameOrbit_refl]
                  · rw [hxa, List.mem_singleton.mp hyb]
                    have hbf : (b == a) = false := beq_false_of_ne hab.symm
                    simp only [beq_self_eq_true, hbf, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by omega, fun ⟨k, hk⟩ => by
                      have hfix : ∀ n, Nat.repeat G.face n a = a := by
                        intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, hfa]
                      exact (hab ((hfix k).symm.trans hk)).elim⟩
                  · rw [List.mem_singleton.mp hxb, hya]
                    have hbf : (b == a) = false := beq_false_of_ne hab.symm
                    simp only [hbf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by omega, fun ⟨k, hk⟩ => by
                      have hfix : ∀ n, Nat.repeat G.face n b = b := by
                        intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, hfb]
                      exact (hab.symm ((hfix k).symm.trans hk)).elim⟩
                  · rw [List.mem_singleton.mp hxb, List.mem_singleton.mp hyb]
                    simp [sameOrbit_refl]
              have hVeq := hasOrbits_unique hV hV1
              have hFeq := hasOrbits_unique hF hF2
              simp only [List.length_cons, List.length_nil]
              omega
    -- Inductive step: E ≥ 2 (at least 4 darts)
    have hE2 : 2 ≤ E := by omega
    by_cases hnonloop : ∃ a ∈ G.darts, ¬ SameOrbit G.rot a (G.mate a)
    · -- Case 1: contract non-loop edge (a, b)
      obtain ⟨a, ha, hdiff⟩ := hnonloop
      let b := G.mate a
      have hb : b ∈ G.darts := G.mate_mem a ha
      have hab : a ≠ b := (G.mate_ne a ha).symm
      let S' := (G.darts.erase a).erase b
      have hlen' : S'.length + 2 = G.darts.length := length_erase2 ha hb hab
      have hnd' : S'.Nodup := (G.nodup.erase a).erase b
      have hne' : S' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'; omega
      let sw := fun x => if x == a then b else if x == b then a else x
      let r1 := fun x => G.rot (sw x)
      let r1Inv := fun x => sw (G.rotInv x)
      have hsw_mem : ∀ x ∈ G.darts, sw x ∈ G.darts := by
        intro x hx; simp only [sw]; split; exact hb; split; exact ha; exact hx
      have hsw_inv : ∀ x, sw (sw x) = x := by
        intro x; simp only [sw]
        by_cases h1 : x = a
        · subst h1; simp [hab.symm]
        · by_cases h2 : x = b
          · subst h2; simp
          · simp [h1, h2]
      have hr1_mem : ∀ x ∈ G.darts, r1 x ∈ G.darts := fun x hx => G.rot_mem _ (hsw_mem x hx)
      have hr1Inv_mem : ∀ x ∈ G.darts, r1Inv x ∈ G.darts := fun x hx => hsw_mem _ (G.rotInv_mem x hx)
      have hr1_left : ∀ x ∈ G.darts, r1Inv (r1 x) = x := fun x hx => by
        simp only [r1, r1Inv]; rw [G.rot_left _ (hsw_mem x hx), hsw_inv]
      have hr1_right : ∀ x ∈ G.darts, r1 (r1Inv x) = x := fun x hx => by
        simp only [r1, r1Inv]; rw [hsw_inv, G.rot_right x hx]
      -- r1 has no 1-cycle or 2-cycle on {a, b}
      have hr1_n1a : r1 a ≠ a := fun h => by
        have : G.rot b = a := by simpa [r1, sw] using h
        exact hdiff (sameOrbit_symm G.rot_mem G.rot_left hb ⟨1, this⟩)
      have hr1_n1b : r1 b ≠ b := fun h => by
        have : G.rot a = b := by simpa [r1, sw, hab.symm] using h
        exact hdiff ⟨1, this⟩
      have hr1_n2 : ¬ (r1 a = b ∧ r1 b = a) := fun ⟨h1, h2⟩ => by
        have hrb : G.rot b = b := by simpa [r1, sw] using h1
        have hra : G.rot a = a := by simpa [r1, sw, hab.symm] using h2
        -- Then {a, b} is closed under mate and rot, contradicting connectedness since |darts| ≥ 4
        have hclosed : ∀ u v, RTC (fun x y => x ∈ G.darts ∧ (y = G.mate x ∨ y = G.rot x)) u v →
            (u = a ∨ u = b) → (v = a ∨ v = b) := by
          intro u v hr hu
          induction hr with
          | refl _ => exact hu
          | step hstep _ ih' =>
            apply ih'
            rcases hu with rfl | rfl
            · rcases hstep.2 with rfl | rfl
              · exact .inr rfl
              · exact .inl hra
            · rcases hstep.2 with rfl | rfl
              · exact .inl (G.mate_inv a ha)
              · exact .inr hrb
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil S' hne'
        have ⟨hcS, hca, hcb⟩ := (mem_erase2_iff G.nodup).mp hc
        rcases hclosed a c (G.conn a ha c hcS) (.inl rfl) with h | h
        · exact hca h
        · exact hcb h
      -- face also has no 1-cycle or 2-cycle on {a, b}
      have hf_n1a : G.face a ≠ a := fun h => by
        have h' : G.rotInv b = a := by simpa [Graph.face, b] using h
        have : G.rot a = b := by rw [← h', G.rot_right b hb]
        exact hdiff ⟨1, this⟩
      have hf_n1b : G.face b ≠ b := fun h => by
        have h' : G.rotInv a = b := by simpa [Graph.face, b, G.mate_inv a ha] using h
        have : G.rot b = a := by rw [← h', G.rot_right a ha]
        exact hdiff (sameOrbit_symm G.rot_mem G.rot_left hb ⟨1, this⟩)
      have hf_n2 : ¬ (G.face a = b ∧ G.face b = a) := fun ⟨h1, h2⟩ => by
        have hrb : G.rot b = b := by
          have : G.rotInv b = b := by simpa [Graph.face, b] using h1
          conv => lhs; rw [← this]
          exact G.rot_right b hb
        have hra : G.rot a = a := by
          have : G.rotInv a = a := by simpa [Graph.face, b, G.mate_inv a ha] using h2
          conv => lhs; rw [← this]
          exact G.rot_right a ha
        exact hr1_n2 ⟨by simpa [r1, sw] using hrb, by simpa [r1, sw, hab.symm] using hra⟩
      obtain ⟨hrot'_mem, hrot'_left, hrot'_orb, hrot'_hit⟩ :=
        skip2_props G.nodup hr1_mem hr1_left hr1_right ha hb hr1_n1a hr1_n1b hr1_n2
      have hr1Inv_n1a : r1Inv a ≠ a := fun h => hr1_n1a (by have := congrArg r1 h; rw [hr1_right a ha] at this; exact this.symm)
      have hr1Inv_n1b : r1Inv b ≠ b := fun h => hr1_n1b (by have := congrArg r1 h; rw [hr1_right b hb] at this; exact this.symm)
      have hr1Inv_n2 : ¬ (r1Inv a = b ∧ r1Inv b = a) := fun ⟨h1, h2⟩ =>
        hr1_n2 ⟨by have := congrArg r1 h2; rw [hr1_right b hb] at this; exact this.symm,
                by have := congrArg r1 h1; rw [hr1_right a ha] at this; exact this.symm⟩
      obtain ⟨hrotInv'_mem, hrot'_right, _, _⟩ :=
        skip2_props G.nodup hr1Inv_mem hr1_right hr1_left ha hb hr1Inv_n1a hr1Inv_n1b hr1Inv_n2
      obtain ⟨_, _, hface_skip_orb, hface_skip_hit⟩ :=
        skip2_props G.nodup (fun x hx => G.face_mem hx)
          (fun x hx => G.face_left hx) (fun x hx => G.face_right hx) ha hb hf_n1a hf_n1b hf_n2
      have hmate'_mem : ∀ x ∈ S', G.mate x ∈ S' := by
        intro x hx
        have ⟨hxS, hxa, hxb⟩ := (mem_erase2_iff G.nodup).mp hx
        refine (mem_erase2_iff G.nodup).mpr ⟨G.mate_mem x hxS, ?_, ?_⟩
        · intro heq; exact hxb (by rw [← G.mate_inv x hxS, heq])
        · intro heq; exact hxa (by
            have := congrArg G.mate heq
            rwa [G.mate_inv x hxS, G.mate_inv a ha] at this)
      -- Connectedness of G'
      have hconn' : ∀ x ∈ S', ∀ y ∈ S',
          RTC (fun u v => u ∈ S' ∧ (v = G.mate u ∨ v = skip2 r1 a b u)) x y := by
        -- Every step in G (mate or rot) preserves reachability in G' via projection to S'
        -- Map any dart z ∈ G.darts to its first forward r1-hit in S'
        have proj_ex : ∀ z ∈ G.darts, ∃ w ∈ S', SameOrbit r1 z w := hrot'_hit
        let proj : Nat → Nat := fun z =>
          if z == a || z == b then
            let y := r1 z
            if y == a || y == b then r1 y else y
          else z
        have proj_mem : ∀ z ∈ G.darts, proj z ∈ S' := by
          intro z hz
          simp only [proj]
          by_cases h1 : (z == a || z == b) = true
          · simp only [h1, ↓reduceIte]
            have hz' : z = a ∨ z = b := by simpa using h1
            by_cases h2 : (r1 z == a || r1 z == b) = true
            · simp only [h2, ↓reduceIte]
              have hr' : r1 z = a ∨ r1 z = b := by simpa using h2
              refine (mem_erase2_iff G.nodup).mpr ⟨hr1_mem _ (hr1_mem z hz), ?_, ?_⟩
              · intro heq; rcases hz' with rfl | rfl <;> rcases hr' with h | h
                · exact hr1_n1a h
                · rw [h] at heq; exact hr1_n2 ⟨h, heq⟩
                · rw [h] at heq; exact hr1_n1a heq
                · exact hr1_n1b h
              · intro heq; rcases hz' with rfl | rfl <;> rcases hr' with h | h
                · exact hr1_n1a h
                · rw [h] at heq; exact hr1_n1b heq
                · rw [h] at heq; exact hr1_n2 ⟨heq, h⟩
                · exact hr1_n1b h
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              have hne : r1 z ≠ a ∧ r1 z ≠ b := by simpa using h2
              exact (mem_erase2_iff G.nodup).mpr ⟨hr1_mem z hz, hne.1, hne.2⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            have hne : z ≠ a ∧ z ≠ b := by simpa using h1
            exact (mem_erase2_iff G.nodup).mpr ⟨hz, hne.1, hne.2⟩
        have proj_id : ∀ z ∈ S', proj z = z := by
          intro z hz
          have ⟨_, hza, hzb⟩ := (mem_erase2_iff G.nodup).mp hz
          simp [proj, hza, hzb]
        have proj_orb : ∀ z ∈ G.darts, SameOrbit r1 z (proj z) := by
          intro z _
          simp only [proj]
          split
          · split
            · exact ⟨2, rfl⟩
            · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
        have rtc_of_r1 : ∀ u ∈ S', ∀ v ∈ S', SameOrbit r1 u v →
            RTC (fun p q => p ∈ S' ∧ (q = G.mate p ∨ q = skip2 r1 a b p)) u v := by
          intro u hu v hv h
          obtain ⟨k, hk⟩ := (hrot'_orb u hu v hv).mpr h
          rw [← hk]
          clear hk v hv h
          induction k with
          | zero => exact .refl u
          | succ k ihk =>
            exact rtc_trans ihk (rtc_single ⟨repeat_mem hrot'_mem hu k, .inr rfl⟩)
        have orb_r1_ab : SameOrbit r1 a b := by
          obtain ⟨m0, hm0, hper0⟩ := repeat_periodic G.rot_mem G.rot_left hb
          obtain ⟨p, ⟨hp_pos, hp_eq⟩, hp_min_raw⟩ := min_nat (P := fun p => 0 < p ∧ Nat.repeat G.rot p b = b) ⟨m0, hm0, hper0⟩
          have hp_min : ∀ j, 0 < j → j < p → Nat.repeat G.rot j b ≠ b := fun j hj1 hj2 heq =>
            hp_min_raw j hj2 ⟨hj1, heq⟩
          have walk : ∀ k, k < p → Nat.repeat r1 k (G.rot b) = Nat.repeat G.rot (k + 1) b := by
            intro k
            induction k with
            | zero => intro _; simp [Nat.repeat]
            | succ k ihk =>
              intro hkp
              rw [show Nat.repeat r1 (k + 1) (G.rot b) = r1 (Nat.repeat r1 k (G.rot b)) from rfl,
                  ihk (by omega)]
              have hnb : Nat.repeat G.rot (k + 1) b ≠ b := hp_min (k + 1) (by omega) hkp
              have hna : Nat.repeat G.rot (k + 1) b ≠ a := fun heq =>
                hdiff (sameOrbit_symm G.rot_mem G.rot_left hb ⟨k + 1, heq⟩)
              have hsw_id : sw (Nat.repeat G.rot (k + 1) b) = Nat.repeat G.rot (k + 1) b := by
                simp [sw, hna, hnb]
              simp only [r1, hsw_id]; rfl
          refine ⟨p, ?_⟩
          have h1 : Nat.repeat r1 p a = Nat.repeat r1 (p - 1) (r1 a) := by
            rw [show p = (p - 1) + 1 by omega, repeat_add]; rfl
          rw [h1, show r1 a = G.rot b by simp [r1, sw], walk (p - 1) (by omega),
              show p - 1 + 1 = p by omega, hp_eq]
        intro x hx y hy
        have hpath := G.conn x ((mem_erase2_iff G.nodup).mp hx).1 y ((mem_erase2_iff G.nodup).mp hy).1
        rw [← proj_id x hx, ← proj_id y hy]
        have hyS := ((mem_erase2_iff G.nodup).mp hy).1
        clear hx hy
        induction hpath with
        | refl u => exact .refl (proj u)
        | step hst rest ihp =>
          rename_i u v w
          have huS : u ∈ G.darts := hst.1
          have hvS : v ∈ G.darts := by
            rcases hst.2 with rfl | rfl
            · exact G.mate_mem u huS
            · exact G.rot_mem u huS
          have hstep' : RTC (fun p q => p ∈ S' ∧ (q = G.mate p ∨ q = skip2 r1 a b p)) (proj u) (proj v) := by
            rcases hst.2 with rfl | rfl
            · by_cases huab : u = a ∨ u = b
              · apply rtc_of_r1 _ (proj_mem u huS) _ (proj_mem (G.mate u) hvS)
                have hba : SameOrbit r1 b a := sameOrbit_symm hr1_mem hr1_left ha orb_r1_ab
                rcases huab with hua | hub
                · rw [hua]
                  exact sameOrbit_trans (sameOrbit_symm hr1_mem hr1_left ha (proj_orb a ha))
                    (sameOrbit_trans orb_r1_ab (proj_orb b hb))
                · rw [hub, show G.mate b = a from G.mate_inv a ha]
                  exact sameOrbit_trans (sameOrbit_symm hr1_mem hr1_left hb (proj_orb b hb))
                    (sameOrbit_trans hba (proj_orb a ha))
              · have hu' : u ∈ S' := (mem_erase2_iff G.nodup).mpr ⟨huS, fun h => huab (.inl h), fun h => huab (.inr h)⟩
                have hmu' : G.mate u ∈ S' := hmate'_mem u hu'
                rw [proj_id u hu', proj_id (G.mate u) hmu']
                exact rtc_single ⟨hu', .inl rfl⟩
            · apply rtc_of_r1 _ (proj_mem u huS) _ (proj_mem (G.rot u) hvS)
              have hba : SameOrbit r1 b a := sameOrbit_symm hr1_mem hr1_left ha orb_r1_ab
              have hur : SameOrbit r1 u (G.rot u) := by
                by_cases hua : u = a
                · subst hua
                  exact sameOrbit_trans orb_r1_ab ⟨1, by simp [Nat.repeat, r1, sw, hab.symm]⟩
                · by_cases hub : u = b
                  · subst hub
                    exact sameOrbit_trans hba ⟨1, by simp [Nat.repeat, r1, sw]⟩
                  · exact ⟨1, by simp [Nat.repeat, r1, sw, hua, hub]⟩
              exact sameOrbit_trans (sameOrbit_symm hr1_mem hr1_left huS (proj_orb u huS))
                (sameOrbit_trans hur (proj_orb (G.rot u) hvS))
          exact rtc_trans hstep' (ihp hyS)
      let G' : Graph := {
        darts := S'
        nodup := hnd'
        nonempty := hne'
        mate := G.mate
        rot := skip2 r1 a b
        rotInv := skip2 r1Inv a b
        mate_mem := hmate'_mem
        mate_inv := fun x hx => G.mate_inv x ((mem_erase2_iff G.nodup).mp hx).1
        mate_ne := fun x hx => G.mate_ne x ((mem_erase2_iff G.nodup).mp hx).1
        rot_mem := hrot'_mem
        rotInv_mem := hrotInv'_mem
        rot_left := hrot'_left
        rot_right := hrot'_right
        conn := hconn'
      }
      -- Check G'.face x = skip2 G.face a b x on S'
      have hface'_eq : ∀ x ∈ S', G'.face x = skip2 G.face a b x := by
        intro x hx
        have ⟨hxS, hxa, hxb⟩ := (mem_erase2_iff G.nodup).mp hx
        have h1 : r1Inv (G.mate x) = sw (G.face x) := rfl
        have hfa : r1Inv b = sw (G.face a) := rfl
        have hfb : r1Inv a = sw (G.face b) := by simp [r1Inv, Graph.face, b, G.mate_inv a ha]
        show skip2 r1Inv a b (G.mate x) = skip2 G.face a b x
        unfold skip2
        rw [h1]
        by_cases hfxa : G.face x = a
        · rw [hfxa]
          have hsw_a : sw a = b := by simp [sw]
          rw [hsw_a]
          simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, hfa]
          by_cases hfab : G.face a = b
          · rw [hfab]
            have hsw_b : sw b = a := by simp [sw, hab.symm]
            rw [hsw_b]
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, hfb]
            have hfb_na : G.face b ≠ a := fun h => hf_n2 ⟨hfab, h⟩
            have hfb_nb : G.face b ≠ b := hf_n1b
            simp [sw, hfb_na, hfb_nb]
          · have hfa_na : G.face a ≠ a := hf_n1a
            have hsw_fa : sw (G.face a) = G.face a := by simp [sw, hfa_na, hfab]
            rw [hsw_fa]
            simp [hfa_na, hfab]
        · by_cases hfxb : G.face x = b
          · rw [hfxb]
            have hsw_b : sw b = a := by simp [sw, hab.symm]
            rw [hsw_b]
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, hfb]
            by_cases hfba : G.face b = a
            · rw [hfba]
              have hsw_a : sw a = b := by simp [sw]
              rw [hsw_a]
              simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, hfa]
              have hfa_nb : G.face a ≠ b := fun h => hf_n2 ⟨h, hfba⟩
              have hfa_na : G.face a ≠ a := hf_n1a
              simp [sw, hfa_na, hfa_nb]
            · have hfb_nb : G.face b ≠ b := hf_n1b
              have hsw_fb : sw (G.face b) = G.face b := by simp [sw, hfba, hfb_nb]
              rw [hsw_fb]
              simp [hfba, hfb_nb]
          · have hsw_fx : sw (G.face x) = G.face x := by simp [sw, hfxa, hfxb]
            rw [hsw_fx]
            simp [hfxa, hfxb]
      have hface'_same : ∀ x ∈ S', ∀ y ∈ S', SameOrbit G'.face x y ↔ SameOrbit G.face x y := by
        intro x hx y hy
        have hrep : ∀ k, Nat.repeat G'.face k x = Nat.repeat (skip2 G.face a b) k x := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            show G'.face (Nat.repeat G'.face k x) = skip2 G.face a b (Nat.repeat (skip2 G.face a b) k x)
            rw [ihk]
            exact hface'_eq _ (repeat_mem (fun u hu => by rw [← hface'_eq u hu]; exact G'.face_mem hu) hx k)
        constructor
        · rintro ⟨k, hk⟩; exact (hface_skip_orb x hx y hy).mp ⟨k, (hrep k).symm.trans hk⟩
        · intro h; obtain ⟨k, hk⟩ := (hface_skip_orb x hx y hy).mpr h; exact ⟨k, (hrep k).trans hk⟩
      have ⟨hV_pos, hV1⟩ := hasOrbits_merge_swap G.rot_mem G.rot_left ha hb hdiff hV
      have hV' : HasOrbits G'.darts G'.rot (V - 1) :=
        hasOrbits_of_skip (fun x hx => ((mem_erase2_iff G.nodup).mp hx).1) hrot'_orb hrot'_hit hV1
      have hF' : HasOrbits G'.darts G'.face F :=
        hasOrbits_of_skip (fun x hx => ((mem_erase2_iff G.nodup).mp hx).1) hface'_same hface_skip_hit hF
      have hrec := ih G'.darts.length (by show S'.length < m; omega) G' (V - 1) F rfl hV' hF'
      show V + F ≤ G.darts.length / 2 + 2
      have hlenG' : G'.darts.length = S'.length := rfl
      omega
    · -- Case 2: every edge is a self-loop, so V = 1
      have hall_loop : ∀ x ∈ G.darts, SameOrbit G.rot x (G.mate x) := by
        intro x hx; exact Classical.byContradiction fun h => hnonloop ⟨x, hx, h⟩
      -- By connectedness, all darts lie in a single rot-orbit (V = 1)
      have hall_rot : ∀ x ∈ G.darts, ∀ y ∈ G.darts, SameOrbit G.rot x y := by
        intro x hx y hy
        have hp := G.conn x hx y hy
        clear hx hy
        induction hp with
        | refl u => exact sameOrbit_refl G.rot u
        | @step u v _ hst _ ihp =>
          have huv : SameOrbit G.rot u v := by
            rcases hst.2 with h1 | h1
            · rw [h1]; exact hall_loop u hst.1
            · rw [h1]; exact ⟨1, rfl⟩
          exact sameOrbit_trans huv ihp
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil G.darts G.nonempty
      have hV1 : HasOrbits G.darts G.rot 1 :=
        ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun j hj => ⟨a, ha, (Nat.lt_one_iff.mp hj).symm⟩,
         fun x hx y hy => by simp [hall_rot x hx y hy]⟩
      have hV_eq1 : V = 1 := hasOrbits_unique hV hV1
      let b := G.mate a
      have hb : b ∈ G.darts := G.mate_mem a ha
      have hab : a ≠ b := (G.mate_ne a ha).symm
      let S' := (G.darts.erase a).erase b
      have hlen' : S'.length + 2 = G.darts.length := length_erase2 ha hb hab
      have hnd' : S'.Nodup := (G.nodup.erase a).erase b
      have hne' : S' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'; omega
      -- Since G.rot has a single orbit of size ≥ 4, it has no 1-cycle or 2-cycle on {a, b}
      have hrot_n1a : G.rot a ≠ a := fun h => by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil S' hne'
        have ⟨hcS, hca, _⟩ := (mem_erase2_iff G.nodup).mp hc
        obtain ⟨k, hk⟩ := hall_rot a ha c hcS
        have hfix : ∀ n, Nat.repeat G.rot n a = a := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, h]
        exact hca (hk.symm.trans (hfix k))
      have hrot_n1b : G.rot b ≠ b := fun h => by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil S' hne'
        have ⟨hcS, _, hcb⟩ := (mem_erase2_iff G.nodup).mp hc
        obtain ⟨k, hk⟩ := hall_rot b hb c hcS
        have hfix : ∀ n, Nat.repeat G.rot n b = b := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [Nat.repeat, ihn, h]
        exact hcb (hk.symm.trans (hfix k))
      have hrot_n2 : ¬ (G.rot a = b ∧ G.rot b = a) := fun ⟨h1, h2⟩ => by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil S' hne'
        have ⟨hcS, hca, hcb⟩ := (mem_erase2_iff G.nodup).mp hc
        obtain ⟨k, hk⟩ := hall_rot a ha c hcS
        have hab_orb : ∀ n, Nat.repeat G.rot n a = a ∨ Nat.repeat G.rot n a = b := by
          intro n
          induction n with
          | zero => exact .inl rfl
          | succ n ihn =>
            rcases ihn with h | h
            · exact .inr (by rw [Nat.repeat, h, h1])
            · exact .inl (by rw [Nat.repeat, h, h2])
        rcases hab_orb k with h | h
        · exact hca (hk.symm.trans h)
        · exact hcb (hk.symm.trans h)
      obtain ⟨hrot'_mem, hrot'_left, hrot'_orb, _⟩ :=
        skip2_props G.nodup G.rot_mem G.rot_left G.rot_right ha hb hrot_n1a hrot_n1b hrot_n2
      have hrotInv_n1a : G.rotInv a ≠ a := fun h => hrot_n1a (by have := congrArg G.rot h; rw [G.rot_right a ha] at this; exact this.symm)
      have hrotInv_n1b : G.rotInv b ≠ b := fun h => hrot_n1b (by have := congrArg G.rot h; rw [G.rot_right b hb] at this; exact this.symm)
      have hrotInv_n2 : ¬ (G.rotInv a = b ∧ G.rotInv b = a) := fun ⟨h1, h2⟩ =>
        hrot_n2 ⟨by have := congrArg G.rot h2; rw [G.rot_right b hb] at this; exact this.symm,
                 by have := congrArg G.rot h1; rw [G.rot_right a ha] at this; exact this.symm⟩
      obtain ⟨hrotInv'_mem, hrot'_right, _, _⟩ :=
        skip2_props G.nodup G.rotInv_mem G.rot_right G.rot_left ha hb hrotInv_n1a hrotInv_n1b hrotInv_n2
      have hmate'_mem : ∀ x ∈ S', G.mate x ∈ S' := by
        intro x hx
        have ⟨hxS, hxa, hxb⟩ := (mem_erase2_iff G.nodup).mp hx
        refine (mem_erase2_iff G.nodup).mpr ⟨G.mate_mem x hxS, ?_, ?_⟩
        · intro heq; exact hxb (by rw [← G.mate_inv x hxS, heq])
        · intro heq; exact hxa (by
            have := congrArg G.mate heq
            rwa [G.mate_inv x hxS, G.mate_inv a ha] at this)
      have hconn' : ∀ x ∈ S', ∀ y ∈ S',
          RTC (fun u v => u ∈ S' ∧ (v = G.mate u ∨ v = skip2 G.rot a b u)) x y := by
        intro x hx y hy
        obtain ⟨k, hk⟩ := (hrot'_orb x hx y hy).mpr (hall_rot x ((mem_erase2_iff G.nodup).mp hx).1
          y ((mem_erase2_iff G.nodup).mp hy).1)
        rw [← hk]
        clear hk y hy
        induction k with
        | zero => exact .refl x
        | succ k ihk => exact rtc_trans ihk (rtc_single ⟨repeat_mem hrot'_mem hx k, .inr rfl⟩)
      let G' : Graph := {
        darts := S'
        nodup := hnd'
        nonempty := hne'
        mate := G.mate
        rot := skip2 G.rot a b
        rotInv := skip2 G.rotInv a b
        mate_mem := hmate'_mem
        mate_inv := fun x hx => G.mate_inv x ((mem_erase2_iff G.nodup).mp hx).1
        mate_ne := fun x hx => G.mate_ne x ((mem_erase2_iff G.nodup).mp hx).1
        rot_mem := hrot'_mem
        rotInv_mem := hrotInv'_mem
        rot_left := hrot'_left
        rot_right := hrot'_right
        conn := hconn'
      }
      obtain ⟨F', hF'⟩ := hasOrbits_exists (fun x hx => G'.face_mem hx) (fun x hx => G'.face_left hx)
      have hV1' : HasOrbits G'.darts G'.rot 1 := by
        obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil S' hne'
        exact ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun j hj => ⟨c0, hc0, (Nat.lt_one_iff.mp hj).symm⟩,
          fun x hx y hy => by
            simp only [true_iff]
            exact (hrot'_orb x hx y hy).mpr (hall_rot x ((mem_erase2_iff G.nodup).mp hx).1
              y ((mem_erase2_iff G.nodup).mp hy).1)⟩
      have hrec := ih G'.darts.length (by show S'.length < m; omega) G' 1 F' rfl hV1' hF'
      -- Now prove F ≤ F' + 1 by counting untouched face orbits avoiding {a, b}
      obtain ⟨c, hb_c, hs_c, he_c⟩ := hF
      obtain ⟨c', hb_c', hs_c', he_c'⟩ := hF'
      -- For any x ∈ G.darts whose face-orbit avoids a and b, G'.face matches G.face on the whole orbit
      have untouched : ∀ x ∈ G.darts, c x ≠ c a → c x ≠ c b →
          x ∈ S' ∧ ∀ k, Nat.repeat G'.face k x = Nat.repeat G.face k x := by
        intro x hx hxa hxb
        have hmem_k : ∀ k, Nat.repeat G.face k x ∈ S' := by
          intro k
          have hkS := repeat_mem (fun u hu => G.face_mem hu) hx k
          have hck : c (Nat.repeat G.face k x) = c x :=
            (he_c _ hkS x hx).mpr (sameOrbit_symm (fun u hu => G.face_mem hu) (fun u hu => G.face_left hu) hx ⟨k, rfl⟩)
          refine (mem_erase2_iff G.nodup).mpr ⟨hkS, ?_, ?_⟩
          · intro h; rw [h] at hck; exact hxa hck.symm
          · intro h; rw [h] at hck; exact hxb hck.symm
        refine ⟨hmem_k 0, ?_⟩
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          show G'.face (Nat.repeat G'.face k x) = G.face (Nat.repeat G.face k x)
          rw [ihk]
          have hnext := hmem_k (k + 1)
          have ⟨_, hna, hnb⟩ := (mem_erase2_iff G.nodup).mp hnext
          show skip2 G.rotInv a b (G.mate (Nat.repeat G.face k x)) = G.rotInv (G.mate (Nat.repeat G.face k x))
          simp [skip2, show G.rotInv (G.mate (Nat.repeat G.face k x)) = Nat.repeat G.face (k + 1) x from rfl, hna, hnb]
      have untouched_orb : ∀ x ∈ G.darts, c x ≠ c a → c x ≠ c b →
          ∀ y ∈ S', SameOrbit G'.face x y → SameOrbit G.face x y := by
        intro x hx hxa hxb y _ ⟨k, hk⟩
        exact ⟨k, ((untouched x hx hxa hxb).2 k).symm.trans hk⟩
      have hF_le : F ≤ F' + 1 := by
        by_cases hcab : c a = c b
        · -- F - 1 untouched colors inject into Fin F'
          have hca_lt : c a < F := hb_c a ha
          let lift : Nat → Nat := fun i => if i < c a then i else i + 1
          have hlift_lt : ∀ i < F - 1, lift i < F := by
            intro i hi; simp only [lift]; split <;> omega
          have hlift_ne : ∀ i < F - 1, lift i ≠ c a := by
            intro i hi; simp only [lift]; split <;> omega
          let p : Nat → Nat := fun i =>
            if h : i < F - 1 then c' (Classical.choose (hs_c (lift i) (hlift_lt i h))) else 0
          have hle := le_of_inj (a := F - 1) (b := F') p
            (fun i hi => by
              simp only [p, dite_eq_left hi]
              have hspec := Classical.choose_spec (hs_c (lift i) (hlift_lt i hi))
              have hna : c (Classical.choose (hs_c (lift i) (hlift_lt i hi))) ≠ c a := by
                rw [hspec.2]; exact hlift_ne i hi
              exact hb_c' _ (untouched _ hspec.1 hna (hcab ▸ hna)).1)
            (fun i hi j hj heq => by
              simp only [p, dite_eq_left hi, dite_eq_left hj] at heq
              have hsi := Classical.choose_spec (hs_c (lift i) (hlift_lt i hi))
              have hsj := Classical.choose_spec (hs_c (lift j) (hlift_lt j hj))
              have hnia : c (Classical.choose (hs_c (lift i) (hlift_lt i hi))) ≠ c a := by
                rw [hsi.2]; exact hlift_ne i hi
              have hnja : c (Classical.choose (hs_c (lift j) (hlift_lt j hj))) ≠ c a := by
                rw [hsj.2]; exact hlift_ne j hj
              have hxi' := (untouched _ hsi.1 hnia (hcab ▸ hnia)).1
              have hxj' := (untouched _ hsj.1 hnja (hcab ▸ hnja)).1
              have horb' := (he_c' _ hxi' _ hxj').mp heq
              have horb := untouched_orb _ hsi.1 hnia (hcab ▸ hnia) _ hxj' horb'
              have hceq := (he_c _ hsi.1 _ hsj.1).mpr horb
              rw [hsi.2, hsj.2] at hceq
              simp only [lift] at hceq
              by_cases h1 : i < c a <;> by_cases h2 : j < c a <;>
                simp only [h1, h2, ↓reduceIte] at hceq <;> omega)
          omega
        · -- c a ≠ c b: F - 2 untouched colors plus one dart in S' from a's or b's orbit inject into Fin F'
          have hca_lt : c a < F := hb_c a ha
          have hcb_lt : c b < F := hb_c b hb
          -- There exists w ∈ S' with c w = c a ∨ c w = c b
          have hex_w : ∃ w ∈ S', c w = c a ∨ c w = c b := by
            by_cases hfa : G.face a = a
            · by_cases hfb : G.face b = b
              · -- Then rot a = b and rot b = a, contradicting hrot_n2
                have hra : G.rot a = b := by
                  have : G.rotInv b = a := by simpa [Graph.face, b] using hfa
                  rw [← this, G.rot_right b hb]
                have hrb : G.rot b = a := by
                  have : G.rotInv a = b := by simpa [Graph.face, b, G.mate_inv a ha] using hfb
                  rw [← this, G.rot_right a ha]
                exact (hrot_n2 ⟨hra, hrb⟩).elim
              · have hfb_ne_a : G.face b ≠ a := fun h => hcab ((he_c b hb a ha).mpr ⟨1, h⟩).symm
                refine ⟨G.face b, (mem_erase2_iff G.nodup).mpr ⟨G.face_mem hb, hfb_ne_a, hfb⟩, .inr ?_⟩
                exact ((he_c b hb (G.face b) (G.face_mem hb)).mpr ⟨1, rfl⟩).symm
            · have hfa_ne_b : G.face a ≠ b := fun h => hcab ((he_c a ha b hb).mpr ⟨1, h⟩)
              refine ⟨G.face a, (mem_erase2_iff G.nodup).mpr ⟨G.face_mem ha, hfa, hfa_ne_b⟩, .inl ?_⟩
              exact ((he_c a ha (G.face a) (G.face_mem ha)).mpr ⟨1, rfl⟩).symm
          obtain ⟨w, hw', hcw⟩ := hex_w
          let lo := min (c a) (c b)
          let hi_c := max (c a) (c b)
          have hlo_lt_hi : lo < hi_c := by omega
          have hhi_lt_F : hi_c < F := by omega
          let lift2 : Nat → Nat := fun i =>
            let j := if i < lo then i else i + 1
            if j < hi_c then j else j + 1
          have hlift2_lt : ∀ i < F - 2, lift2 i < F := by
            intro i hi; simp only [lift2]; split <;> split <;> omega
          have hlift2_ne : ∀ i < F - 2, lift2 i ≠ c a ∧ lift2 i ≠ c b := by
            intro i hi; simp only [lift2]
            have : (lo = c a ∧ hi_c = c b) ∨ (lo = c b ∧ hi_c = c a) := by omega
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (split <;> split <;> omega)
          let p : Nat → Nat := fun i =>
            if h : i < F - 2 then c' (Classical.choose (hs_c (lift2 i) (hlift2_lt i h)))
            else c' w
          have hle := le_of_inj (a := F - 1) (b := F') p
            (fun i hi => by
              by_cases h2 : i < F - 2
              · simp only [p, dite_eq_left h2]
                have hspec := Classical.choose_spec (hs_c (lift2 i) (hlift2_lt i h2))
                have hne := hlift2_ne i h2
                have hna : c (Classical.choose (hs_c (lift2 i) (hlift2_lt i h2))) ≠ c a := by rw [hspec.2]; exact hne.1
                have hnb : c (Classical.choose (hs_c (lift2 i) (hlift2_lt i h2))) ≠ c b := by rw [hspec.2]; exact hne.2
                exact hb_c' _ (untouched _ hspec.1 hna hnb).1
              · simp only [p, dite_eq_right h2]
                exact hb_c' w hw')
            (fun i hi j hj heq => by
              by_cases hi2 : i < F - 2 <;> by_cases hj2 : j < F - 2
              · simp only [p, dite_eq_left hi2, dite_eq_left hj2] at heq
                have hsi := Classical.choose_spec (hs_c (lift2 i) (hlift2_lt i hi2))
                have hsj := Classical.choose_spec (hs_c (lift2 j) (hlift2_lt j hj2))
                have hni := hlift2_ne i hi2
                have hnj := hlift2_ne j hj2
                have hxi' := (untouched _ hsi.1 (by rw [hsi.2]; exact hni.1) (by rw [hsi.2]; exact hni.2)).1
                have hxj' := (untouched _ hsj.1 (by rw [hsj.2]; exact hnj.1) (by rw [hsj.2]; exact hnj.2)).1
                have horb' := (he_c' _ hxi' _ hxj').mp heq
                have horb := untouched_orb _ hsi.1 (by rw [hsi.2]; exact hni.1) (by rw [hsi.2]; exact hni.2) _ hxj' horb'
                have hceq := (he_c _ hsi.1 _ hsj.1).mpr horb
                rw [hsi.2, hsj.2] at hceq
                simp only [lift2] at hceq
                by_cases h1 : i < lo <;> by_cases h2 : j < lo
                · simp only [h1, h2, ↓reduceIte] at hceq
                  by_cases h3 : i < hi_c <;> by_cases h4 : j < hi_c <;>
                    simp only [h3, h4, ↓reduceIte] at hceq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hceq
                  by_cases h3 : i < hi_c <;> by_cases h4 : j + 1 < hi_c <;>
                    simp only [h3, h4, ↓reduceIte] at hceq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hceq
                  by_cases h3 : i + 1 < hi_c <;> by_cases h4 : j < hi_c <;>
                    simp only [h3, h4, ↓reduceIte] at hceq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hceq
                  by_cases h3 : i + 1 < hi_c <;> by_cases h4 : j + 1 < hi_c <;>
                    simp only [h3, h4, ↓reduceIte] at hceq <;> omega
              · simp only [p, dite_eq_left hi2, dite_eq_right hj2] at heq
                have hsi := Classical.choose_spec (hs_c (lift2 i) (hlift2_lt i hi2))
                have hni := hlift2_ne i hi2
                have hxi' := (untouched _ hsi.1 (by rw [hsi.2]; exact hni.1) (by rw [hsi.2]; exact hni.2)).1
                have horb' := (he_c' _ hxi' w hw').mp heq
                have horb := untouched_orb _ hsi.1 (by rw [hsi.2]; exact hni.1) (by rw [hsi.2]; exact hni.2) w hw' horb'
                have hceq := (he_c _ hsi.1 w ((mem_erase2_iff G.nodup).mp hw').1).mpr horb
                rw [hsi.2] at hceq
                rcases hcw with h | h <;> (rw [h] at hceq; first | exact (hni.1 hceq).elim | exact (hni.2 hceq).elim)
              · simp only [p, dite_eq_right hi2, dite_eq_left hj2] at heq
                have hsj := Classical.choose_spec (hs_c (lift2 j) (hlift2_lt j hj2))
                have hnj := hlift2_ne j hj2
                have hxj' := (untouched _ hsj.1 (by rw [hsj.2]; exact hnj.1) (by rw [hsj.2]; exact hnj.2)).1
                have horb' := (he_c' _ hxj' w hw').mp heq.symm
                have horb := untouched_orb _ hsj.1 (by rw [hsj.2]; exact hnj.1) (by rw [hsj.2]; exact hnj.2) w hw' horb'
                have hceq := (he_c _ hsj.1 w ((mem_erase2_iff G.nodup).mp hw').1).mpr horb
                rw [hsj.2] at hceq
                rcases hcw with h | h <;> (rw [h] at hceq; first | exact (hnj.1 hceq).elim | exact (hnj.2 hceq).elim)
              · omega)
          omega
      have hlenG' : G'.darts.length = S'.length := rfl
      omega

end Ribbon
