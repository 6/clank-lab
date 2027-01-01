import TreeClosure.PathMaps
import TreeClosure.Published
import TreeClosure.LoopIdentities
/-! The top-down automaton of the proof: the right Cayley graph, with a start state, of a semigroup whose right
stabilizers satisfy `x x = x` and `x y x = x y`. -/
namespace OneLayer
variable {F A : Type}

/-- Setwise composition. -/
def smul (S T : (A → A) → Prop) : (A → A) → Prop := fun m => ∃ a b, S a ∧ T b ∧ m = a ∘ b

theorem smul_assoc (S T U : (A → A) → Prop) : smul (smul S T) U = smul S (smul T U) := by
  funext m; apply propext; constructor
  · rintro ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b ∘ c, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
  · rintro ⟨a, _, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a ∘ b, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩

theorem Phi_smul (op : F → A → A → A) (u v : List (F × Bool)) :
    Phi op (u ++ v) = smul (Phi op u) (Phi op v) := by
  funext m; exact propext (Phi_append op u v m)

/-- What the later files use of the automaton: `L4`: loops are idempotent and commute; `Z`: a closed word through all
letters of a component that can be labelled so that it changes nothing. -/
structure Auto (op : F → A → A → A) (Q : Type) (δ : Q → F × Bool → Q) (q0 : Q) : Prop where
  L4 : ∀ v m z₁ z₂ l₁ l₂, Phi op v m →
    z₁.foldl δ (v.foldl δ q0) = v.foldl δ q0 → z₂.foldl δ (v.foldl δ q0) = v.foldl δ q0 →
    Phi op z₁ l₁ → Phi op z₂ l₂ → m ∘ l₁ ∘ l₁ = m ∘ l₁ ∧ m ∘ l₁ ∘ l₂ = m ∘ l₂ ∘ l₁
  Z : ∀ v m z, Phi op v m → z.foldl δ (v.foldl δ q0) = v.foldl δ q0 →
    ∃ b, Phi op z b ∧ m ∘ b = m

theorem exists_auto (h1 : Cited.StabiliserCover) (op : F → A → A → A) (hA : Fini A)
    (hS : CondS op) : ∃ (Q : Type) (δ : Q → F × Bool → Q) (q0 : Q), Fini Q ∧ Auto op Q δ q0 := by
  obtain ⟨n, enc, dec, ed⟩ := ((hA.fun hA).fun Fini.prop).retract (fun _ => True)
  obtain ⟨k, mul, π, as, hom, sur, st⟩ := h1 n (fun i j => enc (smul (dec i) (dec j)))
    (by intro a b c; simp only [ed, smul_assoc])
  let gen : F × Bool → Fin k := fun γ => Classical.choose (sur (enc (Phi op [γ])))
  have hgen : ∀ γ, π (gen γ) = enc (Phi op [γ]) := fun γ => Classical.choose_spec (sur _)
  let act : Option (Fin k) → Fin k → Fin k := fun q c => match q with
    | none => c
    | some s => mul s c
  let δ : Option (Fin k) → F × Bool → Option (Fin k) := fun q γ => some (act q (gen γ))
  let h : List (F × Bool) → Option (Fin k) := fun v => v.foldl δ none
  let φ : Option (Fin k) → (A → A) → Prop := fun q => match q with
    | none => Phi op []
    | some s => dec (π s)
  -- action of a nonempty word
  have actw : ∀ z, z ≠ [] → ∃ c, h z = some c ∧ ∀ s, z.foldl δ (some s) = some (mul s c) := by
    intro z
    refine snoc_ind (P := fun z => z ≠ [] → ∃ c, h z = some c ∧
      ∀ s, z.foldl δ (some s) = some (mul s c)) (fun h => (h rfl).elim) ?_ z
    intro z γ ih _
    by_cases e : z = []
    · subst e; exact ⟨gen γ, rfl, fun s => rfl⟩
    · obtain ⟨c, h1, h2⟩ := ih e
      refine ⟨mul c (gen γ), ?_, fun s => ?_⟩
      · show (z ++ [γ]).foldl δ none = _
        rw [List.foldl_append]; show δ (h z) γ = _; rw [h1]
      · rw [List.foldl_append, h2]; show some (mul (mul s c) (gen γ)) = _; rw [as]
  have hφ : ∀ z, φ (h z) = Phi op z := by
    intro z
    refine snoc_ind (P := fun z => φ (h z) = Phi op z) rfl ?_ z
    intro z γ ih
    have e : h (z ++ [γ]) = some (act (h z) (gen γ)) := by
      show (z ++ [γ]).foldl δ none = _; rw [List.foldl_append]; rfl
    rw [e, Phi_smul, ← ih]
    cases h z with
    | none =>
      show dec (π (gen γ)) = smul (Phi op []) _
      rw [hgen, ed, ← Phi_smul]; rfl
    | some s =>
      show dec (π (mul s (gen γ))) = smul (dec (π s)) _
      rw [hom, hgen, ed, ed]
  have same : ∀ z z', h z = h z' → Phi op z = Phi op z' := fun z z' e => by
    rw [← hφ, ← hφ, e]
  -- closed words that stabilise the state `s`
  have clos : ∀ v z, z ≠ [] → z.foldl δ (h v) = h v →
      ∃ s c, h v = some s ∧ h z = some c ∧ mul s c = s ∧ ∀ s, z.foldl δ (some s) = some (mul s c) := by
    intro v z hz e
    obtain ⟨c, h1, h2⟩ := actw z hz
    cases hv : h v with
    | none =>
      rw [hv] at e
      have : h z = none := e
      rw [this] at h1; cases h1
    | some s =>
      rw [hv, h2] at e
      exact ⟨s, c, rfl, h1, Option.some.inj e, h2⟩
  have happ : ∀ u z s c, h u = some s → (∀ s, z.foldl δ (some s) = some (mul s c)) →
      h (u ++ z) = some (mul s c) := by
    intro u z s c hu hz
    show (u ++ z).foldl δ none = _
    rw [List.foldl_append]; show z.foldl δ (h u) = _; rw [hu, hz]
  refine ⟨Option (Fin k), δ, none, (Fini.fin k).option, ⟨?_, ?_⟩⟩
  · intro v m z₁ z₂ l₁ l₂ hm e₁ e₂ hl₁ hl₂
    by_cases n₁ : z₁ = []
    · subst n₁; cases (show l₁ = id from hl₁); exact ⟨rfl, rfl⟩
    by_cases n₂ : z₂ = []
    · subst n₂; cases (show l₂ = id from hl₂)
      refine ⟨?_, rfl⟩
      obtain ⟨s, c, hv, hz, sc, az⟩ := clos v z₁ n₁ e₁
      have cc := (st s c c sc sc).1
      have p1 : Phi op (z₁ ++ z₁) = Phi op z₁ := same _ _ (by rw [happ _ _ _ _ hz az, cc, hz])
      have p2 : Phi op (v ++ (z₁ ++ z₁)) = Phi op v := same _ _ (by
        rw [← List.append_assoc, happ _ _ _ _ (happ _ _ _ _ hv az) az, sc, sc, hv])
      rw [← p2, Phi_append] at hm
      obtain ⟨m', ab, _, hab, rfl⟩ := hm
      obtain ⟨a, b, ha, hb, rfl⟩ := (Phi_append op _ _ _).1 hab
      have S := hS z₁ n₁ (fun m => by rw [p1])
      exact (Comb.lemma4 (Phi op z₁) (fun e k he hk => (S e k k he hk hk).1)
        (fun e k k' he hk hk' => (S e k k' he hk hk').2) m' a b l₁ l₁ ha hb
        (by rw [← p1]; exact (Phi_append op _ _ _).2 ⟨b, l₁, hb, hl₁, rfl⟩)
        (by rw [← p1]; exact (Phi_append op _ _ _).2 ⟨b, l₁, hb, hl₁, rfl⟩)).1
    obtain ⟨s, c₁, hv, hz₁, sc₁, az₁⟩ := clos v z₁ n₁ e₁
    obtain ⟨s', c₂, hv', hz₂, sc₂, az₂⟩ := clos v z₂ n₂ e₂
    cases Option.some.inj (hv.symm.trans hv')
    have c22 := (st s c₂ c₂ sc₂ sc₂).1
    have c121 := (st s c₁ c₂ sc₁ sc₂).2
    have hz := happ _ _ _ _ hz₁ az₂
    have p1 : Phi op ((z₁ ++ z₂) ++ z₁) = Phi op (z₁ ++ z₂) := same _ _ (by
      rw [happ _ _ _ _ hz az₁, c121, hz])
    have p2 : Phi op ((z₁ ++ z₂) ++ z₂) = Phi op (z₁ ++ z₂) := same _ _ (by
      rw [happ _ _ _ _ hz az₂, as, c22, hz])
    have pp : Phi op ((z₁ ++ z₂) ++ (z₁ ++ z₂)) = Phi op (z₁ ++ z₂) := by
      rw [← List.append_assoc, Phi_smul, p1, ← Phi_smul, p2]
    have pv1 : Phi op (v ++ z₁) = Phi op v := same _ _ (by rw [happ _ _ _ _ hv az₁, sc₁, hv])
    have pv2 : Phi op (v ++ z₂) = Phi op v := same _ _ (by rw [happ _ _ _ _ hv az₂, sc₂, hv])
    have pv : Phi op (v ++ (z₁ ++ z₂)) = Phi op v := by
      rw [← List.append_assoc, Phi_smul, pv1, ← Phi_smul, pv2]
    have pvv : Phi op (v ++ ((z₁ ++ z₂) ++ (z₁ ++ z₂))) = Phi op v := by
      rw [← List.append_assoc, Phi_smul, pv, ← Phi_smul, pv]
    rw [← pvv, Phi_append] at hm
    obtain ⟨m', ab, _, hab, rfl⟩ := hm
    obtain ⟨a, b, ha, hb, rfl⟩ := (Phi_append op _ _ _).1 hab
    have S := hS (z₁ ++ z₂) (by simp [n₁]) (fun m => by rw [pp])
    exact Comb.lemma4 (Phi op (z₁ ++ z₂)) (fun e k he hk => (S e k k he hk hk).1)
      (fun e k k' he hk hk' => (S e k k' he hk hk').2) m' a b l₁ l₂ ha hb
      (by rw [← p1]; exact (Phi_append op _ _ _).2 ⟨b, l₁, hb, hl₁, rfl⟩)
      (by rw [← p2]; exact (Phi_append op _ _ _).2 ⟨b, l₂, hb, hl₂, rfl⟩)
  · intro v m z hm e
    by_cases nz : z = []
    · subst nz; exact ⟨id, rfl, rfl⟩
    obtain ⟨s, c, hv, hz, sc, az⟩ := clos v z nz e
    have cc := (st s c c sc sc).1
    have p1 : Phi op (z ++ z) = Phi op z := same _ _ (by rw [happ _ _ _ _ hz az, cc, hz])
    have p2 : Phi op (v ++ (z ++ z)) = Phi op v := same _ _ (by
      rw [← List.append_assoc, happ _ _ _ _ (happ _ _ _ _ hv az) az, sc, sc, hv])
    rw [← p2, Phi_append] at hm
    obtain ⟨m', ab, _, hab, rfl⟩ := hm
    obtain ⟨a, b, ha, hb, rfl⟩ := (Phi_append op _ _ _).1 hab
    exact ⟨b, hb, congrArg (m' ∘ ·) (hS z nz (fun m => by rw [p1]) a b b ha hb hb).1⟩

end OneLayer
