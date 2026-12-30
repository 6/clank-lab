import Double

/-!
Contrapositive form. The finite list is fixed *before* taking n large.
This is the deterministic portion, without the event-continuity hypothesis. -/
open Filter Topology Graham.Axes
noncomputable section
namespace Graham.Germs
variable {E : Subfield ℂ}

def site (x : G E) : ℕ → ℂ := x.property.choose
def turn (t : U E) : ℕ → ℂ := t.property.choose

theorem site_spec (x : G E) :
    (∀ᶠ n in atTop, site x n ∈ E) ∧ Tendsto (site x) atTop (𝓝 0) ∧ rep (site x) = x.val :=
  x.property.choose_spec

theorem turn_spec (t : U E) :
    (∀ᶠ n in atTop, UnitIn E (turn t n)) ∧ Tendsto (turn t) atTop (𝓝 1) ∧
    rep (turn t) = val t := t.property.choose_spec

/-- At arbitrarily large common indices there is a pair of distinct sites
0 and dₙ. Every bit labelling satisfying parity on these finitely many
actual triangles (xₙ, xₙ+tₙ, xₙ+z tₙ) agrees at that pair. -/
theorem patches (e : Closed E) {z : ℂ} (hz : z ∈ E) (ne : z ≠ 0) (diff : z ≠ 1) :
    ∃ (d : G E) (S : Finset (G E × U E)), d ≠ 0 ∧
    ∃ᶠ n in atTop, site d n ∈ E ∧ site d n ≠ 0 ∧
      (∀ j ∈ S, site j.1 n ∈ E ∧ UnitIn E (turn j.2 n)) ∧
      ∀ b : ℂ → ZMod 2, (∀ j ∈ S, let x := site j.1 n; let t := turn j.2 n
        b x + b (x+t) + b (x+z*t) = 0) → b 0 = b (site d n) := by
  classical
  by_contra bad
  apply obstruction e hz ne diff
  intro d hd
  let X := Fin 3 × G E
  let P (j : G E × U E) (a : X → ZMod 2) :=
    a (0,0) ≠ a (0,d) ∧ a (0,j.1) + a (1,j.1 + p j.2) + a (2,j.1 + Z hz ne (p j.2)) = 0
  have loc (j : G E × U E) : ∃ s : Finset X, ∀ a b, (∀ x ∈ s, a x = b x) → P j a → P j b := by
    refine ⟨{(0,0),(0,d),(0,j.1),(1,j.1+p j.2),(2,j.1+Z hz ne (p j.2))},?_⟩
    intro a b h
    unfold P
    rw [h (0,0) (by simp),h (0,d) (by simp),h (0,j.1) (by simp),
      h (1,j.1+p j.2) (by simp),h (2,j.1+Z hz ne (p j.2)) (by simp)]
    exact id
  have sat (S : Finset (G E × U E)) : ∃ a, ∀ j ∈ S, P j a := by
    have chooseN : ∃ᶠ n in atTop, site d n ≠ 0 := by
      intro h
      apply hd
      apply Subtype.ext
      rw [← (site_spec d).2.2]
      exact Germ.coe_eq.mpr (show site d =ᶠ[atTop] (fun _ => 0) from h.mono fun _ k => not_ne_iff.mp k)
    have agree : ∀ᶠ n in atTop, ∀ j ∈ S, site j.1 n ∈ E ∧ UnitIn E (turn j.2 n) ∧
        1 + site (j.1 + p j.2) n = site j.1 n + turn j.2 n ∧
        z + site (j.1 + Z hz ne (p j.2)) n = site j.1 n + z * turn j.2 n := by
      apply (eventually_all_finset S).mpr
      rintro ⟨x,t⟩ _
      have first : (1:R) + rep (site (x+p t)) = rep (site x) + rep (turn t) := by
        rw [(site_spec _).2.2,(site_spec x).2.2,(turn_spec t).2.2]
        change 1 + (x.val + (val t - 1)) = _
        ring
      have last : C z + rep (site (x+Z hz ne (p t))) = rep (site x) + C z * rep (turn t) := by
        rw [(site_spec _).2.2,(site_spec x).2.2,(turn_spec t).2.2]
        change C z + (x.val + C z * (val t - 1)) = _
        ring
      exact (site_spec x).1.and ((turn_spec t).1.and
        ((Germ.coe_eq.mp first).and (Germ.coe_eq.mp last)))
    have zero : ∀ᶠ n in atTop, site (0 : G E) n = 0 := Germ.coe_eq.mp (site_spec (0:G E)).2.2
    have no := not_frequently.mp (fun hh => bad ⟨d,S,hd,hh⟩)
    obtain ⟨n,nd,ds,az,ag,hn⟩ := (chooseN.and_eventually
      ((site_spec d).1.and (zero.and (agree.and no)))).exists
    have fail := mt (fun hh => And.intro ds (And.intro nd (And.intro
      (fun j hj => And.intro (ag j hj).1 (ag j hj).2.1) hh))) hn
    push Not at fail
    obtain ⟨b,hb,sep⟩ := fail
    refine ⟨fun i => b (if i.1 = 0 then site i.2 n else
      if i.1 = 1 then 1 + site i.2 n else z + site i.2 n),fun j hj => ?_⟩
    simp only [P,↓reduceIte,show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide, az,(ag j hj).2.2.1,(ag j hj).2.2.2]
    exact ⟨sep,hb j hj⟩
  obtain ⟨a,h⟩ := compact_labels P loc sat
  exact ⟨fun x => a (0,x),fun x => a (1,x),fun x => a (2,x),
    fun x t => (h (x,t)).2,(h (0,1)).1⟩

#print axioms patches
end Graham.Germs
