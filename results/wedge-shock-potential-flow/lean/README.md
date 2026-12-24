# Lean proof of θ_c = max(θ_d, θ_s) from cited theorems

Regular reflection of a shock by a wedge, for self-similar potential flow. The package proves the numbered statements of Sections 1 and 4 of the paper: Theorem 1, Corollaries 2 and 3, Lemmas 4 and 5. It uses Lean 4.34.0 and Mathlib `5ed2965256430c3649e86755f9576b54eca72435`. It was written with substantial help from AI models.

[B] is G.-Q. Chen and M. Feldman, *The Mathematics of Shock Reflection-Diffraction and von Neumann's Conjectures* (2018), numbered as in the authors' PDF of December 8, 2017, with their corrections of July 27, 2023.

## Statements ([Challenge.lean](Challenge.lean))

The statements hold in any units. Published theorems that a proof uses are explicit hypotheses of the statement, one named binder each. No axiom is declared: every statement rests on
`propext`, `Classical.choice` and `Quot.sound` only, and [Checks.lean](Checks.lean) fails to build otherwise.

| Theorem | Says | Cited theorems among its hypotheses |
| --- | --- | --- |
| `critical_angle` | θ_c = max(θ_d, θ_s), if u₁ > c₁ | the first eleven below |
| `admissible_above` | an admissible solution exists for every wedge angle in (max(θ_d, θ_s), π/2), if u₁ > c₁ | the same |
| `no_detached` | no regular reflection with a shock detached from the vertex for 0 < θ ≤ θ_s, if u₁ > c₁ | none |
| `no_admissible` | no admissible solution for θ_d < θ ≤ θ_s, if u₁ > c₁ | none |
| `limit_velocities_boundary` | Lemma 4, for sequences of admissible solutions with θⁱ → θ in (θ_d, π/2) and P₂ⁱ → P₃: ∂E ⊂ A ∪ V, if u₁ > c₁ | `LocalTheory`, `PointP₁`, `ShockIsGraph`, `LipschitzEstimate`, `WeakSolution`, `InteriorEstimateOne`, `Reshetnyak` |
| `limit_velocities_subset` | Lemma 5: for θ_s < θ < π/2, A ∩ V = ∅, and a compact set E of steady subsonic velocities with ∂E ⊂ A ∪ V lies in A ∪ V, if u₁ > c₁ | none |
| `angles_separated` | θ_s < π/4 ≤ θ_d for γ ≥ 7/5 and u₁ > c₁ | `LocalTheory` |
| `critical_eq_detachment_supersonic` | θ_c = θ_d for γ ≥ 7/5 and u₁ > c₁ | the first eleven below |
| `critical_eq_detachment` | θ_c = θ_d for γ ≥ 7/5 and all ρ₁ > ρ₀ > 0 | the same and `CriticalEqOfSubsonic` |
| `strong_shock_angles` | u₁ > c₁ and θ_d < π/4 < θ_s for γ = 5/4 and ρ₀/ρ₁ ≤ 2⁻⁴⁰ | none |
| `attached_at_critical` | for the same data θ_d < π/4 < θ_s = θ_c, and an attached solution exists at θ_c | the first eleven below and `AttachedSolution` |
| `steady_angle` | θ_s is the same over the whole shock polar and over its subsonic part, if u₁ > c₁ | none |
| `example_angles` | θ_d < π/4 < θ_s for γ = 5/4, ρ₀/ρ₁ = 2⁻⁴⁰ | none |

There is no `sorry` and no `native_decide`. In the paper, `critical_angle`, `admissible_above` and `no_admissible` are parts (a), (b) and (c) of Theorem 1, `limit_velocities_boundary` is Lemma 4, `limit_velocities_subset` is Lemma 5, `critical_eq_detachment` is Corollary 2, `attached_at_critical` is Corollary 3, and `example_angles` is its inequality for one density ratio.

**Definitions to read first.** `Data`, `Data.θs` (`DetachedShock/`), `DetachedReflection` (`DetachedShock/Reflection.lean`), `Data.IsState₂`, `Data.θd` (`CriticalAngle/Example.lean`), `Admissible`, `θc` (`CriticalAngle/Admissible.lean`), `AttachedReflection` (`CriticalAngle/Attached.lean`), and for Lemmas 4 and 5 `limitVelocities`, `shockVelocities`, `wedgeLines`, `SubsonicDisk` (`CriticalAngle/Lemmas.lean`). `Admissible` is [B]
Definitions 15.1.1 and 15.1.2 with all their conditions on Ω and its boundary; the extension (2.6.1) to the rest of the plane follows from them. `Data.θs` is the largest turning angle on the steady shock polar of the stream (ρ₁, u₁): the detachment angle of [B] Lemma 7.3.2(d), called θ_d there (θ_s in part (e) of that lemma is the steady sonic angle, a different one). `Data.θd` is the infimum of the angles above which two states (2) exist; `θd_eq_of_localTheory` shows that it is [B]'s angle. `θc` is Definition 15.7.3, without the normal reflection and without the radius r₁, which don't change it.

## The cited theorems ([Cited.lean](CriticalAngle/Cited.lean), with quotations)

Each is a definition of type `Prop` in the namespace `CriticalAngle.Cited`, stated for all data of the problem.

| Statement (binder) | Source | Difference from the print |
| --- | --- | --- |
| `LocalTheory` (`localTheory`) | [B] Theorem 7.1.1 (a), (b), (i), (ii) | – |
| `PointP₁` (`point_P₁`) | [B] Lemma 7.5.9 (ii), (8.2.20), Lemma 8.2.11, Proposition 15.2.1 | – |
| `CriticalLt` (`critical_lt`) | [B] Lemma 15.7.4 (i) | – |
| `Existence` (`existence`) | [B] Proposition 17.1.1 | misprinted reference (15.7.4 for 15.7.3) |
| `ShockIsGraph` (`shock_is_graph`) | [B] Corollary 8.2.14 for e = ν_w, (8.2.24), (8.2.25) | strict inequality on the open interval, since the two sides are equal at P₂ and, for subsonic and sonic angles, at P₁ |
| `ShockAboveAxis` (`shock_above_axis`) | [B] Corollary 9.3.2, §15.3 | – |
| `ShockOffWedge` (`shock_off_wedge`) | [B] Proposition 15.4.3 | – |
| `LipschitzEstimate` (`lipschitz`) | [B] Corollary 9.1.3, Proposition 15.2.2 | – |
| `WeakSolution` (`weak_solution`) | [B] §9.2, stated after Definition 9.2.3 (not a numbered theorem) | only test functions supported near the vertex |
| `InteriorEstimateOne` (`interiorEstimate_one`) | [B] Theorem 4.2.1 for r = 1 | operator norms; only r = 1, since for small r the constant must depend on r |
| `Reshetnyak` (`reshetnyak`) | Holopainen, Contemp. Math. 338 (2003), Theorem 1.2 | C¹ maps of the plane; only "constant or open" |
| `CriticalEqOfSubsonic` (`critical_eq_of_subsonic`) | [B] Lemma 15.7.4 (ii) | u₁ ≤ c₁ squared |
| `AttachedSolution` (`attached_solution`) | [B] Theorem 2.6.9, second assertion | weaker: `AttachedReflection` leaves out some properties |

It is left to the reader that these statements and `Admissible` say what the sources say. "ϕ ∈ C³ up to the boundary" is stated as in [B]: ϕ is C³ in Ω, and its derivatives have limits from inside. The local extensions across the boundary that the proof
uses are proved (`Extend.lean`, `Regular.lean`). No example of an `Admissible` or `AttachedReflection` solution is constructed, and Lean gives no evidence that the cited statements are consistent: if they contradicted each other, the theorems that take them would say nothing.

## Files

| Directory | Content |
| --- | --- |
| `DetachedShock/` | no detached reflection up to θ_s: a maximum principle, one boundary piece at a time |
| `WedgeShock/` | the upper bound θ_c ≤ max(θ_d, θ_s) from inputs stated as hypotheses. Step 1: blow-up limits at the vertex. Step 2: a boundary point of the set E of their gradients lies on the shock polar or on the lines along the wedge sides. Step 3: so does all of E. Step 4: the gradients along the axis segment P₂P₃ would join the two parts, which are disjoint |
| `MachBound/` | a bound below 1 for the Mach number near the vertex, uniform in the solution |
| `CriticalAngle/` | the definitions, the cited statements, and the proof that they give every input. `Scale` and `Quasi`: the general forms of `InteriorEstimateOne` and `Reshetnyak`. `Extend` and `Regular`: local extensions of ϕ across the walls (C³) and the shock (C²). `Mach`: the inputs of `MachBound/`, with the density bounds of [B] Lemma 9.1.4; they hold in the ball of radius min T(P₁), or ξ₀ if that is smaller, which stays away from the sonic arc uniformly in the solution. `Units`: change of units. `Incident`, `SeparationCore`, `Separation`: the inequality θ_s < π/4 ≤ θ_d of Corollary 2. `Attached`: solutions with the shock attached to the vertex. `Lemmas`: Lemmas 4 and 5 in any units |

## Build

`lake exe cache get`, then `lake build`. The largest modules need 7.3 GB of memory, so on a small machine build one module at a time. The modules of this package take about ten minutes of CPU time in all. `lake env leanchecker <Module>` replays a module in the kernel.
