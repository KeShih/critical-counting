import CritFPTAS.CA1V2_P16K_P2_Local
import CritFPTAS.CA1V2_P16K_P3
import CritFPTAS.CA1V2_P16K_P4
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.CA1V2_P3_Replay

/-!
# P16K2-I. Second freeze of the component-level interior (p16-v2, 2026-12-26)

reports/P16K2-plan.md (statements, SHA-256, truth checks); first freeze CA1V2_P16K_I.lean
(reports/P16K-pieces.md); round-5 reports scratch/p7k-status/P16K-P1..P4.md.

## Changes against the first freeze (`P16K`)

* **Darts priced by the one-dart removal prices.** `WC2 γ = ‖raw γ‖ · e^{δK |fp γ|} ·
  ∏_{q ∈ dts γ} cDart δK q` (`P16K.cDart`, CA1V2_P16K_P2_Local.lean) in place of `2^{|dts γ|}`.
  (P2) is gone: `fineSys_dom2` needs only `P16K.P1a` (proved, `altAgy.p1a_proof`), `P1b2` and the
  unconditional `P16K.cost_optAvoid_le_local`.
* **`P1b2`**: the dart clause of `P16K.P1b` becomes the inclusion `dts i ⊆ ⋃_{γ ∈ dec i} dts γ`
  (the P1 peel gives an equality of dart sets at every step, `P1.matDarts_split`).
* **R5 in Doob form** (`P3D`, split `P3aD` + `P3bD`): no predictor policy; a potential `G` of the
  view, the cover and the slot sequence whose hedge is the predictor (`P16K.P3`, finding R1).
* **R2 in the corrected squared form** (`P4c2`, `P16K.P4R.P4c` with `WC2`), and its kernel form
  `P4K2` with the proved reduction `p4c2_of_p4K2`.
* **Tube inequalities as named hypotheses on `(d, ε, h)` only**: `T2` (Revision 7) and the new
  `T3` (signature cap `sigCap` and square-load cap `loadCap`; D0 Revision 8 text in the report).
  The analytic pieces are stated under `T2 ∧ T3`.
* **Degree-zero components do not exist** (`comp_degree_pos`): every component is a nonempty
  D8 placement, whose `uGrade` is the degree of its source (`P7.placement_grade`); a source of
  degree zero is the neutral source (`P7.zero_occurrence`), whose only placement is `[]`.

## Proved here (no `sorry`, standard axioms)

* `comp_degree_pos`, `dartPrice_ge_one`, `WC2_nonneg`, `sigCap_pos`, `loadCap_pos`;
* `prod_biUnion_le`, `term_le2`, `fineSys_dom2`, `sysOf2` (+ `_unmarked`, `_markedAt`);
* `p3D_of_split`, `p3aD_of_doob`, `r5_of_P3D`, `p4c2_of_p4K2`;
* **`fineCoreInteriorC_of_v2`** and **`kbdGoal_of_v2 : (∀ T2) → (∀ T3) → P16K.P1a → P1b2 → P3D →
  P4c2 → P16.KbdGoal`**, `kbdGoal_of_v2'` (split `P3aD`, `P3bD`), `kbdGoal_of_v2K` (kernel `P4K2`).

Hypotheses of the assemblies: exactly the named `Prop`s above. Nothing here unfolds
`D7.sampleLaw`, `Hid2.muPhi2` or `N2.nuD` (Revision 6).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 0. The tube inequalities (named hypotheses on `d, ε, h` only) -/

section Tube
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- **(T2)** at the P16 constants: the D0 Revision 7 of reports/P16-T1T2-proposal.md. -/
def T2 : Prop :=
  D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε)

/-- The (T3) price of one permanent signature site: the first-degree constant `C_PI` (replay
stage, count, channel ceiling), the envelope (cover tags), the neighbouring positions and the
support price on a footprint of length `G_R2 + 1`. -/
def sigPrice : ℝ :=
  altOpusPI.C_PI hd ε h * (1 + D0.envelope hd ε h) * ((altAgyR2.G_R2 hd ε : ℝ) + 1) *
    Real.exp (D0.small hd ε * ((altAgyR2.G_R2 hd ε : ℝ) + 1))

/-- The (T3) **signature cap**: `ρu · sigPrice · cPiB25 ≤ (χ/8) · min 1 (B₀ ρ)`, so that one
permanent signature site, priced `cperm = (B₀ ρ)⁻¹`, costs at most `χ/(8 cPiB25)`. -/
def sigCap : ℝ :=
  (D0.tolerance hd ε h).χ * min 1 (D0.base0 hd ε h * (D0.tolerance hd ε h).ρ) /
    (8 * cPiB25 d * sigPrice hd ε h)

/-- The (T3) **square-load cap** at the support rate `δK`: `(ρu / a₀)² · b20C(δK) · (1 + ξ30) ≤
χ / 8`, with `a₀` D0's activity. -/
def loadCap : ℝ :=
  (D0.activity hd ε h).choose * Real.sqrt ((D0.tolerance hd ε h).χ /
    (8 * SCCube.b20C (δK hd ε h) * (1 + (D0.tolerance hd ε h).ξ30)))

/-- **(T3)** The tube is below the signature cap and the square-load cap. -/
def T3 : Prop := D0.tube hd ε h ≤ sigCap hd ε h ∧ D0.tube hd ε h ≤ loadCap hd ε h

theorem sigPrice_pos : 0 < sigPrice hd ε h := by
  have hC := altOpusPI.C_PI_pos hd ε h
  have he := D0.envelope_pos hd ε h
  unfold sigPrice
  positivity

theorem sigCap_pos : 0 < sigCap hd ε h := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hs := sigPrice_pos hd ε h
  have hc : (0 : ℝ) < cPiB25 d := by unfold cPiB25; positivity
  have hm : 0 < min 1 (D0.base0 hd ε h * (D0.tolerance hd ε h).ρ) :=
    lt_min one_pos (mul_pos hB hρ)
  unfold sigCap
  positivity

theorem b20C_pos (η : ℝ) (hη : 0 < η) : 0 < SCCube.b20C η := by
  unfold SCCube.b20C
  have : 0 < min (1 / 8 : ℝ) (η / 4) := lt_min (by norm_num) (by positivity)
  positivity

theorem loadCap_pos : 0 < loadCap hd ε h := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have ha := (D0.activity hd ε h).choose_spec.1
  have hb := b20C_pos (δK hd ε h) (δK_pos hd ε h)
  unfold loadCap
  exact mul_pos ha (Real.sqrt_pos.mpr (by positivity))

end Tube

/-! ## 1. The component system with dart prices -/

section Comp2
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- The dart price of a placement index: the product over its matrix output darts of the one-dart
removal prices `cDart δK q` of the optional gas (`P16K.cDart`). -/
def dartPrice (i : Fin (D8.placements (plan hd Q ε h) p x w).length) : ℝ :=
  ∏ q ∈ dts hd Q ε h p x w i, cDart hd Q ε h p x w η a u z v θ (δK hd ε h) q

/-- **The component envelope with dart prices**: the exact D8 weight, the support price
`e^{δK |fp|}` and the one-dart removal prices of its matrix output darts. -/
def WC2 (γ : Comp hd Q ε h p x w) : ℝ :=
  ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
    Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
      dartPrice hd Q ε h p x w η a u z v θ γ.1

theorem dartPrice_nonneg (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    0 ≤ dartPrice hd Q ε h p x w η a u z v θ i :=
  prod_nonneg fun q _ => cDart_nonneg hd Q ε h p x w η a u z v θ _ q

theorem dartPrice_ge_one (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    1 ≤ dartPrice hd Q ε h p x w η a u z v θ i := by
  unfold dartPrice
  calc (1 : ℝ) = ∏ _q ∈ dts hd Q ε h p x w i, (1 : ℝ) := prod_const_one.symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun q _ => cDart_ge_one hd Q ε h p x w η a u z v θ hx hw _ q)

theorem WC2_nonneg (γ : Comp hd Q ε h p x w) : 0 ≤ WC2 hd Q ε h p x w η a u z v θ γ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (dartPrice_nonneg hd Q ε h p x w η a u z v θ γ.1)

/-- The unmarked component sum (R5 load) with dart prices. -/
def unmarkedC2 (c : ℝ) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, if singlesC hd Q ε h p x w γ = ∅ then
    WC2 hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

/-- The component sum marked at `j` (R2 load) with dart prices. -/
def markedAtC2 (c : ℝ) (j : Fin x.t) : ℝ :=
  ∑ γ : Comp hd Q ε h p x w, ∑ A : Finset (Fin x.t),
    if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
      WC2 hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card else 0

theorem markedAtC2_nonneg {c : ℝ} (hc : 0 ≤ c) (j : Fin x.t) :
    0 ≤ markedAtC2 hd Q ε h p x w η a u z v θ c j := by
  unfold markedAtC2
  refine sum_nonneg fun γ _ => sum_nonneg fun A _ => ?_
  split_ifs
  · exact mul_nonneg (WC2_nonneg hd Q ε h p x w η a u z v θ γ) (pow_nonneg hc _)
  · exact le_rfl

end Comp2

/-! ## 1b. Degree-zero components do not exist -/

/-- **Every component has positive u-degree.** A component is a nonempty placement of
`D8.placements`; its `uGrade` is the degree of its source (`P7.placement_grade`), and a source
of degree zero is neutral (`P7.zero_occurrence`), whose only placement is the empty one. -/
theorem comp_degree_pos {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
    (hw : x.P.live w) (j : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hne : (D8.placements (plan hd Q ε h) p x w).get j ≠ []) :
    0 < altAgy.degTotal (D8.uGrade ((D8.placements (plan hd Q ε h) p x w).get j)) := by
  let L := plan hd Q ε h
  have key : ∀ c ∈ D8.placements L p x w, c ≠ [] → 0 < altAgy.degTotal (D8.uGrade c) := by
    intro c hpl hne'
    have hpl' := hpl
    unfold D8.placements at hpl'
    obtain ⟨hm, hm'⟩ := List.mem_filter.mp hpl'
    obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp hm
    have ha' : a ∈ CA1V2J.P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
    have hc : c ∈ P7.accepted L p x w a := List.mem_filter.mpr ⟨hs, hm'⟩
    have he : D8.uGrade c = a.src.degree p.R :=
      (P7.placement_grade p x hd Q ε h hx w hw ha hc).1
    rw [he]
    by_contra hn
    have hz : a.src.degree p.R = 0 := by
      unfold altAgy.degTotal at hn
      ext <;> simp <;> omega
    have hzero := P7.zero_occurrence hx.1 (CA1V2J.P3.layer_reach p x L w ha').1 hz
    unfold split at hs
    by_cases hu : unfinishedAny a.work = true
    · rw [if_pos hu] at hs
      cases hs
    · rw [if_neg hu, if_pos hzero] at hs
      exact hne' (List.mem_singleton.mp hs)
  exact key _ (List.get_mem _ _) hne

/-- The same for the components of the system (`Comp`). -/
theorem comp_degree_pos' {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
    (hw : x.P.live w) (γ : Comp hd Q ε h p x w) :
    0 < altAgy.degTotal (D8.uGrade ((D8.placements (plan hd Q ε h) p x w).get γ.1)) :=
  comp_degree_pos hd Q ε h p x w hx hw γ.1 γ.2.1

/-! ## 2. The pieces -/

/-- **(P1b2) Structural (W2), components and multiplicities, dart inclusion.** As `P16K.P1b`,
with the dart clause an inclusion of dart sets. -/
def P1b2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t),
  ∃ dec : Fin (D8.placements (plan hd Q ε h) p x w).length → Finset (Comp hd Q ε h p x w),
    Set.InjOn dec ↑(reqIdx hd Q ε h p x w D k) ∧
    ∀ i ∈ reqIdx hd Q ε h p x w D k, dec i ∈ clsC hd Q ε h p x w D k ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ ≤
        ∏ γ ∈ dec i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ ∧
      (fp hd Q ε h p x w i).card ≤ ∑ γ ∈ dec i, (fp hd Q ε h p x w γ.1).card ∧
      dts hd Q ε h p x w i ⊆ (dec i).biUnion fun γ => dts hd Q ε h p x w γ.1

/-- **(P3D) R5 at components, Doob form.** Under (T2) and (T3), a real potential `G` of the
view, the cover and the slot sequence (after `u, z, v`), with conditional variances within the
allowance on every good word, whose terminal value dominates the optional exponent at `δK`, the
unmarked component sum with dart prices (priced `cperm` per permanent site) and its own uniform
mean, up to `χℰ/2 + log B₀`. -/
def P3D : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        unmarkedC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) +
          P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 + Real.log (D0.base0 hd ε h)

/-- **(P3aD) The optional gas and the Doob potential** (combination.md §2.2, (B27)–(B29)):
`P16K.P3.P3aDoob` under (T2) and (T3). -/
def P3aD : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4

/-- **(P3bD) The unmarked components with dart prices** (ties.md (M2), combination.md §3): under
(T2) and (T3), the unmarked component sum, priced `cperm` per permanent site, is at most
`χℰ/4 + log B₀`. -/
def P3bD : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    unmarkedC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h)

/-- **(P4c2) R2 at components, corrected squared form, dart prices**: under (T2) and (T3), the
squared component loads total at most `2 (C_PI ρu)² M ℰ` (`P16K.P4R.P4c` with `WC2`). -/
def P4c2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ j, markedAtC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ^ 2 ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h *
        scoreE hd Q ε h p x w η a

/-- **(P4K2) R2 at components, kernel form, dart prices**: under (T2) and (T3), the component
loads at `j` are bounded by word charges (name `i`, degree `k+1`, continuation `l`) at `C_PI` and
a paid class-1 envelope (`P16K.P4R.KernelAt` with `WC2`). -/
def P4K2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
    (∀ j, markedAtC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ≤
      (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
        altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu * b j) ∧
    ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ altAgyR2.G_R2 hd ε * (k + 1) + l then
      altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu *
        ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
          altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0

/-! ## 3. Reductions between the pieces (proved) -/

/-- The split of (P3D). -/
theorem p3D_of_split (h3a : P3aD) (h3b : P3bD) : P3D := by
  intro d m hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨G, hb, hl⟩ := h3a hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨G, hb, fun w hw hm η hη a θ => ?_⟩
  have h1 := hl w hw hm η hη a θ
  have h2 := h3b hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  linarith

/-- `P16K.P3.P3aDoob` (no tube hypothesis) gives `P3aD`. -/
theorem p3aD_of_doob (hD : P16K.P3.P3aDoob) : P3aD :=
  fun hd Q ε h p x _ _ => hD hd Q ε h p x

/-- The kernel form gives the corrected squared form (`P16K.P4R.sq_le_of_kernel`). -/
theorem p4c2_of_p4K2 (hK : P4K2) : P4c2 := by
  intro d m hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨b, hb, ch, hM, hch⟩ := hK hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm
    η hη a θ
  exact P4R.sq_le_of_kernel hd Q ε h p x (zero_le_one.trans (altOpusPI.one_le_C_PI hd ε h)) ht
    hw η a hb ch _ (markedAtC2_nonneg hd Q ε h p x w η a u z v θ (altCore.cperm_pos hd ε h).le)
    hM hch

/-! ## 4. The assembly -/

/-- With all prices at least `1`, the product over a union of index sets is at most the product
of the products. -/
theorem prod_biUnion_le {κ D : Type} [DecidableEq D] (s : Finset κ) (A : κ → Finset D)
    (c : D → ℝ) (hc : ∀ q, 1 ≤ c q) :
    ∏ q ∈ s.biUnion A, c q ≤ ∏ γ ∈ s, ∏ q ∈ A γ, c q := by
  classical
  have hc0 : ∀ q, 0 ≤ c q := fun q => zero_le_one.trans (hc q)
  have hone : ∀ T : Finset D, 1 ≤ ∏ q ∈ T, c q := fun T => by
    calc (1 : ℝ) = ∏ _q ∈ T, (1 : ℝ) := prod_const_one.symm
      _ ≤ ∏ q ∈ T, c q := prod_le_prod₀ (fun _ _ => zero_le_one) (fun q _ => hc q)
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    rw [biUnion_insert, prod_insert hγ]
    have hu := prod_union_inter (s₁ := A γ) (s₂ := s.biUnion A) (f := c)
    have h0 : 0 ≤ ∏ q ∈ A γ ∪ s.biUnion A, c q := prod_nonneg fun q _ => hc0 q
    have hA0 : 0 ≤ ∏ q ∈ A γ, c q := prod_nonneg fun q _ => hc0 q
    have hi := hone (A γ ∩ s.biUnion A)
    calc ∏ q ∈ A γ ∪ s.biUnion A, c q
        ≤ (∏ q ∈ A γ ∪ s.biUnion A, c q) * ∏ q ∈ A γ ∩ s.biUnion A, c q :=
          le_mul_of_one_le_right h0 hi
      _ = (∏ q ∈ A γ, c q) * ∏ q ∈ s.biUnion A, c q := hu
      _ ≤ (∏ q ∈ A γ, c q) * ∏ γ ∈ s, ∏ q ∈ A γ, c q := mul_le_mul_of_nonneg_left ih hA0

/-- One term of `dom` with dart prices: weight, support price and dart prices of a configuration
against the product of its component envelopes. -/
theorem term_le2 {κ D : Type} [DecidableEq D] (s : Finset κ) {δ rw cst : ℝ} {f : ℕ}
    {E : Finset D} {rγ : κ → ℝ} {fγ : κ → ℕ} {Eγ : κ → Finset D} {c : D → ℝ}
    (hδ : 0 ≤ δ) (hr : rw ≤ ∏ γ ∈ s, rγ γ) (hrγ : ∀ γ, 0 ≤ rγ γ)
    (hf : f ≤ ∑ γ ∈ s, fγ γ) (hE : E ⊆ s.biUnion Eγ) (hc1 : ∀ q, 1 ≤ c q)
    (hcst : cst ≤ ∏ q ∈ E, c q) (hc0 : 0 ≤ cst) :
    rw * Real.exp (δ * (f : ℝ)) * cst ≤
      ∏ γ ∈ s, (rγ γ * Real.exp (δ * (fγ γ : ℝ)) * ∏ q ∈ Eγ γ, c q) := by
  classical
  have hcq0 : ∀ q, 0 ≤ c q := fun q => zero_le_one.trans (hc1 q)
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hP1 : 0 ≤ ∏ γ ∈ s, rγ γ := prod_nonneg fun γ _ => hrγ γ
  have hexp : Real.exp (δ * (f : ℝ)) ≤ Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hδ)
    exact_mod_cast hf
  have hmono : ∏ q ∈ E, c q ≤ ∏ q ∈ s.biUnion Eγ, c q := by
    rw [← prod_sdiff hE]
    have h1 : (1 : ℝ) ≤ ∏ q ∈ s.biUnion Eγ \ E, c q := by
      calc (1 : ℝ) = ∏ _q ∈ s.biUnion Eγ \ E, (1 : ℝ) := prod_const_one.symm
        _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun q _ => hc1 q)
    have h0 : 0 ≤ ∏ q ∈ E, c q := prod_nonneg fun q _ => hcq0 q
    nlinarith
  have h2 : cst ≤ ∏ γ ∈ s, ∏ q ∈ Eγ γ, c q :=
    hcst.trans (hmono.trans (prod_biUnion_le s Eγ c hc1))
  have hrw : rw * Real.exp (δ * (f : ℝ)) ≤
      (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) :=
    mul_le_mul hr hexp (Real.exp_pos _).le hP1
  calc rw * Real.exp (δ * (f : ℝ)) * cst
      ≤ (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) * cst :=
        mul_le_mul_of_nonneg_right hrw hc0
    _ ≤ (∏ γ ∈ s, rγ γ) * Real.exp (δ * ∑ γ ∈ s, (fγ γ : ℝ)) *
          ∏ γ ∈ s, ∏ q ∈ Eγ γ, c q :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hP1 (Real.exp_pos _).le)

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- **`FineSys.dom` for the system with dart prices, from `P16K.P1a` and `P1b2` alone** (the
dart envelope is the unconditional `P16K.cost_optAvoid_le_local`). -/
theorem fineSys_dom2 (h1a : P16K.P1a) (h1b : P1b2) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    {w : Word d x.t} (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    {η : D6.Sample (plan hd Q ε h) p x} (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC2 hd Q ε h p x w η a u z v θ γ := by
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fp hd Q ε h p x w)
      (Fibre.raw hd Q ε h p x w η a u z v θ)
      (fun i => optAvoid hd Q ε h p x w η a u z v θ (dts hd Q ε h p x w i))
      (Fibre.restrict hd Q ε h p x w η a u z v θ D k) := fun S =>
    h1a hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
  obtain ⟨dec, hinj, hdec⟩ := h1b hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  refine (cost_le_condCost hZ hA (δK hd ε h)).trans ((sum_le_sum fun i hi => ?_).trans
    (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
      (fun ρ _ => prod_nonneg fun γ _ => WC2_nonneg hd Q ε h p x w η a u z v θ γ)))
  obtain ⟨-, hr, hf, hdt⟩ := hdec i hi
  exact term_le2 (dec i) (δK_pos hd ε h).le hr (fun _ => norm_nonneg _) hf hdt
    (cDart_ge_one hd Q ε h p x w η a u z v θ hx hw (δK hd ε h))
    (cost_optAvoid_le_local hd Q ε h p x w η a u z v θ hx hw (δK hd ε h) _)
    (Connected.cost_nonneg _ _ _)

/-- **The concrete component system with dart prices**, given its `dom`. -/
def sysOf2 {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC2 hd Q ε h p x w η a u z v θ γ) :
    altCore.Fine hd Q ε h p x w η a u z v θ (δK hd ε h) where
  Γ := Comp hd Q ε h p x w
  marks := marksC hd Q ε h p x w
  singles := singlesC hd Q ε h p x w
  sig := sigC hd Q ε h p x w
  W := WC2 hd Q ε h p x w η a u z v θ
  W_nonneg := WC2_nonneg hd Q ε h p x w η a u z v θ
  singles_sub := by
    intro γ j hj
    simp only [singlesC, marksC, mem_filter, mem_univ, true_and] at hj ⊢
    intro he
    rw [he] at hj
    simp at hj
  cls := clsC hd Q ε h p x w
  cls_sep := fun _ _ _ hρ γ hγ γ' hγ' hne => (mem_filter.mp hρ).2.1 γ hγ γ' hγ' hne
  cls_sig := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.1
  cls_allows := fun _ _ _ hρ => (mem_filter.mp hρ).2.2.2.2
  cls_key := fun _ _ _ _ hρ hρ' =>
    (mem_filter.mp hρ).2.2.2.1.trans (mem_filter.mp hρ').2.2.2.1.symm
  dom := hdom

theorem sysOf2_unmarked {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC2 hd Q ε h p x w η a u z v θ γ) (c : ℝ) :
    (sysOf2 hd Q ε h p x hdom).unmarked c = unmarkedC2 hd Q ε h p x w η a u z v θ c := rfl

theorem sysOf2_markedAt {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (Fibre.restrict hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ clsC hd Q ε h p x w D k, ∏ γ ∈ ρ, WC2 hd Q ε h p x w η a u z v θ γ) (c : ℝ)
    (j : Fin x.t) :
    (sysOf2 hd Q ε h p x hdom).markedAt c j = markedAtC2 hd Q ε h p x w η a u z v θ c j := rfl

/-- **R5 from the Doob form**: the hedge of the conditional-expectation potential is the
predictor input (`P16K.P3.linear_play_eq`, `P16K.P3.linear_hedge_condPot`). -/
theorem r5_of_P3D (h3 : P3D) (hT2 : T2 hd ε h) (hT3 : T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hex : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0)
    {u : U3} (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv) :
    ∃ r : Input hd Q ε h p x,
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
          unmarkedC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 +
            Real.log (D0.base0 hd ε h) := by
  obtain ⟨G, hb, hl⟩ := h3 hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  let r : Input hd Q ε h p x := fun q a _ _ _ => hedge (P16K.P3.condPot x.t (G q a))
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  have hb' : ∀ b, Good x b →
      variation (r (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b :=
    fun b hgb => (changes_bound _ hd b).trans (hb η hη a b hgb)
  have hlin := P16K.P3.linear_play_eq hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
    (Score.view hd Q ε h p x η) a u z v hb' w hg
  have he : G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) =
      linear (r (Score.view hd Q ε h p x η) a u z v) w +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] :=
    P16K.P3.linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
  have h1 := hl w hw hm η hη a θ
  rw [hlin]
  linarith

/-- **The corrected interior from the second-freeze pieces** at one instance. -/
theorem fineCoreInteriorC_of_v2 (hT2 : T2 hd ε h) (hT3 : T3 hd ε h) (h1a : P16K.P1a)
    (h1b : P1b2) (h3 : P3D) (h4 : P4c2) (hx : OK (plan hd Q ε h).K ε p x) :
    P4R.FineCoreInteriorC hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := r5_of_P3D hd Q ε h p x h3 hT2 hT3 hx ht hn hex hu hu' hz hz' hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hdom := fineSys_dom2 hd Q ε h p x h1a h1b hx ht hn hw hm hη a u z v θ
  refine ⟨δK hd ε h, δK_pos hd ε h, sysOf2 hd Q ε h p x hdom, ?_, ?_⟩
  · rw [sysOf2_unmarked]
    exact hr w hw hm η hη a θ
  · simp_rw [sysOf2_markedAt]
    exact h4 hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

end Assembly

/-- **`P16.KbdGoal` from the second freeze**: (T2) and (T3) at every `(d, ε, h)`, the proved
`P16K.P1a`, and the pieces `P1b2`, `P3D`, `P4c2`. -/
theorem kbdGoal_of_v2
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P16K.P1a) (h1b : P1b2) (h3 : P3D) (h4 : P4c2) : P16.KbdGoal :=
  P4R.kbdGoal_of_T2_fineCoreC (fun hd ε h => hT2 hd ε h) fun hd Q ε h p x hx =>
    fineCoreInteriorC_of_v2 hd Q ε h p x (hT2 hd ε h) (hT3 hd ε h) h1a h1b h3 h4 hx

/-- The same with (P3D) split into (P3aD) and (P3bD). -/
theorem kbdGoal_of_v2'
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P16K.P1a) (h1b : P1b2) (h3a : P3aD) (h3b : P3bD) (h4 : P4c2) : P16.KbdGoal :=
  kbdGoal_of_v2 hT2 hT3 h1a h1b (p3D_of_split h3a h3b) h4

/-- The same with the kernel form (P4K2). -/
theorem kbdGoal_of_v2K
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h1a : P16K.P1a) (h1b : P1b2) (h3 : P3D) (h4 : P4K2) : P16.KbdGoal :=
  kbdGoal_of_v2 hT2 hT3 h1a h1b h3 (p4c2_of_p4K2 h4)

end CritFPTAS.CA1V2J.P16.P16K2
end
