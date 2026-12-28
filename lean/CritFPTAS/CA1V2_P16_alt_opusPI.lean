import CritFPTAS.CA1V2_P16_alt_opusPI_Tube
import CritFPTAS.CA1V2_P16_alt_opusPI_Decomp

/-!
# P16 (`altOpusPI`). Explicit constants, (T1) proved, the core form of `PolymerInterior`

CA1V2-design.md, P16 sections and Revisions 3–5; combination.md:56–118 ((B21)–(B30), (M2)–(M4));
words.md:145 ((W2)). Builds on `altNamed` (`kbdGoal_of_polymers`), `altAgyR2`
(`kbdGoal_of_polymerR2_indep`, `C_chan`, `TubeDomR4`) and `altKimiR2` (`ReqBounds`,
`polymerJointR2Indep_of_reqBounds`).

## Constants (constants before inputs)

* `Γ_PI hd ε h = 1 + D0.envelope + |(D0.words hd ε).choose / epsM4T(τ₀)^5|`: the whole
  per-degree price already reserved in `D0.reference` (`= altNamed.degPrice / a₀`);
* `C_PI hd ε h = stageUnit d · Γ_PI · max 1 (altAgyR2.C_chan hd ε h)`: the first degree of a
  marked word with its replay stage, its count and agy's channel ceiling (`C_chan` reads only
  `reserve`, `small`, `proj5` and the `d`-only `outputConst`);
* `G_PI hd ε = altNamed.namedG hd ε = D0.span + 2·D0.gap + 4`.
All three are fixed before `D0.tube` (and before every instance).

## Proved here (no `sorry`, standard axioms)

* `degreeTube_PI`: **(T1) holds at the installed D0** (`DegreeTube … Γ_PI`, from
  `degreeTube_now` and `a₀ Γ_PI = degPrice ≤ small/2`); `tubeDomR4_PI`: agy's `TubeDomR4`
  from (T2) alone.
* `kbdGoal_of_T2_polymers` (agy's route), `kbdGoal_of_T2_named` (altNamed's route),
  `kbdGoal_of_T2_core` (the core form below): **(T2) + interior hypothesis ⇒ `P16.KbdGoal`**,
  with no (T1) hypothesis.
* `restrict_blank_split`, `reqCost_blank_le`, `one_le_log_base0`: the unmarked Kimi polymer at
  the blank key and empty signature costs `cost Z (Z + N) δ ≤ 1 + cost Z N δ`, `N` the
  non-quiet unmarked placements (`nonquiet`), and the `1` is paid by `log B₀ ≥ 1`.
* `reqBounds_of_core`: Kimi's `ReqBounds` (hence `PolymerJointR2Indep`) follows from
  `ReqCore`: per `(w, η, a)` a choice `δ θ > 0` with R5 at every `θ` and
  `∑_j (⨆_θ reqMarkedSum θ j)² ≤ (C ρu)² E`. The named kernel, `Wone` and the class-1
  envelope are not needed: `b_j = (⨆_θ reqMarkedSum θ j)/(C ρu)` is the envelope and
  `ch = 0`. `ReqCore` is the exact remaining analytic content.

* `HardCore`, `reqCost_le_hardCore`, `reqMarkedSum_le_hardCore`, `reqUnmarkedSum_le_hardCore`:
  once (W2) supplies, for every signature and key, a hard-core family of required
  configurations (`Decomp.HardCoreForm` relative to the optional gas), Kimi's two aggregates
  are bounded by absolute configuration sums with footprint price `e^{δ|F|}`.
* `tubeD0`, `T1_D0`, `T2_D0`, `tubeDom_D0`, `constR2_D0`, `constP_D0`: the literal D0 text of
  reports/P16-T1T2-proposal.md (scratch copies; `namedCapD0 = tubeR2 C_PI G_R2`) satisfies
  (T1), (T2), agy's `TubeDomR4` and both constant inequalities.

## Open (named hypotheses of the assemblies)

* (T2) `D0.tube ≤ altAgyR2.tubeR2 (C_PI) (G_R2)`: holds after the D0 revision of
  reports/P16-T1T2-proposal.md (checked in `CA1V2_P16_alt_opusPI_Tube.lean`).
* `CoreInterior` (`ReqCore` on the interior regime): R5 for the optional gas plus the squared
  marked loads of the required parts. Truth assessment in the report; the decisive structural
  input is the (W2) hard-core identity for the D8 restricted sums (`Decomp.HardCoreForm`;
  `Decomp.toy_cost` shows no row bound replaces it).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altOpusPI
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Constants -/

section Constants
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

local notation "a₀" => (Exists.choose (D0.activity hd ε h))

/-- The non-stage per-degree constant: the whole per-degree price that D0 reserves in
`D0.reference` (CA1V2_D0.lean:730–732), i.e. `altNamed.degPrice / a₀`: the envelope (reserve,
tie count, the A20 demand constant `a20C`, the U7 constants, the stage unit) and the (W3)
count `|words / epsM4^5|`. -/
def Γ_PI : ℝ :=
  1 + D0.envelope hd ε h + |(D0.words hd ε).choose / ConcreteCA1.L.epsM4T (D0.tolerance hd ε h) ^ 5|

/-- The R2 load constant, fixed before `D0.tube`: the first degree of a marked word carries
its replay stage `stageUnit d`, its (W3) count `Γ_PI` and the channel ceiling of its rows
(`altAgyR2.C_chan`); every further degree is paid by `ρu · stageUnit d · Γ_PI` ((T1)).
`altAgy.outer_price_prod_le` charges `stageUnit d = 3 · replayUnit d` on every degree, the
first included. -/
def C_PI : ℝ := altNamed.stageUnit d * Γ_PI hd ε h * max 1 (altAgyR2.C_chan hd ε h)

/-- The (W3) span coefficient. -/
abbrev G_PI : ℕ := altNamed.namedG hd ε

theorem one_le_Γ_PI : 1 ≤ Γ_PI hd ε h := by
  have := (D0.envelope_pos hd ε h).le
  have := abs_nonneg ((D0.words hd ε).choose / ConcreteCA1.L.epsM4T (D0.tolerance hd ε h) ^ 5)
  unfold Γ_PI
  linarith

theorem one_le_stageUnit : 1 ≤ altNamed.stageUnit d := by
  have h1 := P12.altCodex.stagePrice_one d
  unfold altNamed.stageUnit
  nlinarith

theorem one_le_C_PI : 1 ≤ C_PI hd ε h := by
  have h1 := one_le_stageUnit (d := d)
  have h2 := one_le_Γ_PI hd ε h
  have h3 : (1 : ℝ) ≤ max 1 (altAgyR2.C_chan hd ε h) := le_max_left _ _
  unfold C_PI
  calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

theorem C_PI_pos : 0 < C_PI hd ε h := zero_lt_one.trans_le (one_le_C_PI hd ε h)

theorem C_chan_le_C_PI : altAgyR2.C_chan hd ε h ≤ C_PI hd ε h := by
  have h1 := one_le_stageUnit (d := d)
  have h2 := one_le_Γ_PI hd ε h
  have h3 : altAgyR2.C_chan hd ε h ≤ max 1 (altAgyR2.C_chan hd ε h) := le_max_right _ _
  have h4 : (0 : ℝ) ≤ max 1 (altAgyR2.C_chan hd ε h) := zero_le_one.trans (le_max_left _ _)
  unfold C_PI
  calc altAgyR2.C_chan hd ε h ≤ max 1 (altAgyR2.C_chan hd ε h) := h3
    _ = 1 * 1 * max 1 (altAgyR2.C_chan hd ε h) := by ring
    _ ≤ _ := by gcongr

theorem G_PI_eq : G_PI hd ε = altAgyR2.G_R2 hd ε := rfl

/-- The activity pays the per-degree price: `a₀ · Γ_PI = degPrice ≤ small/2 ≤ 1/128`. -/
theorem act_mul_Γ_PI : a₀ * Γ_PI hd ε h ≤ 1 / 128 := by
  have hp := altNamed.degPrice_le hd ε h
  have hs := altNamed.small_le_quarter hd ε h
  have hθ : 0 ≤ thetaW d * Real.sqrt d := mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg _)
  have he : a₀ * Γ_PI hd ε h = altNamed.degPrice hd ε h := by
    unfold Γ_PI altNamed.degPrice
    ring
  rw [he]
  linarith

/-- **(T1) at the installed D0**, at `Γ_PI`. -/
theorem degreeTube_PI : altNamed.DegreeTube hd ε h (Γ_PI hd ε h) :=
  degreeTube_now hd ε h (zero_le_one.trans (one_le_Γ_PI hd ε h))
    ((act_mul_Γ_PI hd ε h).trans (by norm_num))

/-- agy's `TubeDomR4` at `(C_PI, Γ_PI)` from (T2) alone. -/
theorem tubeDomR4_PI
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε)) :
    altAgyR2.TubeDomR4 hd ε h (C_PI hd ε h) (Γ_PI hd ε h) := by
  unfold altAgyR2.TubeDomR4 altAgyR2.tubeCapR4
  rw [max_eq_right (one_le_C_PI hd ε h), max_eq_right (one_le_Γ_PI hd ε h)]
  refine le_min ?_ hT2
  have hst := stage_tube hd ε h
  rw [stageUnit_eq_replay] at hst
  have hG := act_mul_Γ_PI hd ε h
  have hΓ := one_le_Γ_PI hd ε h
  have hu := altAgy.replayUnit_pos d
  rw [le_div_iff₀ (by positivity)]
  calc D0.tube hd ε h * (2 * (3 * altAgy.replayUnit d * Γ_PI hd ε h))
      = 2 * Γ_PI hd ε h * (3 * altAgy.replayUnit d * D0.tube hd ε h) := by ring
    _ ≤ 2 * Γ_PI hd ε h * (a₀ / 2) := by gcongr
    _ = a₀ * Γ_PI hd ε h := by ring
    _ ≤ 1 := hG.trans (by norm_num)

/-- (T2) at `C_PI` also gives altNamed's (T2). -/
theorem namedTube_of_T2
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε)) :
    D0.tube hd ε h ≤ altNamed.namedTube hd ε h (C_PI hd ε h) (altNamed.namedG hd ε) :=
  hT2.trans (altAgyR2.tubeR2_le_namedTube hd ε h _ _)

end Constants

/-! ## 2. Assemblies from (T2) -/

/-- **`P16.KbdGoal` from (T2) and agy's polymer interior at `(C_PI, Γ_PI, G_R2)`.** -/
theorem kbdGoal_of_T2_polymers
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hP : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altAgyR2.PolymerInteriorR2Indep hd Q ε h p x (C_PI hd ε h) (Γ_PI hd ε h)
          (altAgyR2.G_R2 hd ε)) :
    P16.KbdGoal :=
  altAgyR2.kbdGoal_of_polymerR2_indep (fun hd ε h => C_PI hd ε h) (fun hd ε h => Γ_PI hd ε h)
    (fun hd ε h => (C_PI_pos hd ε h).le) (fun hd ε h => zero_le_one.trans (one_le_Γ_PI hd ε h))
    (fun hd ε h => tubeDomR4_PI hd ε h (hT2 hd ε h)) hP

/-- **`P16.KbdGoal` from (T2) and altNamed's `PolymerInterior` at `(C_PI, Γ_PI, namedG)`.** -/
theorem kbdGoal_of_T2_named
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hP : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altNamed.PolymerInterior hd Q ε h p x (C_PI hd ε h) (Γ_PI hd ε h)
          (altNamed.namedG hd ε)) :
    P16.KbdGoal :=
  altNamed.kbdGoal_of_polymers (fun hd ε h => C_PI hd ε h) (fun hd ε h => Γ_PI hd ε h)
    (fun hd ε h => (C_PI_pos hd ε h).le) (fun hd ε h => zero_le_one.trans (one_le_Γ_PI hd ε h))
    (fun hd ε h => degreeTube_PI hd ε h) (fun hd ε h => namedTube_of_T2 hd ε h (hT2 hd ε h)) hP


/-- **(T2) at `C_PI` also discharges Kimi's `TubeHyp`** (at `C_chan`, `Γ = 1`). -/
theorem kimiTubeHyp_of_T2
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε)) :
    altKimiR2.TubeHyp := by
  intro d hd ε h
  unfold altAgyR2.TubeDomR4 altAgyR2.tubeCapR4
  refine le_min (tubeDomR4_fst_now hd ε h (by norm_num [altKimiR2.Γ])) ?_
  refine (hT2 hd ε h).trans (tubeR2_anti hd ε h (zero_lt_one.trans_le (le_max_left _ _)) ?_ _)
  exact max_le (one_le_C_PI hd ε h) (C_chan_le_C_PI hd ε h)

/-- **Kimi's assembly with the tube hypothesis discharged by (T2).** -/
theorem kbdGoal_of_T2_required
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hR : altKimiR2.RequiredHyp) : P16.KbdGoal :=
  altKimiR2.out.kbd_proof (kimiTubeHyp_of_T2 hT2) hR

/-! ## 3. The unmarked polymer at the blank key -/

section Background
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permBare x.P w)

/-- The non-quiet unmarked placements: blank key, empty signature, not quiet. -/
def nonquiet (S : Finset (Fin (x.t + 1))) : ℂ :=
  ∑ i ∈ (((univ.filter (fun i => Copies.label hd Q ε h p x w i = Fibre.blank d x.t)).filter
      (fun i => Copies.signature hd Q ε h p x w i = Fibre.empty P₀)).filter
      (fun i => ¬ (Fibre.quiet x ((C₀).get i) = true))).filter
      (fun i => Fibre.footprint L₀ ((C₀).get i) ⊆ S),
    Fibre.raw hd Q ε h p x w η a u z v θ i

/-- The blank/empty restricted sum is the optional gas plus the non-quiet placements. -/
theorem restrict_blank_split :
    Fibre.restrict hd Q ε h p x w η a u z v θ (Fibre.empty P₀) (Fibre.blank d x.t) =
      Fibre.optional hd Q ε h p x w η a u z v θ + nonquiet hd Q ε h p x w η a u z v θ := by
  classical
  funext S
  simp only [Fibre.restrict, Fibre.optional, nonquiet, Finset.sum_filter, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : Copies.label hd Q ε h p x w i = Fibre.blank d x.t <;>
  by_cases h2 : Copies.signature hd Q ε h p x w i = Fibre.empty P₀ <;>
  by_cases h3 : Fibre.quiet x ((C₀).get i) = true <;>
  by_cases h4 : Fibre.footprint L₀ ((C₀).get i) ⊆ S <;>
  simp only [List.get_eq_getElem] at h3 h4 <;>
  simp [h1, h2, h3, h4]

theorem wt_empty : Witness.wt P₀ (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h))
    (Fibre.empty P₀) = D0.base0 hd ε h := by
  simp [Witness.wt, Fibre.empty]

/-- **The blank polymer of Kimi's system** costs at most one plus the connected cost of the
non-quiet unmarked placements. -/
theorem reqCost_blank_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) (δ : ℝ) :
    altKimiR2.reqCost hd Q ε h p x w η a u z v θ δ (Fibre.empty P₀) (Fibre.blank d x.t) ≤
      1 + Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (nonquiet hd Q ε h p x w η a u z v θ) δ := by
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  have hB : D0.base0 hd ε h ≠ 0 := (zero_lt_one.trans_le (D0.base0_ge hd ε h)).ne'
  unfold altKimiR2.reqCost
  rw [wt_empty, restrict_blank_split, mul_div_cancel₀ _ hB]
  exact Decomp.cost_background_le _ _ hZ δ

include h in
/-- The empty placement is paid by `log B₀`. -/
theorem one_le_log_base0 : 1 ≤ Real.log (D0.base0 hd ε h) := by
  have hr := (D0.reserve_pos hd h).le
  have ht := (D0.tagPrice_pos hd (D0.small hd ε)).le
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (4 : ℝ) ≤ 2 ^ d := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hB : 13 ≤ D0.base0 hd ε h := by unfold D0.base0; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

end Background

/-! ## 4. The core form of `ReqBounds` -/

section Core
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)
local notation "E₀" => (scoreB26 (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
  (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x)) (D0.obstacle hd ε))

/-- **The core of `PolymerInterior`** at one instance and one `(u, z, v)`: a choice of
`δ θ > 0`, R5 with Kimi's unmarked required polymers at every `θ`, and the squared
maximal marked required loads paid by `(C ρu)² E`. -/
def ReqCore (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
    ∃ δ : (Fin x.t → Fin m) → ℝ, (∀ θ, 0 < δ θ) ∧
      (∀ θ, Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δ θ) +
          altKimiR2.reqUnmarkedSum hd Q ε h p x w η a u z v θ (δ θ) ≤
        linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * E₀ w η a / 2 + Real.log (D0.base0 hd ε h)) ∧
      ∑ j, (⨆ θ, altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j) ^ 2 ≤
        (C * (L₀).K.ρu) ^ 2 * E₀ w η a

/-- **`ReqCore` gives Kimi's `ReqBounds`** with `ch = 0` and the envelope
`b_j = (⨆_θ reqMarkedSum θ j) / (C ρu)`, for every `Γ ≥ 0` and `G`. -/
theorem reqBounds_of_core {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C : ℝ} (hC : 0 < C)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (G : ℕ) (hc : ReqCore hd Q ε h p x r u z v C) :
    altKimiR2.ReqBounds hd Q ε h p x u z v r C Γ G := by
  intro w hw hm η hη a
  obtain ⟨δ, hδ, hR5, hsq⟩ := hc w hw hm η hη a
  set M : Fin x.t → ℝ := fun j =>
    ⨆ θ, altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j with hM
  have hρ : 0 < (L₀).K.ρu := D0.tube_pos hd ε h
  have hCρ : 0 < C * (L₀).K.ρu := mul_pos hC hρ
  have hM0 : ∀ j, 0 ≤ M j := fun j =>
    Real.iSup_nonneg fun θ => altKimiR2.reqMarkedSum_nonneg hd Q ε h p x w η a u z v θ (δ θ) j
  have hMle : ∀ θ j, altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j ≤ M j :=
    fun θ j => by
      show _ ≤ ⨆ θ, altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j
      exact le_ciSup (f := fun θ => altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ (δ θ) j)
        (Set.finite_range _).bddAbove θ
  refine ⟨fun j => M j / (C * (L₀).K.ρu), ⟨fun j => div_nonneg (hM0 j) hCρ.le, ?_⟩,
    fun θ => ⟨δ θ, hδ θ, hR5 θ, fun _ _ _ _ => 0, fun j => ?_, fun j i k l => ?_⟩⟩
  · have he : ∑ j, (M j / (C * (L₀).K.ρu)) ^ 2 = (∑ j, M j ^ 2) / (C * (L₀).K.ρu) ^ 2 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun j _ => div_pow _ _ _
    rw [he, div_le_iff₀ (by positivity)]
    calc ∑ j, M j ^ 2 ≤ (C * (L₀).K.ρu) ^ 2 * E₀ w η a := hsq
      _ = E₀ w η a * (C * (L₀).K.ρu) ^ 2 := mul_comm _ _
  · simp only [sum_const_zero, zero_add]
    rw [mul_div_cancel₀ _ hCρ.ne']
    exact hMle θ j
  · have hW := altNamed.Wone_nonneg hd Q ε h p x w η i
    have hθ := (altAgyR2.thetaR2_pos hd ε).le
    have hu := altAgy.replayUnit_pos d
    split_ifs
    · positivity
    · exact le_rfl

/-- The interior hypothesis in core form (constants first). -/
def CoreInterior (C : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, ReqCore hd Q ε h p x r u z v C

theorem polymerInterior_of_core {C : ℝ} (hC : 0 < C) {Γ : ℝ} (hΓ : 0 ≤ Γ) (G : ℕ)
    (hc : CoreInterior hd Q ε h p x C) :
    altAgyR2.PolymerInteriorR2Indep hd Q ε h p x C Γ G := by
  intro h1 h2 h3 u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hc h1 h2 h3 u hu hu' z hz hz' v hv
  exact ⟨r, altKimiR2.polymerJointR2Indep_of_reqBounds hd Q ε h p x u z v r C Γ G
    (reqBounds_of_core hd Q ε h p x hC hΓ G hr)⟩

end Core

/-- **`P16.KbdGoal` from (T2) and the core interior at `C_PI`.** -/
theorem kbdGoal_of_T2_core
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        CoreInterior hd Q ε h p x (C_PI hd ε h)) :
    P16.KbdGoal :=
  kbdGoal_of_T2_polymers hT2 fun hd Q ε h p x hx =>
    polymerInterior_of_core hd Q ε h p x (C_PI_pos hd ε h)
      (zero_le_one.trans (one_le_Γ_PI hd ε h)) _ (hc hd Q ε h p x hx)


/-! ## 5. Bridge from a (W2) hard-core family to Kimi's aggregates -/

section HardCoreBridge
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permBare x.P w)
local notation "K₀" => (Copies.names hd Q ε h p x w)
local notation "W₀" => (Witness.wt P₀ (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)))

/-- (W2) at the D8 restricted sums, as data (words.md:145, combination.md:99): for every
permanent signature `D` and key `k`, a finite family of required configurations with footprints
and complex weights whose restricted sums are in hard-core form relative to the optional gas.
(Taking the required parts themselves is always possible and gives no information; the
intended family is the non-optional sub-placements with their D8 weights.) -/
structure HardCore where
  R : Witness.Sig P₀ → Copies.Key d x.t → Type
  s : ∀ D k, Finset (R D k)
  F : ∀ D k, R D k → Finset (Fin (x.t + 1))
  wt : ∀ D k, R D k → ℂ
  form : ∀ D k, Decomp.HardCoreForm (s D k) (F D k) (wt D k)
    (Fibre.optional hd Q ε h p x w η a u z v θ) (Fibre.restrict hd Q ε h p x w η a u z v θ D k)

variable {hd Q ε h p x w η a u z v θ}

/-- The absolute configuration sum with footprint price `δ`. -/
def HardCore.abs (H : HardCore hd Q ε h p x w η a u z v θ) (δ : ℝ) (D : Witness.Sig P₀)
    (k : Copies.Key d x.t) : ℝ :=
  ∑ ρ ∈ H.s D k, ‖H.wt D k ρ‖ * Real.exp (δ * ((H.F D k ρ).card : ℝ))

theorem reqCost_le_hardCore (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (H : HardCore hd Q ε h p x w η a u z v θ) (δ : ℝ) (D : Witness.Sig P₀)
    (k : Copies.Key d x.t) :
    altKimiR2.reqCost hd Q ε h p x w η a u z v θ δ D k ≤
      D0.base0 hd ε h * (H.abs δ D k / W₀ D) := by
  have hZ := Fibre.background hd Q ε h p x w η a u z v θ hx hw
  have hB := (zero_lt_one.trans_le (D0.base0_ge hd ε h)).le
  have hW := Witness.price P₀ (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  unfold altKimiR2.reqCost
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Decomp.cost_le_hardcore hZ (H.form D k) δ) hW.le) hB

open Classical in
/-- Kimi's marked aggregate under (W2). -/
theorem reqMarkedSum_le_hardCore (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (H : HardCore hd Q ε h p x w η a u z v θ) (δ : ℝ) (j : Fin x.t) :
    altKimiR2.reqMarkedSum hd Q ε h p x w η a u z v θ δ j ≤
      ∑ D : Witness.Sig P₀, ∑ k : {k : Copies.Key d x.t // k ∈ K₀}, ∑ J : Finset (Fin x.t),
        if j ∈ J ∧ Copies.Allows x.P w k.1 J then
          D0.base0 hd ε h * (H.abs δ D k.1 / W₀ D) else 0 := by
  rw [altKimiR2.reqMarkedSum_eq]
  refine sum_le_sum fun D _ => sum_le_sum fun k _ => sum_le_sum fun J _ => ?_
  split_ifs
  · exact reqCost_le_hardCore hx hw H δ D k.1
  · exact le_rfl

open Classical in
/-- Kimi's unmarked aggregate under (W2). -/
theorem reqUnmarkedSum_le_hardCore (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (H : HardCore hd Q ε h p x w η a u z v θ) (δ : ℝ) :
    altKimiR2.reqUnmarkedSum hd Q ε h p x w η a u z v θ δ ≤
      ∑ D : Witness.Sig P₀, ∑ k : {k : Copies.Key d x.t // k ∈ K₀},
        if Copies.Allows x.P w k.1 ∅ then D0.base0 hd ε h * (H.abs δ D k.1 / W₀ D) else 0 := by
  rw [altKimiR2.reqUnmarkedSum_eq]
  refine sum_le_sum fun D _ => sum_le_sum fun k _ => ?_
  split_ifs
  · exact reqCost_le_hardCore hx hw H δ D k.1
  · exact le_rfl

end HardCoreBridge


/-! ## 6. The proposed D0 text, checked against the P16 hypotheses

Scratch copies of the definitions proposed for D0 in reports/P16-T1T2-proposal.md (D0 itself
is not modified). `outputConst` is agy's (`CA1V2_P16_alt_agy_RowBounds.lean:83`); the proposal
moves that section into D0 unchanged. -/

section D0Text
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "b₀" => (Copies.divisor hd ε h)

/-- Proposed `D0.contRate`. -/
def contRateD0 : ℝ :=
  max (thetaW d * Real.exp (D0.small hd ε)) ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε))

/-- Proposed `D0.namedG`. -/
def namedGD0 : ℕ := D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4

/-- Proposed `D0.namedΓ`. -/
def namedΓD0 : ℝ :=
  1 + D0.envelope hd ε h + |(D0.words hd ε).choose / ConcreteCA1.L.epsM4T (D0.tolerance hd ε h) ^ 5|

/-- Proposed `D0.namedC`. -/
def namedCD0 : ℝ :=
  D0.stageUnit d * namedΓD0 hd ε h * max 1 (Real.sqrt 3 * (6 * ((d : ℝ) - 1) *
    (1 + Real.sqrt (D0.reserve hd ε h / (1 - Real.exp (-(D0.small hd ε))) ^ 2) +
      |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)))

/-- Proposed `D0.namedCap`. -/
def namedCapD0 : ℝ :=
  Real.sqrt ((D0.tolerance hd ε h).χ / (2 * namedCD0 hd ε h ^ 2 *
    (64 * ((namedGD0 hd ε : ℝ) + 1) ^ 2 / (1 - contRateD0 hd ε) ^ 4 * D0.envelope hd ε h + 1)))

/-- Proposed `D0.tube`. -/
def tubeD0 : ℝ :=
  min ((D0.activity hd ε h).choose / (2 * (1 + D0.envelope hd ε h +
    (D0.auxPrice d (D0.small hd ε) : ℝ)))) (namedCapD0 hd ε h)

theorem contRateD0_eq : contRateD0 hd ε = altAgyR2.thetaR2 hd ε := rfl

theorem namedGD0_eq : namedGD0 hd ε = altAgyR2.G_R2 hd ε := rfl

theorem namedΓD0_eq : namedΓD0 hd ε h = Γ_PI hd ε h := rfl

theorem namedCD0_eq : namedCD0 hd ε h = C_PI hd ε h := by
  unfold namedCD0 C_PI
  rw [stageUnit_eq_D0]
  rfl

theorem namedCapD0_eq :
    namedCapD0 hd ε h = altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε) := by
  unfold namedCapD0 altAgyR2.tubeR2
  rw [namedCD0_eq]
  rfl

theorem tubeD0_pos : 0 < tubeD0 hd ε h := by
  have he := D0.envelope_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have hC := C_PI_pos hd ε h
  refine lt_min (div_pos (act_pos hd ε h) (by positivity)) ?_
  rw [namedCapD0_eq]
  exact (max_eq_right (one_le_C_PI hd ε h)) ▸ tubeR2_pos hd ε h (C_PI hd ε h) _

/-- The proof text proposed for `D0.tube_pos`, run on the scratch copy. -/
theorem tubeD0_pos_text : 0 < tubeD0 hd ε h := by
  have he := D0.envelope_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have hC : 0 < namedCD0 hd ε h := by unfold namedCD0 namedΓD0 D0.stageUnit; positivity
  exact lt_min (div_pos (D0.activity hd ε h).choose_spec.1 (by positivity))
    (Real.sqrt_pos.mpr (by positivity))

theorem tubeD0_le_act : tubeD0 hd ε h ≤ a₀ / b₀ := min_le_left _ _

/-- **(T2) for the proposed D0 tube**, in the form taken by the assemblies above. -/
theorem T2_D0 :
    tubeD0 hd ε h ≤ altAgyR2.tubeR2 hd ε h (C_PI hd ε h) (altAgyR2.G_R2 hd ε) :=
  (min_le_right _ _).trans_eq (namedCapD0_eq hd ε h)

/-- **(T1) for the proposed D0 tube** at `Γ_PI`. -/
theorem T1_D0 : DegreeTubeAt (d := d) (tubeD0 hd ε h) (Γ_PI hd ε h) :=
  degreeTubeAt_of_act hd ε h (tubeD0_pos hd ε h).le (tubeD0_le_act hd ε h)
    (zero_le_one.trans (one_le_Γ_PI hd ε h)) ((act_mul_Γ_PI hd ε h).trans (by norm_num))

/-- **agy's `TubeDomR4` for the proposed D0 tube** at `(C_PI, Γ_PI)`. -/
theorem tubeDom_D0 : TubeDomAt hd ε h (tubeD0 hd ε h) (C_PI hd ε h) (Γ_PI hd ε h) := by
  unfold TubeDomAt altAgyR2.tubeCapR4
  rw [max_eq_right (one_le_C_PI hd ε h)]
  refine le_min (tubeDomFst_of_act hd ε h (tubeD0_pos hd ε h).le (tubeD0_le_act hd ε h) ?_)
    (T2_D0 hd ε h)
  rw [max_eq_right (one_le_Γ_PI hd ε h)]
  exact (act_mul_Γ_PI hd ε h).trans (by norm_num)

/-- **The constant inequalities for the proposed D0 tube** (`thetaR2` and `contPrice`). -/
theorem constR2_D0 :
    ConstPAt hd ε h (tubeD0 hd ε h) (1 / 2) (altAgyR2.thetaR2 hd ε) (C_PI hd ε h)
      (altAgyR2.G_R2 hd ε) := by
  have h1 := constPAt_of_cap hd ε h (altAgyR2.thetaR2_lt_one hd ε h) (tubeD0_pos hd ε h).le
    (altAgyR2.G_R2 hd ε) (T2_D0 hd ε h)
  exact h1

theorem constP_D0 :
    ConstPAt hd ε h (tubeD0 hd ε h) (1 / 2) (altNamed.contPrice hd ε) (C_PI hd ε h)
      (altNamed.namedG hd ε) :=
  constPAt_mono_pc hd ε h (altAgyR2.contPrice_le_thetaR2 hd ε) (altAgyR2.thetaR2_lt_one hd ε h)
    (constR2_D0 hd ε h)

theorem tubeD0_mul_divisor : tubeD0 hd ε h * b₀ ≤ a₀ := by
  have hb := Copies.divisor_pos hd ε h
  calc tubeD0 hd ε h * b₀ ≤ a₀ / b₀ * b₀ :=
        mul_le_mul_of_nonneg_right (tubeD0_le_act hd ε h) hb.le
    _ = a₀ := div_mul_cancel₀ _ hb.ne'

end D0Text

end CritFPTAS.CA1V2J.P16.altOpusPI
end
