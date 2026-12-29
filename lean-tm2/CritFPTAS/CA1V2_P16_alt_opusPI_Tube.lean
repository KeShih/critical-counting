import CritFPTAS.CA1V2_P16_alt_kimiR2

/-!
# P16 (`altOpusPI`). The two tube inequalities (T1), (T2) and a check of the D0 revision

CA1V2-design.md, Revisions 4–5 ("Obstruction 2", `D0.stageUnit`); reports/P16-T1T2-proposal.md.

**(T1) needs no D0 change.** `degreeTube_now`: at the installed `D0.tube = a₀/b₀`,
`D0.tube · (stageUnit d · Γ) ≤ a₀ Γ / 2 ≤ 1/2` for every `0 ≤ Γ` with `a₀ Γ ≤ 1`; in
particular for every `Γ ≤ 256` (`activity_le_inv256`). The first component of agy's
`TubeDomR4` holds likewise (`tubeDomR4_fst_now`). Both use the installed tube only through
`tube_le_act_now : D0.tube ≤ a₀/b₀`, which stays true after the revision.

**(T2) needs the D0 revision.** `D0.tube ≤ namedTube C G` relates the activity `a₀` (chosen
by `ConcreteC4.N.act_exists` from `D0.source`) to the KBD tolerance `χ`, the envelope and the
continuation price; D0 states no inequality between them. Recommended revision (`tubeRev2`):
`tube := min (a₀/b₀) (tubeR2 (max 1 C) G)`; the stage term of the three-term form
`tubeRev = min (a₀/b₀) (min (1/(2·stageUnit d·max 1 Γ)) (tubeR2 (max 1 C) G))` is redundant
for `Γ ≤ 256` (and for the P16 constant `Γ_PI`, `a₀ Γ_PI ≤ 1/128`). `tubeR2 ≤ namedTube`
(`altAgyR2.tubeR2_le_namedTube`), so one cap serves both the `contPrice` route of `altNamed`
and the `thetaR2` route of `altAgyR2`. Checked here, for any `C Γ` and `G`, without modifying
D0:
* two-term form: `tubeRev2_pos`, `tubeRev2_le_act`, `tubeRev2_mul_divisor`, (T1)
  `degreeTubeAt_rev2`, (T2) `namedTubeAt_rev2`, `tubeCapAt_rev2` (`TubeDomR4`),
  `constR2At_rev2`, `constPAt_rev2`;
* three-term form: `tubeRev_pos`, `tubeRev_le_act`, `tubeRev_mul_divisor`, (T1)
  `degreeTubeAt_rev` (every `Γ`), (T2) `namedTubeAt_rev`, `tubeR2At_rev`, `tubeCapAt_rev`,
  `constR2At_rev`, `constPAt_rev`;
* the three activity lemmas with `≤`: `pay_degree_le` (for `Copies.pay_degree`),
  `pay_degree_full_le` (for `altAgy.pay_degree_full`), `activity_degree_at`, `scale_full_at`.
`DegreeTube`, `NamedConst`, `ConstP`, `ConstR2`, `TubeDomR4` read the tube only through
`D0.tube` / `(plan …).K.ρu`; the `…At` forms below take the tube value as an argument and
agree with them at `r = D0.tube` by `Iff.rfl` (`degreeTube_iff`, `tubeDomR4_iff`,
`constP_iff`, `constR2_iff`).

Reused: `altAgy.activity_le_small_div_envelope`, `altAgy.replayUnit_pos`,
`altNamed.small_le_quarter`, `altNamed.bound_half`, `altNamed.contPrice_lt_one`,
`altAgyR2.tubeR2_le_namedTube`, `altAgyR2.thetaR2_lt_one`, `altAgyR2.contPrice_le_thetaR2`;
the proofs of `stageUnit_eq`, `stage_le_envelope`, `stage_tube` follow
`scratch/ca1v2-rev4/check/Rev4Check.lean:129–154`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altOpusPI
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16

set_option maxHeartbeats 800000

section Tube
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "b₀" => (Copies.divisor hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)

/-! ## 1. The stage factor and the installed tube -/

theorem stageUnit_eq_D0 : D0.stageUnit d = altNamed.stageUnit d := by
  unfold D0.stageUnit altNamed.stageUnit P12.altCodex.stagePrice P12.stageBase
  ring

theorem stageUnit_eq_replay : altNamed.stageUnit d = 3 * altAgy.replayUnit d := rfl

theorem stage_le_envelope : altNamed.stageUnit d ≤ D0.envelope hd ε h := by
  rw [← stageUnit_eq_D0]
  have hr := (D0.reserve_pos hd h).le
  have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
  unfold D0.envelope
  have := le_abs_self (D0.stageUnit d)
  have := abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0)
  have := abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose
  have := abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose
  linarith

theorem act_pos : 0 < a₀ := (D0.activity hd ε h).choose_spec.1

theorem envelope_ge_two : 2 ≤ D0.envelope hd ε h := by
  have hr := (D0.reserve_pos hd h).le
  have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
  unfold D0.envelope
  have := abs_nonneg (SCAn.A20.a20C (D0.layout hd ε).ε0)
  have := abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose
  have := abs_nonneg (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose
  have := abs_nonneg (D0.stageUnit d)
  linarith

/-- The installed activity is tiny: `a₀ ≤ small / (2 · envelope) ≤ 1/256`. -/
theorem activity_le_inv256 : a₀ ≤ 1 / 256 := by
  have h1 := altAgy.activity_le_small_div_envelope hd ε h
  have he := envelope_ge_two hd ε h
  have hs := altNamed.small_le_quarter hd ε h
  have hs0 := D0.small_pos hd h
  have hθ : 0 ≤ thetaW d * Real.sqrt d := mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg _)
  have hs1 : D0.small hd ε ≤ 1 / 64 := by linarith
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The only fact about the installed tube used below. Since Revision 7 (the D0 revision of
reports/P16-T1T2-proposal.md) it is `D0.tube_le_act` (`min_le_left`). -/
theorem tube_le_act_now : D0.tube hd ε h ≤ a₀ / b₀ := D0.tube_le_act hd ε h

/-- The stage factor at the activity-limited tube is at most half the activity. -/
theorem stage_act : altNamed.stageUnit d * (a₀ / b₀) ≤ a₀ / 2 := by
  have hs := stage_le_envelope hd ε h
  have ha := act_pos hd ε h
  have he := D0.envelope_pos hd ε h
  have hx : (0 : ℝ) ≤ (D0.auxPrice d (D0.small hd ε) : ℝ) := Nat.cast_nonneg _
  have hu : 0 < altNamed.stageUnit d := altNamed.stageUnit_pos d
  unfold Copies.divisor
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The installed tube times the stage factor is at most half the activity. -/
theorem stage_tube : altNamed.stageUnit d * D0.tube hd ε h ≤ a₀ / 2 :=
  (mul_le_mul_of_nonneg_left (tube_le_act_now hd ε h) (altNamed.stageUnit_pos d).le).trans
    (stage_act hd ε h)

/-- **(T1) at the installed D0**: no revision is needed for `DegreeTube`. -/
theorem degreeTube_now {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : a₀ * Γ ≤ 1) :
    altNamed.DegreeTube hd ε h Γ := by
  unfold altNamed.DegreeTube
  have hst := stage_tube hd ε h
  have ht := (D0.tube_pos hd ε h).le
  calc D0.tube hd ε h * (altNamed.stageUnit d * Γ)
      = (altNamed.stageUnit d * D0.tube hd ε h) * Γ := by ring
    _ ≤ (a₀ / 2) * Γ := mul_le_mul_of_nonneg_right hst hΓ0
    _ = a₀ * Γ / 2 := by ring
    _ ≤ 1 / 2 := by linarith

theorem degreeTube_now_le {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ 256) :
    altNamed.DegreeTube hd ε h Γ := by
  refine degreeTube_now hd ε h hΓ0 ?_
  have ha := activity_le_inv256 hd ε h
  have ha0 := (act_pos hd ε h).le
  nlinarith

/-- The first component of agy's `TubeDomR4` at the installed D0. -/
theorem tubeDomR4_fst_now {Γ : ℝ} (hΓ : max 1 Γ ≤ 256) :
    D0.tube hd ε h ≤ 1 / (2 * (3 * altAgy.replayUnit d * max 1 Γ)) := by
  have hst := stage_tube hd ε h
  have ha := activity_le_inv256 hd ε h
  have hu := altAgy.replayUnit_pos d
  have hm : 1 ≤ max 1 Γ := le_max_left _ _
  rw [stageUnit_eq_replay] at hst
  rw [le_div_iff₀ (by positivity)]
  have ht := (D0.tube_pos hd ε h).le
  calc D0.tube hd ε h * (2 * (3 * altAgy.replayUnit d * max 1 Γ))
      = 2 * max 1 Γ * (3 * altAgy.replayUnit d * D0.tube hd ε h) := by ring
    _ ≤ 2 * max 1 Γ * (a₀ / 2) := by gcongr
    _ = max 1 Γ * a₀ := by ring
    _ ≤ 256 * (1 / 256) := mul_le_mul hΓ ha (act_pos hd ε h).le (by norm_num)
    _ = 1 := by norm_num

/-! ## 2. The tube inequalities as functions of the tube value -/

/-- (T1) at a tube value `r`. -/
def DegreeTubeAt (r Γ : ℝ) : Prop := r * (altNamed.stageUnit d * Γ) ≤ 1 / 2

theorem degreeTube_iff (Γ : ℝ) :
    altNamed.DegreeTube hd ε h Γ ↔ DegreeTubeAt (d := d) (D0.tube hd ε h) Γ := Iff.rfl

/-- agy's combined cap `TubeDomR4` at a tube value `r`. -/
def TubeDomAt (r C Γ : ℝ) : Prop := r ≤ altAgyR2.tubeCapR4 hd ε h C Γ

theorem tubeDomR4_iff (C Γ : ℝ) :
    altAgyR2.TubeDomR4 hd ε h C Γ ↔ TubeDomAt hd ε h (D0.tube hd ε h) C Γ := Iff.rfl

/-- `altNamed.ConstP` at a tube value `r` (it reads the tube only as `(plan …).K.ρu`). -/
def ConstPAt (r pd pc C : ℝ) (G : ℕ) : Prop :=
  2 * (C * r) ^ 2 * (altNamed.bound pd pc G ^ 2 * D0.envelope hd ε h + 1) ≤ (τ₀).χ

theorem constP_iff {m : ℕ} (Q : Quadrature d m) (pd pc C : ℝ) (G : ℕ) :
    altNamed.ConstP hd Q ε h pd pc C G ↔ ConstPAt hd ε h (D0.tube hd ε h) pd pc C G := Iff.rfl

theorem constR2_iff {m : ℕ} (Q : Quadrature d m) (pd C : ℝ) (G : ℕ) :
    altAgyR2.ConstR2 hd Q ε h pd C G ↔
      ConstPAt hd ε h (D0.tube hd ε h) pd (altAgyR2.thetaR2 hd ε) C G := Iff.rfl

/-! ## 3. The proposed revised tube -/

/-- **The proposed D0 revision** (reports/P16-T1T2-proposal.md). -/
def tubeRev (C Γ : ℝ) (G : ℕ) : ℝ :=
  min (a₀ / b₀) (min (1 / (2 * (altNamed.stageUnit d * max 1 Γ)))
    (altAgyR2.tubeR2 hd ε h (max 1 C) G))

theorem tubeR2_pos (C : ℝ) (G : ℕ) : 0 < altAgyR2.tubeR2 hd ε h (max 1 C) G := by
  have hχ : 0 < (τ₀).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  have hc : 0 < 1 - altAgyR2.thetaR2 hd ε := by linarith [altAgyR2.thetaR2_lt_one hd ε h]
  have hC : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  unfold altAgyR2.tubeR2
  apply Real.sqrt_pos.mpr
  positivity

theorem tubeRev_pos (C Γ : ℝ) (G : ℕ) : 0 < tubeRev hd ε h C Γ G := by
  have hu := altNamed.stageUnit_pos d
  have hm : 0 < max 1 Γ := lt_of_lt_of_le zero_lt_one (le_max_left 1 Γ)
  unfold tubeRev
  exact lt_min (div_pos (act_pos hd ε h) (Copies.divisor_pos hd ε h))
    (lt_min (by positivity) (tubeR2_pos hd ε h C G))

theorem tubeRev_le_act (C Γ : ℝ) (G : ℕ) : tubeRev hd ε h C Γ G ≤ a₀ / b₀ :=
  min_le_left _ _

theorem tubeRev_mul_divisor (C Γ : ℝ) (G : ℕ) : tubeRev hd ε h C Γ G * b₀ ≤ a₀ := by
  have hb := Copies.divisor_pos hd ε h
  calc tubeRev hd ε h C Γ G * b₀ ≤ a₀ / b₀ * b₀ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
    _ = a₀ := div_mul_cancel₀ _ hb.ne'

/-- **(T1) at the revised tube**, for every `Γ`. -/
theorem degreeTubeAt_rev (C Γ : ℝ) (G : ℕ) :
    DegreeTubeAt (d := d) (tubeRev hd ε h C Γ G) Γ := by
  unfold DegreeTubeAt
  have hu := altNamed.stageUnit_pos d
  have hm : 1 ≤ max 1 Γ := le_max_left _ _
  have h1 : tubeRev hd ε h C Γ G ≤ 1 / (2 * (altNamed.stageUnit d * max 1 Γ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ht := (tubeRev_pos hd ε h C Γ G).le
  rw [le_div_iff₀ (by positivity)] at h1
  have hmono : altNamed.stageUnit d * Γ ≤ altNamed.stageUnit d * max 1 Γ :=
    mul_le_mul_of_nonneg_left (le_max_right 1 Γ) hu.le
  nlinarith [mul_le_mul_of_nonneg_left hmono ht]

/-- The cap at `thetaR2` (agy) at the revised tube. -/
theorem tubeR2At_rev (C Γ : ℝ) (G : ℕ) :
    tubeRev hd ε h C Γ G ≤ altAgyR2.tubeR2 hd ε h (max 1 C) G :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma namedTube_mono {C C' : ℝ} (hC0 : C ≠ 0) (hC : |C| ≤ |C'|) (G : ℕ) :
    altNamed.namedTube hd ε h C' G ≤ altNamed.namedTube hd ε h C G := by
  unfold altNamed.namedTube
  apply Real.sqrt_le_sqrt
  have hχ : 0 < (τ₀).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  have hc : 0 < 1 - altNamed.contPrice hd ε := by linarith [altNamed.contPrice_lt_one hd ε h]
  set D := 64 * ((G : ℝ) + 1) ^ 2 / (1 - altNamed.contPrice hd ε) ^ 4 * D0.envelope hd ε h + 1
  have hD : 0 < D := by positivity
  have hsq : C ^ 2 ≤ C' ^ 2 := by
    rw [← sq_abs C, ← sq_abs C']
    exact pow_le_pow_left₀ (abs_nonneg _) hC 2
  have hpos : 0 < C ^ 2 := by positivity
  exact div_le_div_of_nonneg_left hχ.le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hD.le)

/-- At `C = 0` the cap vanishes (`x / 0 = 0`), so (T2) `D0.tube ≤ namedTube 0 G` is false. -/
theorem namedTube_zero (G : ℕ) : altNamed.namedTube hd ε h 0 G = 0 := by
  unfold altNamed.namedTube
  simp

/-- The `thetaR2` cap is antitone in the constant. -/
theorem tubeR2_anti {C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (G : ℕ) :
    altAgyR2.tubeR2 hd ε h C' G ≤ altAgyR2.tubeR2 hd ε h C G := by
  unfold altAgyR2.tubeR2
  apply Real.sqrt_le_sqrt
  have hχ : 0 < (τ₀).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  set D := 64 * ((G : ℝ) + 1) ^ 2 / (1 - altAgyR2.thetaR2 hd ε) ^ 4 * D0.envelope hd ε h + 1
  have hD : 0 < D := by positivity
  have hsq : C ^ 2 ≤ C' ^ 2 := pow_le_pow_left₀ hC.le hCC 2
  exact div_le_div_of_nonneg_left hχ.le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hD.le)

/-- **(T2) at the revised tube** (the `contPrice` cap of `altNamed`), for every `C > 0`.
(At `C = 0`, `namedTube 0 G = √(χ/0) = 0`, so (T2) is unsatisfiable there; `ConstP` itself
holds trivially at `C = 0`.) -/
theorem namedTubeAt_rev {C : ℝ} (hC : 0 < C) (Γ : ℝ) (G : ℕ) :
    tubeRev hd ε h C Γ G ≤ altNamed.namedTube hd ε h C G := by
  refine (tubeR2At_rev hd ε h C Γ G).trans ((altAgyR2.tubeR2_le_namedTube hd ε h _ G).trans ?_)
  apply namedTube_mono hd ε h hC.ne'
  rw [abs_of_pos hC, abs_of_pos (zero_lt_one.trans_le (le_max_left 1 C))]
  exact le_max_right 1 C

/-- agy's combined cap `TubeDomR4` at the revised tube (`G = G_R2`). -/
theorem tubeCapAt_rev (C Γ : ℝ) :
    TubeDomAt hd ε h (tubeRev hd ε h C Γ (altAgyR2.G_R2 hd ε)) C Γ := by
  unfold TubeDomAt altAgyR2.tubeCapR4
  refine le_min ?_ (tubeR2At_rev hd ε h C Γ _)
  have h1 : tubeRev hd ε h C Γ (altAgyR2.G_R2 hd ε) ≤
      1 / (2 * (altNamed.stageUnit d * max 1 Γ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  exact h1

/-- The constant inequality at degree price `1/2` from a cap at continuation price `pc`. -/
theorem constPAt_of_cap {pc : ℝ} (hpc1 : pc < 1) {C r : ℝ} (hr0 : 0 ≤ r) (G : ℕ)
    (hcap : r ≤ Real.sqrt ((τ₀).χ / (2 * C ^ 2 *
      (64 * ((G : ℝ) + 1) ^ 2 / (1 - pc) ^ 4 * D0.envelope hd ε h + 1)))) :
    ConstPAt hd ε h r (1 / 2) pc C G := by
  unfold ConstPAt
  have hχ : 0 < (τ₀).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  have hc : 0 < 1 - pc := by linarith
  have hB2 : altNamed.bound (1 / 2) pc G ^ 2 = 64 * ((G : ℝ) + 1) ^ 2 / (1 - pc) ^ 4 := by
    rw [altNamed.bound_half]
    field_simp
    ring
  rw [hB2]
  set D := 64 * ((G : ℝ) + 1) ^ 2 / (1 - pc) ^ 4 * D0.envelope hd ε h + 1 with hD
  have hD0 : 0 < D := by positivity
  rcases eq_or_ne C 0 with hC0 | hC0
  · rw [hC0]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact hχ.le
  have hC2 : 0 < C ^ 2 := by positivity
  have hsq : r ^ 2 ≤ (τ₀).χ / (2 * C ^ 2 * D) := by
    have h2 := pow_le_pow_left₀ hr0 hcap 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)] at hsq
  calc 2 * (C * r) ^ 2 * D = r ^ 2 * (2 * C ^ 2 * D) := by ring
    _ ≤ (τ₀).χ := hsq

/-- **`altAgyR2.ConstR2` at the revised tube** (`thetaR2`, degree price `1/2`). -/
theorem constR2At_rev {C : ℝ} (hC : 0 ≤ C) (Γ : ℝ) (G : ℕ) :
    ConstPAt hd ε h (tubeRev hd ε h C Γ G) (1 / 2) (altAgyR2.thetaR2 hd ε) C G := by
  have h1 := constPAt_of_cap hd ε h (altAgyR2.thetaR2_lt_one hd ε h)
    (tubeRev_pos hd ε h C Γ G).le G (tubeR2At_rev hd ε h C Γ G) (C := max 1 C)
  unfold ConstPAt at h1 ⊢
  have hr0 := (tubeRev_pos hd ε h C Γ G).le
  have hle : (C * tubeRev hd ε h C Γ G) ^ 2 ≤ (max 1 C * tubeRev hd ε h C Γ G) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC hr0) (mul_le_mul_of_nonneg_right (le_max_right 1 C) hr0) 2
  have hfac : 0 ≤ altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) G ^ 2 *
      D0.envelope hd ε h + 1 := by
    have := D0.envelope_pos hd ε h
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hfac).trans h1

/-- Monotonicity of the constant inequality in the continuation price. -/
theorem constPAt_mono_pc {pc pc' : ℝ} (hpc : pc ≤ pc') (hpc1 : pc' < 1) {r C : ℝ} {G : ℕ}
    (hc : ConstPAt hd ε h r (1 / 2) pc' C G) : ConstPAt hd ε h r (1 / 2) pc C G := by
  unfold ConstPAt at hc ⊢
  have he := D0.envelope_pos hd ε h
  have h1 : 0 < 1 - pc' := by linarith
  have h2 : 1 - pc' ≤ 1 - pc := by linarith
  have hb : altNamed.bound (1 / 2) pc G ≤ altNamed.bound (1 / 2) pc' G := by
    rw [altNamed.bound_half, altNamed.bound_half]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ h1.le h2 2)
  have hb0 : 0 ≤ altNamed.bound (1 / 2) pc G := by
    rw [altNamed.bound_half]; have : 0 < 1 - pc := by linarith
    positivity
  have hsq := pow_le_pow_left₀ hb0 hb 2
  refine le_trans ?_ hc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hsq he.le]

/-- **`altNamed.ConstP` at the revised tube** (`contPrice`, degree price `1/2`), `C ≥ 0`. -/
theorem constPAt_rev {C : ℝ} (hC : 0 ≤ C) (Γ : ℝ) (G : ℕ) :
    ConstPAt hd ε h (tubeRev hd ε h C Γ G) (1 / 2) (altNamed.contPrice hd ε) C G :=
  constPAt_mono_pc hd ε h (altAgyR2.contPrice_le_thetaR2 hd ε) (altAgyR2.thetaR2_lt_one hd ε h)
    (constR2At_rev hd ε h hC Γ G)

/-! ## 3b. The recommended two-term revision (no stage term) -/

/-- (T1) for every tube value below the activity-limited one: the stage factor costs at most
half the activity per degree. -/
theorem stage_le_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a₀ / b₀) :
    altNamed.stageUnit d * r ≤ a₀ / 2 :=
  (mul_le_mul_of_nonneg_left hr (altNamed.stageUnit_pos d).le).trans (stage_act hd ε h)

theorem degreeTubeAt_of_le {r Γ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a₀ / b₀) (hΓ0 : 0 ≤ Γ)
    (hΓ : Γ ≤ 256) : DegreeTubeAt (d := d) r Γ := by
  unfold DegreeTubeAt
  have hst := stage_le_of_le hd ε h hr0 hr
  have ha := activity_le_inv256 hd ε h
  have ha0 := (act_pos hd ε h).le
  calc r * (altNamed.stageUnit d * Γ) = (altNamed.stageUnit d * r) * Γ := by ring
    _ ≤ (a₀ / 2) * Γ := mul_le_mul_of_nonneg_right hst hΓ0
    _ ≤ (1 / 256 / 2) * 256 := by
        apply mul_le_mul _ hΓ hΓ0 (by norm_num)
        linarith
    _ ≤ 1 / 2 := by norm_num


/-- (T1) for every tube value below the activity-limited one, for every `Γ` with `a₀ Γ ≤ 1`. -/
theorem degreeTubeAt_of_act {r Γ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a₀ / b₀) (hΓ0 : 0 ≤ Γ)
    (hΓ : a₀ * Γ ≤ 1) : DegreeTubeAt (d := d) r Γ := by
  unfold DegreeTubeAt
  have hst := stage_le_of_le hd ε h hr0 hr
  calc r * (altNamed.stageUnit d * Γ) = (altNamed.stageUnit d * r) * Γ := by ring
    _ ≤ (a₀ / 2) * Γ := mul_le_mul_of_nonneg_right hst hΓ0
    _ = a₀ * Γ / 2 := by ring
    _ ≤ 1 / 2 := by linarith

/-- The first component of `TubeDomR4` for every tube value below the activity-limited one. -/
theorem tubeDomFst_of_act {r Γ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a₀ / b₀)
    (hΓ : a₀ * max 1 Γ ≤ 1) : r ≤ 1 / (2 * (3 * altAgy.replayUnit d * max 1 Γ)) := by
  have hst := stage_le_of_le hd ε h hr0 hr
  rw [stageUnit_eq_replay] at hst
  have hu := altAgy.replayUnit_pos d
  have hm : 1 ≤ max 1 Γ := le_max_left _ _
  rw [le_div_iff₀ (by positivity)]
  calc r * (2 * (3 * altAgy.replayUnit d * max 1 Γ))
      = 2 * max 1 Γ * (3 * altAgy.replayUnit d * r) := by ring
    _ ≤ 2 * max 1 Γ * (a₀ / 2) := by gcongr
    _ = a₀ * max 1 Γ := by ring
    _ ≤ 1 := hΓ

/-- **The recommended revision**: `tube := min (a₀/b₀) (tubeR2 (max 1 C) G)`. -/
def tubeRev2 (C : ℝ) (G : ℕ) : ℝ :=
  min (a₀ / b₀) (altAgyR2.tubeR2 hd ε h (max 1 C) G)

theorem tubeRev2_pos (C : ℝ) (G : ℕ) : 0 < tubeRev2 hd ε h C G :=
  lt_min (div_pos (act_pos hd ε h) (Copies.divisor_pos hd ε h)) (tubeR2_pos hd ε h C G)

theorem tubeRev2_le_act (C : ℝ) (G : ℕ) : tubeRev2 hd ε h C G ≤ a₀ / b₀ :=
  min_le_left _ _

/-- (T1) at the two-term revision, for `0 ≤ Γ ≤ 256`. -/
theorem degreeTubeAt_rev2 (C : ℝ) (G : ℕ) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ 256) :
    DegreeTubeAt (d := d) (tubeRev2 hd ε h C G) Γ :=
  degreeTubeAt_of_le hd ε h (tubeRev2_pos hd ε h C G).le (tubeRev2_le_act hd ε h C G) hΓ0 hΓ

/-- (T2) at the two-term revision, `contPrice` cap (`C > 0`) and `thetaR2` cap. -/
theorem namedTubeAt_rev2 {C : ℝ} (hC : 0 < C) (G : ℕ) :
    tubeRev2 hd ε h C G ≤ altNamed.namedTube hd ε h C G := by
  refine (min_le_right _ _).trans ((altAgyR2.tubeR2_le_namedTube hd ε h _ G).trans ?_)
  apply namedTube_mono hd ε h hC.ne'
  rw [abs_of_pos hC, abs_of_pos (zero_lt_one.trans_le (le_max_left 1 C))]
  exact le_max_right 1 C

/-- agy's `TubeDomR4` at the two-term revision, for `max 1 Γ ≤ 256`. -/
theorem tubeCapAt_rev2 (C : ℝ) {Γ : ℝ} (hΓ : max 1 Γ ≤ 256) :
    TubeDomAt hd ε h (tubeRev2 hd ε h C (altAgyR2.G_R2 hd ε)) C Γ := by
  unfold TubeDomAt altAgyR2.tubeCapR4
  refine le_min ?_ (min_le_right _ _)
  have hr0 := (tubeRev2_pos hd ε h C (altAgyR2.G_R2 hd ε)).le
  have hst := stage_le_of_le hd ε h hr0 (tubeRev2_le_act hd ε h C _)
  rw [stageUnit_eq_replay] at hst
  have ha := activity_le_inv256 hd ε h
  have hu := altAgy.replayUnit_pos d
  have hm : 1 ≤ max 1 Γ := le_max_left _ _
  rw [le_div_iff₀ (by positivity)]
  calc tubeRev2 hd ε h C (altAgyR2.G_R2 hd ε) * (2 * (3 * altAgy.replayUnit d * max 1 Γ))
      = 2 * max 1 Γ * (3 * altAgy.replayUnit d * tubeRev2 hd ε h C (altAgyR2.G_R2 hd ε)) := by
        ring
    _ ≤ 2 * max 1 Γ * (a₀ / 2) := by gcongr
    _ = max 1 Γ * a₀ := by ring
    _ ≤ 256 * (1 / 256) := mul_le_mul hΓ ha (act_pos hd ε h).le (by norm_num)
    _ = 1 := by norm_num

/-- The constant inequalities at the two-term revision (`thetaR2`, then `contPrice`). -/
theorem constR2At_rev2 {C : ℝ} (hC : 0 ≤ C) (G : ℕ) :
    ConstPAt hd ε h (tubeRev2 hd ε h C G) (1 / 2) (altAgyR2.thetaR2 hd ε) C G := by
  have hr0 := (tubeRev2_pos hd ε h C G).le
  have h1 := constPAt_of_cap hd ε h (altAgyR2.thetaR2_lt_one hd ε h) hr0 G
    (min_le_right _ _ : tubeRev2 hd ε h C G ≤ altAgyR2.tubeR2 hd ε h (max 1 C) G) (C := max 1 C)
  unfold ConstPAt at h1 ⊢
  have hle : (C * tubeRev2 hd ε h C G) ^ 2 ≤ (max 1 C * tubeRev2 hd ε h C G) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC hr0) (mul_le_mul_of_nonneg_right (le_max_right 1 C) hr0) 2
  have hfac : 0 ≤ altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) G ^ 2 *
      D0.envelope hd ε h + 1 := by
    have := D0.envelope_pos hd ε h
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hfac).trans h1

theorem constPAt_rev2 {C : ℝ} (hC : 0 ≤ C) (G : ℕ) :
    ConstPAt hd ε h (tubeRev2 hd ε h C G) (1 / 2) (altNamed.contPrice hd ε) C G :=
  constPAt_mono_pc hd ε h (altAgyR2.contPrice_le_thetaR2 hd ε) (altAgyR2.thetaR2_lt_one hd ε h)
    (constR2At_rev2 hd ε h hC G)

theorem tubeRev2_mul_divisor (C : ℝ) (G : ℕ) : tubeRev2 hd ε h C G * b₀ ≤ a₀ := by
  have hb := Copies.divisor_pos hd ε h
  calc tubeRev2 hd ε h C G * b₀ ≤ a₀ / b₀ * b₀ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
    _ = a₀ := div_mul_cancel₀ _ hb.ne'

end Tube

/-! ## 4. The activity lemmas with `≤` (the repairs the revision needs) -/

section Activity
variable {d : ℕ}

/-- `Copies.pay_degree` with `r · b ≤ a` instead of `r · b = a`. -/
lemma pay_degree_le {a r b q ρ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (ha : r * b ≤ a) (hq : a ≤ q) (hρ : a ≤ ρ) {u : U3} (hu : ∀ i, ‖u i‖ ≤ r)
    {δ : A3} {k s : ℕ} (hd : k + s ≤ δ.2.1 + δ.2.2) :
    ‖mon δ u‖ * b ^ Copies.order δ ≤ ρ ^ k * (q ^ s * a ^ (Copies.order δ - (k + s))) := by
  have hn : k + s ≤ Copies.order δ := by unfold Copies.order; omega
  have ha' : 0 < a := lt_of_lt_of_le (mul_pos hr hb) ha
  have hm : ‖mon δ u‖ ≤ r ^ Copies.order δ := by
    unfold mon Copies.order
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    gcongr <;> exact hu _
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hb.le _)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hr hb).le ha _).trans ?_
  have he : a ^ k * a ^ s * a ^ (Copies.order δ - (k + s)) = a ^ Copies.order δ := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hn]
  rw [← he, mul_assoc]
  have ha0 : 0 ≤ a := ha'.le
  gcongr
  exact pow_nonneg (ha0.trans hρ) k

/-- `altAgy.pay_degree_full` with `r · b ≤ a`. -/
lemma pay_degree_full_le {a r b ρ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (ha : r * b ≤ a) (hρ : a ≤ ρ) {u : U3} (hu : ∀ i, ‖u i‖ ≤ r)
    {δ : A3} {k : ℕ} (hk : k ≤ Copies.order δ) :
    ‖mon δ u‖ * b ^ Copies.order δ ≤ ρ ^ k * a ^ (Copies.order δ - k) := by
  have ha' : 0 < a := lt_of_lt_of_le (mul_pos hr hb) ha
  have hm : ‖mon δ u‖ ≤ r ^ Copies.order δ := by
    unfold mon Copies.order
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
    gcongr <;> exact hu _
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hb.le _)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hr hb).le ha _).trans ?_
  have he : a ^ k * a ^ (Copies.order δ - k) = a ^ Copies.order δ := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha'.le hρ k) (pow_nonneg ha'.le _)

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "B₀" => (D0.base0 hd ε h)
local notation "b₀" => (Copies.divisor hd ε h)

/-- `Copies.activity_degree` at any tube value `r` with `r · b₀ ≤ a₀`. -/
lemma activity_degree_at {r : ℝ} (hr : 0 < r) (hrb : r * b₀ ≤ a₀) {u : U3}
    (hu : ∀ i, ‖u i‖ ≤ r) {δ : A3} {k s : ℕ} (hg : k + s ≤ δ.2.1 + δ.2.2) :
    ‖mon δ u‖ * b₀ ^ Copies.order δ ≤
      (τ₀).ρ ^ k * ((τ₀).q ^ s * a₀ ^ (Copies.order δ - (k + s))) :=
  pay_degree_le hr (Copies.divisor_pos hd ε h) hrb (Copies.activity_q hd ε h)
    (D0.activity hd ε h).choose_spec.2.2.1 hu hg

/-- `altAgy.scale_full` at any tube value `r` with `r · b₀ ≤ a₀`. -/
lemma scale_full_at {r : ℝ} (hr : 0 < r) (hrb : r * b₀ ≤ a₀) {P : Finset ℕ} (D : Witness.Sig P)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ r) {δ : A3} (hk : D.val.card ≤ Copies.order δ) :
    ‖mon δ u / (Witness.wt P B₀ (τ₀).ρ D : ℂ)‖ ≤
      a₀ ^ (Copies.order δ - D.val.card) / (B₀ ^ (1 + D.val.card) * b₀ ^ Copies.order δ) := by
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hr' := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hb := Copies.divisor_pos hd ε h
  have hw := Witness.price P hB hr' D
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, Witness.wt,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pay_degree_full_le hr hb hrb (D0.activity hd ε h).choose_spec.2.2.1 hu hk
  convert mul_le_mul_of_nonneg_left hh (pow_nonneg hB.le (1 + D.val.card)) using 1 <;> ring

end Activity

end CritFPTAS.CA1V2J.P16.altOpusPI
end
