import CritFPTAS.CA1V2_P16K2_I

/-!
# P16K2-T3. The D0 Revision 8 text for (T3), checked on scratch copies (D0 untouched)

reports/P16K2-plan.md §3. Revision 8 sits on top of Revision 7 (reports/P16-T1T2-proposal.md,
staged/ca1v2-rev7): it adds `sigPrice`, `sigCap`, `loadCap` to section `Tube` of `CA1V2_D0.lean`
after `namedCap`, and caps the tube by both. The literal D0 text is copied below as
`sigPriceD0`, `sigCapD0`, `loadCapD0`, `tubeD08` (Revision 7's `namedCD0`, `namedGD0`,
`namedCapD0` are `altOpusPI`'s copies).

## Checked here (no `sorry`, standard axioms)

* `sigPriceD0_eq`, `sigCapD0_eq`, `loadCapD0_eq`: the D0 text is the freeze's `P16K2.sigPrice`,
  `sigCap`, `loadCap` (so (T3) at the revised tube is `⟨tube_le_sigCap, tube_le_loadCap⟩`).
* `tubeD08_pos`, `tubeD08_pos_text` (the proof text proposed for `D0.tube_pos`), the four
  Revision 7 interfaces with unchanged statements (`tubeD08_le_act`, `tubeD08_le_cap`,
  `tubeD08_mul_divisor`), and
* **`T2_D08`, `T3_D08`, `T2T3_D08`**: (T2) at `(C_PI, G_R2)` and (T3) hold together at the
  revised tube; **`T1_D08`**: (T1) at `Γ_PI` still holds.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2.D0Text8
open Finset SCB25

section
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "b₀" => (Copies.divisor hd ε h)

/-- Proposed `D0.sigPrice` (Revision 8). -/
def sigPriceD0 : ℝ :=
  altOpusPI.namedCD0 hd ε h * (1 + D0.envelope hd ε h) * ((altOpusPI.namedGD0 hd ε : ℝ) + 1) *
    Real.exp (D0.small hd ε * ((altOpusPI.namedGD0 hd ε : ℝ) + 1))

/-- Proposed `D0.sigCap` (Revision 8). -/
def sigCapD0 : ℝ :=
  (D0.tolerance hd ε h).χ * min 1 (D0.base0 hd ε h * (D0.tolerance hd ε h).ρ) /
    (8 * SCB25.cPiB25 d * sigPriceD0 hd ε h)

/-- Proposed `D0.loadCap` (Revision 8); `b20C` is written out. -/
def loadCapD0 : ℝ :=
  (D0.activity hd ε h).choose * Real.sqrt ((D0.tolerance hd ε h).χ /
    (8 * (4 + 2 / min (1 / 8) (min ((D0.tolerance hd ε h).η / 2) (D0.small hd ε / 65536) / 4)) *
      (1 + (D0.tolerance hd ε h).ξ30)))

/-- Proposed `D0.tube` (Revision 8). -/
def tubeD08 : ℝ :=
  min (min ((D0.activity hd ε h).choose / (2 * (1 + D0.envelope hd ε h +
      (D0.auxPrice d (D0.small hd ε) : ℝ)))) (altOpusPI.namedCapD0 hd ε h))
    (min (sigCapD0 hd ε h) (loadCapD0 hd ε h))

theorem sigPriceD0_eq : sigPriceD0 hd ε h = sigPrice hd ε h := by
  unfold sigPriceD0 sigPrice
  rw [altOpusPI.namedCD0_eq, altOpusPI.namedGD0_eq]

theorem sigCapD0_eq : sigCapD0 hd ε h = sigCap hd ε h := by
  unfold sigCapD0 sigCap
  rw [sigPriceD0_eq]

theorem loadCapD0_eq : loadCapD0 hd ε h = loadCap hd ε h := rfl

theorem tubeD08_eq : tubeD08 hd ε h =
    min (altOpusPI.tubeD0 hd ε h) (min (sigCapD0 hd ε h) (loadCapD0 hd ε h)) := rfl

theorem tubeD08_pos : 0 < tubeD08 hd ε h := by
  rw [tubeD08_eq, sigCapD0_eq, loadCapD0_eq]
  exact lt_min (altOpusPI.tubeD0_pos hd ε h) (lt_min (sigCap_pos hd ε h) (loadCap_pos hd ε h))

/-- The proof text proposed for `D0.tube_pos` (Revision 8), run on the scratch copy. -/
theorem tubeD08_pos_text : 0 < tubeD08 hd ε h := by
  have he := D0.envelope_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hη := (D0.tolerance_pos hd ε h).2.2.2.2.2.1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hs := D0.small_pos hd h
  have hC : 0 < altOpusPI.namedCD0 hd ε h := by
    unfold altOpusPI.namedCD0 altOpusPI.namedΓD0 D0.stageUnit; positivity
  have hP : 0 < sigPriceD0 hd ε h := by unfold sigPriceD0; positivity
  have hc : (0 : ℝ) < SCB25.cPiB25 d := by unfold SCB25.cPiB25; positivity
  have hm : 0 < min 1 (D0.base0 hd ε h * (D0.tolerance hd ε h).ρ) := lt_min one_pos (by positivity)
  have hm' : 0 < min (1 / 8 : ℝ) (min ((D0.tolerance hd ε h).η / 2) (D0.small hd ε / 65536) / 4) :=
    lt_min (by norm_num) (by have := lt_min (half_pos hη) (show 0 < D0.small hd ε / 65536 by positivity); positivity)
  refine lt_min (lt_min (div_pos (D0.activity hd ε h).choose_spec.1 (by positivity))
    (Real.sqrt_pos.mpr (by positivity))) (lt_min (by unfold sigCapD0; positivity) ?_)
  exact mul_pos (D0.activity hd ε h).choose_spec.1 (Real.sqrt_pos.mpr (by positivity))

/-- Revision 7 interface `D0.tube_le_act`, unchanged statement. -/
theorem tubeD08_le_act : tubeD08 hd ε h ≤ a₀ / b₀ :=
  (min_le_left _ _).trans (altOpusPI.tubeD0_le_act hd ε h)

/-- Revision 7 interface `D0.tube_le_cap`, unchanged statement. -/
theorem tubeD08_le_cap : tubeD08 hd ε h ≤ altOpusPI.namedCapD0 hd ε h :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- Revision 7 interface `D0.tube_mul_divisor_le`, unchanged statement. -/
theorem tubeD08_mul_divisor : tubeD08 hd ε h * b₀ ≤ a₀ := by
  have hb := Copies.divisor_pos hd ε h
  calc tubeD08 hd ε h * b₀ ≤ a₀ / b₀ * b₀ :=
        mul_le_mul_of_nonneg_right (tubeD08_le_act hd ε h) hb.le
    _ = a₀ := div_mul_cancel₀ _ hb.ne'

theorem tubeD08_le_sigCap : tubeD08 hd ε h ≤ sigCap hd ε h :=
  ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (sigCapD0_eq hd ε h)

theorem tubeD08_le_loadCap : tubeD08 hd ε h ≤ loadCap hd ε h :=
  ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (loadCapD0_eq hd ε h)

/-- **(T2) at the revised tube**, in the form of `P16K2.T2` with `tubeD08` for `D0.tube`. -/
theorem T2_D08 :
    tubeD08 hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε) :=
  (tubeD08_le_cap hd ε h).trans_eq (altOpusPI.namedCapD0_eq hd ε h)

/-- **(T3) at the revised tube**, in the form of `P16K2.T3` with `tubeD08` for `D0.tube`. -/
theorem T3_D08 : tubeD08 hd ε h ≤ sigCap hd ε h ∧ tubeD08 hd ε h ≤ loadCap hd ε h :=
  ⟨tubeD08_le_sigCap hd ε h, tubeD08_le_loadCap hd ε h⟩

/-- **(T2) and (T3) hold together at the revised tube, and it stays positive.** -/
theorem T2T3_D08 : 0 < tubeD08 hd ε h ∧
    tubeD08 hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε) ∧
    tubeD08 hd ε h ≤ sigCap hd ε h ∧ tubeD08 hd ε h ≤ loadCap hd ε h :=
  ⟨tubeD08_pos hd ε h, T2_D08 hd ε h, T3_D08 hd ε h⟩

/-- **(T1) at the revised tube** at `Γ_PI` (`altOpusPI.degreeTubeAt_of_act`). -/
theorem T1_D08 : altOpusPI.DegreeTubeAt (d := d) (tubeD08 hd ε h) (altOpusPI.Γ_PI hd ε h) :=
  altOpusPI.degreeTubeAt_of_act hd ε h (tubeD08_pos hd ε h).le (tubeD08_le_act hd ε h)
    (zero_le_one.trans (altOpusPI.one_le_Γ_PI hd ε h))
    ((altOpusPI.act_mul_Γ_PI hd ε h).trans (by norm_num))

end

end CritFPTAS.CA1V2J.P16.P16K2.D0Text8
end
