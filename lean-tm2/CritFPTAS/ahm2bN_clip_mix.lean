import CritFPTAS.AHClip
import CritFPTAS.AHProduct
import CritFPTAS.AHHidden

/-!
# ahm2b node `clip_mix` (CLIPMIX, v1 sub-node of RD11)

Frozen statement: `AHRDNodes.lean:401` (`CritFPTAS.AH.clip_mix`); design report
`formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4.  `may_assume`: none.

Source (`proof/readout.md:127–133`): "Replace `Y` by `Yχ(log|Y|−b)` … This has gauge `C e^b` in the
local alphabet of the factors. Indeed `f(x)=e^xχ(x)` … is an integral of unit phases with bounded
total variation. Use the local contractions `(y_j/|y_j|) exp(iω log|y_j|)` … and use the frequency
multiplier `e^b e^{−iωb}` in Fourier inversion. The factors are read after seeing the outcome of the
public tuple at that time. … Finite-dimensional compactness on the finite public alphabet permits all
the hidden mixtures and frequency averages".

## Proof

`Cc := 2·Cclip²` with `(ψ, Cclip)` from `AHClip.clip_fourier` (`∫‖ψ‖ ≤ Cclip`), chosen before every
input.

1. **Pathwise Fourier identity** (`clip_mix_clip_pathScalar`): `clip_b (pathScalar y) =
   ∫ ψ(ω) e^{b−2πiωb} pathScalar (unitPhase ω ∘ y) dω` — `clip_fourier` with the factors
   `stepScalar`; on a dead history `stepScalar = 1` and `unitPhase ω 1 = 1` (`clip_mix_stepScalar`).
2. **Double integral** (`clip_mix_identity`): the product of the two clipped factors times `G` is
   `∫∫ c(ω,ω') X_{ω,ω'}` (`MeasureTheory.integral_prod_mul`, `integral_mul_const`) with
   `c(ω,ω') = clipMixDens ψ b ω · clipMixDens ψ b' ω'` and
   `X_{ω,ω'} = pathScalar(uP_ω yS) · pathScalar(uP_ω' yD) · G` (`clipMixX`); the draw average is a
   finite sum (`integral_finsetSum`, integrability by `Integrable.mul_prod` and `Integrable.mul_bdd`,
   `‖X‖ ≤ ‖G‖`).
3. **Gauge of each member** (`clip_mix_inPathGauge_X`): `X_{ω,ω'}` has path gauge `N`
   (`isPathReading_pathScalar` + `norm_unitPhase_le`, `IsPathReading.inPathGauge_one`,
   `InPathGauge.mul`); `Re` and `Im = Re(−i ·)` of its draw average have table gauge `N`
   (`InPathGauge.smul`, `.re`, `.inGaugeT_pathAvg`).
4. **Mixture** (`clip_mix_approx`): `Re(c·Y) = Re c · Re Y + (−Im c) · Im Y`; apply
   `AHHidden.approx_integral_density` twice on `ℝ × ℝ` (`volume.prod volume`) with the real densities
   `Re c`, `−Im c` at accuracy `δ/2`; measurability from continuity in `(ω, ω')`
   (`clip_mix_continuous_pathAvg`); add (`InGaugeT.add`).
5. **Gauge bound**: `∫|Re c|, ∫|Im c| ≤ ∫‖c‖ = (∫‖ψ‖)² e^{b+b'} ≤ Cclip² e^{b+b'}`
   (`clip_mix_integral_norm`); `N ≥ 0` by `InPathGauge.nonneg`; `InGaugeT.mono`.

Reused: `CritFPTAS.AH.clip_fourier`, `CritFPTAS.AH.norm_unitPhase_le`, `CritFPTAS.AH.unitPhase`,
`CritFPTAS.AH.clip` (AHClip); `CritFPTAS.AH.isPathReading_pathScalar`,
`CritFPTAS.AH.IsPathReading.inPathGauge_one`, `CritFPTAS.AH.InPathGauge.mul`, `.smul`, `.re`,
`.inGaugeT_pathAvg`, `.nonneg`, `CritFPTAS.AH.pathAvg`, `CritFPTAS.AH.pathScalar`,
`CritFPTAS.AH.stepScalar` (AHProduct); `CritFPTAS.AH.approx_integral_density` (AHHidden);
`CritFPTAS.InGaugeT.add`, `.mono`, `.congr`, `.abs_le` (PublicTableLemmas); Mathlib
`MeasureTheory.integral_prod_mul`, `MeasureTheory.Integrable.mul_prod`, `integral_finsetSum`,
`integral_mul_const`, `integral_smul`, `integral_re`, `integral_add`, `integral_mono`,
`Integrable.mul_bdd`, `Integrable.re`, `Integrable.im`, `Continuous.comp_aestronglyMeasurable`,
`Complex.norm_exp`, `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`,
`Complex.norm_le_abs_re_add_abs_im`, `continuous_finsetProd`, `continuous_finsetSum`.
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

section ClipMix

/-! ## Unit phases along a path -/

/-- The Fourier density of the clipping at threshold `b`: `ψ(ω) e^{b − 2πiωb}`
(`readout.md:130`, "the frequency multiplier `e^b e^{−iωb}`"). -/
noncomputable def clipMixDens (ψ : ℝ → ℂ) (b ω : ℝ) : ℂ :=
  ψ ω * Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b)

/-- The local unit-phase contractions `unitPhase ω ∘ y` of a scalar local factor
(`readout.md:129`). -/
noncomputable def clipMixU {V : Type*} {d k : ℕ} (ω : ℝ) (y : LocalScalar V d k ℂ) :
    LocalScalar V d k ℂ :=
  fun t p c ℓ o => unitPhase ω (y t p c ℓ o)

/-- The member `X_{ω,ω'} = pathScalar(uP_ω yS) · pathScalar(uP_ω' yD) · G` of the frequency mixture
at `z = (ω, ω')`. -/
noncomputable def clipMixX {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (z : ℝ × ℝ) :
    PathFn V d 𝔗.k ℂ :=
  fun t w D => pathScalar P 𝔗 (clipMixU z.1 yS) t w D * pathScalar P 𝔗 (clipMixU z.2 yD) t w D *
    G t w D

theorem clip_mix_unitPhase_one (ω : ℝ) : unitPhase ω 1 = 1 := by
  simp [unitPhase]

theorem clip_mix_continuous_unitPhase (y : ℂ) : Continuous fun ω : ℝ => unitPhase ω y := by
  by_cases hy : y = 0
  · simp only [unitPhase, hy, if_true]
    exact continuous_const
  · simp only [unitPhase, hy, if_false]
    fun_prop

theorem clip_mix_norm_exp (b ω : ℝ) :
    ‖Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b)‖ = Real.exp b := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem clip_mix_norm_dens (ψ : ℝ → ℂ) (b ω : ℝ) : ‖clipMixDens ψ b ω‖ = ‖ψ ω‖ * Real.exp b := by
  rw [clipMixDens, norm_mul, clip_mix_norm_exp]

theorem clip_mix_integrable_dens {ψ : ℝ → ℂ} (hψ : Integrable ψ) (b : ℝ) :
    Integrable (clipMixDens ψ b) := by
  have hcont : Continuous fun ω : ℝ => Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) := by
    fun_prop
  have h : clipMixDens ψ b =
      fun ω => ψ ω * Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) := rfl
  rw [h]
  exact hψ.mul_bdd hcont.aestronglyMeasurable (ae_of_all _ fun ω => (clip_mix_norm_exp b ω).le)

section Path

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem clip_mix_stepScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k ℂ) (ω : ℝ) {t : ℕ} (h : Word d t) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) :
    stepScalar P 𝔗 (clipMixU ω y) h ℓ T = unitPhase ω (stepScalar P 𝔗 y h ℓ T) := by
  rcases hr : P.run h with _ | st
  · simp only [stepScalar, hr, clip_mix_unitPhase_one]
  · simp only [stepScalar, hr, clipMixU]

theorem clip_mix_pathScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k ℂ) (ω : ℝ) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    pathScalar P 𝔗 (clipMixU ω y) t w D =
      ∏ j, unitPhase ω (stepScalar P 𝔗 y (stepHist t w j).2 (w j) (D j)) := by
  simp only [pathScalar, clip_mix_stepScalar]

theorem clip_mix_norm_pathScalar_le (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k ℂ) (ω : ℝ) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    ‖pathScalar P 𝔗 (clipMixU ω y) t w D‖ ≤ 1 := by
  rw [clip_mix_pathScalar, norm_prod]
  exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => norm_unitPhase_le _ _

theorem clip_mix_continuous_pathScalar (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (y : LocalScalar V d 𝔗.k ℂ) (t : ℕ) (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    Continuous fun ω : ℝ => pathScalar P 𝔗 (clipMixU ω y) t w D := by
  simp only [clip_mix_pathScalar]
  exact continuous_finsetProd _ fun j _ => clip_mix_continuous_unitPhase _

/-- **Pathwise Fourier identity** (`readout.md:127–131`): the clipped product of scalar local
factors is the frequency mixture of the products of their unit phases. -/
theorem clip_mix_clip_pathScalar {ψ : ℝ → ℂ}
    (hψ : ∀ (b : ℝ) (m : ℕ) (y : Fin m → ℂ), clip b (∏ j, y j) =
      ∫ ω, ψ ω * Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) * ∏ j, unitPhase ω (y j))
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (y : LocalScalar V d 𝔗.k ℂ) (b : ℝ) (t : ℕ)
    (w : Word d t) (D : Fin t → Fin 𝔗.k → List V) :
    clip b (pathScalar P 𝔗 y t w D) =
      ∫ ω, clipMixDens ψ b ω * pathScalar P 𝔗 (clipMixU ω y) t w D := by
  rw [show pathScalar P 𝔗 y t w D = ∏ j, stepScalar P 𝔗 y (stepHist t w j).2 (w j) (D j) from rfl,
    hψ b t fun j => stepScalar P 𝔗 y (stepHist t w j).2 (w j) (D j)]
  simp only [clip_mix_pathScalar, clipMixDens]

theorem clip_mix_norm_X_le (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (z : ℝ × ℝ) (t : ℕ) (w : Word d t)
    (D : Fin t → Fin 𝔗.k → List V) : ‖clipMixX P 𝔗 yS yD G z t w D‖ ≤ ‖G t w D‖ := by
  simp only [clipMixX, norm_mul]
  have h1 := clip_mix_norm_pathScalar_le P 𝔗 yS z.1 t w D
  have h2 := clip_mix_norm_pathScalar_le P 𝔗 yD z.2 t w D
  calc ‖pathScalar P 𝔗 (clipMixU z.1 yS) t w D‖ * ‖pathScalar P 𝔗 (clipMixU z.2 yD) t w D‖ *
        ‖G t w D‖ ≤ 1 * 1 * ‖G t w D‖ := by gcongr
    _ = ‖G t w D‖ := by ring

theorem clip_mix_continuous_X (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (t : ℕ) (w : Word d t)
    (D : Fin t → Fin 𝔗.k → List V) : Continuous fun z : ℝ × ℝ => clipMixX P 𝔗 yS yD G z t w D := by
  simp only [clipMixX]
  exact (((clip_mix_continuous_pathScalar P 𝔗 yS t w D).comp continuous_fst).mul
    ((clip_mix_continuous_pathScalar P 𝔗 yD t w D).comp continuous_snd)).mul continuous_const

theorem clip_mix_continuous_pathAvg (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (t : ℕ) (w : Word d t) :
    Continuous fun z : ℝ × ℝ => pathAvg P 𝔗 (clipMixX P 𝔗 yS yD G z) t w := by
  simp only [pathAvg, Complex.real_smul]
  exact continuous_finsetSum _ fun D _ =>
    continuous_const.mul (clip_mix_continuous_X P 𝔗 yS yD G t w D)

/-- **Gauge of each member** (`readout.md:129–131`, "The factors are read after seeing the outcome of
the public tuple"): `X_{ω,ω'}` has path gauge `N` whenever `G` does. -/
theorem clip_mix_inPathGauge_X (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (yS yD : LocalScalar V d 𝔗.k ℂ) {G : PathFn V d 𝔗.k ℂ} {N : ℝ}
    (hG : InPathGauge ℂ P 𝔗 N G) (z : ℝ × ℝ) : InPathGauge ℂ P 𝔗 N (clipMixX P 𝔗 yS yD G z) := by
  have h1 := (isPathReading_pathScalar P 𝔗 (clipMixU z.1 yS)
    fun t p c ℓ o => norm_unitPhase_le _ _).inPathGauge_one
  have h2 := (isPathReading_pathScalar P 𝔗 (clipMixU z.2 yD)
    fun t p c ℓ o => norm_unitPhase_le _ _).inPathGauge_one
  have h := (h1.mul h2).mul hG
  rw [one_mul, one_mul] at h
  exact h

/-- **The double-integral identity** (`readout.md:127–131`): the draw average of
`clip_b(∏ yS) · clip_{b'}(∏ yD) · G` is `∫∫ c(ω,ω') · avg X_{ω,ω'}` over `ℝ × ℝ`. -/
theorem clip_mix_identity {ψ : ℝ → ℂ} (hψint : Integrable ψ)
    (hψ : ∀ (b : ℝ) (m : ℕ) (y : Fin m → ℂ), clip b (∏ j, y j) =
      ∫ ω, ψ ω * Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) * ∏ j, unitPhase ω (y j))
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ)
    (G : PathFn V d 𝔗.k ℂ) (b b' : ℝ) (t : ℕ) (w : Word d t) :
    pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w =
      ∫ z : ℝ × ℝ, (clipMixDens ψ b z.1 * clipMixDens ψ b' z.2) *
        pathAvg P 𝔗 (clipMixX P 𝔗 yS yD G z) t w ∂((volume : Measure ℝ).prod volume) := by
  have hc : Integrable (fun z : ℝ × ℝ => clipMixDens ψ b z.1 * clipMixDens ψ b' z.2)
      ((volume : Measure ℝ).prod volume) :=
    (clip_mix_integrable_dens hψint b).mul_prod (clip_mix_integrable_dens hψint b')
  have hD : ∀ D : Fin t → Fin 𝔗.k → List V,
      clip b (pathScalar P 𝔗 yS t w D) * clip b' (pathScalar P 𝔗 yD t w D) * G t w D =
        ∫ z : ℝ × ℝ, (clipMixDens ψ b z.1 * clipMixDens ψ b' z.2) * clipMixX P 𝔗 yS yD G z t w D
          ∂((volume : Measure ℝ).prod volume) := by
    intro D
    rw [clip_mix_clip_pathScalar hψ, clip_mix_clip_pathScalar hψ,
      ← integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)),
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [clipMixX]
    ring
  have hint : ∀ D ∈ jointSupp P 𝔗 t w, Integrable (fun z : ℝ × ℝ => jointWeight P 𝔗 t w D •
      ((clipMixDens ψ b z.1 * clipMixDens ψ b' z.2) * clipMixX P 𝔗 yS yD G z t w D))
      ((volume : Measure ℝ).prod volume) := by
    intro D _
    exact (hc.mul_bdd (clip_mix_continuous_X P 𝔗 yS yD G t w D).aestronglyMeasurable
      (ae_of_all _ fun z => clip_mix_norm_X_le P 𝔗 yS yD G z t w D)).smul (jointWeight P 𝔗 t w D)
  simp only [pathAvg, hD]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Finset.mul_sum, mul_smul_comm]

/-- **The mixture step** (`readout.md:133`, "Finite-dimensional compactness on the finite public
alphabet permits all the hidden mixtures and frequency averages"; `AHHidden.approx_integral_density`
twice): for an integrable complex density `c` and a family `X` of path gauge `N` whose draw averages
are measurable at level `t`, the real part of `∫ c · avg X` is `δ`-close at level `t` to a function
of table gauge `N ∫|Re c| + N ∫|Im c|`. -/
theorem clip_mix_approx {P : DirectedProblem V d} {𝔗 : PublicTable V d} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (c : Ω → ℂ) (hc : Integrable c μ)
    (X : Ω → PathFn V d 𝔗.k ℂ) {N : ℝ} (hX : ∀ z, InPathGauge ℂ P 𝔗 N (X z)) (t : ℕ)
    (hm : ∀ w : Word d t, AEStronglyMeasurable (fun z => pathAvg P 𝔗 (X z) t w) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Fn d, InGaugeT P 𝔗 (N * ∫ z, |(c z).re| ∂μ + N * ∫ z, |(c z).im| ∂μ) f ∧
      ∀ w : Word d t, |f t w - (∫ z, c z * pathAvg P 𝔗 (X z) t w ∂μ).re| ≤ δ := by
  have hg1 : ∀ z, InGaugeT P 𝔗 N (fun t w => (pathAvg P 𝔗 (X z) t w).re) := by
    intro z
    refine (hX z).re.inGaugeT_pathAvg.congr fun t w => ?_
    simp only [pathAvg, Complex.re_sum, Complex.smul_re, smul_eq_mul, RCLike.re_to_complex]
  have hg2 : ∀ z, InGaugeT P 𝔗 N (fun t w => (pathAvg P 𝔗 (X z) t w).im) := by
    intro z
    have h := ((hX z).smul (-Complex.I)).re.inGaugeT_pathAvg
    rw [norm_neg, Complex.norm_I, one_mul] at h
    refine h.congr fun t w => ?_
    simp [pathAvg, Complex.im_sum, Complex.mul_re]
  have hY : ∀ (w : Word d t) z, ‖pathAvg P 𝔗 (X z) t w‖ ≤ 2 * N := by
    intro w z
    have h1 := (hg1 z).abs_le t w
    have h2 := (hg2 z).abs_le t w
    calc ‖pathAvg P 𝔗 (X z) t w‖
        ≤ |(pathAvg P 𝔗 (X z) t w).re| + |(pathAvg P 𝔗 (X z) t w).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ N + N := add_le_add h1 h2
      _ = 2 * N := by ring
  have hmre : ∀ w : Word d t, AEStronglyMeasurable (fun z => (pathAvg P 𝔗 (X z) t w).re) μ :=
    fun w => Complex.continuous_re.comp_aestronglyMeasurable (hm w)
  have hmim : ∀ w : Word d t, AEStronglyMeasurable (fun z => (pathAvg P 𝔗 (X z) t w).im) μ :=
    fun w => Complex.continuous_im.comp_aestronglyMeasurable (hm w)
  have hcre : Integrable (fun z => (c z).re) μ := hc.re
  have hcim : Integrable (fun z => -(c z).im) μ := hc.im.neg
  obtain ⟨f1, hf1, hf1e⟩ := approx_integral_density μ (fun z => (c z).re) hcre
    (fun z t w => (pathAvg P 𝔗 (X z) t w).re) hg1 t (fun w => (hmre w).aemeasurable)
    (half_pos hδ)
  obtain ⟨f2, hf2, hf2e⟩ := approx_integral_density μ (fun z => -(c z).im) hcim
    (fun z t w => (pathAvg P 𝔗 (X z) t w).im) hg2 t (fun w => (hmim w).aemeasurable)
    (half_pos hδ)
  refine ⟨fun t w => f1 t w + f2 t w, ?_, fun w => ?_⟩
  · have h := hf1.add hf2
    simp only [abs_neg] at h
    exact h
  · have hcY : Integrable (fun z => c z * pathAvg P 𝔗 (X z) t w) μ :=
      hc.mul_bdd (hm w) (ae_of_all _ (hY w))
    have hA : Integrable (fun z => (c z).re * (pathAvg P 𝔗 (X z) t w).re) μ :=
      hcre.mul_bdd (hmre w) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hY w z))
    have hB : Integrable (fun z => -(c z).im * (pathAvg P 𝔗 (X z) t w).im) μ :=
      hcim.mul_bdd (hmim w) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (hY w z))
    have hre : ∫ z, (c z * pathAvg P 𝔗 (X z) t w).re ∂μ =
        (∫ z, c z * pathAvg P 𝔗 (X z) t w ∂μ).re := integral_re hcY
    have hsplit : (∫ z, c z * pathAvg P 𝔗 (X z) t w ∂μ).re =
        (∫ z, (c z).re * (pathAvg P 𝔗 (X z) t w).re ∂μ) +
          ∫ z, -(c z).im * (pathAvg P 𝔗 (X z) t w).im ∂μ := by
      rw [← integral_add hA hB, ← hre]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Complex.mul_re]
      ring
    have e1 := hf1e w
    have e2 := hf2e w
    beta_reduce at e1 e2 ⊢
    rw [hsplit]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem clip_mix_integral_norm (ψ : ℝ → ℂ) (b b' : ℝ) :
    ∫ z : ℝ × ℝ, ‖clipMixDens ψ b z.1 * clipMixDens ψ b' z.2‖ ∂((volume : Measure ℝ).prod volume) =
      (∫ ω, ‖ψ ω‖) ^ 2 * Real.exp (b + b') := by
  calc ∫ z : ℝ × ℝ, ‖clipMixDens ψ b z.1 * clipMixDens ψ b' z.2‖ ∂((volume : Measure ℝ).prod volume)
      = ∫ z : ℝ × ℝ, ‖clipMixDens ψ b z.1‖ * ‖clipMixDens ψ b' z.2‖
          ∂((volume : Measure ℝ).prod volume) := by simp only [norm_mul]
    _ = (∫ ω, ‖clipMixDens ψ b ω‖) * ∫ ω, ‖clipMixDens ψ b' ω‖ :=
        integral_prod_mul (L := ℝ) (fun ω => ‖clipMixDens ψ b ω‖) (fun ω => ‖clipMixDens ψ b' ω‖)
    _ = ((∫ ω, ‖ψ ω‖) * Real.exp b) * ((∫ ω, ‖ψ ω‖) * Real.exp b') := by
        simp only [clip_mix_norm_dens, integral_mul_const]
    _ = (∫ ω, ‖ψ ω‖) ^ 2 * Real.exp (b + b') := by rw [Real.exp_add]; ring

end Path

/-! ## The node -/

/-- **CLIPMIX** (v1 sub-node of RD11; `readout.md:127–133`: "Replace `Y` by `Yχ(log|Y|−b)` … This
has gauge `C e^b` in the local alphabet of the factors. Indeed `f(x)=e^xχ(x)` … is an integral of
unit phases with bounded total variation. Use the local contractions `(y_j/|y_j|) exp(iω log|y_j|)`
… and use the frequency multiplier `e^b e^{−iωb}` in Fourier inversion. The factors are read after
seeing the outcome of the public tuple at that time. … Finite-dimensional compactness on the finite
public alphabet permits all the hidden mixtures and frequency averages"): there is a constant `C_c`
(from `AHClip.clip_fourier`) such that for any two products of scalar local factors `yS`, `yD` on a
table and any complex path function `G` of path gauge `N`, the real part of the draw average of
`clip_b(∏ yS) · clip_{b'}(∏ yD) · G` is, at every level `t` and to any accuracy `δ > 0`, a function
of table gauge `C_c N e^{b+b'}`. -/
theorem clip_mix :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ := by
  obtain ⟨ψ, Cclip, hψint, hψC, hψ⟩ := clip_fourier
  have hψ0 : 0 ≤ ∫ ω, ‖ψ ω‖ := integral_nonneg fun ω => norm_nonneg (ψ ω)
  have hC0 : 0 ≤ Cclip := hψ0.trans hψC
  refine ⟨2 * Cclip ^ 2, by positivity, ?_⟩
  intro V _ _ d P 𝔗 yS yD G N hG b b' t δ hδ
  have hN : 0 ≤ N := hG.nonneg
  have hc : Integrable (fun z : ℝ × ℝ => clipMixDens ψ b z.1 * clipMixDens ψ b' z.2)
      ((volume : Measure ℝ).prod volume) :=
    (clip_mix_integrable_dens hψint b).mul_prod (clip_mix_integrable_dens hψint b')
  obtain ⟨f, hf, hfe⟩ := clip_mix_approx ((volume : Measure ℝ).prod volume)
    (fun z : ℝ × ℝ => clipMixDens ψ b z.1 * clipMixDens ψ b' z.2) hc
    (clipMixX P 𝔗 yS yD G) (clip_mix_inPathGauge_X P 𝔗 yS yD hG) t
    (fun w => (clip_mix_continuous_pathAvg P 𝔗 yS yD G t w).aestronglyMeasurable) hδ
  refine ⟨f, hf.mono ?_, fun w => ?_⟩
  · have hnorm := clip_mix_integral_norm ψ b b'
    have he : 0 ≤ Real.exp (b + b') := (Real.exp_pos _).le
    have hsq : (∫ ω, ‖ψ ω‖) ^ 2 ≤ Cclip ^ 2 := pow_le_pow_left₀ hψ0 hψC 2
    have hK : ∫ z : ℝ × ℝ, ‖clipMixDens ψ b z.1 * clipMixDens ψ b' z.2‖
        ∂((volume : Measure ℝ).prod volume) ≤ Cclip ^ 2 * Real.exp (b + b') := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right hsq he
    have hre : ∫ z : ℝ × ℝ, |(clipMixDens ψ b z.1 * clipMixDens ψ b' z.2).re|
        ∂((volume : Measure ℝ).prod volume) ≤ Cclip ^ 2 * Real.exp (b + b') :=
      (integral_mono hc.re.abs hc.norm fun z => Complex.abs_re_le_norm _).trans hK
    have him : ∫ z : ℝ × ℝ, |(clipMixDens ψ b z.1 * clipMixDens ψ b' z.2).im|
        ∂((volume : Measure ℝ).prod volume) ≤ Cclip ^ 2 * Real.exp (b + b') :=
      (integral_mono hc.im.abs hc.norm fun z => Complex.abs_im_le_norm _).trans hK
    have h1 := mul_le_mul_of_nonneg_left hre hN
    have h2 := mul_le_mul_of_nonneg_left him hN
    calc _ ≤ N * (Cclip ^ 2 * Real.exp (b + b')) + N * (Cclip ^ 2 * Real.exp (b + b')) :=
          add_le_add h1 h2
      _ = 2 * Cclip ^ 2 * N * Real.exp (b + b') := by ring
  · rw [clip_mix_identity hψint hψ P 𝔗 yS yD G b b' t w]
    exact hfe w

/-- Alias with the name requested by the prover task (same type as the frozen `clip_mix`). -/
theorem clip_mix_proof :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ) (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ :=
  clip_mix

end ClipMix

end CritFPTAS.AH.N
