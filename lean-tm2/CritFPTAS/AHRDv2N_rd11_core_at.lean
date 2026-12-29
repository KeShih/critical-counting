import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bN_rd11_combine

/-!
# ahm2v2 node `rd11_core_at` (RD11-AT): the v1 RD11 core with the moment bounds at one hidden datum

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rd11_core_at`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: none.

Proof: the proof of the v1 lemma `CritFPTAS.AH.N.rd11_core` (`ahm2bN_rd11_combine.lean:1765–2026`, root,
sorry-free), **copied verbatim** except that the two uses `hS η (gridPt r g) …`, `hDm η (gridPt r g) …`
become `hS (gridPt r g) …`, `hDm (gridPt r g) …`: the moment hypotheses were only ever used at the
given hidden datum.  All helper lemmas are those of the v1 node file (namespace `CritFPTAS.AH.N`).
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory CritFPTAS.AH.N

section Core

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

open Classical in
theorem rd11_core_at (HT : N.rd11Transport) (HR : N.rd11RevLab) (HW : N.rd11ClipW) {Cc : ℝ}
    (HM : N.rd11ClipMixAt Cc) (hCc : 0 ≤ Cc) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} (hK : K.Ok) {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hB : 2 * (d + 2) ≤ B) (hR : rb + 2 ≤ r₁) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) (hT : 0 ≤ T)
    {p₀ p₁ a t₀ : ℝ} (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀u : t₀ ≤ K.ru B) {AS0 AD0 : ℝ} (hAS0 : 0 ≤ AS0) (hAD0 : 0 ≤ AD0)
    (η : 𝓜.ΦHid)
    (hS : ∀ (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
        AS0)
    (hDm : ∀ (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits =>
        ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * a)) ≤ AD0)
    (α : ℕ × ℕ × ℕ) (k β : ℕ)
    (hRD5 : ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid),
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits))
    (b b' δ₁ : ℝ) (M : ℕ) (hδ₁ : 0 < δ₁) {Wb : ℝ}
    (hWb : ∑ j ∈ range (cutL Ccap n s + 1),
      ∏ i, ‖N.rd11r t₀ (K.rz B) (K.rvv B) (K.re B) i‖⁻¹ ^ (N.rd11Mu α k β j i) ≤ Wb) :
    ∃ f : Fn d, InGaugeT P (readTable P H κ c B Qlen r₁)
        (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 *
          (|cstar d| * (2 * Wb * (Cc * (‖(𝓜.scaleQ : ℂ)‖ * 2 ^ (M + 1)) * Real.exp (b + b'))))) f ∧
      Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
        ((if P.live w then (∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
            (((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
              coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))).re
          else 0) - f t w) ^ 2) ≤
      cstar d * Wb * ((1 + 𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (2 * a * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) *
        (𝓜.scaleQ * (Real.exp (-b * (p₀ - p₁) / p₁) * (AS0 ^ (1 / p₀)) ^ (p₀ / p₁) *
            AD0 ^ (1 / (2 * a)) +
          AS0 ^ (1 / p₀) * (Real.exp (-b') * (AD0 ^ (1 / (2 * a))) ^ 2) +
          AS0 ^ (1 / p₀) * AD0 ^ (1 / (2 * a)) *
            Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a)))) + 2 * δ₁) := by
  obtain ⟨hL, hL1⟩ := rd11_hLaw_facts 𝓜 hd hH hξ
  obtain ⟨-, -, -, -, -, -, hrad, -, -, -, -, -, -⟩ := hK
  obtain ⟨hru, hrz, -, hrv, hre⟩ := hrad B
  obtain ⟨hu, hv, hs0, -, hMQ⟩ := hH.normQ
  set r : Fin 6 → ℂ := rd11r t₀ (K.rz B) (K.rvv B) (K.re B) with hrdef
  have hr : ∀ i, r i ≠ 0 := rd11_r_ne ht₀ hrz hrv hre
  have hy : ∀ {N : ℕ} (g : Fin 6 → Fin N),
      gridPt r g ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) ∧
        gridPt r g ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) :=
    fun g => rd11_gridPt_mem ht₀.le hrz.le hrv.le hre.le ht₀u g
  set cap : ℕ := cutL Ccap n s with hcapdef
  -- the Fourier order at this `η`
  obtain ⟨D₀, hD₀⟩ := Finite.exists_le (fun z : Word d t × (Fin t → Fin m) × 𝓜.Hd ×
      (Fin (t + 1) → Fin (H + 1)) × (Fin t → Fin (4 + 4) → ReqLab Qlen d) =>
    (𝓜.Qb z.1 z.2.1 η z.2.2.1 z.2.2.2.2 * 𝓜.Sb ξ z.1 z.2.1 η z.2.2.1 z.2.2.2.1 *
      𝓜.Db ξ z.1 z.2.1 η z.2.2.1 z.2.2.2.1).totalDegree)
  set N : ℕ := D₀ + (α.1 + α.2.1 + α.2.2 + k + β + cap) + 1 with hNdef
  have hN : α.1 + α.2.1 + α.2.2 + k + β + cap < N := by omega
  have hN0 : 0 < N := by omega
  have hdeg : ∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (x : Fin t → Fin (4 + 4) → ReqLab Qlen d),
      ∀ ν ∈ (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits).support,
        ν 5 ≤ cap ∧ ∀ i, ν i < N := by
    intro w ρ h hits x ν hν
    refine ⟨?_, fun i => ?_⟩
    · have h1 := MvPolynomial.monomial_le_degreeOf 5 hν
      have hQ : MvPolynomial.degreeOf 5 (𝓜.Qb w ρ η h x) ≤ cap :=
        MvPolynomial.degreeOf_le_iff.2 (hH.qdeg w ρ η h x)
      have hSd := rd11_deg_Sb 𝓜 ξ w ρ η h hits (fun n μ hμ => ((hH.aux w ρ η).2 n μ hμ).1)
      have hDd := rd11_deg_Db 𝓜 ξ w ρ η h hits (fun n μ hμ => (hH.r18hom w ρ η n μ hμ).2.2)
      have hm1 := MvPolynomial.degreeOf_mul_le 5 (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits)
        (𝓜.Db ξ w ρ η h hits)
      have hm2 := MvPolynomial.degreeOf_mul_le 5 (𝓜.Qb w ρ η h x) (𝓜.Sb ξ w ρ η h hits)
      omega
    · have h1 := MvPolynomial.monomial_le_degreeOf i hν
      have h2 := MvPolynomial.degreeOf_le_totalDegree
        (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) i
      have h3 : (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits).totalDegree ≤ D₀ :=
        hD₀ (w, ρ, h, hits, x)
      omega
  -- the Fourier weights
  set ω : (Fin 6 → Fin N) → ℂ := rd11Om N cap r α k β with hωdef
  have hω : ∑ g, ‖ω g‖ ≤ Wb := (rd11_om_weight hN0 r α k β).trans hWb
  -- the truncated request factor and the clipped approximants (CLIPMIX)
  set Gq : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) →
      PathFn V d (readTable P H κ c B Qlen r₁).k ℂ := fun Hh h g t' w' D =>
    (𝓜.scaleQ : ℂ) * ∑ x : Fin t' → (readLabKernel P H κ c B Qlen r₁).Lab,
      ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t' w' j).2 (w' j) (D j)
        (x j) : ℝ) : ℂ) *
      (if labHitCount P (𝓜.hitQ η Hh h) t' w' D x ≤ M then
        inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h (gridPt r g)) t' w' D x 𝓜.uQ) else 0)
    with hGqdef
  set NG : ℝ := ‖(𝓜.scaleQ : ℂ)‖ * 2 ^ (M + 1) with hNGdef
  have hGq : ∀ Hh h g, InPathGauge ℂ P (readTable P H κ c B Qlen r₁) NG (Gq Hh h g) := by
    intro Hh h g
    exact (inPathGauge_hitTruncL P (readTable P H κ c B Qlen r₁) (readLabKernel P H κ c B Qlen r₁)
      (𝓜.hitQ η Hh h) M 𝓜.uQ 𝓜.vQ (𝓜.MQ η Hh h (gridPt r g)) hu hv
      (fun t' p' c' ℓ x o => hMQ η Hh h _ (hy g).2 t' p' c' ℓ x o)).smul (𝓜.scaleQ : ℂ)
  have hGq2 : ∀ Hh h g, InPathGauge ℂ P (readTable P H κ c B Qlen r₁) NG
      (fun t' w' D => -Complex.I * Gq Hh h g t' w' D) := by
    intro Hh h g
    have := (hGq Hh h g).smul (-Complex.I)
    rwa [norm_neg, Complex.norm_I, one_mul] at this
  set Zp : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Word d t → ℂ :=
    fun Hh h g w => pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D =>
      clip b (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g)) t' w' D) *
      clip b' (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h (gridPt r g)) t' w' D) *
      Gq Hh h g t' w' D) t w with hZpdef
  have hcm : ∀ Hh h (g : Fin 6 → Fin N), ∃ f₁ f₂ : Fn d,
      InGaugeT P (readTable P H κ c B Qlen r₁) (Cc * NG * Real.exp (b + b')) f₁ ∧
      InGaugeT P (readTable P H κ c B Qlen r₁) (Cc * NG * Real.exp (b + b')) f₂ ∧
      (∀ w : Word d t, |f₁ t w - (Zp Hh h g w).re| ≤ δ₁) ∧
      (∀ w : Word d t, |f₂ t w - (Zp Hh h g w).im| ≤ δ₁) := by
    intro Hh h g
    obtain ⟨f₁, hf₁, hf₁a⟩ := HM P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g))
      (𝓜.yD η Hh h (gridPt r g)) (Gq Hh h g) NG (hGq Hh h g) b b' t δ₁ hδ₁
    obtain ⟨f₂, hf₂, hf₂a⟩ := HM P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g))
      (𝓜.yD η Hh h (gridPt r g)) (fun t' w' D => -Complex.I * Gq Hh h g t' w' D) NG
      (hGq2 Hh h g) b b' t δ₁ hδ₁
    refine ⟨f₁, f₂, hf₁, hf₂, hf₁a, fun w => ?_⟩
    have := hf₂a w
    rwa [rd11_pathAvg_negI] at this
  choose f1 f2 hf1g hf2g hf1a hf2a using hcm
  -- the gauge
  have hN₀ : 0 ≤ Cc * NG * Real.exp (b + b') := by positivity
  have hgauge := rd11_gauge_combo 𝓜 hd n hT hDp (bexp := bexp) hR hL hL1 ω hN₀ hω f1 f2 hf1g hf2g
  refine ⟨rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2, hgauge, ?_⟩
  -- the exact pathwise products and the error function on the joint space
  set Z : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Word d t → ℂ :=
    fun Hh h g w => ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
      ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
        ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
          (D j) (x j) : ℝ) : ℂ) *
        (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g)) t w D *
          pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h (gridPt r g)) t w D *
          ((𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
            (labJointProd P (𝓜.MQ η Hh h (gridPt r g)) t w D x 𝓜.uQ))) with hZdef
  set Δ : (Fin 6 → Fin N) → (Σ _ : Word d t, rd11Fib 𝓜) → ℂ := fun g ω =>
    pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η ω.2.1 ω.2.2.1 (gridPt r g)) t ω.1
        ω.2.2.2.1 *
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η ω.2.1 ω.2.2.1 (gridPt r g)) t ω.1
        ω.2.2.2.1 *
      ((𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
        (labJointProd P (𝓜.MQ η ω.2.1 ω.2.2.1 (gridPt r g)) t ω.1 ω.2.2.2.1 ω.2.2.2.2 𝓜.uQ)) -
    clip b (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η ω.2.1 ω.2.2.1 (gridPt r g)) t
        ω.1 ω.2.2.2.1) *
      clip b' (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η ω.2.1 ω.2.2.1 (gridPt r g))
        t ω.1 ω.2.2.2.1) *
      (if labHitCount P (𝓜.hitQ η ω.2.1 ω.2.2.1) t ω.1 ω.2.2.2.1 ω.2.2.2.2 ≤ M then
        (𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
          (labJointProd P (𝓜.MQ η ω.2.1 ω.2.2.1 (gridPt r g)) t ω.1 ω.2.2.2.1 ω.2.2.2.2 𝓜.uQ)
        else 0) with hΔdef
  have hZ : ∀ Hh h g w, Z Hh h g w - Zp Hh h g w =
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * Δ g ⟨w, (Hh, h, D, x)⟩ := by
    intro Hh h g w
    have e := rd11_pathAvg_trunc 𝓜
      (fun t' w' D => clip b (pathScalar P (readTable P H κ c B Qlen r₁)
        (𝓜.yS η Hh h (gridPt r g)) t' w' D))
      (fun t' w' D => clip b' (pathScalar P (readTable P H κ c B Qlen r₁)
        (𝓜.yD η Hh h (gridPt r g)) t' w' D)) η Hh h (gridPt r g) M w
    beta_reduce at e
    simp only [hZpdef, hGqdef, hZdef]
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub]
  -- the joint-space bound for every Fourier point
  set X : ℝ := 𝓜.tabE hd ξ n T (fun w Hh h D x =>
    Real.exp (2 * a * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef, rd11_tabE_eq]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (rd11_mass_nonneg 𝓜 hd n hL ω)
      (Real.exp_pos _).le
  have hm0 : ∀ ω, 0 ≤ rd11Mass 𝓜 hd ξ n T ω := rd11_mass_nonneg 𝓜 hd n hL
  have hm1 := rd11_sum_mass_le 𝓜 hd n T hL hL1
  have hΔb : ∀ g, wNorm (rd11Mass 𝓜 hd ξ n T) 2 (fun ω => Δ g ω.1) ≤
      (1 + X) * (𝓜.scaleQ * (Real.exp (-b * (p₀ - p₁) / p₁) * (AS0 ^ (1 / p₀)) ^ (p₀ / p₁) *
            AD0 ^ (1 / (2 * a)) +
          AS0 ^ (1 / p₀) * (Real.exp (-b') * (AD0 ^ (1 / (2 * a))) ^ 2) +
          AS0 ^ (1 / p₀) * AD0 ^ (1 / (2 * a)) *
            Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a)))) := by
    intro g
    set Sω : ↥(rd11Supp 𝓜) → ℂ := fun ω => pathScalar P (readTable P H κ c B Qlen r₁)
      (𝓜.yS η ω.1.2.1 ω.1.2.2.1 (gridPt r g)) t ω.1.1 ω.1.2.2.2.1 with hSω
    set Dω : ↥(rd11Supp 𝓜) → ℂ := fun ω => pathScalar P (readTable P H κ c B Qlen r₁)
      (𝓜.yD η ω.1.2.1 ω.1.2.2.1 (gridPt r g)) t ω.1.1 ω.1.2.2.2.1 with hDω
    set Qω : ↥(rd11Supp 𝓜) → ℂ := fun ω => (𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
      (labJointProd P (𝓜.MQ η ω.1.2.1 ω.1.2.2.1 (gridPt r g)) t ω.1.1 ω.1.2.2.2.1
        ω.1.2.2.2.2 𝓜.uQ) with hQω
    set Nω : ↥(rd11Supp 𝓜) → ℕ := fun ω =>
      labHitCount P (𝓜.hitQ η ω.1.2.1 ω.1.2.2.1) t ω.1.1 ω.1.2.2.2.1 ω.1.2.2.2.2 with hNω
    have hSc := HW (rd11Mass 𝓜 hd ξ n T) hm0 (p := p₁) (p' := p₀) (by linarith) hp₀ Sω b
    have hDc := HW (rd11Mass 𝓜 hd ξ n T) hm0 (p := a) (p' := 2 * a) (by linarith) (by linarith)
      Dω b'
    have hAS := rd11_momentS HT 𝓜 hd hH hξ hκ hc hB η (gridPt r g) (hy g).2
      (by linarith : (0 : ℝ) < p₀) (hS (gridPt r g) (hy g).1)
    have hAD := rd11_momentD HT 𝓜 hd hH hξ hκ hc hB η (gridPt r g) (hy g).2
      (by linarith : (0 : ℝ) < 2 * a) (hDm (gridPt r g) (hy g).1)
    have hQb : ∀ ω, ‖Qω ω‖ ≤ 𝓜.scaleQ * 2 ^ Nω ω := fun ω =>
      rd11_normQ 𝓜 hd hH η ω.1.2.1 ω.1.2.2.1 (gridPt r g) (hy g).2 t ω.1.1 ω.1.2.2.2.1
        ω.1.2.2.2.2
    have hXs : ∑ ω, rd11Mass 𝓜 hd ξ n T ω * Real.exp (2 * a * Real.log 2 * (Nω ω : ℝ)) = X := by
      rw [hXdef, rd11_tabE_eq]
    have hHo := rd11_holder (rd11Mass 𝓜 hd ξ n T) hm0 hm1 hp₁ hp₀ ha hpa Sω Dω Qω Nω M b b'
      𝓜.scaleQ (AS0 ^ (1 / p₀)) (AD0 ^ (1 / (2 * a))) X hs0 hSc hDc hAS hAD hQb hXs
    refine le_trans (le_of_eq rfl) (hHo.trans ?_)
    exact rd11_bnd_le hX0 ha hs0
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.rpow_nonneg hAS0 _) _))
        (Real.rpow_nonneg hAD0 _))
      (mul_nonneg (Real.rpow_nonneg hAS0 _) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hAS0 _) (Real.rpow_nonneg hAD0 _)) (Real.exp_pos _).le
  have hBd : 0 ≤ (1 + X) * (𝓜.scaleQ * (Real.exp (-b * (p₀ - p₁) / p₁) *
        (AS0 ^ (1 / p₀)) ^ (p₀ / p₁) * AD0 ^ (1 / (2 * a)) +
      AS0 ^ (1 / p₀) * (Real.exp (-b') * (AD0 ^ (1 / (2 * a))) ^ 2) +
      AS0 ^ (1 / p₀) * AD0 ^ (1 / (2 * a)) *
        Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a)))) := by
    have h1 := Real.rpow_nonneg hAS0 (1 / p₀)
    have h2 := Real.rpow_nonneg hAD0 (1 / (2 * a))
    have h3 := Real.rpow_nonneg h1 (p₀ / p₁)
    have h4 := Real.rpow_nonneg (Real.exp_pos (-(2 * a * Real.log 2 * ((M : ℝ) + 1)))).le
      (1 / (2 * a))
    have h5 := Real.exp_pos (-b * (p₀ - p₁) / p₁)
    have h6 := Real.exp_pos (-b')
    positivity
  -- the target integrand on live histories (the exact identity)
  have hG : ∀ w, P.live w → (if P.live w then (∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
        (((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))).re else 0) =
      maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
        ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * (∑ g : Fin 6 → Fin N, ω g * Z Hh h g w).re := by
    intro w hw
    rw [if_pos hw]
    have hid := rd11_identity HR 𝓜 hd hH hκ hc hB η α k β r hr hN hdeg (fun g => (hy g).2) w hw
      (fun ρ => hRD5 w hw ρ η)
    have e1 : ∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
        (((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭)) =
        ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
          ∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
            coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [e1, hid, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, Complex.re_ofReal_mul, hZdef, hωdef]
  exact rd11_err_combo 𝓜 hd n T hDp rb bexp hL hL1 ω hω f1 f2 Z Zp hδ₁.le hf1a hf2a Δ hZ hBd
    hΔb _ hG

end Core

end CritFPTAS.AH.N2
