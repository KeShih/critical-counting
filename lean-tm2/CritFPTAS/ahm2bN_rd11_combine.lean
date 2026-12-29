import CritFPTAS.CoefficientRules
import CritFPTAS.ahm2bDefs
import CritFPTAS.AHFourierCoef
import CritFPTAS.AHHolder
import CritFPTAS.AHMask
import CritFPTAS.AHULocal
import CritFPTAS.AHHidden

/-!
# ahm2b node `rd11_combine` (RD11): clipping, Hölder, Fourier extraction and gauge bookkeeping

Frozen statement: `AHRDNodes.lean:432` (`CritFPTAS.AH.rd11_combine`, v1: extra `ε`, `ht₀u : t₀ ≤ K.ru B`);
design report `formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4 (hint RD11), prover log §11.8.

`may_assume` (explicit hypotheses, the frozen statements verbatim, in this order): **`revLab_law`**
(REVLAB, `:260`), **`rd_transport`** (TRANSPORT, `:283`), **`clip_wsum`** (CLIP-W, `:385`, at `Type`),
**`clip_mix`** (CLIPMIX, `:401`).  `N.rd11_combine` is `revLab_law → rd_transport → clip_wsum → clip_mix →
rd11_combine` (checked by `Expr.eqv` and `type_of%` in `scratch/ahm2b/Rd11Check.lean`); `N.rd11_combine_proof`
is the same theorem under the name of the round-1 workflow task.  No frozen statement is changed; no new
hypothesis is introduced (the only inputs are the frozen hypotheses of RD11 and the four `may_assume` nodes).

Source (`proof/readout.md:116–133`): "All coefficient operations in `u,z` can be finite Fourier averages on
the above circles before any approximation of products. … Choose `2<p₁<p₀`, then finite `a≥2` with
`1/p₁+2/a≤1/2` … Apply to `S` from `p₀` to `p₁` and to `D` from `2a` to `a`. With `b=C'L` and (R11) for the
clipping of `Q`, the respective errors can all be made `exp(−D₁L)` … Subtract one factor at a time and apply
Hölder, followed by conditional Jensen. … Append the rounded mask as in (V8), the bounded constant `c_*`, and
the local contraction `U`. … Finite-dimensional compactness on the finite public alphabet permits all the
hidden mixtures and frequency averages."

## Proof

* **Exact identity** (`rd11_identity`, on live histories, at every `η`): RD4 (a) `phidef` gives
  `[u^α z^k v^β]Φ^let = M_T c_* U ∑_ρ postW ∫_η coefRet(placement sum)`; the RD5 hypothesis turns the
  placement coefficient into the readout average of `coefRet(Q·S·D)`; `AHHidden.prior_table_average` turns
  `postW` into the hidden priority table `Hh`; REVLAB turns hit lengths and request strings into the joint
  draws and labels of `readTable`; R8 (`rd11_coefRet_fourier`, from `AHFourierCoef.fourierCoef` with
  `sum_circ_inv_pow_mul_pow`) extracts `coefRet` exactly as a finite Fourier average on the readout torus
  (`N` points per circle, `N` above all degrees at this `η`; the auxiliary degree is summed up to the cap:
  `qdeg` for `Q`, `aux`/`r18hom` make `S`, `D` free of `e`); `realSD`, `realQ` identify `aeval y (Q S D)`
  with the realized pathwise product.
* **Approximant at fixed `η`** (`rd11_core`): for every hidden table, readout hidden datum and torus point,
  CLIPMIX applied to `clip_b S · clip_{b'} D · G` with `G = s_Q × (label average of the hit-truncated
  product)` (path gauge `s_Q 2^{M+1}`, `AHHit.inPathGauge_hitTruncL`; once with `G` and once with `−i G`, for
  the real and imaginary parts), then finite mixtures (`InGaugeT.sum/mix`), `c_*`, and `M_T U` on
  `readTable` (`rd11_inGaugeT_mul_maskDamp`: `AHMask.inPathGauge_maskT`, `AHULocal.isPathReading_dampU`
  lifted by `IsPathReading.lift_right/lift_left`, `mem_jointSupp_append`, `exists_inPathGauge_of_inGaugeT`,
  `InPathGauge.inGaugeT_pathAvg`).
* **Error at fixed `η`** (`rd11_err_combo`, `rd11_jensen`, `rd11_holder`): pointwise comparison per Fourier
  term (`rd11_term_err`), Minkowski over the torus points (`sqrt_wsum_*`), conditional Jensen on the joint
  table space (`rd11Supp`, weight `rd11Mass`; `tabE` is its expectation, `rd11_tabE_eq`), then
  `AHHolder.holder_telescope` with CLIP-W for `S` (`p₀ → p₁`) and `D` (`2a → a`), `AHHit.wNorm_trunc_le`
  for `Q` (`|Q| ≤ s_Q 2^N`, `rd11_normQ`, at `c₁ = 2a log 2`), the moments of `S`, `D` transported to the bare
  law by TRANSPORT (`rd11_momentS/D`), and `X^θ ≤ 1 + X` (`rd11_bnd_le`).
* **The `η`-mixture** (`rd11_mixL2`; review N1 (i), **`meas` is not used**): the closed convex hull argument
  of `AHHidden.approx_integral` (`Convex.integral_mem`) on `(level-t values, error)` pairs, with the
  integrable majorant `c_* W_b ((1 + X(η)) K₀ + 2δ)`; integrability of the target from `phidef`, of `X` from
  the RQ hypothesis.  The `η`-integral of the integrand is `Re Φ^let` (`integral_re`, `integral_finsetSum`).
* **Constants** (all before the instance): `λ = −log min(t₀, r_z, r_v, r_e, 1)`, `C_W = λ(C_d+C_z+C_v+C_cap+3)
  + C_cap + 2` (`rd11_weight_bound`), `E₁ = C_W + C_{Qs} + |C_Qm| + |D| + 4`, `E = |C_S| + |C_D| + E₁`,
  `b = E p₁/(p₀−p₁) L`, `b' = E L`, `M = ⌈2E L⌉`; `C₁ = 5 + C_T + C_W + C_c + C_{Qs} + 2E + E p₁/(p₀−p₁) + E`
  (`rd11_gauge_le`); errors `rd11_K0_le`, `rd11_final_arith`.

## Observations (no statement change proposed)

* The hypothesis `ht₀1 : t₀ ≤ 1` is not used (the radius enters only through `λ`); in `N.rd11_combine` the
  binder is named `_ht₀1` (alpha-equivalent), `N.rd11_combine_proof` keeps the frozen text.
* `hcap` is used only for `Ccap ≥ 0`; from `hadm` the clauses `C_req C_H ≤ C_Q` and `(C_aux+1) C_H ≤ C_cap`
  are not used (they serve RD5, a hypothesis here).
* `RDHyps` fields used: `phidef`, `rd4` (`W`-law, `m ≥ 2`), `oth`, `realSD`, `realQ` (first conjunct), `normQ`,
  `qdeg`, `aux` (implicit weights have no auxiliary degree), `r18hom` (static coefficients have none).  Not used:
  `meas` (avoided as the review asked), and all inputs consumed by the other nodes.

## Reuse

`AHFourierCoef.fourierCoef`, `gridPt`, `circPt`, `norm_circPt`, `sum_circ_inv_pow_mul_pow`, `fourierCoef_weight`;
`AHHolder.wNorm`, `wNorm_nonneg`, `wNorm_le_wNorm`, `holder_telescope`; `AHHit.inPathGauge_hitTruncL`,
`wNorm_trunc_le`, `labJointProd`, `labHitCount`, `labStepW`; `AHClip.clip`, `clip_bounds`; `AHProduct.pathAvg`,
`pathScalar`, `InPathGauge.smul/mul/inGaugeT_pathAvg`, `IsPathReading.inPathGauge_one/lift_left/lift_right`,
`exists_inPathGauge_of_inGaugeT`; `AHULocal.isPathReading_dampU`, `mem_jointSupp_append`, `dampU_antitone`;
`AHMask.inPathGauge_maskT`, `sqrt_maskStates_le`; `AHHidden.prior_table_average`, `depKey`;
`AHAssembly.liveMass`, `liveMass_nonneg`, `levelNormSq_eq`, `sqrt_wsum_add_le`, `sqrt_wsum_smul`,
`sqrt_wsum_sum_le`; `AHRDLabel.sum_prod_le_one`; `AHSchedule.drawLaw_nonneg`, `drawLaw_sum_eq_one`;
`AHM1Asm.va_cstar_pos`; `ScaleDampLemmas.sdl_sandwich_bounds`; `PublicTableLemmas.InGaugeT.*`;
`PublicTableDraw.sum_jointWeight`, `jointWeight_nonneg`; `ahm2bDefs.levFn_self`; Mathlib
`Convex.integral_mem`, `eval_integral`, `Integrable.of_eval`, `integral_re`, `integral_finsetSum`,
`integral_const_mul`, `Finite.exists_le`, `MvPolynomial.eval₂_eq'`, `degreeOf_*`, `monomial_le_degreeOf`,
`Finset.sum_mul_sq_le_sq_mul_sq`, `Real.exp_one_gt_d9`, `Real.log_two_gt_d9`.
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

/-! ## A. Generic lemmas: powers, the mixture in `L²`, Fourier extraction of coefficients -/

/-- `X^θ ≤ 1 + X` for `X ≥ 0`, `θ ∈ [0, 1]`. -/
theorem rd11_rpow_le_one_add {X θ : ℝ} (hX : 0 ≤ X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    X ^ θ ≤ 1 + X := by
  rcases le_total X 1 with h | h
  · have := Real.rpow_le_one hX h hθ0; linarith
  · have : X ^ θ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hθ1
    rw [Real.rpow_one] at this; linarith

/-- **The probability mixture in a weighted `ℓ²` norm** (the closed-convex-hull argument of
`AHHidden.approx_integral`, with the per-point error carried as an extra coordinate; review N1 (i),
no measurability of the approximants is needed): if at every `η` some point of the convex set `S`
is within `e η` of `G η` in the weighted norm `(∑ c_w x_w²)^{1/2}` (`∑ c ≤ 1`), and `G`, `e` are
integrable, then some point of `S` is within `∫ e + δ` of `∫ G`. -/
theorem rd11_mixL2 {W Ω : Type*} [Fintype W] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : W → ℝ) (hc : ∀ w, 0 ≤ c w) (hc1 : ∑ w, c w ≤ 1)
    (S : Set (W → ℝ)) (hS : Convex ℝ S) (G : Ω → W → ℝ)
    (hG : ∀ w, Integrable (fun η => G η w) μ) (e : Ω → ℝ) (he : Integrable e μ)
    (happ : ∀ η, ∃ x ∈ S, Real.sqrt (∑ w, c w * (G η w - x w) ^ 2) ≤ e η) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ x ∈ S, Real.sqrt (∑ w, c w * ((∫ η, G η w ∂μ) - x w) ^ 2) ≤ (∫ η, e η ∂μ) + δ := by
  classical
  let E : Set (Option W → ℝ) :=
    {z | ∃ x ∈ S, Real.sqrt (∑ w, c w * (z (some w) - x w) ^ 2) ≤ z none}
  have hconv : Convex ℝ E := by
    rintro z₁ ⟨x₁, hx₁, h₁⟩ z₂ ⟨x₂, hx₂, h₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, ?_⟩
    have e1 : ∀ w, (a • z₁ + b • z₂) (some w) - (a • x₁ + b • x₂) w =
        a * (z₁ (some w) - x₁ w) + b * (z₂ (some w) - x₂ w) := fun w => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [e1]
    have hs := sqrt_wsum_add_le Finset.univ c (fun w => a * (z₁ (some w) - x₁ w))
      (fun w => b * (z₂ (some w) - x₂ w)) (fun w _ => hc w)
    rw [sqrt_wsum_smul _ _ _ _ (fun w _ => hc w), sqrt_wsum_smul _ _ _ _ (fun w _ => hc w),
      abs_of_nonneg ha, abs_of_nonneg hb] at hs
    refine hs.trans ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  let Φ : Ω → Option W → ℝ := fun η o => o.elim (e η) (G η)
  have hΦi : ∀ o, Integrable (fun η => Φ η o) μ := by
    intro o
    cases o with
    | none => exact he
    | some w => exact hG w
  have hint : Integrable Φ μ := Integrable.of_eval hΦi
  have hmem : (∫ η, Φ η ∂μ) ∈ closure E := by
    refine hconv.closure.integral_mem isClosed_closure
      (Filter.Eventually.of_forall fun η => subset_closure ?_) hint
    obtain ⟨x, hx, hle⟩ := happ η
    exact ⟨x, hx, hle⟩
  obtain ⟨z, ⟨x, hx, hzx⟩, hz⟩ := Metric.mem_closure_iff.1 hmem (δ / 2) (by linarith)
  have hco : ∀ o, |(∫ η, Φ η o ∂μ) - z o| ≤ δ / 2 := by
    intro o
    have h1 : (∫ η, Φ η ∂μ) o = ∫ η, Φ η o ∂μ := eval_integral hΦi o
    rw [← h1, ← Real.dist_eq]
    exact (dist_le_pi_dist _ _ o).trans hz.le
  refine ⟨x, hx, ?_⟩
  have hsplit : ∀ w, (∫ η, G η w ∂μ) - x w =
      ((∫ η, G η w ∂μ) - z (some w)) + (z (some w) - x w) := fun w => by ring
  simp_rw [hsplit]
  refine (sqrt_wsum_add_le _ _ _ _ (fun w _ => hc w)).trans ?_
  have h1 : Real.sqrt (∑ w, c w * ((∫ η, G η w ∂μ) - z (some w)) ^ 2) ≤ δ / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    calc ∑ w, c w * ((∫ η, G η w ∂μ) - z (some w)) ^ 2 ≤ ∑ w, c w * (δ / 2) ^ 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hc w)
          have := abs_le.1 (hco (some w))
          have e3 : (∫ η, Φ η (some w) ∂μ) = ∫ η, G η w ∂μ := rfl
          rw [e3] at this
          exact sq_le_sq' (by linarith [this.1]) (by linarith [this.2])
      _ = (∑ w, c w) * (δ / 2) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ 1 * (δ / 2) ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
      _ = (δ / 2) ^ 2 := one_mul _
  have h2 : z none ≤ (∫ η, e η ∂μ) + δ / 2 := by
    have := abs_le.1 (hco none)
    have e2 : (∫ η, Φ η none ∂μ) = ∫ η, e η ∂μ := rfl
    rw [e2] at this
    linarith [this.1]
  linarith

/-- **Orthogonality on the torus** (from `AHFourierCoef.sum_circ_inv_pow_mul_pow`): the finite
Fourier coefficient at `μ` of the monomial `y^ν` is `1{ν = μ}` when all exponents are `< N`. -/
theorem rd11_fourier_monomial {m N : ℕ} (hN : 0 < N) (r : Fin m → ℂ) (hr : ∀ i, r i ≠ 0)
    (μ ν : Fin m → ℕ) (hμ : ∀ i, μ i < N) (hν : ∀ i, ν i < N) :
    fourierCoef N r μ (fun y => ∏ i, y i ^ ν i) = if ν = μ then 1 else 0 := by
  classical
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold fourierCoef
  have key : ∑ k : Fin m → Fin N, (∏ i, (gridPt r k i)⁻¹ ^ μ i) • ∏ i, gridPt r k i ^ ν i =
      if ν = μ then (N : ℂ) ^ m else 0 := by
    simp_rw [smul_eq_mul, ← Finset.prod_mul_distrib]
    simp only [gridPt]
    rw [← Fintype.prod_sum (fun i (j : Fin N) =>
      (r i * circPt N j)⁻¹ ^ μ i * (r i * circPt N j) ^ ν i)]
    have e : ∀ i, ∑ j : Fin N, (r i * circPt N j)⁻¹ ^ μ i * (r i * circPt N j) ^ ν i =
        if ν i = μ i then (N : ℂ) else 0 := fun i =>
      sum_circ_inv_pow_mul_pow (r i) (hr i) (hν i) (hμ i)
    simp_rw [e]
    by_cases hab : ν = μ
    · rw [if_pos hab]; simp [hab]
    · rw [if_neg hab]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [key]
  split_ifs
  · rw [smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero _ hN0)]
  · rw [smul_zero]

/-- **Exact extraction of a coefficient of a polynomial** (`AHFourierCoef`, R8, in the
`MvPolynomial` form): all exponents of `p` and of `μ` below `N`. -/
theorem rd11_fourierCoef_aeval {m N : ℕ} (hN : 0 < N) (r : Fin m → ℂ) (hr : ∀ i, r i ≠ 0)
    (p : MvPolynomial (Fin m) ℂ) (hp : ∀ ν ∈ p.support, ∀ i, ν i < N) (μ : Fin m →₀ ℕ)
    (hμ : ∀ i, μ i < N) :
    fourierCoef N r μ (fun y => MvPolynomial.aeval y p) = AddMonoidAlgebra.coeff p μ := by
  classical
  have e1 : (fun y : Fin m → ℂ => MvPolynomial.aeval y p) =
      fun y => ∑ ν ∈ p.support, AddMonoidAlgebra.coeff p ν * ∏ i, y i ^ ν i := by
    funext y
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [e1]
  have lin : fourierCoef N r μ
      (fun y => ∑ ν ∈ p.support, AddMonoidAlgebra.coeff p ν * ∏ i, y i ^ ν i) =
      ∑ ν ∈ p.support, AddMonoidAlgebra.coeff p ν *
        fourierCoef N r μ (fun y => ∏ i, y i ^ ν i) := by
    unfold fourierCoef
    simp_rw [Finset.smul_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun k _ => by ring
  rw [lin]
  have e2 : ∀ ν ∈ p.support, AddMonoidAlgebra.coeff p ν *
      fourierCoef N r μ (fun y => ∏ i, y i ^ ν i) =
      if ν = μ then AddMonoidAlgebra.coeff p ν else 0 := by
    intro ν hν
    rw [rd11_fourier_monomial hN r hr μ ν hμ (hp ν hν)]
    by_cases h : ν = μ
    · subst h; simp
    · have : ¬ ((⇑ν : Fin m → ℕ) = ⇑μ) := fun h' => h (DFunLike.coe_fn_eq.1 h')
      simp [this, h]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' p.support μ]
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

/-- `e = 1` on a monomial erases the auxiliary exponent. -/
theorem rd11_setE1_monomial (μ : Fin 6 →₀ ℕ) (a : ℂ) :
    setE1 (MvPolynomial.monomial μ a) = MvPolynomial.monomial (μ.erase 5) a := by
  classical
  have hX : ∀ i : Fin 6, setE1 (MvPolynomial.X i) = if i = 5 then 1 else MvPolynomial.X i := by
    intro i; simp only [setE1, MvPolynomial.aeval_X]
  have hC : setE1 (MvPolynomial.C a) = MvPolynomial.C a := by
    simp only [setE1, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, Finsupp.prod_pow,
    Finsupp.prod_pow, map_prod, hC]
  refine congrArg (fun z => MvPolynomial.C a * z) (Finset.prod_congr rfl fun i _ => ?_)
  rw [map_pow, hX]
  by_cases hi : i = 5
  · subst hi; simp [Finsupp.erase_same]
  · rw [if_neg hi, Finsupp.erase_ne hi]

/-- **The coefficient at `e = 1`** is the sum of the coefficients over the auxiliary degrees
`≤ cap`, when every monomial has auxiliary degree `≤ cap` and `ν` has none. -/
theorem rd11_coeff_setE1 {cap : ℕ} (p : RPol) (hp : ∀ μ ∈ p.support, μ 5 ≤ cap)
    (ν : Fin 6 →₀ ℕ) (hν : ν 5 = 0) :
    AddMonoidAlgebra.coeff (setE1 p) ν =
      ∑ j ∈ range (cap + 1), AddMonoidAlgebra.coeff p (ν + Finsupp.single (5 : Fin 6) j) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  simp_rw [rd11_setE1_monomial, MvPolynomial.coeff_sum, CritFPTAS.CoefficientRules.coeff_monomial]
  -- the right side as a sum over the support
  have eR : ∀ j, AddMonoidAlgebra.coeff p (ν + Finsupp.single (5 : Fin 6) j) =
      ∑ μ ∈ p.support, if μ = ν + Finsupp.single (5 : Fin 6) j then AddMonoidAlgebra.coeff p μ else 0 := by
    intro j
    rw [Finset.sum_ite_eq' p.support]
    split_ifs with h
    · rfl
    · exact MvPolynomial.notMem_support_iff.1 h
  simp_rw [eR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  by_cases hE : μ.erase 5 = ν
  · rw [if_pos hE]
    have hμe : μ = ν + Finsupp.single (5 : Fin 6) (μ 5) := by
      ext i
      by_cases hi : i = 5
      · subst hi; simp [hν]
      · have := congrArg (fun f : Fin 6 →₀ ℕ => f i) hE
        simp only [Finsupp.erase_ne hi] at this
        simp [this, Ne.symm hi]
    rw [Finset.sum_eq_single (μ 5)]
    · rw [if_pos hμe]
    · intro j _ hj
      have hne : ¬ (μ = ν + Finsupp.single (5 : Fin 6) j) := by
        intro h
        apply hj
        have := congrArg (fun f : Fin 6 →₀ ℕ => f 5) h
        simpa [hν] using this.symm
      rw [if_neg hne]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hp μ hμ))) h
  · rw [if_neg hE]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have hne : ¬ (μ = ν + Finsupp.single (5 : Fin 6) j) := by
      intro h
      apply hE
      rw [h]
      ext i
      by_cases hi : i = 5
      · subst hi; simp [hν]
      · simp [Finsupp.erase_ne hi]
    rw [if_neg hne]

/-- The exponent `retExp α k β + j e₅` (auxiliary degree `j`). -/
noncomputable def rd11Mu (α : ℕ × ℕ × ℕ) (k β j : ℕ) : Fin 6 →₀ ℕ :=
  retExp α k β + Finsupp.single (5 : Fin 6) j

/-- The finite Fourier weight of the retained coefficient at `e = 1` (auxiliary degrees `≤ cap`)
at the grid point `g` (`N`-th roots of unity on the circles of radii `|r_i|`). -/
noncomputable def rd11Om (N cap : ℕ) (r : Fin 6 → ℂ) (α : ℕ × ℕ × ℕ) (k β : ℕ)
    (g : Fin 6 → Fin N) : ℂ :=
  ∑ j ∈ range (cap + 1), ((N : ℂ) ^ 6)⁻¹ *
    ∏ i, (gridPt r g i)⁻¹ ^ ((rd11Mu α k β j) i)

theorem rd11_retExp_apply (α : ℕ × ℕ × ℕ) (k β j : ℕ) (i : Fin 6) :
    (rd11Mu α k β j) i ≤ α.1 + α.2.1 + α.2.2 + k + β + j := by
  fin_cases i <;> simp [rd11Mu, retExp] <;> omega

theorem rd11_retExp_five (α : ℕ × ℕ × ℕ) (k β : ℕ) : retExp α k β 5 = 0 := by
  simp [retExp]

/-- **R8 for the retained coefficient** (`readout.md:116`, "All coefficient operations in `u,z` can
be finite Fourier averages on the above circles"): `[u^α z^k v^β](p at e = 1)` is the finite Fourier
average of `p` with the weights `rd11Om`, when every exponent of `p` is `< N`, its auxiliary degree
is `≤ cap`, and `|α| + k + β + cap < N`. -/
theorem rd11_coefRet_fourier {N cap : ℕ} (r : Fin 6 → ℂ) (hr : ∀ i, r i ≠ 0)
    (α : ℕ × ℕ × ℕ) (k β : ℕ) (hN : α.1 + α.2.1 + α.2.2 + k + β + cap < N) (p : RPol)
    (hp : ∀ ν ∈ p.support, ν 5 ≤ cap ∧ ∀ i, ν i < N) :
    coefRet α k β p =
      ∑ g : Fin 6 → Fin N, rd11Om N cap r α k β g * MvPolynomial.aeval (gridPt r g) p := by
  have hN0 : 0 < N := by omega
  unfold coefRet
  rw [rd11_coeff_setE1 p (fun μ hμ => (hp μ hμ).1) _ (rd11_retExp_five α k β)]
  simp only [show ∀ j, retExp α k β + Finsupp.single (5 : Fin 6) j = rd11Mu α k β j from
    fun j => rfl]
  have e1 : ∀ j ∈ range (cap + 1), AddMonoidAlgebra.coeff p (rd11Mu α k β j) =
      fourierCoef N r (rd11Mu α k β j) (fun y => MvPolynomial.aeval y p) := by
    intro j hj
    refine (rd11_fourierCoef_aeval hN0 r hr p (fun ν hν => (hp ν hν).2) _ fun i => ?_).symm
    have := rd11_retExp_apply α k β j i
    have hj' := Finset.mem_range.1 hj
    omega
  rw [Finset.sum_congr rfl e1]
  unfold fourierCoef rd11Om
  simp_rw [Finset.smul_sum, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => by ring

/-- The weights `rd11Om` have total absolute value at most `∑_{j ≤ cap} ∏_i |r_i|^{-μ_j(i)}`
(`AHFourierCoef.fourierCoef_weight`; independent of `N`). -/
theorem rd11_om_weight {N cap : ℕ} (hN : 0 < N) (r : Fin 6 → ℂ) (α : ℕ × ℕ × ℕ) (k β : ℕ) :
    ∑ g : Fin 6 → Fin N, ‖rd11Om N cap r α k β g‖ ≤
      ∑ j ∈ range (cap + 1), ∏ i, ‖r i‖⁻¹ ^ ((rd11Mu α k β j) i) := by
  unfold rd11Om
  calc ∑ g : Fin 6 → Fin N, ‖∑ j ∈ range (cap + 1), ((N : ℂ) ^ 6)⁻¹ *
          ∏ i, (gridPt r g i)⁻¹ ^ ((rd11Mu α k β j) i)‖
      ≤ ∑ g : Fin 6 → Fin N, ∑ j ∈ range (cap + 1), ‖((N : ℂ) ^ 6)⁻¹ *
          ∏ i, (gridPt r g i)⁻¹ ^ ((rd11Mu α k β j) i)‖ :=
        Finset.sum_le_sum fun g _ => norm_sum_le _ _
    _ = ∑ j ∈ range (cap + 1), ∏ i, ‖r i‖⁻¹ ^ ((rd11Mu α k β j) i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← fourierCoef_weight hN r (fun i => (rd11Mu α k β j) i),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => norm_mul _ _

/-- Jensen for a sub-probability weight on a finite set: `(∑ p a)² ≤ ∑ p a²`. -/
theorem rd11_sq_wsum_le {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i ≤ 1) : (∑ i ∈ s, p i * a i) ^ 2 ≤ ∑ i ∈ s, p i * a i ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * a i)
  have e1 : ∀ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * a i) = p i * a i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (p i) ^ 2 = p i := fun i hi => Real.sq_sqrt (hp i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (p i) * a i) ^ 2 = p i * a i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hp i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at hCS
  have h0 : 0 ≤ ∑ i ∈ s, p i * a i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  nlinarith

/-! ## B. The table side: label weights, labelled products, mask and damping -/

section TableSide

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem rd11_labStepW_nonneg (P : DirectedProblem V d) {k : ℕ} (K : LabKernel V d k) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin k → List V) (x : K.Lab) :
    0 ≤ labStepW P K h ℓ T x := by
  unfold labStepW
  split
  · exact K.cw_nonneg _ _ _ _ _ _
  · split_ifs <;> norm_num

theorem rd11_sum_labStepW_le (P : DirectedProblem V d) {k : ℕ} (K : LabKernel V d k) {t : ℕ}
    (h : Word d t) (ℓ : Letter d) (T : Fin k → List V) : ∑ x, labStepW P K h ℓ T x ≤ 1 := by
  classical
  unfold labStepW
  split
  · exact K.cw_sum_le _ _ _ _ _
  · rw [Finset.sum_ite_eq' Finset.univ K.x₀]; simp

/-- The label weights along a path form a sub-probability law. -/
theorem rd11_sum_prod_labStepW_le (P : DirectedProblem V d) {k : ℕ} (K : LabKernel V d k)
    (t : ℕ) (w : Word d t) (D : Fin t → Fin k → List V) :
    ∑ x : Fin t → K.Lab, ∏ j, labStepW P K (stepHist t w j).2 (w j) (D j) (x j) ≤ 1 :=
  sum_prod_le_one (fun j l => labStepW P K (stepHist t w j).2 (w j) (D j) l)
    (fun _ _ => rd11_labStepW_nonneg _ _ _ _ _ _) (fun _ => rd11_sum_labStepW_le _ _ _ _ _)

theorem rd11_prod_labStepW_nonneg (P : DirectedProblem V d) {k : ℕ} (K : LabKernel V d k)
    (t : ℕ) (w : Word d t) (D : Fin t → Fin k → List V) (x : Fin t → K.Lab) :
    0 ≤ ∏ j, labStepW P K (stepHist t w j).2 (w j) (D j) (x j) :=
  Finset.prod_nonneg fun _ _ => rd11_labStepW_nonneg _ _ _ _ _ _

theorem rd11_norm_list_prod_ofFn_le {𝕜 : Type} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : ∀ {n : ℕ} (f : Fin n → E →L[𝕜] E),
    ‖(List.ofFn f).prod‖ ≤ ∏ j, ‖f j‖
  | 0, f => by
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (rd11_norm_list_prod_ofFn_le (fun j => f j.succ))
      (norm_nonneg _)

/-- **The labelled product is at most `2^N`** (`packets.md:29`, "divide the entire transition by
two on each hit"): if the labelled matrices have norm `≤ 2` at hits and `≤ 1` elsewhere. -/
theorem rd11_norm_labJointProd_le (P : DirectedProblem V d) {k : ℕ} {Lab : Type} {𝕜 : Type}
    [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (MQ : LabMatsK 𝕜 V d k Lab E) (hit : LabHitPred V d k Lab)
    (hMQ : ∀ t p c ℓ x o, ‖MQ t p c ℓ x o‖ ≤ if hit t p c ℓ x o then 2 else 1)
    (t : ℕ) (w : Word d t) (D : Fin t → Fin k → List V) (x : Fin t → Lab) :
    ‖labJointProd P MQ t w D x‖ ≤ 2 ^ labHitCount P hit t w D x := by
  classical
  unfold labJointProd
  refine (rd11_norm_list_prod_ofFn_le _).trans ?_
  have hstep : ∀ j, ‖labStepMat P MQ (stepHist t w j).2 (w j) (D j) (x j)‖ ≤
      if labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j) = true then (2 : ℝ) else 1 := by
    intro j
    rcases hr : P.run (stepHist t w j).2 with _ | st
    · simp only [labStepMat, labStepHit, hr]
      simpa using ContinuousLinearMap.norm_id_le
    · simp only [labStepMat, labStepHit, hr]
      exact hMQ _ _ _ _ _ _
  calc ∏ j, ‖labStepMat P MQ (stepHist t w j).2 (w j) (D j) (x j)‖
      ≤ ∏ j, (if labStepHit P hit (stepHist t w j).2 (w j) (D j) (x j) = true
          then (2 : ℝ) else 1) :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hstep j)
    _ = 2 ^ labHitCount P hit t w D x := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl

end TableSide

/-- **Mask and damping on the readout table** (statement review of §6.6, items 1, 3: the pathwise
forms `AHMask.inPathGauge_maskT` and `AHULocal.isPathReading_dampU`, lifted into `readTable` with
`IsPathReading.lift_right/lift_left` and `mem_jointSupp_append`): a function of table gauge `N`
times `M_T U` has table gauge `√(⌊(n+1)T⌋+1) · N`.  (Same-trial product with the deterministic
damping reading, which equals `U` on the joint support.) -/
theorem rd11_inGaugeT_mul_maskDamp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Qlen r₁ : ℕ) {N : ℝ} {f : Fn d}
    (hf : InGaugeT P (readTable P H κ c B Qlen r₁) N f) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp : ℕ} (hR : rb + 2 ≤ r₁) (n : ℕ) {T : ℝ}
    (hT : 0 ≤ T) :
    InGaugeT P (readTable P H κ c B Qlen r₁) (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 * N)
      (fun t w => maskV P n T t w * P.dampU Dp rb bexp t w * f t w) := by
  obtain ⟨X, hX, hfX⟩ := exists_inPathGauge_of_inGaugeT hf
  obtain ⟨Xd, hXd, hXdU⟩ := isPathReading_dampU P hDp (bexp := bexp) hR
  let A : PublicTable V d := (((((revTable P H κ c).append (reqTable P B Qlen)).append
    (reqTable P B Qlen)).append (reqTable P B Qlen)).append (reqTable P B Qlen))
  let Xd' : PathFn V d (readTable P H κ c B Qlen r₁).k ℝ :=
    PathFn.liftLeft (dummyTable P (readBase P H κ c B Qlen r₁)) (PathFn.liftRight A Xd)
  have hXd' : IsPathReading ℝ P (readTable P H κ c B Qlen r₁) Xd' :=
    (hXd.lift_right (𝔗₁ := A)).lift_left (𝔗₂ := dummyTable P (readBase P H κ c B Qlen r₁))
  have hmask := inPathGauge_maskT P (readTable P H κ c B Qlen r₁) (vertexCost P) n hT
  have hprod := (hmask.mul hXd'.inPathGauge_one).mul hX
  refine (hprod.inGaugeT_pathAvg).congr fun t w => ?_
  rw [hfX]
  unfold pathAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD1 := ((mem_jointSupp_append (𝔗₁ := readBase P H κ c B Qlen r₁)
    (𝔗₂ := dummyTable P (readBase P H κ c B Qlen r₁)) D).1 hD).1
  have hD2 := ((mem_jointSupp_append (𝔗₁ := A) (𝔗₂ := PublicTable.ballRead P r₁) _).1 hD1).2
  have hU : Xd' t w D = P.dampU Dp rb bexp t w := hXdU t w _ hD2
  simp only [smul_eq_mul, hU]
  unfold maskV
  ring

/-! ## C. The joint table space of `tabE` (histories, hidden table, readout hidden data, draws,
labels) as a finite weighted space -/

section Joint

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The law of the readout hidden data is nonnegative. -/
theorem rd11_hLaw_nonneg (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < 1)
    (hW : ∀ k, 0 ≤ 𝓜.Wp k) (hoth : ∀ o, 0 ≤ 𝓜.othLaw o) (h : 𝓜.Hd) : 0 ≤ 𝓜.hLaw ξ h := by
  unfold RDModel.hLaw
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (hoth _)
  · exact Finset.prod_nonneg fun τ _ => drawLaw_nonneg hξ.1.le hξ.2.le H _
  · exact Finset.prod_nonneg fun τ _ => hW _
  · positivity

theorem rd11_sum_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ x : α × β, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The law of the readout hidden data is a probability law. -/
theorem rd11_hLaw_sum (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ)
    (hW1 : ∑ k, 𝓜.Wp k = 1) (hm : 1 ≤ 𝓜.mξ) (hoth1 : ∑ o, 𝓜.othLaw o = 1) :
    ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h = 1 := by
  have e : ∀ h : 𝓜.Hd, 𝓜.hLaw ξ h = (∏ τ, drawLaw ξ H (h.1 τ)) *
      ((∏ τ, 𝓜.Wp (h.2.1 τ)) * (((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw h.2.2.2)) := by
    intro h; unfold RDModel.hLaw; ring
  simp_rw [e]
  have hfac : ∑ h : 𝓜.Hd, (∏ τ, drawLaw ξ H (h.1 τ)) *
      ((∏ τ, 𝓜.Wp (h.2.1 τ)) * (((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw h.2.2.2)) =
      (∑ s : Fin (t + 1) → Draw H, ∏ τ, drawLaw ξ H (s τ)) *
        ((∑ W : Fin (t + 1) → Fin 𝓜.WK, ∏ τ, 𝓜.Wp (W τ)) *
          ((∑ _ph : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name)) *
            ∑ o, 𝓜.othLaw o)) := by
    refine (rd11_sum_prod_mul (fun s : Fin (t + 1) → Draw H => ∏ τ, drawLaw ξ H (s τ))
      (fun y : (Fin (t + 1) → Fin 𝓜.WK) × ((𝓜.Name → Fin 𝓜.mξ) × 𝓜.Oth) =>
        (∏ τ, 𝓜.Wp (y.1 τ)) * (((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw y.2.2))).trans ?_
    congr 1
    refine (rd11_sum_prod_mul (fun W : Fin (t + 1) → Fin 𝓜.WK => ∏ τ, 𝓜.Wp (W τ))
      (fun y : (𝓜.Name → Fin 𝓜.mξ) × 𝓜.Oth =>
        ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw y.2)).trans ?_
    congr 1
    exact rd11_sum_prod_mul (fun _ : 𝓜.Name → Fin 𝓜.mξ => (𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name)
      (fun o => 𝓜.othLaw o)
  rw [hfac]
  have h1 : ∑ s : Fin (t + 1) → Draw H, ∏ τ, drawLaw ξ H (s τ) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (t + 1)) x => drawLaw ξ H x)]
    simp [drawLaw_sum_eq_one]
  have h2 : ∑ W : Fin (t + 1) → Fin 𝓜.WK, ∏ τ, 𝓜.Wp (W τ) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (t + 1)) x => 𝓜.Wp x)]
    simp [hW1]
  have h3 : ∑ _ph : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast (show 𝓜.mξ ≠ 0 by omega)), one_pow]
  rw [h1, h2, h3, hoth1]
  norm_num

/-- The fibre of the table space over a history: hidden priority table, readout hidden data,
joint draws, request labels. -/
abbrev rd11Fib (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) : Type :=
  (V × MoveType V d → Fin m) × 𝓜.Hd × (Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V) ×
    (Fin t → (readLabKernel P H κ c B Qlen r₁).Lab)

/-- The support of the fibre over `w` (draws in the joint support). -/
noncomputable def rd11Fb (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (w : Word d t) :
    Finset (rd11Fib 𝓜) :=
  univ ×ˢ (univ ×ˢ (jointSupp P (readTable P H κ c B Qlen r₁) t w ×ˢ univ))

/-- The fibre weight: prior table, readout hidden law, draw law, label law. -/
noncomputable def rd11pf (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t)
    (b : rd11Fib 𝓜) : ℝ :=
  (∏ k, Qd.post (k.2.2.2 : ℕ) (b.1 k)) * 𝓜.hLaw ξ b.2.1 *
    jointWeight P (readTable P H κ c B Qlen r₁) t w b.2.2.1 *
    ∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (b.2.2.1 j)
      (b.2.2.2 j)

/-- The nested sums of `tabE` are a flat sum over the fibre. -/
theorem rd11_nested_flat (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t)
    {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : rd11Fib 𝓜 → M) :
    ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) •
      ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h •
        ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D •
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) • g (Hh, h, D, x) =
      ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b • g b := by
  unfold rd11Fb
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun Hh _ => ?_
  rw [Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_product, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_smul, rd11pf]
  congr 1
  ring

/-- The joint support (a finite set in a sigma type). -/
noncomputable def rd11Supp (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) :
    Finset (Σ _ : Word d t, rd11Fib 𝓜) :=
  univ.sigma (rd11Fb 𝓜)

/-- The joint weight on the sigma type. -/
noncomputable def rd11MassS (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ)
    (T : ℝ) (ω : Σ _ : Word d t, rd11Fib 𝓜) : ℝ :=
  liveMass (P.toTree hd) ω.1 * maskV P n T t ω.1 * rd11pf 𝓜 ξ ω.1 ω.2

/-- The joint weight on the finite joint space. -/
noncomputable def rd11Mass (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ)
    (T : ℝ) (ω : ↥(rd11Supp 𝓜)) : ℝ :=
  rd11MassS 𝓜 hd ξ n T ω.1

theorem rd11_sum_mass (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ) (T : ℝ)
    (g : (Σ _ : Word d t, rd11Fib 𝓜) → ℝ) :
    ∑ ω : ↥(rd11Supp 𝓜), rd11Mass 𝓜 hd ξ n T ω * g ω.1 =
      ∑ w : Word d t, liveMass (P.toTree hd) w * maskV P n T t w *
        ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * g ⟨w, b⟩ := by
  refine (Finset.sum_coe_sort (rd11Supp 𝓜) (fun ω => rd11MassS 𝓜 hd ξ n T ω * g ω)).trans ?_
  unfold rd11Supp
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold rd11MassS
  ring

/-- `tabE` is the expectation for the joint weight. -/
theorem rd11_tabE_eq (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ) (T : ℝ)
    (F : Word d t → (V × MoveType V d → Fin m) → 𝓜.Hd →
      (Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V) →
      (Fin t → (readLabKernel P H κ c B Qlen r₁).Lab) → ℝ) :
    𝓜.tabE hd ξ n T F = ∑ ω : ↥(rd11Supp 𝓜),
      rd11Mass 𝓜 hd ξ n T ω * F ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2.1 ω.1.2.2.2.2 := by
  rw [rd11_sum_mass 𝓜 hd ξ n T (fun ω => F ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2)]
  unfold RDModel.tabE
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have := rd11_nested_flat 𝓜 ξ w (M := ℝ) (fun b => F w b.1 b.2.1 b.2.2.1 b.2.2.2)
  simp only [smul_eq_mul] at this
  exact this

theorem rd11_pf_nonneg (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) {ξ : ℝ}
    (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (w : Word d t) (b : rd11Fib 𝓜) : 0 ≤ rd11pf 𝓜 ξ w b := by
  unfold rd11pf
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (hL _)) (jointWeight_nonneg _ _ _ _ _))
    (rd11_prod_labStepW_nonneg _ _ _ _ _ _)
  exact Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _

theorem rd11_sum_pf_le (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ}
    (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (hL1 : ∑ h, 𝓜.hLaw ξ h = 1) (w : Word d t) :
    ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b ≤ 1 := by
  have e := rd11_nested_flat 𝓜 ξ w (M := ℝ) (fun _ => 1)
  simp only [smul_eq_mul, mul_one] at e
  rw [← e]
  have hπ1 : ∑ Hh : V × MoveType V d → Fin m, ∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k) = 1 := by
    rw [← Fintype.prod_sum (fun (k : V × MoveType V d) (l : Fin m) => Qd.post (k.2.2.2 : ℕ) l)]
    exact Finset.prod_eq_one fun k _ => Qd.post_sum (by omega) (by have := k.2.2.2.isLt; omega)
  calc ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j) (x j)
      ≤ ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D * 1 := by
        refine Finset.sum_le_sum fun Hh _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _)
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hL h)
        refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
          (jointWeight_nonneg _ _ _ _ _)
        exact rd11_sum_prod_labStepW_le _ _ _ _ _
    _ = 1 := by
        simp only [mul_one, sum_jointWeight, hL1, hπ1]

theorem rd11_mass_nonneg (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ} (n : ℕ)
    {T : ℝ} (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (ω : ↥(rd11Supp 𝓜)) : 0 ≤ rd11Mass 𝓜 hd ξ n T ω := by
  unfold rd11Mass rd11MassS
  refine mul_nonneg (mul_nonneg (liveMass_nonneg _ _) ?_) (rd11_pf_nonneg 𝓜 hL _ _)
  unfold maskV maskT
  split_ifs <;> norm_num

omit [Fintype V] in
theorem rd11_sum_liveMass_le (hd : 2 ≤ d) (P : DirectedProblem V d) (t : ℕ) :
    ∑ w : Word d t, liveMass (P.toTree hd) w ≤ 1 := by
  classical
  have hmass : 0 ≤ mass d t := by unfold mass; positivity
  have hcard : (Fintype.card (Word d t) : ℝ) * mass d t ≤ 1 := by
    have hc : Fintype.card (Word d t) = (d.factorial * d) ^ t := by
      simp [Word, Letter, Fintype.card_prod, Fintype.card_perm]
    rw [hc, mass]
    push_cast
    rw [← mul_pow]
    rcases eq_or_ne ((d.factorial : ℝ) * d) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact pow_le_one₀ le_rfl zero_le_one
    · rw [mul_inv_cancel₀ h0, one_pow]
  calc ∑ w : Word d t, liveMass (P.toTree hd) w ≤ ∑ _w : Word d t, mass d t := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold liveMass
        split_ifs
        · exact le_rfl
        · exact hmass
    _ = (Fintype.card (Word d t) : ℝ) * mass d t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 1 := hcard

theorem rd11_maskV_mem (P : DirectedProblem V d) (n : ℕ) (T : ℝ) (t : ℕ) (w : Word d t) :
    0 ≤ maskV P n T t w ∧ maskV P n T t w ≤ 1 := by
  unfold maskV maskT
  split_ifs <;> norm_num

theorem rd11_sum_mass_le (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ} (n : ℕ)
    (T : ℝ) (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (hL1 : ∑ h, 𝓜.hLaw ξ h = 1) :
    ∑ ω : ↥(rd11Supp 𝓜), rd11Mass 𝓜 hd ξ n T ω ≤ 1 := by
  have e := rd11_sum_mass 𝓜 hd ξ n T (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  refine le_trans ?_ (rd11_sum_liveMass_le hd P t)
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 := rd11_sum_pf_le 𝓜 hd hL hL1 w
  have h2 := rd11_maskV_mem P n T t w
  have h3 := liveMass_nonneg (P.toTree hd) w
  calc liveMass (P.toTree hd) w * maskV P n T t w * ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b
      ≤ liveMass (P.toTree hd) w * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2.2 h3) h1
          (Finset.sum_nonneg fun b _ => rd11_pf_nonneg 𝓜 hL w b) (by positivity)
    _ = liveMass (P.toTree hd) w := by ring

end Joint

/-! ## D. Weighted norms: monotonicity, and the clipped/truncated three-factor Hölder bound -/

section Holder

variable {Ω : Type*} [Fintype Ω]

theorem rd11_wNorm_mono (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) {p : ℝ} (hp : 0 < p) {X Y : Ω → ℂ}
    (h : ∀ ω, ‖X ω‖ ≤ ‖Y ω‖) : wNorm m p X ≤ wNorm m p Y := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h ω) hp.le) (hm ω)) (by positivity)

theorem rd11_wNorm_congr (m : Ω → ℝ) (p : ℝ) {X Y : Ω → ℂ} (h : ∀ ω, ‖X ω‖ = ‖Y ω‖) :
    wNorm m p X = wNorm m p Y := by
  unfold wNorm
  simp_rw [h]

/-- **R11 with clipping and truncation** (`readout.md:120–131`; V3 §3.5): on a finite space of
mass `≤ 1`, with `1/p₁ + 2/a ≤ 1/2`, the error of `clip_b S · clip_{b'} D · Q 1{N ≤ M}` against
`S D Q` in the second norm is bounded by the three telescoping terms, given the clipping errors
(CLIP-W), the moments `‖S‖_{p₀} ≤ A_S`, `‖D‖_{2a} ≤ A_D`, and `|Q| ≤ s_Q 2^N` (so
`‖Q‖_{2a} ≤ s_Q X^{1/(2a)}`, `X = E e^{2a log 2 · N}`). -/
theorem rd11_holder (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (hm1 : ∑ ω, m ω ≤ 1) {p₀ p₁ a : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2)
    (S D Q : Ω → ℂ) (Nh : Ω → ℕ) (M : ℕ) (b b' sQ AS AD X : ℝ) (hsQ : 0 ≤ sQ)
    (hSc : wNorm m p₁ (fun ω => clip b (S ω) - S ω) ≤
      Real.exp (-b * (p₀ - p₁) / p₁) * wNorm m p₀ S ^ (p₀ / p₁))
    (hDc : wNorm m a (fun ω => clip b' (D ω) - D ω) ≤
      Real.exp (-b' * (2 * a - a) / a) * wNorm m (2 * a) D ^ (2 * a / a))
    (hAS : wNorm m p₀ S ≤ AS) (hAD : wNorm m (2 * a) D ≤ AD)
    (hQ : ∀ ω, ‖Q ω‖ ≤ sQ * 2 ^ Nh ω)
    (hX : ∑ ω, m ω * Real.exp (2 * a * Real.log 2 * (Nh ω : ℝ)) = X) :
    wNorm m 2 (fun ω => S ω * D ω * Q ω -
        clip b (S ω) * clip b' (D ω) * (if Nh ω ≤ M then Q ω else 0)) ≤
      Real.exp (-b * (p₀ - p₁) / p₁) * AS ^ (p₀ / p₁) * AD * (sQ * X ^ (1 / (2 * a))) +
      AS * (Real.exp (-b') * AD ^ 2) * (sQ * X ^ (1 / (2 * a))) +
      AS * AD * ((sQ * X ^ (1 / (2 * a))) *
        (Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) * X) ^ (1 / (2 * a))) := by
  classical
  have hp₁0 : 0 < p₁ := by linarith
  have hp₀0 : 0 < p₀ := by linarith
  have ha0 : 0 < a := by linarith
  have ha20 : 0 < 2 * a := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX0 : 0 ≤ X := hX ▸ Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (Real.exp_pos _).le
  set S' : Ω → ℂ := fun ω => clip b (S ω) with hS'
  set D' : Ω → ℂ := fun ω => clip b' (D ω) with hD'
  set Q' : Ω → ℂ := fun ω => if Nh ω ≤ M then Q ω else 0 with hQ'
  have H := holder_telescope m hm hm1 hp₁0 ha0 hpa S S' D D' Q Q'
  have hn : ∀ (p : ℝ) (Y : Ω → ℂ), 0 ≤ wNorm m p Y := fun p Y => wNorm_nonneg m hm p Y
  -- (1) the clipping error of `S`
  have h1 : wNorm m p₁ (S - S') ≤ Real.exp (-b * (p₀ - p₁) / p₁) * AS ^ (p₀ / p₁) := by
    rw [rd11_wNorm_congr m p₁ (Y := fun ω => clip b (S ω) - S ω) fun ω => by
      simp only [Pi.sub_apply, hS']; exact norm_sub_rev _ _]
    refine hSc.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact Real.rpow_le_rpow (hn _ _) hAS (by positivity)
  -- (2) `D` in `a`
  have hDa : wNorm m a D ≤ AD :=
    (wNorm_le_wNorm m hm hm1 ha0 (by linarith) D).trans hAD
  -- (3) `Q` in `2a` and in `a`
  have hQ2 : wNorm m (2 * a) Q ≤ sQ * X ^ (1 / (2 * a)) := by
    unfold wNorm
    have hpt : ∀ ω, m ω * ‖Q ω‖ ^ (2 * a) ≤
        sQ ^ (2 * a) * (m ω * Real.exp (2 * a * Real.log 2 * (Nh ω : ℝ))) := by
      intro ω
      have h2 : (2 : ℝ) ^ Nh ω = Real.exp ((Nh ω : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hb : ‖Q ω‖ ^ (2 * a) ≤ (sQ * 2 ^ Nh ω) ^ (2 * a) :=
        Real.rpow_le_rpow (norm_nonneg _) (hQ ω) ha20.le
      have he : (sQ * 2 ^ Nh ω) ^ (2 * a) =
          sQ ^ (2 * a) * Real.exp (2 * a * Real.log 2 * (Nh ω : ℝ)) := by
        rw [Real.mul_rpow hsQ (by positivity), h2, ← Real.exp_mul]
        congr 2; ring
      calc m ω * ‖Q ω‖ ^ (2 * a) ≤ m ω * (sQ ^ (2 * a) *
            Real.exp (2 * a * Real.log 2 * (Nh ω : ℝ))) :=
            mul_le_mul_of_nonneg_left (hb.trans he.le) (hm ω)
        _ = _ := by ring
    calc (∑ ω, m ω * ‖Q ω‖ ^ (2 * a)) ^ (1 / (2 * a))
        ≤ (sQ ^ (2 * a) * X) ^ (1 / (2 * a)) := by
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ =>
            mul_nonneg (hm ω) (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (by positivity)
          rw [← hX, Finset.mul_sum]
          exact Finset.sum_le_sum fun ω _ => hpt ω
      _ = sQ * X ^ (1 / (2 * a)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hsQ _) hX0, ← Real.rpow_mul hsQ,
            mul_one_div_cancel ha20.ne', Real.rpow_one]
  have hQa : wNorm m a Q ≤ sQ * X ^ (1 / (2 * a)) :=
    (wNorm_le_wNorm m hm hm1 ha0 (by linarith) Q).trans hQ2
  -- (4) `S'` in `p₁`
  have hS'b : wNorm m p₁ S' ≤ AS := by
    refine (rd11_wNorm_mono m hm hp₁0 (Y := S) fun ω => (clip_bounds b (S ω)).1).trans ?_
    exact (wNorm_le_wNorm m hm hm1 hp₁0 hp₀.le S).trans hAS
  -- (5) the clipping error of `D`
  have h5 : wNorm m a (D - D') ≤ Real.exp (-b') * AD ^ 2 := by
    rw [rd11_wNorm_congr m a (Y := fun ω => clip b' (D ω) - D ω) fun ω => by
      simp only [Pi.sub_apply, hD']; exact norm_sub_rev _ _]
    have e1 : -b' * (2 * a - a) / a = -b' := by field_simp; ring
    have e2 : (2 * a / a : ℝ) = 2 := by field_simp
    rw [e1, e2, Real.rpow_two] at hDc
    refine hDc.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact pow_le_pow_left₀ (hn _ _) hAD 2
  -- (6) `D'` in `a`
  have hD'b : wNorm m a D' ≤ AD :=
    (rd11_wNorm_mono m hm ha0 (Y := D) fun ω => (clip_bounds b' (D ω)).1).trans hDa
  -- (7) the truncation error of `Q`
  have h7 : wNorm m a (Q - Q') ≤ (sQ * X ^ (1 / (2 * a))) *
      (Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) * X) ^ (1 / (2 * a)) := by
    have e : (Q - Q') = fun ω => if M < Nh ω then Q ω else 0 := by
      funext ω
      simp only [Pi.sub_apply, hQ']
      split_ifs with h1 h2 h2 <;> first | omega | simp
    rw [e]
    have ht := wNorm_trunc_le m hm Q Nh M ha0 (by linarith : a < 2 * a)
      (by positivity : (0 : ℝ) ≤ 2 * a * Real.log 2)
    rw [hX] at ht
    have e3 : (1 / a - 1 / (2 * a) : ℝ) = 1 / (2 * a) := by field_simp; ring
    rw [e3] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right hQ2 (Real.rpow_nonneg ?_ _))
    exact mul_nonneg (Real.exp_pos _).le hX0
  -- combine
  have hA : 0 ≤ sQ * X ^ (1 / (2 * a)) := mul_nonneg hsQ (Real.rpow_nonneg hX0 _)
  have hAS0 : 0 ≤ AS := (hn _ _).trans hAS
  have hAD0 : 0 ≤ AD := (hn _ _).trans hAD
  refine H.trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul (mul_le_mul h1 hDa (hn _ _) (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hAS0 _))) hQa (hn _ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hAS0 _)) hAD0)
  · exact mul_le_mul (mul_le_mul hS'b h5 (hn _ _) hAS0) hQa (hn _ _)
      (mul_nonneg hAS0 (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  · exact mul_le_mul (mul_le_mul hS'b hD'b (hn _ _) hAS0) h7 (hn _ _) (mul_nonneg hAS0 hAD0)

end Holder

/-! ## E. The named inputs as propositions (for the internal lemmas; the node statement keeps the
frozen forms verbatim, which are definitionally these) -/

/-- The frozen statement of REVLAB (`AHRDNodes.lean:260`). -/
def rd11RevLab : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x

/-- The frozen statement of TRANSPORT (`AHRDNodes.lean:283`). -/
def rd11Transport : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hξ : 0 < ξ ∧ ξ < 1) (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (_hB : 2 * (d + 2) ≤ B)
      (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
      (_hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits),
      𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
        𝓜.bareRev ξ n T F

/-- The frozen statement of CLIP-W (`AHRDNodes.lean:385`) at `Type`. -/
def rd11ClipW : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (m : Ω → ℝ) (_hm : ∀ ω, 0 ≤ m ω) {p p' : ℝ}
      (_hp : 1 ≤ p) (_hpp' : p < p') (Y : Ω → ℂ) (b : ℝ),
      wNorm m p (fun ω => clip b (Y ω) - Y ω) ≤
        Real.exp (-b * (p' - p) / p) * wNorm m p' Y ^ (p' / p)

/-- The body of the frozen statement of CLIPMIX (`AHRDNodes.lean:401`) at the constant `Cc`. -/
def rd11ClipMixAt (Cc : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ)
      (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ

/-! ## F. Model-level lemmas: congruence of `tabE`, auxiliary degrees, Jensen, moments -/

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

theorem rd11_tabE_congr (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ)
    (T : ℝ) {F F' : Word d t → (V × MoveType V d → Fin m) → 𝓜.Hd →
      (Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V) →
      (Fin t → (readLabKernel P H κ c B Qlen r₁).Lab) → ℝ}
    (hFF : ∀ w, P.live w → ∀ Hh h, ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      ∀ x, F w Hh h D x = F' w Hh h D x) :
    𝓜.tabE hd ξ n T F = 𝓜.tabE hd ξ n T F' := by
  unfold RDModel.tabE
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · refine congrArg (fun y : ℝ => (_ : ℝ) * y) ?_
    refine Finset.sum_congr rfl fun Hh _ => ?_
    refine congrArg (fun y : ℝ => (_ : ℝ) * y) ?_
    refine Finset.sum_congr rfl fun h' _ => ?_
    refine congrArg (fun y : ℝ => (_ : ℝ) * y) ?_
    refine Finset.sum_congr rfl fun D hD => ?_
    refine congrArg (fun y : ℝ => (_ : ℝ) * y) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hFF w hw Hh h' D hD x]
  · have h0 : liveMass (P.toTree hd) w = 0 := by
      unfold liveMass
      split_ifs with h1
      · exact absurd h1 hw
      · rfl
    rw [h0]; simp

theorem rd11_deg_C (a : ℂ) : MvPolynomial.degreeOf 5 (MvPolynomial.C a : RPol) ≤ 0 :=
  (MvPolynomial.degreeOf_C a 5).le

theorem rd11_deg_one : MvPolynomial.degreeOf 5 (1 : RPol) ≤ 0 :=
  (MvPolynomial.degreeOf_one 5).le

theorem rd11_deg_mul {p q : RPol} (hp : MvPolynomial.degreeOf 5 p ≤ 0)
    (hq : MvPolynomial.degreeOf 5 q ≤ 0) : MvPolynomial.degreeOf 5 (p * q) ≤ 0 :=
  (MvPolynomial.degreeOf_mul_le 5 p q).trans (by omega)

theorem rd11_deg_add {p q : RPol} (hp : MvPolynomial.degreeOf 5 p ≤ 0)
    (hq : MvPolynomial.degreeOf 5 q ≤ 0) : MvPolynomial.degreeOf 5 (p + q) ≤ 0 :=
  (MvPolynomial.degreeOf_add_le 5 p q).trans (max_le hp hq)

theorem rd11_deg_sum {ι : Type*} (s : Finset ι) (f : ι → RPol)
    (h : ∀ i ∈ s, MvPolynomial.degreeOf 5 (f i) ≤ 0) :
    MvPolynomial.degreeOf 5 (∑ i ∈ s, f i) ≤ 0 :=
  (MvPolynomial.degreeOf_sum_le 5 s f).trans (Finset.sup_le h)

theorem rd11_deg_prod {ι : Type*} (s : Finset ι) (f : ι → RPol)
    (h : ∀ i ∈ s, MvPolynomial.degreeOf 5 (f i) ≤ 0) :
    MvPolynomial.degreeOf 5 (∏ i ∈ s, f i) ≤ 0 :=
  (MvPolynomial.degreeOf_prod_le 5 s f).trans
    (le_of_eq (Finset.sum_eq_zero fun i hi => Nat.le_zero.1 (h i hi)))

theorem rd11_deg_of_support {p : RPol} (h : ∀ μ ∈ p.support, μ 5 = 0) :
    MvPolynomial.degreeOf 5 p ≤ 0 :=
  MvPolynomial.degreeOf_le_iff.2 fun μ hμ => (h μ hμ).le

/-- `S` has no auxiliary degree (AUX: implicit weights have none). -/
theorem rd11_deg_Sb (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
    (hx : ∀ n μ, μ ∈ (𝓜.xImp w ρ η n).support → μ 5 = 0) :
    MvPolynomial.degreeOf 5 (𝓜.Sb ξ w ρ η h hits) ≤ 0 := by
  have hXa : ∀ a, MvPolynomial.degreeOf 5 (𝓜.Xa w ρ η h a) ≤ 0 := fun a =>
    rd11_deg_sum _ _ fun n _ => rd11_deg_mul (rd11_deg_of_support (hx n))
      (rd11_deg_add rd11_deg_one (rd11_deg_C _))
  unfold RDModel.Sb
  refine rd11_deg_prod _ _ fun a _ => rd11_deg_add rd11_deg_one ?_
  unfold RDModel.zS
  split_ifs
  · exact rd11_deg_mul (rd11_deg_C _) (hXa a)
  · exact rd11_deg_mul (rd11_deg_C _) (hXa a)
  · exact (MvPolynomial.degreeOf_zero 5).le

/-- `D` has no auxiliary degree ((R18) homogeneity: static coefficients have none). -/
theorem rd11_deg_Db (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t)
    (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
    (hc : ∀ n μ, μ ∈ (𝓜.coef w ρ η n).support → μ 5 = 0) :
    MvPolynomial.degreeOf 5 (𝓜.Db ξ w ρ η h hits) ≤ 0 := by
  unfold RDModel.Db
  refine rd11_deg_prod _ _ fun a _ => rd11_deg_add rd11_deg_one ?_
  unfold RDModel.wD
  refine rd11_deg_sum _ _ fun x _ => rd11_deg_mul (rd11_deg_C _) ?_
  unfold RDModel.cHat
  refine rd11_deg_mul (rd11_deg_C _) (rd11_deg_sum _ _ fun n _ => rd11_deg_mul ?_
    (rd11_deg_mul (rd11_deg_of_support (hc n)) (rd11_deg_add rd11_deg_one (rd11_deg_C _))))
  split_ifs
  · exact rd11_deg_one
  · exact rd11_deg_C _
  · exact (MvPolynomial.degreeOf_zero 5).le

/-- **Jensen on the joint table space** (`readout.md:131`, "followed by conditional Jensen"): the
live second norm of the masked hidden/draw/label average of `Δ` is at most the second norm of `Δ`
for the joint weight. -/
theorem rd11_jensen (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ} (n : ℕ) (T : ℝ)
    (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (hL1 : ∑ h, 𝓜.hLaw ξ h = 1)
    (Δ : (Σ _ : Word d t, rd11Fib 𝓜) → ℂ) :
    Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w * (maskV P n T t w *
      ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          ‖∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
            ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
            ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
              ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
                (x j) : ℝ) : ℂ) * Δ ⟨w, (Hh, h, D, x)⟩‖) ^ 2) ≤
      wNorm (rd11Mass 𝓜 hd ξ n T) 2 (fun ω => Δ ω.1) := by
  have hπ0 : ∀ Hh : V × MoveType V d → Fin m, 0 ≤ ∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k) :=
    fun Hh => Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _
  have hin : ∀ w Hh h,
      ‖∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * Δ ⟨w, (Hh, h, D, x)⟩‖ ≤
        ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * ‖Δ ⟨w, (Hh, h, D, x)⟩‖ := by
    intro w Hh h
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jointWeight_nonneg _ _ _ _ _)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
      (jointWeight_nonneg _ _ _ _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rd11_prod_labStepW_nonneg _ _ _ _ _ _)]
  have hpt : ∀ w : Word d t, liveMass (P.toTree hd) w * (maskV P n T t w *
      ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          ‖∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
            ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
            ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
              ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
                (x j) : ℝ) : ℂ) * Δ ⟨w, (Hh, h, D, x)⟩‖) ^ 2 ≤
      liveMass (P.toTree hd) w * maskV P n T t w *
        ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * ‖Δ ⟨w, b⟩‖ ^ 2 := by
    intro w
    have hflat := rd11_nested_flat 𝓜 ξ w (M := ℝ) (fun b => ‖Δ ⟨w, b⟩‖)
    simp only [smul_eq_mul] at hflat
    have hmk := rd11_maskV_mem P n T t w
    have hlm := liveMass_nonneg (P.toTree hd) w
    have hb : maskV P n T t w *
        ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
            ‖∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
              ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
              ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
                ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
                  (D j) (x j) : ℝ) : ℂ) * Δ ⟨w, (Hh, h, D, x)⟩‖ ≤
        maskV P n T t w * ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * ‖Δ ⟨w, b⟩‖ := by
      rw [← hflat]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Hh _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hin w Hh h) (hL h)) (hπ0 Hh)) hmk.1
    have h0 : 0 ≤ maskV P n T t w *
        ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
            ‖∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
              ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
              ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
                ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
                  (D j) (x j) : ℝ) : ℂ) * Δ ⟨w, (Hh, h, D, x)⟩‖ :=
      mul_nonneg hmk.1 (Finset.sum_nonneg fun Hh _ => mul_nonneg (hπ0 Hh)
        (Finset.sum_nonneg fun h _ => mul_nonneg (hL h) (norm_nonneg _)))
    have hJ := rd11_sq_wsum_le (rd11Fb 𝓜 w) (rd11pf 𝓜 ξ w) (fun b => ‖Δ ⟨w, b⟩‖)
      (fun b _ => rd11_pf_nonneg 𝓜 hL w b) (rd11_sum_pf_le 𝓜 hd hL hL1 w)
    have hsq : maskV P n T t w ^ 2 ≤ maskV P n T t w := by nlinarith [hmk.1, hmk.2]
    calc _ ≤ liveMass (P.toTree hd) w *
          (maskV P n T t w * ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * ‖Δ ⟨w, b⟩‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hb 2) hlm
      _ = liveMass (P.toTree hd) w * (maskV P n T t w ^ 2 *
          (∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * ‖Δ ⟨w, b⟩‖) ^ 2) := by ring
      _ ≤ liveMass (P.toTree hd) w * (maskV P n T t w *
          ∑ b ∈ rd11Fb 𝓜 w, rd11pf 𝓜 ξ w b * ‖Δ ⟨w, b⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq hJ (sq_nonneg _) hmk.1) hlm
      _ = _ := by ring
  have hsum := rd11_sum_mass 𝓜 hd ξ n T (fun ω => ‖Δ ω‖ ^ 2)
  unfold wNorm
  rw [← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [hsum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun w _ => hpt w)

end Model

/-! ## G. The readout torus, the exact identity, the moments on the joint space -/

/-- The radii of the readout torus `(t₀, t₀, t₀, r_z, r_v, r_e)` (`readTorus`). -/
noncomputable def rd11r (t₀ rz rv re : ℝ) : Fin 6 → ℂ :=
  fun i => (((![t₀, t₀, t₀, rz, rv, re] : Fin 6 → ℝ) i : ℝ) : ℂ)

theorem rd11_norm_gridPt {t₀ rz rv re : ℝ} (h0 : 0 ≤ t₀) (h3 : 0 ≤ rz) (h4 : 0 ≤ rv)
    (h5 : 0 ≤ re) {N : ℕ} (g : Fin 6 → Fin N) (i : Fin 6) :
    ‖gridPt (rd11r t₀ rz rv re) g i‖ = (![t₀, t₀, t₀, rz, rv, re] : Fin 6 → ℝ) i := by
  rw [gridPt, norm_mul, norm_circPt, mul_one, rd11r, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  fin_cases i <;> simp [h0, h3, h4, h5]

theorem rd11_gridPt_mem {t₀ ru rz rv re : ℝ} (h0 : 0 ≤ t₀) (h3 : 0 ≤ rz) (h4 : 0 ≤ rv)
    (h5 : 0 ≤ re) (hu : t₀ ≤ ru) {N : ℕ} (g : Fin 6 → Fin N) :
    gridPt (rd11r t₀ rz rv re) g ∈ readTorus t₀ rz rv re ∧
      gridPt (rd11r t₀ rz rv re) g ∈ polyDisc ru rz rv re := by
  have hn := rd11_norm_gridPt h0 h3 h4 h5 g
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_⟩, ⟨fun i hi => ?_, ?_, ?_, ?_⟩⟩
  · rw [hn]; fin_cases i <;> simp_all
  · rw [hn]; rfl
  · rw [hn]; rfl
  · rw [hn]; rfl
  · rw [hn]; fin_cases i <;> simp_all
  · rw [hn]; rfl
  · rw [hn]; rfl
  · rw [hn]; rfl

theorem rd11_r_ne {t₀ rz rv re : ℝ} (h0 : 0 < t₀) (h3 : 0 < rz) (h4 : 0 < rv) (h5 : 0 < re)
    (i : Fin 6) : rd11r t₀ rz rv re i ≠ 0 := by
  rw [rd11r, Complex.ofReal_ne_zero]
  fin_cases i <;> simp [h0.ne', h3.ne', h4.ne', h5.ne']

section Identity

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The inner step of the identity at a fixed hidden table and readout hidden data: Fourier
extraction (R8) and the realization of `Q·S·D` on the readout table (`realSD`, `realQ`). -/
theorem rd11_identity_inner (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {K : RDConst}
    {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ)
    {N cap : ℕ} (r : Fin 6 → ℂ) (hr : ∀ i, r i ≠ 0) (hN : α.1 + α.2.1 + α.2.2 + k + β + cap < N)
    (hdeg : ∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (x : Fin t → Fin (4 + 4) → ReqLab Qlen d),
      ∀ ν ∈ (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits).support,
        ν 5 ≤ cap ∧ ∀ i, ν i < N)
    (hy : ∀ g : Fin 6 → Fin N, gridPt r g ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B))
    (w : Word d t) (hw : P.live w) (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) *
          coefRet α k β (𝓜.Qb w (fun j => Hh (depKey P w j)) η h x *
            𝓜.Sb ξ w (fun j => Hh (depKey P w j)) η h (revHits P H κ c B Qlen r₁ w D) *
            𝓜.Db ξ w (fun j => Hh (depKey P w j)) η h (revHits P H κ c B Qlen r₁ w D)) =
      ∑ g : Fin 6 → Fin N, rd11Om N cap r α k β g *
        ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) *
            (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g)) t w D *
              pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h (gridPt r g)) t w D *
              ((𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
                (labJointProd P (𝓜.MQ η Hh h (gridPt r g)) t w D x 𝓜.uQ))) := by
  calc _ = ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) *
          ∑ g : Fin 6 → Fin N, rd11Om N cap r α k β g *
            (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g)) t w D *
              pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h (gridPt r g)) t w D *
              ((𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
                (labJointProd P (𝓜.MQ η Hh h (gridPt r g)) t w D x 𝓜.uQ))) := by
        refine Finset.sum_congr rfl fun D hD => ?_
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hlw : ∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
            (D j) (x j) ≠ 0
        · congr 1
          rw [rd11_coefRet_fourier r hr α k β hN _ (hdeg _ _ _ _ x)]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hSD := hH.realSD η Hh h (gridPt r g) (hy g) w hw D hD
          have hQ := (hH.realQ η Hh h (gridPt r g) (hy g) w hw D hD x hlw).1
          rw [map_mul, map_mul, ← hSD.1, ← hSD.2, ← hQ]
          ring
        · obtain ⟨j, hj⟩ := not_forall_not.1 (fun h => hlw fun j hj => h j hj)
          have h0 : ∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
              (D j) (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
          rw [h0]
          simp
    _ = _ := by
        symm
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := (univ : Finset (Fin 6 → Fin N)))
          (t := jointSupp P (readTable P H κ c B Qlen r₁) t w)]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.sum_comm (s := (univ : Finset (Fin 6 → Fin N)))]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
        ring

open Classical in
/-- **The exact identity on the readout table** (`readout.md:109–114, 116, 131`): on a live
history, the priority-averaged retained coefficient of the valid-placement sum equals the
hidden-table / readout-hidden / Fourier / draw / label average of the realized pathwise product
`S·D·Q` (RD5 hypothesis, `prior_table_average`, REVLAB, R8, `realSD`, `realQ`). -/
theorem rd11_identity (HR : rd11RevLab) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (hB : 2 * (d + 2) ≤ B)
    (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ) {N cap : ℕ} (r : Fin 6 → ℂ) (hr : ∀ i, r i ≠ 0)
    (hN : α.1 + α.2.1 + α.2.2 + k + β + cap < N)
    (hdeg : ∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (x : Fin t → Fin (4 + 4) → ReqLab Qlen d),
      ∀ ν ∈ (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits).support,
        ν 5 ≤ cap ∧ ∀ i, ν i < N)
    (hy : ∀ g : Fin 6 → Fin N, gridPt r g ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B))
    (w : Word d t) (hw : P.live w)
    (hRD5 : ∀ ρ : Fin t → Fin m,
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)) :
    ∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
      ∑ Hh : V × MoveType V d → Fin m, ((∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q) : ℝ) : ℂ) *
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) *
          ∑ g : Fin 6 → Fin N, rd11Om N cap r α k β g *
            ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
              ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
              ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
                ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
                  (D j) (x j) : ℝ) : ℂ) *
                (pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h (gridPt r g)) t w D *
                  pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h (gridPt r g)) t w D *
                  ((𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ
                    (labJointProd P (𝓜.MQ η Hh h (gridPt r g)) t w D x 𝓜.uQ))) := by
  set Φ : (Fin t → Fin m) → ℂ := fun ρ => ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) *
    ∑ hits : Fin (t + 1) → Fin (H + 1),
      ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
      ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
          coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) with hΦ
  have hprior := prior_table_average P hd Qd w hw (X := ℂ) Φ
  simp only [Complex.real_smul] at hprior
  calc ∑ ρ : Fin t → Fin m, (postW Qd w ρ : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭)
      = ∑ ρ : Fin t → Fin m, ((∏ j, Qd.post ((w j).2 : ℕ) (ρ j) : ℝ) : ℂ) * Φ ρ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hRD5 ρ]
        rfl
    _ = ∑ Hh : V × MoveType V d → Fin m, ((∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q) : ℝ) : ℂ) *
          Φ (fun j => Hh (depKey P w j)) := hprior.symm
    _ = _ := by
        refine Finset.sum_congr rfl fun Hh _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        rw [← HR hd P H hκ hc B Qlen r₁ hB w hw (fun hits x =>
          coefRet α k β (𝓜.Qb w (fun j => Hh (depKey P w j)) η h x *
            𝓜.Sb ξ w (fun j => Hh (depKey P w j)) η h hits *
            𝓜.Db ξ w (fun j => Hh (depKey P w j)) η h hits))]
        exact rd11_identity_inner 𝓜 hd hH η α k β r hr hN hdeg hy w hw Hh h

end Identity

section Moments

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

theorem rd11_m_pos {d m : ℕ} (Qd : Quadrature d m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := Qd.exact 0 (by omega)
    simp at this
  · exact h

/-- The readout hidden law is a probability law (from `rd4`'s `W`-law and `m ≥ 2`, and `oth`). -/
theorem rd11_hLaw_facts (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {K : RDConst}
    {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1) :
    (∀ h, 0 ≤ 𝓜.hLaw ξ h) ∧ ∑ h, 𝓜.hLaw ξ h = 1 := by
  obtain ⟨η'⟩ := nonempty_of_isProbabilityMeasure 𝓜.μΦ
  have hPL := hH.rd4 (fun _ => (1, ⟨0, by omega⟩)) (fun _ => ⟨0, rd11_m_pos Qd⟩) η'
  have hW0 : ∀ k, 0 ≤ 𝓜.Wp k := hPL.Wp_nonneg
  have hW1 : ∑ k, 𝓜.Wp k = 1 := hPL.Wp_sum
  have hm2 : 2 ≤ 𝓜.mξ := hPL.m_ge
  exact ⟨rd11_hLaw_nonneg 𝓜 hξ hW0 hH.oth.1, rd11_hLaw_sum 𝓜 ξ hW1 (by omega) hH.oth.2⟩

/-- **The moment of `S` on the joint table space** (`readout.md:64, 68`): the realized `S` equals
`aeval y Sb` on live histories and supported draws (`realSD`), and TRANSPORT bounds the masked live
table expectation by the bare one. -/
theorem rd11_momentS (HT : rd11Transport) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hB : 2 * (d + 2) ≤ B) (η : 𝓜.ΦHid) (y : Fin 6 → ℂ)
    (hy : y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B)) {p A : ℝ} (hp : 0 < p)
    (hA : 𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p) ≤
      A) :
    wNorm (rd11Mass 𝓜 hd ξ n T) p (fun ω => pathScalar P (readTable P H κ c B Qlen r₁)
      (𝓜.yS η ω.1.2.1 ω.1.2.2.1 y) t ω.1.1 ω.1.2.2.2.1) ≤ A ^ (1 / p) := by
  have hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h := (rd11_hLaw_facts 𝓜 hd hH hξ).1
  unfold wNorm
  beta_reduce
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ => mul_nonneg
    (rd11_mass_nonneg 𝓜 hd n hL ω) (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (by positivity)
  have e1 := rd11_tabE_eq 𝓜 hd ξ n T (fun w Hh h D _ =>
    ‖pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h y) t w D‖ ^ p)
  beta_reduce at e1
  rw [← e1, rd11_tabE_congr 𝓜 hd ξ n T (F' := fun w Hh h D _ =>
    ‖MvPolynomial.aeval y (𝓜.Sb ξ w (fun j => Hh (depKey P w j)) η h
      (revHits P H κ c B Qlen r₁ w D))‖ ^ p)
    (fun w hw Hh h D hD x => by rw [(hH.realSD η Hh h y hy w hw D hD).1])]
  exact (HT hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hB
    (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p)
    (fun w ρ h hits => Real.rpow_nonneg (norm_nonneg _) _)).trans hA

/-- **The moment of `D` on the joint table space** (as `rd11_momentS`). -/
theorem rd11_momentD (HT : rd11Transport) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hB : 2 * (d + 2) ≤ B) (η : 𝓜.ΦHid) (y : Fin 6 → ℂ)
    (hy : y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B)) {p A : ℝ} (hp : 0 < p)
    (hA : 𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ p) ≤
      A) :
    wNorm (rd11Mass 𝓜 hd ξ n T) p (fun ω => pathScalar P (readTable P H κ c B Qlen r₁)
      (𝓜.yD η ω.1.2.1 ω.1.2.2.1 y) t ω.1.1 ω.1.2.2.2.1) ≤ A ^ (1 / p) := by
  have hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h := (rd11_hLaw_facts 𝓜 hd hH hξ).1
  unfold wNorm
  beta_reduce
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ => mul_nonneg
    (rd11_mass_nonneg 𝓜 hd n hL ω) (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (by positivity)
  have e1 := rd11_tabE_eq 𝓜 hd ξ n T (fun w Hh h D _ =>
    ‖pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h y) t w D‖ ^ p)
  beta_reduce at e1
  rw [← e1, rd11_tabE_congr 𝓜 hd ξ n T (F' := fun w Hh h D _ =>
    ‖MvPolynomial.aeval y (𝓜.Db ξ w (fun j => Hh (depKey P w j)) η h
      (revHits P H κ c B Qlen r₁ w D))‖ ^ p)
    (fun w hw Hh h D hD x => by rw [(hH.realSD η Hh h y hy w hw D hD).2])]
  exact (HT hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hB
    (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ p)
    (fun w ρ h hits => Real.rpow_nonneg (norm_nonneg _) _)).trans hA

/-- **`|Q| ≤ s_Q 2^N`** pathwise (`normQ`; `packets.md:29`). -/
theorem rd11_normQ (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {K : RDConst}
    {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (η : 𝓜.ΦHid)
    (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ)
    (hy : y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B)) (t' : ℕ) (w : Word d t')
    (D : Fin t' → Fin (readTable P H κ c B Qlen r₁).k → List V)
    (x : Fin t' → (readLabKernel P H κ c B Qlen r₁).Lab) :
    ‖(𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t' w D x 𝓜.uQ)‖ ≤
      𝓜.scaleQ * 2 ^ labHitCount P (𝓜.hitQ η Hh h) t' w D x := by
  obtain ⟨hu, hv, hs0, -, hM⟩ := hH.normQ
  have hL := rd11_norm_labJointProd_le P (𝓜.MQ η Hh h y) (𝓜.hitQ η Hh h)
    (fun t p c ℓ x o => hM η Hh h y hy t p c ℓ x o) t' w D x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  calc ‖inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t' w D x 𝓜.uQ)‖
      ≤ ‖𝓜.vQ‖ * ‖labJointProd P (𝓜.MQ η Hh h y) t' w D x 𝓜.uQ‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (2 ^ labHitCount P (𝓜.hitQ η Hh h) t' w D x * 1) := by
        refine mul_le_mul hv (((labJointProd P (𝓜.MQ η Hh h y) t' w D x).le_opNorm _).trans
          (mul_le_mul hL hu (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one
    _ = 2 ^ labHitCount P (𝓜.hitQ η Hh h) t' w D x := by ring

end Moments

/-! ## H. The approximant at fixed `η`: gauge and error bookkeeping -/

section Assembly

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The approximant at fixed `η`: `M_T U c_* ∑_{Hh} π ∑_h hLaw ∑_g (Re ω_g f¹ − Im ω_g f²)`. -/
noncomputable def rd11Fapp (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (n : ℕ) (T : ℝ)
    (Dp : V → ℝ) (rb bexp : ℕ) {N : ℕ} (ω : (Fin 6 → Fin N) → ℂ)
    (f1 f2 : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Fn d) : Fn d :=
  fun t' w => maskV P n T t' w * P.dampU Dp rb bexp t' w *
    (cstar d * ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
      ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
        ∑ g : Fin 6 → Fin N, ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w))

theorem rd11_sum_post (hd : 2 ≤ d) (Qd : Quadrature d m) :
    ∑ Hh : V × MoveType V d → Fin m, ∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q) = 1 := by
  rw [← Fintype.prod_sum (fun (q : V × MoveType V d) (l : Fin m) => Qd.post (q.2.2.2 : ℕ) l)]
  exact Finset.prod_eq_one fun q _ => Qd.post_sum (by omega) (by have := q.2.2.2.isLt; omega)

/-- **Gauge of the approximant** (`readout.md:133`, "the hidden mixtures and frequency averages";
`algorithm.md:25`): mixtures over the hidden table, the readout hidden data and the Fourier points,
then `c_*`, then `M_T U` (`rd11_inGaugeT_mul_maskDamp`). -/
theorem rd11_gauge_combo (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ} (n : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp : ℕ}
    (hR : rb + 2 ≤ r₁) (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (hL1 : ∑ h, 𝓜.hLaw ξ h = 1) {N : ℕ}
    (ω : (Fin 6 → Fin N) → ℂ) {Wb N₀ : ℝ} (hN₀ : 0 ≤ N₀) (hω : ∑ g, ‖ω g‖ ≤ Wb)
    (f1 f2 : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Fn d)
    (hf1 : ∀ Hh h g, InGaugeT P (readTable P H κ c B Qlen r₁) N₀ (f1 Hh h g))
    (hf2 : ∀ Hh h g, InGaugeT P (readTable P H κ c B Qlen r₁) N₀ (f2 Hh h g)) :
    InGaugeT P (readTable P H κ c B Qlen r₁)
      (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 * (|cstar d| * (2 * Wb * N₀)))
      (rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2) := by
  have hπ0 : ∀ Hh : V × MoveType V d → Fin m, 0 ≤ ∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q) :=
    fun Hh => Finset.prod_nonneg fun q _ => Qd.post_nonneg _ _
  have hπ1 := rd11_sum_post (V := V) hd Qd
  have hterm : ∀ Hh h g, InGaugeT P (readTable P H κ c B Qlen r₁)
      (|(ω g).re| * N₀ + |(ω g).im| * N₀)
      (fun t' w => (ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w) :=
    fun Hh h g => ((hf1 Hh h g).smul (ω g).re).sub ((hf2 Hh h g).smul (ω g).im)
  have hg : ∀ Hh h, InGaugeT P (readTable P H κ c B Qlen r₁) (2 * Wb * N₀)
      (fun t' w => ∑ g : Fin 6 → Fin N,
        ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w)) := by
    intro Hh h
    refine (InGaugeT.sum univ fun g _ => hterm Hh h g).mono ?_
    calc ∑ g : Fin 6 → Fin N, (|(ω g).re| * N₀ + |(ω g).im| * N₀)
        ≤ ∑ g : Fin 6 → Fin N, 2 * N₀ * ‖ω g‖ := by
          refine Finset.sum_le_sum fun g _ => ?_
          have h1 := Complex.abs_re_le_norm (ω g)
          have h2 := Complex.abs_im_le_norm (ω g)
          nlinarith
      _ = 2 * N₀ * ∑ g, ‖ω g‖ := by rw [Finset.mul_sum]
      _ ≤ 2 * N₀ * Wb := mul_le_mul_of_nonneg_left hω (by positivity)
      _ = 2 * Wb * N₀ := by ring
  have hh : ∀ Hh, InGaugeT P (readTable P H κ c B Qlen r₁) (2 * Wb * N₀)
      (fun t' w => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N,
        ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w)) := by
    classical
    intro Hh
    refine (InGaugeT.mix (Finset.univ : Finset 𝓜.Hd) (fun h => 𝓜.hLaw ξ h)
      (N := fun _ => 2 * Wb * N₀) (f := fun h t' w => ∑ g : Fin 6 → Fin N,
        ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w))
      fun h _ => hg Hh h).mono (le_of_eq ?_)
    simp_rw [abs_of_nonneg (hL _)]
    rw [← Finset.sum_mul, hL1, one_mul]
  have hHh : InGaugeT P (readTable P H κ c B Qlen r₁) (2 * Wb * N₀)
      (fun t' w => ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N,
          ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w)) := by
    refine (InGaugeT.mix (Finset.univ : Finset (V × MoveType V d → Fin m))
      (fun Hh => ∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) (N := fun _ => 2 * Wb * N₀)
      (f := fun Hh t' w => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N,
        ((ω g).re * f1 Hh h g t' w - (ω g).im * f2 Hh h g t' w))
      fun Hh _ => hh Hh).mono (le_of_eq ?_)
    simp_rw [abs_of_nonneg (hπ0 _)]
    rw [← Finset.sum_mul, hπ1, one_mul]
  have hfin := rd11_inGaugeT_mul_maskDamp P H κ c B Qlen r₁ (hHh.smul (cstar d)) hDp
    (bexp := bexp) hR n hT
  exact hfin.congr fun t' w => by unfold rd11Fapp; rfl

theorem rd11_avg_add {β : Type*} [Fintype β] (p : β → ℝ) (hp : ∑ b, p b = 1) (a : β → ℝ)
    (e : ℝ) : ∑ b, p b * (a b + e) = ∑ b, p b * a b + e := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

theorem rd11_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (p : α → ℝ) (q : β → ℝ)
    (u : γ → ℝ) (x : α → β → γ → ℝ) :
    ∑ a, p a * ∑ b, q b * ∑ g, u g * x a b g = ∑ g, u g * ∑ a, p a * ∑ b, q b * x a b g := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => by ring

/-- The pointwise error of one Fourier term: `|Re(ω Z) − (Re ω f¹ − Im ω f²)| ≤ ‖ω‖(‖Z − Z'‖ + 2δ)`
when `f¹, f²` are `δ`-close to `Re Z'`, `Im Z'`. -/
theorem rd11_term_err (ω Z Z' : ℂ) {f₁ f₂ δ : ℝ} (h1 : |f₁ - Z'.re| ≤ δ) (h2 : |f₂ - Z'.im| ≤ δ) :
    |(ω * Z).re - (ω.re * f₁ - ω.im * f₂)| ≤ ‖ω‖ * (‖Z - Z'‖ + 2 * δ) := by
  have e : (ω * Z).re - (ω.re * f₁ - ω.im * f₂) =
      (ω * (Z - Z')).re + ω.re * (Z'.re - f₁) - ω.im * (Z'.im - f₂) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
  rw [e]
  have hr := Complex.abs_re_le_norm ω
  have hi := Complex.abs_im_le_norm ω
  have hm := Complex.abs_re_le_norm (ω * (Z - Z'))
  rw [norm_mul] at hm
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have a1 : |ω.re * (Z'.re - f₁)| ≤ ‖ω‖ * δ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hr h1 (abs_nonneg _) (norm_nonneg _)
  have a2 : |ω.im * (Z'.im - f₂)| ≤ ‖ω‖ * δ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hi h2 (abs_nonneg _) (norm_nonneg _)
  calc |(ω * (Z - Z')).re + ω.re * (Z'.re - f₁) - ω.im * (Z'.im - f₂)|
      ≤ |(ω * (Z - Z')).re| + |ω.re * (Z'.re - f₁)| + |ω.im * (Z'.im - f₂)| := by
        have k1 := abs_add_le (ω * (Z - Z')).re (ω.re * (Z'.re - f₁))
        have k2 := abs_sub ((ω * (Z - Z')).re + ω.re * (Z'.re - f₁)) (ω.im * (Z'.im - f₂))
        linarith
    _ ≤ ‖ω‖ * ‖Z - Z'‖ + ‖ω‖ * δ + ‖ω‖ * δ := add_le_add (add_le_add hm a1) a2
    _ = ‖ω‖ * (‖Z - Z'‖ + 2 * δ) := by ring

/-- **Error bookkeeping at fixed `η`** (`readout.md:131`, "Subtract one factor at a time and apply
Hölder, followed by conditional Jensen"): if the target is `M_T c_* U` times the hidden mixture of
`Re ∑_g ω_g Z_g`, the approximant's pieces are `δ`-close to `Re Z'_g`, `Im Z'_g`, and
`Z_g − Z'_g` is the draw/label average of `Δ_g` with joint second norm `≤ B_d`, then the live
second norm of the error is at most `c_* W_b (B_d + 2δ)`. -/
theorem rd11_err_combo (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d) {ξ : ℝ} (n : ℕ)
    (T : ℝ) {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) (rb bexp : ℕ)
    (hL : ∀ h, 0 ≤ 𝓜.hLaw ξ h) (hL1 : ∑ h, 𝓜.hLaw ξ h = 1) {N : ℕ}
    (ω : (Fin 6 → Fin N) → ℂ) {Wb : ℝ} (hω : ∑ g, ‖ω g‖ ≤ Wb)
    (f1 f2 : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Fn d)
    (Z Z' : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → Word d t → ℂ)
    {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hf1 : ∀ Hh h g w, |f1 Hh h g t w - (Z' Hh h g w).re| ≤ δ₁)
    (hf2 : ∀ Hh h g w, |f2 Hh h g t w - (Z' Hh h g w).im| ≤ δ₁)
    (Δ : (Fin 6 → Fin N) → (Σ _ : Word d t, rd11Fib 𝓜) → ℂ)
    (hZ : ∀ Hh h g w, Z Hh h g w - Z' Hh h g w =
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * Δ g ⟨w, (Hh, h, D, x)⟩)
    {Bd : ℝ} (hBd : 0 ≤ Bd) (hΔ : ∀ g, wNorm (rd11Mass 𝓜 hd ξ n T) 2 (fun ω => Δ g ω.1) ≤ Bd)
    (G : Word d t → ℝ)
    (hG : ∀ w, P.live w → G w = maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
      ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
        ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * (∑ g : Fin 6 → Fin N, ω g * Z Hh h g w).re) :
    Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
      (G w - rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2 t w) ^ 2) ≤ cstar d * Wb * (Bd + 2 * δ₁) := by
  have hcs : 0 < cstar d := va_cstar_pos hd
  have hπ0 : ∀ Hh : V × MoveType V d → Fin m, 0 ≤ ∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q) :=
    fun Hh => Finset.prod_nonneg fun q _ => Qd.post_nonneg _ _
  have hπ1 := rd11_sum_post (V := V) hd Qd
  set U : (Fin 6 → Fin N) → Word d t → ℝ := fun g w => maskV P n T t w *
    ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
      ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ‖Z Hh h g w - Z' Hh h g w‖ with hUdef
  have hU0 : ∀ g w, 0 ≤ U g w := fun g w => mul_nonneg (rd11_maskV_mem P n T t w).1
    (Finset.sum_nonneg fun Hh _ => mul_nonneg (hπ0 Hh)
      (Finset.sum_nonneg fun h _ => mul_nonneg (hL h) (norm_nonneg _)))
  -- pointwise bound on live histories
  have hpt : ∀ w, P.live w → |G w - rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2 t w| ≤
      ∑ g : Fin 6 → Fin N, cstar d * ‖ω g‖ * (U g w + 2 * δ₁) := by
    intro w hw
    have hmk := rd11_maskV_mem P n T t w
    have hU1 := dampU_antitone P hDp (rb := rb) (bexp := bexp) le_rfl le_rfl t w
    rw [hG w hw]
    unfold rd11Fapp
    set Hs : (V × MoveType V d → Fin m) → 𝓜.Hd → (Fin 6 → Fin N) → ℝ := fun Hh h g =>
      (ω g * Z Hh h g w).re - ((ω g).re * f1 Hh h g t w - (ω g).im * f2 Hh h g t w)
    have e1 : maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
        ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * (∑ g : Fin 6 → Fin N, ω g * Z Hh h g w).re -
        maskV P n T t w * P.dampU Dp rb bexp t w *
          (cstar d * ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
            ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N,
              ((ω g).re * f1 Hh h g t w - (ω g).im * f2 Hh h g t w)) =
        maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
          ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
            ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N, Hs Hh h g := by
      simp only [Hs, Complex.re_sum, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [e1, abs_mul]
    have hc0 : 0 ≤ maskV P n T t w * cstar d * P.dampU Dp rb bexp t w :=
      mul_nonneg (mul_nonneg hmk.1 hcs.le) hU1.1
    rw [abs_of_nonneg hc0]
    have hin : |∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N, Hs Hh h g| ≤
        ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N,
            ‖ω g‖ * (‖Z Hh h g w - Z' Hh h g w‖ + 2 * δ₁) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Hh _ => ?_)
      rw [abs_mul, abs_of_nonneg (hπ0 Hh)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun h _ => ?_)) (hπ0 Hh)
      rw [abs_mul, abs_of_nonneg (hL h)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun g _ => ?_)) (hL h)
      exact rd11_term_err _ _ _ (hf1 Hh h g w) (hf2 Hh h g w)
    rw [rd11_swap] at hin
    have hsw : ∀ g : Fin 6 → Fin N,
        ∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * (‖Z Hh h g w - Z' Hh h g w‖ + 2 * δ₁) =
        (∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
          ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ‖Z Hh h g w - Z' Hh h g w‖) + 2 * δ₁ := by
      intro g
      simp_rw [rd11_avg_add _ hL1, rd11_avg_add _ hπ1]
    simp only [hsw] at hin
    calc maskV P n T t w * cstar d * P.dampU Dp rb bexp t w *
          |∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
            ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ g : Fin 6 → Fin N, Hs Hh h g|
        ≤ cstar d * maskV P n T t w * ∑ g : Fin 6 → Fin N, ‖ω g‖ *
            ((∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
              ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ‖Z Hh h g w - Z' Hh h g w‖) + 2 * δ₁) := by
          have hcm : maskV P n T t w * cstar d * P.dampU Dp rb bexp t w ≤
              cstar d * maskV P n T t w := by
            nlinarith [mul_nonneg hmk.1 hcs.le, hU1.2.2]
          exact mul_le_mul hcm hin (abs_nonneg _) (mul_nonneg hcs.le hmk.1)
      _ = cstar d * ∑ g : Fin 6 → Fin N, ‖ω g‖ * (maskV P n T t w *
            (∑ Hh : V × MoveType V d → Fin m, (∏ q, Qd.post (q.2.2.2 : ℕ) (Hh q)) *
              ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ‖Z Hh h g w - Z' Hh h g w‖) +
              maskV P n T t w * (2 * δ₁)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ cstar d * ∑ g : Fin 6 → Fin N, ‖ω g‖ * (U g w + 2 * δ₁) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) hcs.le
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have : maskV P n T t w * (2 * δ₁) ≤ 2 * δ₁ := by nlinarith [hmk.2]
          simp only [hUdef]
          linarith
      _ = ∑ g : Fin 6 → Fin N, cstar d * ‖ω g‖ * (U g w + 2 * δ₁) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by ring
  -- the live second norm
  have hlm : ∀ w : Word d t, 0 ≤ liveMass (P.toTree hd) w := fun w => liveMass_nonneg _ w
  have hmono : Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
      (G w - rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2 t w) ^ 2) ≤
      Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
        (∑ g : Fin 6 → Fin N, cstar d * ‖ω g‖ * (U g w + 2 * δ₁)) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun w _ => ?_)
    by_cases hw : P.live w
    · refine mul_le_mul_of_nonneg_left ?_ (hlm w)
      have h1 := hpt w hw
      have h2 : 0 ≤ ∑ g : Fin 6 → Fin N, cstar d * ‖ω g‖ * (U g w + 2 * δ₁) :=
        Finset.sum_nonneg fun g _ => mul_nonneg (mul_nonneg hcs.le (norm_nonneg _))
          (by linarith [hU0 g w])
      exact sq_le_sq' (by linarith [neg_abs_le (G w - rd11Fapp 𝓜 ξ n T Dp rb bexp ω f1 f2 t w)])
        ((le_abs_self _).trans h1)
    · have h0 : liveMass (P.toTree hd) w = 0 := by
        unfold liveMass
        split_ifs with h1
        · exact absurd h1 hw
        · rfl
      rw [h0, zero_mul, zero_mul]
  refine hmono.trans ?_
  refine (sqrt_wsum_sum_le univ _ univ (fun g w => cstar d * ‖ω g‖ * (U g w + 2 * δ₁))
    (fun w _ => hlm w)).trans ?_
  have hg : ∀ g : Fin 6 → Fin N, Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
      (cstar d * ‖ω g‖ * (U g w + 2 * δ₁)) ^ 2) ≤ cstar d * ‖ω g‖ * (Bd + 2 * δ₁) := by
    intro g
    rw [sqrt_wsum_smul _ _ _ _ (fun w _ => hlm w),
      abs_of_nonneg (mul_nonneg hcs.le (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcs.le (norm_nonneg _))
    refine (sqrt_wsum_add_le _ _ _ _ (fun w _ => hlm w)).trans (add_le_add ?_ ?_)
    · -- Jensen
      have hJ := rd11_jensen 𝓜 hd n T hL hL1 (Δ g)
      refine le_trans (le_of_eq ?_) (hJ.trans (hΔ g))
      refine congrArg Real.sqrt ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hUdef, hZ]
    · have hc : (∑ w : Word d t, liveMass (P.toTree hd) w * (2 * δ₁) ^ 2) ≤ (2 * δ₁) ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (rd11_sum_liveMass_le hd P t)
      rw [Real.sqrt_le_left (by linarith)]
      exact hc
  calc ∑ g : Fin 6 → Fin N, Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
        (cstar d * ‖ω g‖ * (U g w + 2 * δ₁)) ^ 2)
      ≤ ∑ g : Fin 6 → Fin N, cstar d * ‖ω g‖ * (Bd + 2 * δ₁) := Finset.sum_le_sum fun g _ => hg g
    _ = cstar d * (∑ g, ‖ω g‖) * (Bd + 2 * δ₁) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ cstar d * Wb * (Bd + 2 * δ₁) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω hcs.le) (by linarith)

end Assembly

/-! ## I. The core at fixed `η` -/

/-- The three telescoping terms of `rd11_holder` are at most `(1 + X) K₀`. -/
theorem rd11_bnd_le {X a sQ A1 A2 A3 e3 : ℝ} (hX : 0 ≤ X) (ha : 2 ≤ a) (hsQ : 0 ≤ sQ)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (he3 : 0 ≤ e3) :
    A1 * (sQ * X ^ (1 / (2 * a))) + A2 * (sQ * X ^ (1 / (2 * a))) +
        A3 * ((sQ * X ^ (1 / (2 * a))) * (e3 * X) ^ (1 / (2 * a))) ≤
      (1 + X) * (sQ * (A1 + A2 + A3 * e3 ^ (1 / (2 * a)))) := by
  have hθ0 : 0 ≤ 1 / (2 * a) := by positivity
  have hθ1 : 1 / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : X ^ (1 / (2 * a)) ≤ 1 + X := rd11_rpow_le_one_add hX hθ0 hθ1
  have h2 : X ^ (1 / (2 * a)) * X ^ (1 / (2 * a)) ≤ 1 + X := by
    rw [← Real.rpow_add' hX (by positivity)]
    exact rd11_rpow_le_one_add hX (by positivity) (by
      rw [← add_div, div_le_one (by linarith)]; linarith)
  have he : (e3 * X) ^ (1 / (2 * a)) = e3 ^ (1 / (2 * a)) * X ^ (1 / (2 * a)) :=
    Real.mul_rpow he3 hX
  rw [he]
  have hX0 : 0 ≤ X ^ (1 / (2 * a)) := Real.rpow_nonneg hX _
  have he0 : 0 ≤ e3 ^ (1 / (2 * a)) := Real.rpow_nonneg he3 _
  have k1 : A1 * (sQ * X ^ (1 / (2 * a))) ≤ A1 * (sQ * (1 + X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsQ) hA1
  have k2 : A2 * (sQ * X ^ (1 / (2 * a))) ≤ A2 * (sQ * (1 + X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsQ) hA2
  have k3 : A3 * ((sQ * X ^ (1 / (2 * a))) * (e3 ^ (1 / (2 * a)) * X ^ (1 / (2 * a)))) ≤
      A3 * (sQ * e3 ^ (1 / (2 * a)) * (1 + X)) := by
    refine mul_le_mul_of_nonneg_left ?_ hA3
    calc sQ * X ^ (1 / (2 * a)) * (e3 ^ (1 / (2 * a)) * X ^ (1 / (2 * a)))
        = sQ * e3 ^ (1 / (2 * a)) * (X ^ (1 / (2 * a)) * X ^ (1 / (2 * a))) := by ring
      _ ≤ sQ * e3 ^ (1 / (2 * a)) * (1 + X) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hsQ he0)
  calc _ ≤ A1 * (sQ * (1 + X)) + A2 * (sQ * (1 + X)) +
        A3 * (sQ * e3 ^ (1 / (2 * a)) * (1 + X)) := add_le_add (add_le_add k1 k2) k3
    _ = _ := by ring

section Core

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The draw average of the clipped product with the truncated request factor, expanded over the
draws and the labels. -/
theorem rd11_pathAvg_trunc (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)
    (A A' : PathFn V d (readTable P H κ c B Qlen r₁).k ℂ) (η : 𝓜.ΦHid)
    (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (M : ℕ) (w : Word d t) :
    pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D => A t' w' D * A' t' w' D *
      ((𝓜.scaleQ : ℂ) * ∑ x : Fin t' → (readLabKernel P H κ c B Qlen r₁).Lab,
        ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t' w' j).2 (w' j) (D j)
          (x j) : ℝ) : ℂ) *
        (if labHitCount P (𝓜.hitQ η Hh h) t' w' D x ≤ M then
          inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t' w' D x 𝓜.uQ) else 0))) t w =
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) *
          (A t w D * A' t w D * (if labHitCount P (𝓜.hitQ η Hh h) t w D x ≤ M then
            (𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t w D x 𝓜.uQ)
            else 0)) := by
  unfold pathAvg
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Complex.real_smul]
  congr 1
  beta_reduce
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- `Re` of the draw average of `A A' (−i G)` is `Im` of the draw average of `A A' G`. -/
theorem rd11_pathAvg_negI (X : PathFn V d (readTable P H κ c B Qlen r₁).k ℂ)
    (A A' : PathFn V d (readTable P H κ c B Qlen r₁).k ℂ) (w : Word d t) :
    (pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D => A t' w' D * A' t' w' D *
      (-Complex.I * X t' w' D)) t w).re =
      (pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D => A t' w' D * A' t' w' D *
        X t' w' D) t w).im := by
  have e : pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D => A t' w' D * A' t' w' D *
      (-Complex.I * X t' w' D)) t w = -Complex.I *
      pathAvg P (readTable P H κ c B Qlen r₁) (fun t' w' D => A t' w' D * A' t' w' D *
        X t' w' D) t w := by
    unfold pathAvg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [mul_smul_comm]
    congr 1
    ring
  rw [e]
  simp [Complex.mul_re]

end Core

section Core2

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

open Classical in
/-- **RD11 at a fixed hidden datum `η` of Φ** (`readout.md:116–133`): an approximant of table
gauge `√(⌊(n+1)T⌋+1) · c_* · 2 W_b · C_c s_Q 2^{M+1} e^{b+b'}` whose live second-norm error
against the `η`-integrand of `Re [u^α z^k v^β]Φ^let` is at most `c_* W_b ((1 + X(η)) K₀ + 2δ)`,
where `X(η)` is the table moment of `2^{2a N}` and `K₀` collects the clipping and truncation
errors. -/
theorem rd11_core (HT : rd11Transport) (HR : rd11RevLab) (HW : rd11ClipW) {Cc : ℝ}
    (HM : rd11ClipMixAt Cc) (hCc : 0 ≤ Cc) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (hd : 2 ≤ d)
    {K : RDConst} (hK : K.Ok) {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (hξ : 0 < ξ ∧ ξ < 1)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hB : 2 * (d + 2) ≤ B) (hR : rb + 2 ≤ r₁) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) (hT : 0 ≤ T)
    {p₀ p₁ a t₀ : ℝ} (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀u : t₀ ≤ K.ru B) {AS0 AD0 : ℝ} (hAS0 : 0 ≤ AS0) (hAD0 : 0 ≤ AD0)
    (hS : ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
        AS0)
    (hDm : ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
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
      ∏ i, ‖rd11r t₀ (K.rz B) (K.rvv B) (K.re B) i‖⁻¹ ^ (rd11Mu α k β j i) ≤ Wb)
    (η : 𝓜.ΦHid) :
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
      (by linarith : (0 : ℝ) < p₀) (hS η (gridPt r g) (hy g).1)
    have hAD := rd11_momentD HT 𝓜 hd hH hξ hκ hc hB η (gridPt r g) (hy g).2
      (by linarith : (0 : ℝ) < 2 * a) (hDm η (gridPt r g) (hy g).1)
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

end Core2

/-! ## J. Constant bookkeeping (`e^{O(L)}` gauges, `e^{-DL}` errors) -/

/-- The Fourier weight of a retained coefficient is `e^{O(L)}` (`readout.md:116`, "only
`t₀^{-|k|} = e^{O(L)}` … do"; V3 §3.6). -/
theorem rd11_weight_bound {t₀ rz rv re : ℝ} (h0 : 0 < t₀) (h3 : 0 < rz) (h4 : 0 < rv)
    (h5 : 0 < re) {Cd Cz Cv Ccap L : ℝ} (hL : 1 ≤ L)
    (α : ℕ × ℕ × ℕ) (k β : ℕ) (hα : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * L)
    (hk : (k : ℝ) ≤ Cz * L + 1) (hβ : (β : ℝ) ≤ Cv * L + 1) (cap : ℕ)
    (hcap : (cap : ℝ) ≤ Ccap * L + 1) :
    ∑ j ∈ range (cap + 1), ∏ i, ‖rd11r t₀ rz rv re i‖⁻¹ ^ (rd11Mu α k β j i) ≤
      Real.exp (((-Real.log (min (min t₀ rz) (min rv (min re 1)))) *
        (Cd + Cz + Cv + Ccap + 3) + Ccap + 2) * L) := by
  set ϱ := min (min t₀ rz) (min rv (min re 1)) with hϱ
  have hϱ0 : 0 < ϱ := lt_min (lt_min h0 h3) (lt_min h4 (lt_min h5 one_pos))
  have hϱ1 : ϱ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set lam := -Real.log ϱ with hlamdef
  have hlam : 0 ≤ lam := neg_nonneg.2 (Real.log_nonpos hϱ0.le hϱ1)
  have hinv : ϱ⁻¹ = Real.exp lam := by rw [hlamdef, Real.exp_neg, Real.exp_log hϱ0]
  have hone : 1 ≤ ϱ⁻¹ := (one_le_inv₀ hϱ0).2 hϱ1
  have hri : ∀ i, ‖rd11r t₀ rz rv re i‖⁻¹ ≤ ϱ⁻¹ := by
    intro i
    have hpos : 0 < ‖rd11r t₀ rz rv re i‖ := norm_pos_iff.2 (rd11_r_ne h0 h3 h4 h5 i)
    refine inv_anti₀ hϱ0 ?_
    rw [rd11r, Complex.norm_real, Real.norm_eq_abs]
    have a1 : ϱ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : ϱ ≤ rz := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : ϱ ≤ rv := (min_le_right _ _).trans (min_le_left _ _)
    have a4 : ϱ ≤ re := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    fin_cases i <;> simp [abs_of_pos h0, abs_of_pos h3, abs_of_pos h4, abs_of_pos h5] <;>
      assumption
  set nn : ℕ := α.1 + α.2.1 + α.2.2 + k + β + cap with hnn
  have hterm : ∀ j ∈ range (cap + 1),
      ∏ i, ‖rd11r t₀ rz rv re i‖⁻¹ ^ (rd11Mu α k β j i) ≤ ϱ⁻¹ ^ nn := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hsum : ∑ i, rd11Mu α k β j i = α.1 + α.2.1 + α.2.2 + k + β + j := by
      rw [Fin.sum_univ_six]
      simp [rd11Mu, retExp]
    calc ∏ i, ‖rd11r t₀ rz rv re i‖⁻¹ ^ (rd11Mu α k β j i)
        ≤ ∏ i, ϱ⁻¹ ^ (rd11Mu α k β j i) :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
            (fun i _ => pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (hri i) _)
      _ = ϱ⁻¹ ^ (∑ i, rd11Mu α k β j i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ϱ⁻¹ ^ nn := pow_le_pow_right₀ hone (by rw [hsum]; omega)
  have hn : (nn : ℝ) ≤ (Cd + Cz + Cv + Ccap + 3) * L := by
    have : (nn : ℝ) = ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) + k + β + cap := by
      rw [hnn]; push_cast; ring
    rw [this]
    nlinarith
  calc ∑ j ∈ range (cap + 1), ∏ i, ‖rd11r t₀ rz rv re i‖⁻¹ ^ (rd11Mu α k β j i)
      ≤ ∑ _j ∈ range (cap + 1), ϱ⁻¹ ^ nn := Finset.sum_le_sum hterm
    _ = ((cap : ℝ) + 1) * Real.exp (lam * nn) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hinv, ← Real.exp_nat_mul]
        push_cast; ring_nf
    _ ≤ Real.exp ((Ccap + 2) * L) * Real.exp (lam * ((Cd + Cz + Cv + Ccap + 3) * L)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hlam))
          (Real.exp_pos _).le (Real.exp_pos _).le
        have := Real.add_one_le_exp ((Ccap + 2) * L)
        nlinarith
    _ = Real.exp ((lam * (Cd + Cz + Cv + Ccap + 3) + Ccap + 2) * L) := by
        rw [← Real.exp_add]; ring_nf

theorem rd11_cstar_le_two {d : ℕ} (hd : 2 ≤ d) : cstar d ≤ 2 := by
  unfold cstar
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hq : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have h34 : (3 : ℝ) / 4 ≤ 1 - ((d : ℝ) ^ 2)⁻¹ := by linarith
  calc (1 - ((d : ℝ) ^ 2)⁻¹)⁻¹ ≤ ((3 : ℝ) / 4)⁻¹ := inv_anti₀ (by norm_num) h34
    _ ≤ 2 := by norm_num

/-- The gauge of `rd11_core` is `e^{C₁ L}`. -/
theorem rd11_gauge_le {d : ℕ} (hd : 2 ≤ d) {n : ℕ} {s T CT L CW Cc sQ CQs C₃ Cb Cb' : ℝ} {M : ℕ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hLdef : L = scaleL n s) (hT1 : T ≤ CT * L)
    (hCT : 0 ≤ CT) (hCc : 0 ≤ Cc) (hsQ0 : 0 ≤ sQ) (hsQ : sQ ≤ Real.exp (CQs * L))
    (hM : (M : ℝ) ≤ C₃ * L + 1) :
    Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 *
        (|cstar d| * (2 * Real.exp (CW * L) * (Cc * (‖(sQ : ℂ)‖ * 2 ^ (M + 1)) *
          Real.exp (Cb * L + Cb' * L)))) ≤
      Real.exp ((5 + CT + CW + Cc + CQs + C₃ + Cb + Cb') * L) := by
  have hL1 : 1 ≤ L := hLdef ▸ CritFPTAS.AH.one_le_scaleL hs0 hs1
  have hL0 : 0 ≤ L := by linarith
  have hexpL : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  -- the mask
  have f1 : Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) ≤ Real.exp ((1 + CT) * L) := by
    have hfl : (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) ≤ (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) := by
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left (hLdef ▸ hT1) (by positivity))
    refine (Real.sqrt_le_sqrt (show (⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1 ≤
      (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) + 1 by linarith)).trans ?_
    have := sqrt_maskStates_le hCT n hs0 hs1
    rw [gaugeExp] at this
    rw [hLdef]
    exact this
  -- `c_* ≤ 2`
  have f2 : |cstar d| ≤ Real.exp L := by
    have hcs := va_cstar_pos hd
    rw [abs_of_pos hcs]
    have hle := rd11_cstar_le_two hd
    linarith
  have f3 : 2 * Real.exp (CW * L) ≤ Real.exp ((CW + 1) * L) := by
    rw [show (CW + 1) * L = CW * L + L by ring, Real.exp_add]
    nlinarith [Real.exp_pos (CW * L)]
  have f4 : Cc ≤ Real.exp (Cc * L) := by
    have := Real.add_one_le_exp (Cc * L)
    nlinarith
  have f5 : ‖(sQ : ℂ)‖ ≤ Real.exp (CQs * L) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsQ0]; exact hsQ
  have f6 : (2 : ℝ) ^ (M + 1) ≤ Real.exp ((C₃ + 2) * L) := by
    have h2 : (2 : ℝ) ^ (M + 1) = Real.exp (((M : ℝ) + 1) * Real.log 2) := by
      rw [show ((M : ℝ) + 1) * Real.log 2 = ((M + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have f7 : Real.exp (Cb * L + Cb' * L) = Real.exp ((Cb + Cb') * L) := by ring_nf
  have hEF := mul_le_mul f5 f6 (by positivity) (Real.exp_pos _).le
  have hD := mul_le_mul f4 hEF (by positivity) (Real.exp_pos _).le
  have hG := mul_le_mul hD (le_of_eq f7) (Real.exp_pos _).le (by positivity)
  have hC := mul_le_mul f3 hG (by positivity) (Real.exp_pos _).le
  have hB := mul_le_mul f2 hC (by positivity) (Real.exp_pos _).le
  have hA := mul_le_mul (mul_le_mul_of_nonneg_right f1 zero_le_one) hB (by positivity)
    (by positivity)
  refine hA.trans (le_of_eq ?_)
  simp only [mul_one, ← Real.exp_add]
  ring_nf

theorem rd11_mul_le_abs {x q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : x * q ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; nlinarith
  · nlinarith [abs_nonneg x]

/-- The clipping and truncation errors `K₀` are `≤ 3 e^{(C_{Qs} − E₁) L}` for the choices
`b = E p₁/(p₀ − p₁) L`, `b' = E L`, `M ≥ 2 E L`, `E = |C_S| + |C_D| + E₁`. -/
theorem rd11_K0_le {L CS CD E₁ p₀ p₁ a sQ CQs : ℝ} {M : ℕ} (hL : 1 ≤ L) (hp₁ : 2 < p₁)
    (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hM : 2 * (|CS| + |CD| + E₁) * L ≤ M)
    (hsQ : sQ ≤ Real.exp (CQs * L)) :
    sQ * (Real.exp (-((|CS| + |CD| + E₁) * p₁ / (p₀ - p₁) * L) * (p₀ - p₁) / p₁) *
          (Real.exp (CS * L) ^ (1 / p₀)) ^ (p₀ / p₁) * Real.exp (CD * L) ^ (1 / (2 * a)) +
        Real.exp (CS * L) ^ (1 / p₀) *
          (Real.exp (-((|CS| + |CD| + E₁) * L)) * (Real.exp (CD * L) ^ (1 / (2 * a))) ^ 2) +
        Real.exp (CS * L) ^ (1 / p₀) * Real.exp (CD * L) ^ (1 / (2 * a)) *
          Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a))) ≤
      3 * Real.exp ((CQs - E₁) * L) := by
  have hL0 : 0 ≤ L := by linarith
  have hp₁0 : 0 < p₁ := by linarith
  have hp₀0 : 0 < p₀ := by linarith
  have ha0 : 0 < a := by linarith
  have hpp : 0 < p₀ - p₁ := by linarith
  set E := |CS| + |CD| + E₁ with hE
  -- the three exponents
  have bS1 : CS * L * (1 / p₀) * (p₀ / p₁) ≤ |CS| * L := by
    have : CS * L * (1 / p₀) * (p₀ / p₁) = CS * (1 / p₁) * L := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (rd11_mul_le_abs (by positivity)
      (by rw [div_le_one hp₁0]; linarith)) hL0
  have bS0 : CS * L * (1 / p₀) ≤ |CS| * L := by
    have : CS * L * (1 / p₀) = CS * (1 / p₀) * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (rd11_mul_le_abs (by positivity)
      (by rw [div_le_one hp₀0]; linarith)) hL0
  have bD1 : CD * L * (1 / (2 * a)) ≤ |CD| * L := by
    have : CD * L * (1 / (2 * a)) = CD * (1 / (2 * a)) * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (rd11_mul_le_abs (by positivity)
      (by rw [div_le_one (by linarith)]; linarith)) hL0
  have bD2 : 2 * (CD * L * (1 / (2 * a))) ≤ |CD| * L := by
    have : 2 * (CD * L * (1 / (2 * a))) = CD * (1 / a) * L := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (rd11_mul_le_abs (by positivity)
      (by rw [div_le_one ha0]; linarith)) hL0
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hb1 : -(E * p₁ / (p₀ - p₁) * L) * (p₀ - p₁) / p₁ = -(E * L) := by
    field_simp
  have t1 : Real.exp (-(E * p₁ / (p₀ - p₁) * L) * (p₀ - p₁) / p₁) *
      (Real.exp (CS * L) ^ (1 / p₀)) ^ (p₀ / p₁) * Real.exp (CD * L) ^ (1 / (2 * a)) ≤
      Real.exp (-E₁ * L) := by
    rw [hb1, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hE]; nlinarith
  have t2 : Real.exp (CS * L) ^ (1 / p₀) *
      (Real.exp (-(E * L)) * (Real.exp (CD * L) ^ (1 / (2 * a))) ^ 2) ≤ Real.exp (-E₁ * L) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    rw [hE]; nlinarith
  have t3 : Real.exp (CS * L) ^ (1 / p₀) * Real.exp (CD * L) ^ (1 / (2 * a)) *
      Real.exp (-(2 * a * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * a)) ≤ Real.exp (-E₁ * L) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e3 : -(2 * a * Real.log 2 * ((M : ℝ) + 1)) * (1 / (2 * a)) =
        -(Real.log 2 * ((M : ℝ) + 1)) := by field_simp
    rw [e3]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have : E * L ≤ Real.log 2 * ((M : ℝ) + 1) := by nlinarith
    have h' : (|CS| + |CD| + E₁) * L ≤ Real.log 2 * ((M : ℝ) + 1) := hE ▸ this
    nlinarith
  calc sQ * (_ + _ + _) ≤ Real.exp (CQs * L) * (Real.exp (-E₁ * L) + Real.exp (-E₁ * L) +
        Real.exp (-E₁ * L)) := by
        refine mul_le_mul hsQ (add_le_add (add_le_add t1 t2) t3) (by positivity)
          (Real.exp_pos _).le
    _ = 3 * Real.exp ((CQs - E₁) * L) := by
        rw [show (CQs - E₁) * L = CQs * L + -E₁ * L by ring, Real.exp_add]; ring

/-- The final error arithmetic: `c_* W_b ((1 + ∫X) K₀ + 2δ₁) + e^{-DL}/4 ≤ e^{-DL}`. -/
theorem rd11_final_arith {L D CW CQs CQm E₁ cs K₀ IX δ₁ : ℝ} (hL : 1 ≤ L)
    (hE₁ : E₁ = CW + CQs + |CQm| + |D| + 4) (hcs0 : 0 ≤ cs) (hcs : cs ≤ 2) (hK0 : 0 ≤ K₀)
    (hK : K₀ ≤ 3 * Real.exp ((CQs - E₁) * L)) (hIX : IX ≤ Real.exp (CQm * L))
    (hδ₁ : δ₁ = Real.exp (-D * L) / (16 * Real.exp (CW * L))) :
    cs * Real.exp (CW * L) * ((1 + IX) * K₀ + 2 * δ₁) + Real.exp (-D * L) / 4 ≤
      Real.exp (-D * L) := by
  have hL0 : 0 ≤ L := by linarith
  have e1 : Real.exp 1 > 2.7 := by have := Real.exp_one_gt_d9; linarith
  have e4 : (48 : ℝ) ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) e1.le 4
    norm_num at this
    linarith
  have hW := Real.exp_pos (CW * L)
  have hQ1 : 1 + IX ≤ 2 * Real.exp (|CQm| * L) := by
    have a1 : Real.exp (CQm * L) ≤ Real.exp (|CQm| * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
    have a2 : 1 ≤ Real.exp (|CQm| * L) := Real.one_le_exp (by positivity)
    linarith
  have hmain : cs * Real.exp (CW * L) * ((1 + IX) * K₀) ≤ Real.exp (-D * L) / 4 := by
    have b1 : (1 + IX) * K₀ ≤ 2 * Real.exp (|CQm| * L) * (3 * Real.exp ((CQs - E₁) * L)) :=
      (mul_le_mul_of_nonneg_right hQ1 hK0).trans
        (mul_le_mul_of_nonneg_left hK (by positivity))
    have b2 : cs * Real.exp (CW * L) * ((1 + IX) * K₀) ≤
        2 * Real.exp (CW * L) * (2 * Real.exp (|CQm| * L) * (3 * Real.exp ((CQs - E₁) * L))) := by
      by_cases hsg : 0 ≤ (1 + IX) * K₀
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hcs hW.le) b1 hsg (by positivity)
      · rw [not_le] at hsg
        have : cs * Real.exp (CW * L) * ((1 + IX) * K₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hsg.le
        exact this.trans (by positivity)
    refine b2.trans ?_
    have e5 : 2 * Real.exp (CW * L) * (2 * Real.exp (|CQm| * L) * (3 * Real.exp ((CQs - E₁) * L))) =
        12 * (Real.exp (-|D| * L) * Real.exp (-4 * L)) := by
      rw [← Real.exp_add, hE₁]
      have : ∀ x y z : ℝ, 2 * Real.exp x * (2 * Real.exp y * (3 * Real.exp z)) =
          12 * Real.exp (x + y + z) := by
        intro x y z; rw [Real.exp_add, Real.exp_add]; ring
      rw [this]; congr 2; ring
    rw [e5]
    have f1 : Real.exp (-|D| * L) ≤ Real.exp (-D * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) hL0)
    have f2 : Real.exp (-4 * L) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have f3 : Real.exp (-4) ≤ 1 / 48 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]; norm_num; linarith
    have hDp := Real.exp_pos (-D * L)
    calc 12 * (Real.exp (-|D| * L) * Real.exp (-4 * L)) ≤ 12 * (Real.exp (-D * L) * (1 / 48)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul f1 (f2.trans f3) (Real.exp_pos _).le hDp.le)
            (by norm_num)
      _ ≤ Real.exp (-D * L) / 4 := by nlinarith
  have hδ : cs * Real.exp (CW * L) * (2 * δ₁) ≤ Real.exp (-D * L) / 4 := by
    rw [hδ₁]
    have hDp := Real.exp_pos (-D * L)
    have : cs * Real.exp (CW * L) * (2 * (Real.exp (-D * L) / (16 * Real.exp (CW * L)))) =
        cs * Real.exp (-D * L) / 8 := by field_simp; ring
    rw [this]
    nlinarith
  have := add_le_add hmain hδ
  nlinarith [Real.exp_pos (-D * L)]

open Classical in
theorem rd11_combine
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    (H_rd_transport : ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hξ : 0 < ξ ∧ ξ < 1) (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (_hB : 2 * (d + 2) ≤ B)
      (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
      (_hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits),
      𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
        𝓜.bareRev ξ n T F)
    (H_clip_wsum : ∀ {Ω : Type} [Fintype Ω] (m : Ω → ℝ) (_hm : ∀ ω, 0 ≤ m ω) {p p' : ℝ}
      (_hp : 1 ≤ p) (_hpp' : p < p') (Y : Ω → ℂ) (b : ℝ),
      wNorm m p (fun ω => clip b (Y ω) - Y ω) ≤
        Real.exp (-b * (p' - p) / p) * wNorm m p' Y ^ (p' / p))
    (H_clip_mix : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ)
      (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) {p₀ p₁ aH t₀ : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (haH : 2 ≤ aH) (hpa : 1 / p₁ + 2 / aH ≤ 1 / 2)
    (ht₀ : 0 < t₀) (_ht₀1 : t₀ ≤ 1) (rb bexp : ℕ) (ε ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) (hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁) (ht₀u : t₀ ≤ K.ru B)
    (CS CD CQm CT Cd Cz Cv D : ℝ) (hCT : 0 ≤ CT) (hCd : 0 ≤ Cd) (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hCH : Cz + Cv + Cd + 1 ≤ CH) (hcap : ((K.Caux : ℝ) + 1) * (CH + 1) ≤ Ccap) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℚ) (n t : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 →
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → T ≤ CT * scaleL n s →
      ∀ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
        RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            Real.exp (CS * scaleL n s)) →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
            ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.exp (CD * scaleL n s)) →
        (Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
          ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
            Real.exp (CQm * scaleL n s)) →
        (∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ)
          (k β : ℕ), k ≤ cutL CH n s →
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
            ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
              ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
              ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
                ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
                  coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)) →
        ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          k ≤ cutL Cz n s → β ≤ cutL Cv n s →
          ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w => f tt w -
              levFn t (fun w => (𝓜.phiLet w α k β).re) tt w) t ≤
              Real.exp (-D * scaleL n s) ^ 2 := by
  obtain ⟨Cc, hCc0, hCm⟩ := H_clip_mix
  obtain ⟨hξ0, hξ1, hκ, hc, hB2, hCH0, -, -, hr₁⟩ := hadm
  have hK' := hK
  obtain ⟨-, -, -, -, -, -, hrad, hCQs0, -, -, -, -, -⟩ := hK'
  obtain ⟨-, hrz, -, hrv, hre⟩ := hrad B
  -- the constants, fixed before the instance
  set CQs : ℝ := K.CQs B Ccap with hCQsdef
  set lam : ℝ := -Real.log (min (min t₀ (K.rz B)) (min (K.rvv B) (min (K.re B) 1))) with hlamdef
  set CW : ℝ := lam * (Cd + Cz + Cv + Ccap + 3) + Ccap + 2 with hCWdef
  set E₁ : ℝ := CW + CQs + |CQm| + |D| + 4 with hE₁def
  set Et : ℝ := |CS| + |CD| + E₁ with hEtdef
  set Cb : ℝ := Et * p₁ / (p₀ - p₁) with hCbdef
  set C₃ : ℝ := 2 * Et with hC₃def
  have hϱ0 : 0 < min (min t₀ (K.rz B)) (min (K.rvv B) (min (K.re B) 1)) :=
    lt_min (lt_min ht₀ hrz) (lt_min hrv (lt_min hre one_pos))
  have hlam0 : 0 ≤ lam := neg_nonneg.2 (Real.log_nonpos hϱ0.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCaux : (0 : ℝ) ≤ K.Caux := Nat.cast_nonneg _
  have hCcap0 : 0 ≤ Ccap := by nlinarith
  have hCW0 : 0 ≤ CW := by positivity
  have hCQs : 0 ≤ CQs := hCQs0 B Ccap
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hEt0 : 0 ≤ Et := by positivity
  have hCb0 : 0 ≤ Cb := div_nonneg (mul_nonneg hEt0 (by linarith)) (by linarith)
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨5 + CT + CW + Cc + CQs + C₃ + Cb + Et, by positivity, ?_⟩
  intro V _ _ m P Qd R Dp n t s T hs0 hs1 hn hDS hT0 hT1 𝓜 hH hS hDm hQ hRD5 α k β hα hk hβ
  set L : ℝ := scaleL n s with hLdef
  have hL1 : 1 ≤ L := CritFPTAS.AH.one_le_scaleL hs0 hs1
  have hL0 : 0 ≤ L := by linarith
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 := fun v => by
    have := P.sdl_sandwich_bounds hDS v; constructor <;> linarith [this.1, this.2]
  have hR : rb + 2 ≤ r₁ := by omega
  -- the retained degrees are kept by the readout (`|α|, k, β ≤ H`)
  have hcut : ∀ {C : ℝ}, C ≤ CH → cutL C n s ≤ cutL CH n s := fun h =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_right h hL0)
  have hkH : k ≤ cutL CH n s := hk.trans (hcut (by linarith))
  have hβH : β ≤ cutL CH n s := hβ.trans (hcut (by linarith))
  have hαH : α.1 + α.2.1 + α.2.2 ≤ cutL CH n s := by
    have h1 : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ CH * L :=
      hα.trans (mul_le_mul_of_nonneg_right (by linarith) hL0)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hceil : ∀ {C : ℝ}, 0 ≤ C → ((cutL C n s : ℕ) : ℝ) ≤ C * L + 1 := fun hC =>
    (Nat.ceil_lt_add_one (mul_nonneg hC hL0)).le
  -- the Fourier weight
  have hWb := rd11_weight_bound ht₀ hrz hrv hre hL1 α k β hα
    ((Nat.cast_le.2 hk).trans (hceil hCz)) ((Nat.cast_le.2 hβ).trans (hceil hCv)) (cutL Ccap n s)
    (hceil hCcap0)
  -- the clipping levels, the hit cutoff and the mixture accuracies
  set M : ℕ := cutL C₃ n s with hMdef
  set δ₁ : ℝ := Real.exp (-D * L) / (16 * Real.exp (CW * L)) with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  have hcore := fun η => rd11_core H_rd_transport H_revLab_law H_clip_wsum hCm hCc0 𝓜 hd hK hH
    ⟨hξ0, hξ1⟩ hκ hc hB2 hR hDp hT0 hp₁ hp₀ haH hpa ht₀ ht₀u (Real.exp_pos _).le
    (Real.exp_pos _).le hS hDm α k β (fun w hw ρ η => hRD5 w hw ρ η α k β hkH) (Cb * L) (Et * L)
    δ₁ M hδ₁ hWb η
  -- the convex set of level values of the gauge ball
  set Ntot : ℝ := Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 *
    (|cstar d| * (2 * Real.exp (CW * L) * (Cc * (‖(𝓜.scaleQ : ℂ)‖ * 2 ^ (M + 1)) *
      Real.exp (Cb * L + Et * L)))) with hNtotdef
  set Sset : Set (Word d t → ℝ) := {x | ∃ f : Fn d,
    InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) Ntot f ∧
      ∀ w, f t w = x w} with hSsetdef
  have hconv : Convex ℝ Sset := by
    rintro x ⟨f, hf, hfx⟩ y ⟨f', hf', hfy⟩ a b ha hb hab
    refine ⟨fun t w => a * f t w + b * f' t w, ?_, fun w => ?_⟩
    · refine ((hf.smul a).add (hf'.smul b)).mono ?_
      rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfx, hfy]
  -- the integrand and its integrability (RD4 (a))
  set c₀ : Word d t → ℝ := fun w => maskV P n T t w * cstar d * P.dampU (fun v => (Dp v : ℝ)) rb bexp t w
    with hc₀def
  set Gf : 𝓜.ΦHid → Word d t → ℝ := fun η w => if P.live w then (∑ ρ : Fin t → Fin m,
      (postW Qd w ρ : ℂ) * ((c₀ w : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))).re else 0
    with hGfdef
  have hint : ∀ w : Word d t, P.live w → ∀ ρ : Fin t → Fin m,
      Integrable (fun η => coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))
        𝓜.μΦ := fun w hw ρ => (hH.phidef w hw ρ α k β hαH hkH hβH).1
  have hintC : ∀ w : Word d t, P.live w → Integrable (fun η => ∑ ρ : Fin t → Fin m,
      (postW Qd w ρ : ℂ) * ((c₀ w : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))) 𝓜.μΦ :=
    fun w hw => integrable_finsetSum _ fun ρ _ => ((hint w hw ρ).const_mul _).const_mul _
  have hGint : ∀ w, Integrable (fun η => Gf η w) 𝓜.μΦ := by
    intro w
    by_cases hw : P.live w
    · simp only [hGfdef, if_pos hw]
      exact (hintC w hw).re
    · simp only [hGfdef, if_neg hw]
      exact integrable_zero _ _ _
  -- the error majorant
  set X : 𝓜.ΦHid → ℝ := fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
    Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) with hXdef
  set K₀ : ℝ := 𝓜.scaleQ * (Real.exp (-(Cb * L) * (p₀ - p₁) / p₁) *
      (Real.exp (CS * L) ^ (1 / p₀)) ^ (p₀ / p₁) * Real.exp (CD * L) ^ (1 / (2 * aH)) +
    Real.exp (CS * L) ^ (1 / p₀) * (Real.exp (-(Et * L)) *
      (Real.exp (CD * L) ^ (1 / (2 * aH))) ^ 2) +
    Real.exp (CS * L) ^ (1 / p₀) * Real.exp (CD * L) ^ (1 / (2 * aH)) *
      Real.exp (-(2 * aH * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * aH))) with hK₀def
  set ef : 𝓜.ΦHid → ℝ := fun η => cstar d * Real.exp (CW * L) * ((1 + X η) * K₀ + 2 * δ₁)
    with hefdef
  have hXi : Integrable X 𝓜.μΦ := hQ.1
  have i0 : Integrable (fun η => 1 + X η) 𝓜.μΦ := (integrable_const 1).add hXi
  have i1 : Integrable (fun η => (1 + X η) * K₀) 𝓜.μΦ := i0.mul_const K₀
  have i2 : Integrable (fun η => (1 + X η) * K₀ + 2 * δ₁) 𝓜.μΦ :=
    i1.add (integrable_const (2 * δ₁))
  have hefi : Integrable ef 𝓜.μΦ := i2.const_mul (cstar d * Real.exp (CW * L))
  have hefint : ∫ η, ef η ∂𝓜.μΦ =
      cstar d * Real.exp (CW * L) * ((1 + ∫ η, X η ∂𝓜.μΦ) * K₀ + 2 * δ₁) := by
    simp only [hefdef]
    rw [integral_const_mul, integral_add i1 (integrable_const _), integral_mul_const,
      integral_add (integrable_const 1) hXi, integral_const, integral_const]
    simp
  -- the per-`η` approximation
  have happ : ∀ η, ∃ x ∈ Sset, Real.sqrt (∑ w, liveMass (P.toTree hd) w * (Gf η w - x w) ^ 2) ≤
      ef η := by
    intro η
    obtain ⟨f, hf, herr⟩ := hcore η
    exact ⟨fun w => f t w, ⟨f, hf, fun w => rfl⟩, herr⟩
  have hδ₂ : 0 < Real.exp (-D * L) / 4 := by positivity
  obtain ⟨x, ⟨f, hf, hfx⟩, hx⟩ := rd11_mixL2 𝓜.μΦ (fun w => liveMass (P.toTree hd) w)
    (fun w => liveMass_nonneg _ w) (rd11_sum_liveMass_le hd P t) Sset hconv Gf hGint ef hefi
    happ hδ₂
  -- the gauge
  have hsQ := hH.normQ
  refine ⟨f, hf.mono ?_, ?_⟩
  · have := rd11_gauge_le (CW := CW) (Cc := Cc) (Cb := Cb) (Cb' := Et) hd hs0 hs1 hLdef hT1
      hCT hCc0 hsQ.2.2.1 hsQ.2.2.2.1 (hceil hC₃0) (M := M)
    unfold gaugeExp
    exact this
  -- the error: `Re Φ^let = ∫ G` on live histories
  have hphi : ∀ w : Word d t, P.live w → (𝓜.phiLet w α k β).re = ∫ η, Gf η w ∂𝓜.μΦ := by
    intro w hw
    simp only [hGfdef, if_pos hw]
    have hre := integral_re (hintC w hw)
    simp only [RCLike.re_to_complex] at hre
    rw [hre, integral_finsetSum _ fun ρ _ => ((hint w hw ρ).const_mul _).const_mul _]
    unfold RDModel.phiLet
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_const_mul, integral_const_mul, (hH.phidef w hw ρ α k β hαH hkH hβH).2]
  rw [levelNormSq_eq]
  have hsum : ∑ w : Word d t, liveMass (P.toTree hd) w *
      (f t w - levFn t (fun w => (𝓜.phiLet w α k β).re) t w) ^ 2 =
      ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [levFn_self, hfx]
    by_cases hw : P.live w
    · rw [hphi w hw]; ring
    · have h0 : liveMass (P.toTree hd) w = 0 := by
        unfold liveMass
        split_ifs with h1
        · exact absurd h1 hw
        · rfl
      rw [h0, zero_mul, zero_mul]
  rw [hsum]
  have hS0 : 0 ≤ ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2 :=
    Finset.sum_nonneg fun w _ => mul_nonneg (liveMass_nonneg _ w) (sq_nonneg _)
  -- the budget
  have hK₀0 : 0 ≤ K₀ := by
    have := hsQ.2.2.1
    positivity
  have hK₀ : K₀ ≤ 3 * Real.exp ((CQs - E₁) * L) := by
    have hM2 : 2 * (|CS| + |CD| + E₁) * L ≤ (M : ℝ) := Nat.le_ceil _
    have := rd11_K0_le (CS := CS) (CD := CD) (E₁ := E₁) (CQs := CQs) hL1 hp₁ hp₀ haH hM2
      hsQ.2.2.2.1
    exact this
  have hcs0 := (va_cstar_pos hd).le
  have hcs2 : cstar d ≤ 2 := rd11_cstar_le_two hd
  have hfin := rd11_final_arith (D := D) (CQm := CQm) hL1 hE₁def hcs0 hcs2 hK₀0 hK₀ hQ.2 hδ₁def
  rw [← hefint] at hfin
  have hx' : Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
      ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2) ≤ Real.exp (-D * L) := by linarith
  calc ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2
      = Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
          ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2) ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ Real.exp (-D * L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 2

open Classical in
/-- The same theorem under the name of the round-1 workflow task. -/
theorem rd11_combine_proof
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    (H_rd_transport : ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hξ : 0 < ξ ∧ ξ < 1) (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (_hB : 2 * (d + 2) ≤ B)
      (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
      (_hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits),
      𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
        𝓜.bareRev ξ n T F)
    (H_clip_wsum : ∀ {Ω : Type} [Fintype Ω] (m : Ω → ℝ) (_hm : ∀ ω, 0 ≤ m ω) {p p' : ℝ}
      (_hp : 1 ≤ p) (_hpp' : p < p') (Y : Ω → ℂ) (b : ℝ),
      wNorm m p (fun ω => clip b (Y ω) - Y ω) ≤
        Real.exp (-b * (p' - p) / p) * wNorm m p' Y ^ (p' / p))
    (H_clip_mix : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (yS yD : LocalScalar V d 𝔗.k ℂ)
      (G : PathFn V d 𝔗.k ℂ) (N : ℝ),
      InPathGauge ℂ P 𝔗 N G → ∀ (b b' : ℝ) (t : ℕ) (δ : ℝ), 0 < δ →
      ∃ f : Fn d, InGaugeT P 𝔗 (Cc * N * Real.exp (b + b')) f ∧
        ∀ w : Word d t, |f t w - (pathAvg P 𝔗 (fun t w D => clip b (pathScalar P 𝔗 yS t w D) *
          clip b' (pathScalar P 𝔗 yD t w D) * G t w D) t w).re| ≤ δ)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) {p₀ p₁ aH t₀ : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (haH : 2 ≤ aH) (hpa : 1 / p₁ + 2 / aH ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (rb bexp : ℕ) (ε ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) (hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁) (ht₀u : t₀ ≤ K.ru B)
    (CS CD CQm CT Cd Cz Cv D : ℝ) (hCT : 0 ≤ CT) (hCd : 0 ≤ Cd) (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hCH : Cz + Cv + Cd + 1 ≤ CH) (hcap : ((K.Caux : ℝ) + 1) * (CH + 1) ≤ Ccap) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℚ) (n t : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 →
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → T ≤ CT * scaleL n s →
      ∀ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
        RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
            Real.exp (CS * scaleL n s)) →
        (∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.bareRev ξ n T (fun w ρ h hits =>
            ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.exp (CD * scaleL n s)) →
        (Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
          ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
            Real.exp (CQm * scaleL n s)) →
        (∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ)
          (k β : ℕ), k ≤ cutL CH n s →
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
            ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
              ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
              ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
                ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
                  coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)) →
        ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          k ≤ cutL Cz n s → β ≤ cutL Cv n s →
          ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w => f tt w -
              levFn t (fun w => (𝓜.phiLet w α k β).re) tt w) t ≤
              Real.exp (-D * scaleL n s) ^ 2 :=
  rd11_combine H_revLab_law H_rd_transport H_clip_wsum H_clip_mix hd K hK hp₁ hp₀ haH hpa ht₀ ht₀1
    rb bexp ε ξ κ c B CH CQ Ccap r₁ hadm ht₀u CS CD CQm CT Cd Cz Cv D hCT hCd hCz hCv hCH hcap

end CritFPTAS.AH.N
