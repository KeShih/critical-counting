import CritFPTAS.PublicTableDraw
import CritFPTAS.AHMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# APPROXHYP FT-5 (nodes R4, R5): hidden mixtures and the hidden priority table

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F1/F2, §1.5, §2.3 R4–R5, §3 FT-5.

Sources (verbatim):

* `proof/algorithm.md:25`: "Mixtures with sum of absolute weights at most `N` also have gauge at
  most `N`, by direct sums with square roots at both ends and compactness on a finite alphabet."
* `proof/readout.md:133`: "Finite-dimensional compactness on the finite public alphabet permits all
  the hidden mixtures and frequency averages."
* `proof/interpolation.md:11`: "At each departure `j` draw a priority `ρ_j` from a fixed positive
  quadrature for uniform measure on `[0,1]`, symmetric, with all nodes strictly interior, exact
  through degree `max(2,d−1)`."
* `proof/pivots.md:140–144`: "conditional on a raw permutation and its chosen position with `b`
  earlier slots, the posterior mass at a quadrature node `r_l` of original mass `π_l` is
  `d binom(d−1,b) π_l r_l^b (1−r_l)^{d−1−b}`. These laws are independent at the distinct departures
  of a fixed simple path. … One can realize this averaging in the witness by mixing over a table
  with an independent entry per physical site and raw move type. Every later read of that type at
  the given site, including across all product factors, must use the **same** hidden priority. …
  Direct-sum mixtures cost no additional gauge".

## Contents

* **R4** `approx_integral` — `InGaugeT` (finite mixtures only) is *approximately* closed under
  probability mixtures over an arbitrary measurable family: at any level `t₀` the mixture is
  `ε`-close (sup over `Word d t₀`) to a function of the **same** gauge `N`.  This replaces the
  source's "compactness" (the gauge ball need not be closed); the slack in `s` pays for `ε`.
  Intended proof: `Convex.integral_mem` for the closed convex hull of the level-`t₀` values of the
  gauge-`N` ball in the finite-dimensional space `Word d t₀ → ℝ` (convexity from `InGaugeT.add`,
  `InGaugeT.smul`).
* **R4** `approx_integral_density` — signed real densities `ψ ∈ L¹(μ)` (e.g. Lebesgue measure on
  `ℝ` in the Fourier clipping, FT-10): gauge `N · ∫|ψ|`.  Complex densities reduce to this with
  `AHProduct.InPathGauge.re` (R3): `Re(ψ G) = |ψ| Re((ψ/|ψ|) G)`.
* **R5** `Quadrature`, `Quadrature.post` (the posterior of `pivots.md:142`), `Quadrature.post_sum`,
  `exists_quadrature` (non-vacuity of the structure).
* **R5** `depKey` (the site and move type of the departure `j`), `depKey_injective` (distinct on
  live histories: a departed vertex leaves `R`), `sum_hiddenTable_comp` (the abstract marginal
  identity for an injective key map, which also covers bare simple paths), `prior_table_average`
  (the hidden table indexed by `(site, move type)` with independent posterior entries reproduces,
  on every live history, the product of the posteriors along the path) and `prior_mix_inGaugeT`
  (the gauge form: if every hidden table gives gauge `N`, the conditional average over the
  priorities given the letters has gauge `N` on live histories).

All main statements were frozen with `sorry`; **all are proved** (proof round 1, 2026-12-23, axioms
`propext, Classical.choice, Quot.sound`; log in design §6.5.2).  Proved helpers (not frozen):
`levelNormSq_le_sq_of_abs_le` (glue for R4, statement review item 7), `sum_pow_mul_one_sub_pow`
(Beta moments from power moments), `depKey_letter`, `live_tail`, `run_stepHist_sub`; the
moment-cone existence of a positive rule is in `AHMoment.lean`.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## R4: approximate closure under continuous mixtures -/

section Mixture

variable {V : Type*} [DecidableEq V] {d : ℕ} {P : DirectedProblem V d} {𝔗 : PublicTable V d}

/-- **R4 (MIX-ε, probability mixtures)** (`algorithm.md:25`, `readout.md:133`): if every member of
a family `g ω` has table gauge `N` and the family is a.e.-measurable at the level `t₀`, then for any
`ε > 0` there is a function of table gauge `N` within `ε` of the mixture `∫ g ω ∂μ` at every
history of length `t₀`. -/
theorem approx_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℝ} (g : Ω → Fn d) (hg : ∀ ω, InGaugeT P 𝔗 N (g ω)) (t₀ : ℕ)
    (hm : ∀ w : Word d t₀, AEMeasurable (fun ω => g ω t₀ w) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fn d, InGaugeT P 𝔗 N f ∧ ∀ w : Word d t₀, |f t₀ w - ∫ ω, g ω t₀ w ∂μ| ≤ ε := by
  -- the level-`t₀` values of the gauge-`N` ball form a convex set `S` in `Word d t₀ → ℝ`
  let S : Set (Word d t₀ → ℝ) := {x | ∃ f : Fn d, InGaugeT P 𝔗 N f ∧ ∀ w, f t₀ w = x w}
  have hconv : Convex ℝ S := by
    rintro x ⟨f, hf, hfx⟩ y ⟨f', hf', hfy⟩ a b ha hb hab
    refine ⟨fun t w => a * f t w + b * f' t w, ?_, fun w => ?_⟩
    · refine ((hf.smul a).add (hf'.smul b)).mono ?_
      rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfx, hfy]
  let G : Ω → (Word d t₀ → ℝ) := fun ω w => g ω t₀ w
  have hGi : ∀ w, Integrable (fun ω => G ω w) μ := fun w =>
    Integrable.of_bound (hm w).aestronglyMeasurable N (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (hg ω).abs_le t₀ w)
  have hint : Integrable G μ := Integrable.of_eval hGi
  -- the mixture lies in the closed convex hull (`Convex.integral_mem`)
  have hmem : (∫ ω, G ω ∂μ) ∈ closure S :=
    hconv.closure.integral_mem isClosed_closure
      (Filter.Eventually.of_forall fun ω => subset_closure ⟨g ω, hg ω, fun w => rfl⟩) hint
  obtain ⟨y, hyS, hy⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨f, hf, hfy⟩ := hyS
  refine ⟨f, hf, fun w => ?_⟩
  have h1 : (∫ ω, G ω ∂μ) w = ∫ ω, g ω t₀ w ∂μ := eval_integral hGi w
  rw [hfy, ← h1, abs_sub_comm, ← Real.dist_eq]
  exact (dist_le_pi_dist _ _ w).trans hy.le

/-- **R4 (MIX-ε, signed densities)**: for an integrable real density `ψ` against any measure `μ`
and a family of gauge-`N` functions that is a.e.-measurable at the level `t₀`, the mixture
`∫ ψ ω · g ω ∂μ` is `ε`-close at level `t₀` to a function of table gauge `N · ∫ |ψ| ∂μ`. -/
theorem approx_integral_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℝ}
    (ψ : Ω → ℝ) (hψ : Integrable ψ μ) (g : Ω → Fn d) (hg : ∀ ω, InGaugeT P 𝔗 N (g ω)) (t₀ : ℕ)
    (hm : ∀ w : Word d t₀, AEMeasurable (fun ω => g ω t₀ w) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fn d, InGaugeT P 𝔗 (N * ∫ ω, |ψ ω| ∂μ) f ∧
      ∀ w : Word d t₀, |f t₀ w - ∫ ω, ψ ω * g ω t₀ w ∂μ| ≤ ε := by
  set Z := ∫ ω, |ψ ω| ∂μ with hZdef
  have hZ : 0 ≤ Z := integral_nonneg fun ω => abs_nonneg _
  rcases hZ.eq_or_lt with hZ0 | hZpos
  · -- `∫ |ψ| = 0`: the density vanishes a.e.
    have hψ0 : ψ =ᵐ[μ] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg (ψ ω)) hψ.abs).1 hZ0.symm
      filter_upwards [this] with ω hω using abs_eq_zero.1 hω
    refine ⟨fun _ _ => 0, ?_, fun w => ?_⟩
    · rw [← hZ0, mul_zero]
      exact inGaugeT_zero P 𝔗
    · have : ∫ ω, ψ ω * g ω t₀ w ∂μ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [hψ0] with ω hω
        simp [hω]
      rw [this, sub_zero, abs_zero]
      exact hε.le
  · -- normalize: `ν = (|ψ'|/Z) μ` with a measurable version `ψ'` of `ψ`
    set ψ' := hψ.aestronglyMeasurable.mk ψ with hψ'def
    have hψ'm : StronglyMeasurable ψ' := hψ.aestronglyMeasurable.stronglyMeasurable_mk
    have hψψ' : ψ =ᵐ[μ] ψ' := hψ.aestronglyMeasurable.ae_eq_mk
    have hψ'i : Integrable ψ' μ := hψ.congr hψψ'
    have hZ' : ∫ ω, |ψ' ω| ∂μ = Z := by
      rw [hZdef]
      refine integral_congr_ae ?_
      filter_upwards [hψψ'] with ω hω
      rw [hω]
    let ρ : Ω → NNReal := fun ω => Real.toNNReal (|ψ' ω| / Z)
    have habs : Measurable fun ω => |ψ' ω| := continuous_abs.measurable.comp hψ'm.measurable
    have hρm : Measurable ρ := Measurable.real_toNNReal (habs.div_const Z)
    let ν := μ.withDensity (fun ω => (ρ ω : ENNReal))
    have hν : IsProbabilityMeasure ν := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have : ∫⁻ ω, (ρ ω : ENNReal) ∂μ = ENNReal.ofReal (∫ ω, |ψ' ω| / Z ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hψ'i.abs.div_const Z)
          (Filter.Eventually.of_forall fun ω => div_nonneg (abs_nonneg _) hZpos.le)]
        rfl
      rw [this, integral_div, hZ', div_self hZpos.ne', ENNReal.ofReal_one]
    let g' : Ω → Fn d := fun ω t w => ψ' ω / |ψ' ω| * g ω t w
    have hsgn : ∀ ω, abs (ψ' ω / abs (ψ' ω)) ≤ 1 := fun ω => by
      rw [abs_div, abs_abs]
      exact div_self_le_one _
    have hg' : ∀ ω, InGaugeT P 𝔗 N (g' ω) := fun ω =>
      ((hg ω).smul _).mono (by
        have := (hg ω).nonneg
        nlinarith [hsgn ω, abs_nonneg (ψ' ω / abs (ψ' ω))])
    have hm' : ∀ w : Word d t₀, AEMeasurable (fun ω => g' ω t₀ w) ν := fun w =>
      (((hψ'm.measurable.div habs).aemeasurable.mul (hm w))).mono_ac
        (withDensity_absolutelyContinuous μ _)
    have hI : ∀ w : Word d t₀, ∫ ω, g' ω t₀ w ∂ν = (∫ ω, ψ ω * g ω t₀ w ∂μ) / Z := by
      intro w
      rw [integral_withDensity_eq_integral_smul hρm, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [hψψ'] with ω hω
      simp only [ρ, g', NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) hZpos.le),
        smul_eq_mul, hω]
      by_cases h0 : ψ' ω = 0
      · simp [h0]
      · have h1 : |ψ' ω| ≠ 0 := abs_ne_zero.2 h0
        field_simp
    obtain ⟨f', hf', hf'w⟩ := approx_integral ν g' hg' t₀ hm' (div_pos hε hZpos)
    refine ⟨fun t w => Z * f' t w, (hf'.smul Z).mono (le_of_eq (by
      rw [abs_of_pos hZpos, mul_comm])), fun w => ?_⟩
    have h1 := hf'w w
    rw [hI w] at h1
    have e : Z * f' t₀ w - ∫ ω, ψ ω * g ω t₀ w ∂μ =
        Z * (f' t₀ w - (∫ ω, ψ ω * g ω t₀ w ∂μ) / Z) := by
      field_simp
    show |Z * f' t₀ w - ∫ ω, ψ ω * g ω t₀ w ∂μ| ≤ ε
    rw [e, abs_mul, abs_of_pos hZpos]
    calc Z * |f' t₀ w - (∫ ω, ψ ω * g ω t₀ w ∂μ) / Z| ≤ Z * (ε / Z) :=
          mul_le_mul_of_nonneg_left h1 hZpos.le
      _ = ε := by field_simp

/-- **Glue for R4** (statement review §6.5, item 7): a uniform bound `|g t w| ≤ ε` at every word
of length `t` gives `levelNormSq g t ≤ ε²` (the live mass at level `t` is at most `1`). -/
theorem levelNormSq_le_sq_of_abs_le {N' : ℕ} (T : DeletionTree d N') (g : Fn d) (t : ℕ) {ε : ℝ}
    (hg : ∀ w : Word d t, |g t w| ≤ ε) : T.levelNormSq g t ≤ ε ^ 2 := by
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
  unfold DeletionTree.levelNormSq
  calc ∑ w : Word d t, (if T.live w then mass d t * g t w ^ 2 else 0)
      ≤ ∑ _w : Word d t, mass d t * ε ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hsq : g t w ^ 2 ≤ ε ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hg w) 2
          rwa [sq_abs] at this
        split_ifs
        · exact mul_le_mul_of_nonneg_left hsq hmass
        · positivity
    _ = (Fintype.card (Word d t) : ℝ) * mass d t * ε ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg ε)
    _ = ε ^ 2 := one_mul _

end Mixture

/-! ## R5: the quadrature and the posterior -/

/-- A **priority quadrature** (`interpolation.md:11`): positive masses at nodes strictly inside
`(0,1)`, symmetric under `x ↦ 1 - x`, exact for the uniform measure through degree `max(2, d-1)`.
(Real nodes: the priorities are hidden data of the witness and are never constructed.  The total
mass `1` is the case `k = 0` of `exact`.) -/
structure Quadrature (d m : ℕ) where
  node : Fin m → ℝ
  mass : Fin m → ℝ
  node_mem : ∀ l, 0 < node l ∧ node l < 1
  mass_pos : ∀ l, 0 < mass l
  exact : ∀ k : ℕ, k ≤ max 2 (d - 1) → ∑ l, mass l * node l ^ k = 1 / ((k : ℝ) + 1)
  symm : ∃ σ : Equiv.Perm (Fin m), ∀ l, node (σ l) = 1 - node l ∧ mass (σ l) = mass l

/-- The **posterior mass** at the node `l` given a raw letter whose chosen position has `b` earlier
slots (`pivots.md:142`): `d · binom(d-1, b) · π_l · r_l^b (1-r_l)^{d-1-b}`. -/
noncomputable def Quadrature.post {d m : ℕ} (Qd : Quadrature d m) (b : ℕ) (l : Fin m) : ℝ :=
  (d : ℝ) * ((d - 1).choose b : ℝ) * Qd.mass l * Qd.node l ^ b * (1 - Qd.node l) ^ (d - 1 - b)

theorem Quadrature.post_nonneg {d m : ℕ} (Qd : Quadrature d m) (b : ℕ) (l : Fin m) :
    0 ≤ Qd.post b l := by
  unfold Quadrature.post
  have h1 := Qd.node_mem l
  have h2 := Qd.mass_pos l
  have h3 : 0 ≤ 1 - Qd.node l := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h2.le) (pow_nonneg h1.1.le _))
    (pow_nonneg h3 _)

/-- **Beta moments from power moments**: if a finite rule integrates `x^k` exactly for `k ≤ D`, it
integrates `x^b (1-x)^n` exactly, `= b! n! / (b+n+1)!`, for `b + n ≤ D` (recursion
`x^b (1-x)^{n+1} = x^b (1-x)^n - x^{b+1} (1-x)^n`). -/
theorem sum_pow_mul_one_sub_pow {ι : Type*} (s : Finset ι) (a r : ι → ℝ) {D : ℕ}
    (h : ∀ k ≤ D, ∑ i ∈ s, a i * r i ^ k = 1 / ((k : ℝ) + 1)) :
    ∀ n b : ℕ, b + n ≤ D → ∑ i ∈ s, a i * r i ^ b * (1 - r i) ^ n =
      ((b.factorial : ℝ) * n.factorial) / (b + n + 1).factorial := by
  intro n
  induction n with
  | zero =>
    intro b hb
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [h b (by omega), Nat.factorial_succ]
    have : (b.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  | succ n ih =>
    intro b hb
    have e : ∀ i ∈ s, a i * r i ^ b * (1 - r i) ^ (n + 1) =
        a i * r i ^ b * (1 - r i) ^ n - a i * r i ^ (b + 1) * (1 - r i) ^ n := by
      intro i _
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ih b (by omega), ih (b + 1) (by omega)]
    rw [show b + (n + 1) + 1 = (b + n + 1) + 1 by ring,
      show b + 1 + n + 1 = (b + n + 1) + 1 by ring]
    rw [Nat.factorial_succ (b + n + 1), Nat.factorial_succ b, Nat.factorial_succ n]
    have h1 : ((b + n + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((b + n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **The posterior is a probability law** (`interpolation.md:11`: "a prescribed pattern with `b`
ones has probability `∫₀¹ x^b (1-x)^{d-1-b} dx = 1/(d binom(d-1,b))`"; exactness through degree
`d - 1`). -/
theorem Quadrature.post_sum {d m : ℕ} (Qd : Quadrature d m) (hd : 1 ≤ d) {b : ℕ} (hb : b ≤ d - 1) :
    ∑ l, Qd.post b l = 1 := by
  have hmom := sum_pow_mul_one_sub_pow Finset.univ Qd.mass Qd.node (D := max 2 (d - 1))
    (fun k hk => Qd.exact k hk) (d - 1 - b) b (by omega)
  have e1 : b + (d - 1 - b) + 1 = d := by omega
  rw [e1] at hmom
  have h1 : ((d - 1).choose b : ℝ) * b.factorial * (d - 1 - b).factorial = (d - 1).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have h2 : (d : ℝ) * (d - 1).factorial = d.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : d ≠ 0)
  have e2 : ∀ l, Qd.post b l = ((d : ℝ) * ((d - 1).choose b : ℝ)) *
      (Qd.mass l * Qd.node l ^ b * (1 - Qd.node l) ^ (d - 1 - b)) := fun l => by
    unfold Quadrature.post
    ring
  simp_rw [e2]
  rw [← Finset.mul_sum, hmom]
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← h2, ← h1]
  ring

/-- **Non-vacuity**: priority quadratures exist for every `d` (e.g. Gauss–Legendre on `[0,1]` with
enough nodes; or the moment vector of the uniform law lies in the interior of the convex hull of
the moment curve on `(0,1)`, then symmetrize). -/
theorem exists_quadrature (d : ℕ) : ∃ m : ℕ, Nonempty (Quadrature d m) := by
  classical
  obtain ⟨ι, hι, w, r, hw, hr, hw1, hmom⟩ := Moment.exists_pos_rule (max 2 (d - 1))
  -- exactness of the positive rule for `x^k`, `k ≤ max 2 (d-1)` (`AHMoment.lean`)
  have hA : ∀ k ≤ max 2 (d - 1), ∑ i ∈ Finset.univ, w i * r i ^ k = 1 / ((k : ℝ) + 1) := by
    intro k hk
    rcases k with _ | k
    · simpa using hw1
    · rw [hmom k (by omega)]
      push_cast
      ring
  -- the reflected rule `x ↦ 1 - x` is exact too (`sum_pow_mul_one_sub_pow` with `b = 0`)
  have hB : ∀ k ≤ max 2 (d - 1), ∑ i, w i * (1 - r i) ^ k = 1 / ((k : ℝ) + 1) := by
    intro k hk
    have := sum_pow_mul_one_sub_pow Finset.univ w r hA k 0 (by omega)
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at this
    rw [this, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  -- symmetrize: nodes `r_i` and `1 - r_i`, masses `w_i / 2`
  let e := Fintype.equivFin (ι ⊕ ι)
  let node : ι ⊕ ι → ℝ := Sum.elim r (fun i => 1 - r i)
  let mass : ι ⊕ ι → ℝ := Sum.elim (fun i => w i / 2) (fun i => w i / 2)
  refine ⟨Fintype.card (ι ⊕ ι), ⟨{
    node := fun l => node (e.symm l)
    mass := fun l => mass (e.symm l)
    node_mem := ?_
    mass_pos := ?_
    exact := ?_
    symm := ?_ }⟩⟩
  · intro l
    generalize e.symm l = s
    rcases s with i | i
    · exact hr i
    · exact ⟨by simp only [node, Sum.elim_inr]; linarith [(hr i).2],
        by simp only [node, Sum.elim_inr]; linarith [(hr i).1]⟩
  · intro l
    generalize e.symm l = s
    rcases s with i | i <;> exact half_pos (hw i)
  · intro k hk
    rw [e.symm.sum_comp (fun s => mass s * node s ^ k), Fintype.sum_sum_type]
    simp only [mass, node, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i, w i / 2 * r i ^ k = (1 / 2) * ∑ i ∈ Finset.univ, w i * r i ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, w i / 2 * (1 - r i) ^ k = (1 / 2) * ∑ i, w i * (1 - r i) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, hA k hk, hB k hk]
    ring
  · refine ⟨e.symm.trans ((Equiv.sumComm ι ι).trans e), fun l => ?_⟩
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    generalize e.symm l = s
    rcases s with i | i
    · simp [node, mass]
    · simp [node, mass]

/-! ## R5: the hidden priority table -/

section Prior

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The **key** of the departure `j` of `w` (`j = 0` the most recent): the departed vertex and its
move type `(incoming dart tail, raw letter)`.  On a dead prefix (impossible on live histories) the
root with no incoming dart.  In both cases the letter component is `w j`. -/
def depKey (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (j : Fin t) : V × MoveType V d :=
  match P.run (stepHist t w j).2 with
  | some st => (st.cur, (st.pred, w j))
  | none => (P.root, (none, w j))

/-- The letter component of a departure key is the raw letter of the departure. -/
theorem depKey_letter (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (j : Fin t) :
    (depKey P w j).2.2 = w j := by
  unfold depKey
  split <;> rfl

/-- A live history has a live tail. -/
theorem live_tail (P : DirectedProblem V d) {t : ℕ} {w : Word d (t + 1)} (hw : P.live w) :
    P.live (Fin.tail w) := by
  unfold DirectedProblem.live at hw ⊢
  rw [DirectedProblem.run] at hw
  rcases h : P.run (Fin.tail w) with _ | st
  · rw [h] at hw
    simp at hw
  · simp

/-- Along a run, the remaining set at the end lies in the remaining set before every earlier
departure, minus the vertex departed then. -/
theorem run_stepHist_sub (P : DirectedProblem V d) : ∀ (t : ℕ) (h : Word d t) (st : WalkState V),
    P.run h = some st → ∀ j : Fin t, ∃ st' : WalkState V,
      P.run (stepHist t h j).2 = some st' ∧ st.R ⊆ st'.R.erase st'.cur
  | 0, _, _, _, j => j.elim0
  | t + 1, h, st, hst, j => by
    rw [DirectedProblem.run] at hst
    obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 hst
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    have hsub : (s0.R.erase s0.cur) \ P.earlier s0 (h 0).1 (h 0).2 ⊆ s0.R.erase s0.cur :=
      Finset.sdiff_subset
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact ⟨s0, by simpa using h0, hsub⟩
    · obtain ⟨st', h1, h2⟩ := run_stepHist_sub P t (Fin.tail h) s0 h0 j'
      exact ⟨st', by simpa using h1, hsub.trans ((Finset.erase_subset _ _).trans h2)⟩

/-- **A live path departs each site at most once** (`pivots.md:144`, "independent at the distinct
departures of a fixed simple path"): the departure keys — already their vertices — are pairwise
distinct on a live history (`run_inv`: the departed vertex leaves `R`, the current one is in `R`). -/
theorem depKey_injective (P : DirectedProblem V d) {t : ℕ} {w : Word d t} (hw : P.live w) :
    Function.Injective (depKey P w) := by
  induction t with
  | zero => intro j; exact j.elim0
  | succ t ih =>
    have hw' : P.live (Fin.tail w) := live_tail P hw
    obtain ⟨s0, h0⟩ := Option.isSome_iff_exists.1 hw'
    have hsucc : ∀ j : Fin t, depKey P w j.succ = depKey P (Fin.tail w) j := fun j => rfl
    have e0 : depKey P w 0 = (s0.cur, (s0.pred, w 0)) := by
      simp only [depKey, stepHist_zero, h0]
    have key : ∀ j : Fin t, depKey P w 0 ≠ depKey P w j.succ := by
      intro j hj
      obtain ⟨st', h1, h2⟩ := run_stepHist_sub P t (Fin.tail w) s0 h0 j
      have e1 : depKey P w j.succ = (st'.cur, (st'.pred, w j.succ)) := by
        simp only [depKey, stepHist_succ, h1]
      rw [e0, e1] at hj
      have hc : s0.cur = st'.cur := congrArg Prod.fst hj
      have hmem := h2 (P.run_inv _ s0 h0).cur_mem
      rw [hc] at hmem
      exact (Finset.notMem_erase _ _) hmem
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rfl
    · exact absurd hij (key j)
    · exact absurd hij.symm (key i)
    · rw [hsucc, hsucc] at hij
      rw [ih hw' hij]

/-- **The marginal identity of a hidden table** (abstract form; also covers bare simple paths): if
the entries `Hh k` of a hidden table are independent with laws `π k`, and the path reads the
entries at pairwise distinct keys `κ j`, the induced law of `(Hh (κ j))_j` is the product
`∏_j π (κ j)`. -/
theorem sum_hiddenTable_comp {K : Type*} [Fintype K] [DecidableEq K] {m t : ℕ}
    (π : K → Fin m → ℝ) (hπ : ∀ k, ∑ l, π k l = 1) {κ : Fin t → K} (hκ : Function.Injective κ)
    {X : Type*} [AddCommGroup X] [Module ℝ X] (F : (Fin t → Fin m) → X) :
    ∑ Hh : K → Fin m, (∏ k, π k (Hh k)) • F (fun j => Hh (κ j)) =
      ∑ ρ : Fin t → Fin m, (∏ j, π (κ j) (ρ j)) • F ρ := by
  rw [← Finset.sum_fiberwise Finset.univ (fun Hh : K → Fin m => fun j => Hh (κ j))]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_congr rfl (fun Hh hHh => by rw [(Finset.mem_filter.1 hHh).2]), ← Finset.sum_smul]
  congr 1
  -- the fibre over `ρ` is a product set
  let S : K → Finset (Fin m) := fun k => Finset.univ.filter (fun l => ∀ j, κ j = k → ρ j = l)
  have hfib : Finset.univ.filter (fun Hh : K → Fin m => (fun j => Hh (κ j)) = ρ) =
      Fintype.piFinset S := by
    ext Hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro rfl k j rfl
      rfl
    · intro h
      funext j
      exact (h (κ j) j rfl).symm
  rw [hfib, ← Finset.prod_univ_sum]
  have hS1 : ∀ j, S (κ j) = {ρ j} := by
    intro j
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S]
    constructor
    · intro h
      exact (h j rfl).symm
    · rintro rfl j' hj'
      rw [hκ hj']
  have hS2 : ∀ k ∉ Finset.univ.image κ, ∑ l ∈ S k, π k l = 1 := by
    intro k hk
    have : S k = Finset.univ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, iff_true]
      intro j hj
      exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) hk
    rw [this, hπ]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image κ))
    (fun k _ hk => hS2 k hk), Finset.prod_image (fun i _ j _ h => hκ h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hS1, Finset.sum_singleton]

/-- **R5 (PRIOR)** (`pivots.md:140–144`): the hidden priority table with an independent entry per
physical site and move type, entry `(v, (p, ℓ))` drawn from the posterior `post ℓ.2` (`ℓ.2` = the
chosen position = the number of earlier slots), reproduces on every live history `w` the
conditional priority law given the letters: the product over the departures `j` of the posteriors
`post (w j).2`.  Every read of the same `(site, move type)` uses the same entry. -/
theorem prior_table_average [Fintype V] (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ}
    (Qd : Quadrature d m) {t : ℕ} (w : Word d t) (hw : P.live w) {X : Type*} [AddCommGroup X]
    [Module ℝ X] (F : (Fin t → Fin m) → X) :
    ∑ Hh : V × MoveType V d → Fin m,
        (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) • F (fun j => Hh (depKey P w j)) =
      ∑ ρ : Fin t → Fin m, (∏ j, Qd.post ((w j).2 : ℕ) (ρ j)) • F ρ := by
  have hπ : ∀ k : V × MoveType V d, ∑ l, Qd.post (k.2.2.2 : ℕ) l = 1 := fun k =>
    Qd.post_sum (by omega) (by have := k.2.2.2.isLt; omega)
  have h := sum_hiddenTable_comp (K := V × MoveType V d) (m := m) (t := t)
    (fun (k : V × MoveType V d) (l : Fin m) => Qd.post (k.2.2.2 : ℕ) l) hπ
    (depKey_injective P hw) F
  refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
  simp only [depKey_letter]

/-- **R5, gauge form** (`pivots.md:144`, "Direct-sum mixtures cost no additional gauge"): if for
every hidden table `Hh` the function `w ↦ Ψ(w, (Hh (key_j w))_j)` has table gauge `N`, then the
**explicit** hidden-table mixture `w ↦ ∑_Hh (∏_k post(k.ℓ.2, Hh k)) Ψ(w, (Hh (key_j w))_j)` (a
fixed-weight finite mixture, defined at **every** history) has table gauge `N`, and on live
histories it equals the conditional average of `Ψ` over the priorities given the letters,
`w ↦ ∑_ρ ∏_j post((w j).2, ρ_j) Ψ(w, ρ)`.  (The witness is explicit so that it composes with R4,
whose measurability hypothesis concerns every word of the level, dead ones included.) -/
theorem prior_mix_inGaugeT [Fintype V] {P : DirectedProblem V d} {𝔗 : PublicTable V d}
    (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) {N : ℝ}
    (Ψ : (t : ℕ) → Word d t → (Fin t → Fin m) → ℝ)
    (hΨ : ∀ Hh : V × MoveType V d → Fin m,
      InGaugeT P 𝔗 N (fun t w => Ψ t w (fun j => Hh (depKey P w j)))) :
    InGaugeT P 𝔗 N (fun t w => ∑ Hh : V × MoveType V d → Fin m,
        (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) * Ψ t w (fun j => Hh (depKey P w j))) ∧
      ∀ t (w : Word d t), P.live w →
        ∑ Hh : V × MoveType V d → Fin m,
            (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) * Ψ t w (fun j => Hh (depKey P w j)) =
          ∑ ρ : Fin t → Fin m, (∏ j, Qd.post ((w j).2 : ℕ) (ρ j)) * Ψ t w ρ := by
  refine ⟨?_, fun t w hw => ?_⟩
  · have hmix := InGaugeT.mix (Finset.univ : Finset (V × MoveType V d → Fin m))
      (fun Hh => ∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) (N := fun _ => N)
      (f := fun Hh t w => Ψ t w (fun j => Hh (depKey P w j))) (fun Hh _ => hΨ Hh)
    refine hmix.mono ?_
    have hnn : ∀ Hh : V × MoveType V d → Fin m, 0 ≤ ∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k) :=
      fun Hh => Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _
    have hsum : ∑ Hh : V × MoveType V d → Fin m, ∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k) = 1 := by
      rw [← Fintype.prod_sum (fun (k : V × MoveType V d) (l : Fin m) => Qd.post (k.2.2.2 : ℕ) l)]
      exact Finset.prod_eq_one fun k _ => Qd.post_sum (by omega) (by have := k.2.2.2.isLt; omega)
    simp_rw [abs_of_nonneg (hnn _)]
    rw [← Finset.sum_mul, hsum, one_mul]
  · have := prior_table_average P hd Qd w hw (X := ℝ) (fun ρ => Ψ t w ρ)
    simpa only [smul_eq_mul] using this

end Prior

end CritFPTAS.AH
