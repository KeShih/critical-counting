import CritFPTAS.SCSparseEmitN_young_geom_sq
import CritFPTAS.SCSparseEmitN_logseg_rem_diff
import CritFPTAS.SCSparseEmitN_abs_sum_exp_mom
import CritFPTAS.SCSparseEmitN_s15_probe_local
import CritFPTAS.SCSparseEmitN_stat_ker_bridge
import CritFPTAS.SCSparseEmitN_stat_cov_exact
import CritFPTAS.SCSparseEmitN_stat_coupling_doob
import CritFPTAS.SCSparseEmitN_fw_real_pos
import CritFPTAS.SCSparseEmitN_ord_owner_asg
import CritFPTAS.SCSparseEmitN_stat_azuma
import CritFPTAS.SCSparseEmitN_prod_azuma
import CritFPTAS.SCSparseEmitN_prod_cov_bound
import CritFPTAS.SCSparseEmitN_emit_lin_quad_mom
import CritFPTAS.SCSparseEmitN_s16_s17_local

/-!
# SPARSE-EMIT assembly (`SCSparseEmitFinal`)

Restates the 14 frozen nodes of `SCSparseEmitNodes.lean` verbatim, each proved from `SCSparseEmitN_<node>.lean` (`<node>_proof`), then the frozen targets of `SCSparseEmit.lean` with their frozen proofs; never imports a skeleton. Design report: `formalization/reports/SPARSEEMIT-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

section Generic

/-- Square-sum Young inequality `Σ_l (Σ_k p^k C_{l+k})² ≤ (1−p)⁻² Σ_l C_l²` (`proof/sparse.md:259`). -/
theorem young_geom_sq : YoungGeomSqStmt :=
  young_geom_sq_proof

/-- FTC difference bound for `remQ` along a segment from `[0,1]^{Y'}` (`proof/sparse.md:60–66,262`). -/
theorem logseg_rem_diff : LogSegRemDiffStmt :=
  logseg_rem_diff_proof

/-- Finite-space `|X|` moment, sum convexity, tilt Cauchy–Schwarz, small-power (`proof/sparse.md:260–268`). -/
theorem abs_sum_exp_mom : AbsSumExpMomStmt :=
  abs_sum_exp_mom_proof

/-- Pointwise `(S15)` linear bound from `S5Shape` and two real probes (`proof/sparse.md:235–240`, `proof/chain.md:167`). -/
theorem s15_probe_local : S15ProbeLocalStmt :=
  s15_probe_local_proof

end Generic

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- `statKer d` is a probability kernel whose `ex` matches `statChainExp` (`proof/sparse.md:258`). -/
theorem stat_ker_bridge : StatKerBridgeStmt d :=
  stat_ker_bridge_proof hd

/-- Exact mean `p₀` and covariance `p₀(1−p₀)(−p)^{|l−l'|}` of `AH.statLaw` (`proof/chain.md:50`). -/
theorem stat_cov_exact : StatCovExactStmt d :=
  stat_cov_exact_proof hd

/-- Doob increment bound `≤ Σ_k p^k C_{l+k}` by Markov coupling (`proof/sparse.md:258–259`). -/
theorem stat_coupling_doob : StatCouplingDoobStmt d :=
  stat_coupling_doob_proof hd

/-- `SCSparse.Fw` is multiaffine, real-positive on `[0,1]^{Y'}` with real `μ` (`proof/sparse.md:17–23`). -/
theorem fw_real_pos : FwRealPosStmt d :=
  fw_real_pos_proof hd

/-- Departure owner `ordOwnerNat`, assignment with `lagD = natDist`, `|dirD|,|dirE| ≤ 1` (`proof/sparse.md:231,257–258`). -/
theorem ord_owner_asg : OrdOwnerAsgStmt d :=
  ord_owner_asg_proof hd

/-- Sub-Gaussian concentration for the stationary two-state chain (`proof/sparse.md:259–260`, `proof/chain.md:66`). -/
theorem stat_azuma (hKer : StatKerBridgeStmt d) (hDoob : StatCouplingDoobStmt d)
    (hYoung : YoungGeomSqStmt) : StatAzumaStmt d :=
  stat_azuma_proof hd hKer hDoob hYoung

/-- Sub-Gaussian concentration for block-Lipschitz functionals of `(I, ξ)` (`proof/sparse.md:259–260`, `proof/pivots.md:85–88`). -/
theorem prod_azuma (hStat : StatAzumaStmt d) : ProdAzumaStmt d :=
  prod_azuma_proof hd hStat

/-- Geometric covariance decay at rate `qMix R` for window emissions of `(I, ξ)` (`proof/sparse.md:257`, `proof/pivots.md:85–88`). -/
theorem prod_cov_bound (hCov : StatCovExactStmt d) : ProdCovBoundStmt d :=
  prod_cov_bound_proof hd hCov

/-- Mean and sub-Gaussian moments for all linear and quadratic emission forms (`proof/sparse.md:253–260`). -/
theorem emit_lin_quad_mom (hProd : ProdAzumaStmt d) (hCov : ProdCovBoundStmt d) :
    EmitLinQuadMomStmt d :=
  emit_lin_quad_mom_proof hd hProd hCov

/-- Pointwise `(S16)` and `(S17)` at one observation with constants before inputs (`proof/sparse.md:243–268`). -/
theorem s16_s17_local (hMom : EmitLinQuadMomStmt d) (hRem : LogSegRemDiffStmt)
    (hExp : AbsSumExpMomStmt) : S16S17LocalStmt d :=
  s16_s17_local_proof hd hMom hRem hExp

end Degree

end N
end SCSparseEmit
end CritFPTAS

end

/-!
# SPARSE-EMIT (obligation `sparseemit`): targets assembled from the nodes

Design report: `formalization/reports/SPARSEEMIT-design.md`. Every target is proved from the node
theorems of `SCSparseEmitNodes.lean` (sorry-free apart from the imported nodes). Upstream frozen
theorems are taken as explicit hypotheses (LOCAL_WORKFLOW §4c):
* `H_core : SCSparse.SparseCoreStmt d` (`frozen/scsparse/SCSparseDefs.lean`, sha256
  `609a6f1fb623870d90f4c87b376bae6b0747e24dc81ad256a0e312f2030b5512`, target `SCSparse.sparse_core`);
* `H_I8 : SCInterp.I8Stmt d Qd` / `H_I8C : SCInterp.I8CStmt d Qd` / `H_I9 : SCInterp.I9Stmt d Qd`
  (`frozen/scinterp/SCInterpDefs.lean`, sha256
  `94e86bb55e9123e7a39e44b08073460bb7c7eb5ac1c830e7246903d7fb85509a`, targets `SCInterp.scinterp_I8`,
  `SCInterp.scinterp_I8C`, `SCInterp.scinterp_I9`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit

open Finset AH SCProb SCSparse SCInterp SCArms SCForest SCGreen SCClock

section Helpers

/-- Nonnegativity of `extAct d X u` from `LabelsAdm a X Y' Y' u` (`0 < a`, `2 ≤ d`). -/
private theorem extAct_nonneg_of_labelsAdm {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' : Finset V} {u : V → ℝ} (hu : SCArms.LabelsAdm a X Y' Y' u) (v : V) :
    0 ≤ SCArms.extAct d X u v := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  unfold SCArms.extAct
  split_ifs with hvX
  · unfold SCArms.rootAct
    by_cases hvY : v ∈ Y'
    · obtain ⟨h0, h1⟩ := hu.1 v hvY
      have hnum : 0 ≤ 1 - u v := by linarith
      have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
        linarith
      exact div_nonneg (mul_nonneg hlam hnum) hden.le
    · rcases hu.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, h1⟩ | h1
      · have hnum : 0 ≤ 1 - u v := by linarith
        have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
          have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
          linarith
        exact div_nonneg (mul_nonneg hlam hnum) hden.le
      · rw [h1, sub_self, mul_zero, zero_div]
  · exact hlam

/-- Real symmetric polarization on `span{D, E}`: a bound `K` on `|rᵀ N r|` for `r = αD + βE`
(`|α|,|β| ≤ 1`) gives `|r₁ᵀ N r₂| ≤ 3K` for all `r₁, r₂` of the same form. -/
private theorem symm_quad_polar {V : Type*} (Y' : Finset V) (N : V → V → ℝ)
    (hN : ∀ i j, N i j = N j i) (D E : V → ℝ) (K : ℝ)
    (hQ : ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 →
      |∑ i ∈ Y', ∑ j ∈ Y', (α * D i + β * E i) * N i j * (α * D j + β * E j)| ≤ K)
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : |α₁| ≤ 1) (hβ₁ : |β₁| ≤ 1) (hα₂ : |α₂| ≤ 1) (hβ₂ : |β₂| ≤ 1) :
    |∑ i ∈ Y', ∑ j ∈ Y', (α₁ * D i + β₁ * E i) * N i j * (α₂ * D j + β₂ * E j)| ≤ 3 * K := by
  let r₁ : V → ℝ := fun i => α₁ * D i + β₁ * E i
  let r₂ : V → ℝ := fun i => α₂ * D i + β₂ * E i
  have hsym : ∑ i ∈ Y', ∑ j ∈ Y', r₂ i * N i j * r₁ j =
      ∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₂ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]; ring
  have hid : ∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₂ j =
      2 * (∑ i ∈ Y', ∑ j ∈ Y',
          (((α₁ + α₂) / 2) * D i + ((β₁ + β₂) / 2) * E i) * N i j *
            (((α₁ + α₂) / 2) * D j + ((β₁ + β₂) / 2) * E j)) -
        (1 / 2) * (∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₁ j) -
        (1 / 2) * (∑ i ∈ Y', ∑ j ∈ Y', r₂ i * N i j * r₂ j) := by
    have hcomb : ∑ i ∈ Y', ∑ j ∈ Y',
        (((α₁ + α₂) / 2) * D i + ((β₁ + β₂) / 2) * E i) * N i j *
          (((α₁ + α₂) / 2) * D j + ((β₁ + β₂) / 2) * E j) =
        (1 / 4) * (∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₁ j) +
        (1 / 4) * (∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₂ j) +
        (1 / 4) * (∑ i ∈ Y', ∑ j ∈ Y', r₂ i * N i j * r₁ j) +
        (1 / 4) * (∑ i ∈ Y', ∑ j ∈ Y', r₂ i * N i j * r₂ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [r₁, r₂]; ring
    rw [hcomb, hsym]; ring
  have hmidα : |(α₁ + α₂) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    linarith [abs_add_le α₁ α₂]
  have hmidβ : |(β₁ + β₂) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    linarith [abs_add_le β₁ β₂]
  have q1 := hQ α₁ β₁ hα₁ hβ₁
  have q2 := hQ α₂ β₂ hα₂ hβ₂
  have qm := hQ ((α₁ + α₂) / 2) ((β₁ + β₂) / 2) hmidα hmidβ
  rw [hid]
  set S_m := ∑ i ∈ Y', ∑ j ∈ Y',
    (((α₁ + α₂) / 2) * D i + ((β₁ + β₂) / 2) * E i) * N i j *
      (((α₁ + α₂) / 2) * D j + ((β₁ + β₂) / 2) * E j)
  set S_1 := ∑ i ∈ Y', ∑ j ∈ Y', r₁ i * N i j * r₁ j
  set S_2 := ∑ i ∈ Y', ∑ j ∈ Y', r₂ i * N i j * r₂ j
  have h1 := abs_sub (2 * S_m - 1 / 2 * S_1) (1 / 2 * S_2)
  have h2 := abs_sub (2 * S_m) (1 / 2 * S_1)
  have h3 : |2 * S_m| = 2 * |S_m| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have h4 : |1 / 2 * S_1| = 1 / 2 * |S_1| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have h5 : |1 / 2 * S_2| = 1 / 2 * |S_2| := by rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

/-- Combining two Gibbs exponential moments via AM–GM (`c = min c₁ c₂ / 2`). -/
private theorem hcE_exp_add {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    {c₁ c₂ M₁ M₂ : ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {f₁ f₂ : Finset V → ℝ} (hf₁ : ∀ J, 0 ≤ f₁ J) (hf₂ : ∀ J, 0 ≤ f₂ J)
    (h₁ : SCClock.hcE H b univ (fun J => Real.exp (c₁ * f₁ J)) ≤ Real.exp M₁)
    (h₂ : SCClock.hcE H b univ (fun J => Real.exp (c₂ * f₂ J)) ≤ Real.exp M₂) :
    SCClock.hcE H b univ (fun J => Real.exp ((min c₁ c₂ / 2) * (f₁ J + f₂ J))) ≤
      Real.exp (M₁ + M₂) := by
  set c := min c₁ c₂
  have hZpos : 0 < SCClock.Zw H b univ := by
    unfold SCClock.Zw
    have h0 : (∅ : Finset V) ∈ indepSets H univ :=
      SCClock.mem_indepSets.2 ⟨empty_subset _, fun v hv => absurd hv (notMem_empty v)⟩
    have hterm : (0 : ℝ) < ∏ v ∈ (∅ : Finset V), b v := by simp
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun J => ∏ v ∈ J, b v)
        (fun J _ => Finset.prod_nonneg fun v _ => hb v) h0)
  have hpt : ∀ J : Finset V, Real.exp ((c / 2) * (f₁ J + f₂ J)) ≤
      (Real.exp (c₁ * f₁ J) + Real.exp (c₂ * f₂ J)) / 2 := fun J => by
    have e : Real.exp ((c / 2) * (f₁ J + f₂ J)) =
        Real.exp ((c / 2) * f₁ J) * Real.exp ((c / 2) * f₂ J) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : Real.exp ((c / 2) * f₁ J) ^ 2 ≤ Real.exp (c₁ * f₁ J) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₁ := min_le_left _ _
      have := hf₁ J; push_cast; nlinarith
    have a2 : Real.exp ((c / 2) * f₂ J) ^ 2 ≤ Real.exp (c₂ * f₂ J) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have : c ≤ c₂ := min_le_right _ _
      have := hf₂ J; push_cast; nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.exp ((c / 2) * f₁ J) - Real.exp ((c / 2) * f₂ J))]
  have hmono : SCClock.hcE H b univ (fun J => Real.exp ((c / 2) * (f₁ J + f₂ J))) ≤
      (SCClock.hcE H b univ (fun J => Real.exp (c₁ * f₁ J)) +
        SCClock.hcE H b univ (fun J => Real.exp (c₂ * f₂ J))) / 2 := by
    unfold SCClock.hcE
    rw [← add_div, div_div, ← Finset.sum_add_distrib]
    have hnum : ∑ J ∈ indepSets H univ, (∏ v ∈ J, b v) * Real.exp ((c / 2) * (f₁ J + f₂ J)) ≤
        (∑ J ∈ indepSets H univ,
          ((∏ v ∈ J, b v) * Real.exp (c₁ * f₁ J) + (∏ v ∈ J, b v) * Real.exp (c₂ * f₂ J))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun J _ => ?_
      have hw : 0 ≤ ∏ v ∈ J, b v := Finset.prod_nonneg fun v _ => hb v
      have := mul_le_mul_of_nonneg_left (hpt J) hw
      linarith
    rw [div_le_div_iff₀ hZpos (by positivity)]
    have hdiv2 : (∑ J ∈ indepSets H univ,
        ((∏ v ∈ J, b v) * Real.exp (c₁ * f₁ J) + (∏ v ∈ J, b v) * Real.exp (c₂ * f₂ J))) / 2 *
        (SCClock.Zw H b univ * 2) =
        (∑ J ∈ indepSets H univ,
          ((∏ v ∈ J, b v) * Real.exp (c₁ * f₁ J) + (∏ v ∈ J, b v) * Real.exp (c₂ * f₂ J))) *
        SCClock.Zw H b univ := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ SCClock.Zw H b univ * 2 by positivity)]
  have h1' : Real.exp M₁ ≤ Real.exp (M₁ + M₂) := Real.exp_le_exp.2 (by linarith)
  have h2' : Real.exp M₂ ≤ Real.exp (M₁ + M₂) := Real.exp_le_exp.2 (by linarith)
  linarith

end Helpers

/-- **Target T4** (`sparse.md:235–240`, `chain.md:167`): pointwise `(S15)` linear bound from
`S5Shape` and two real probes. -/
theorem s15_probe_local : S15ProbeLocalStmt := N.s15_probe_local

section Targets

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **Target T1** (`chain.md:50`, `sparse.md:257`): exact mean and covariance of `AH.statLaw d t`. -/
theorem statChain_cov : StatCovExactStmt d := N.stat_cov_exact hd

/-- **Target T2** (`sparse.md:259–260`, `chain.md:66` `(R3)`): sub-Gaussian concentration for the
stationary two-state chain `AH.statLaw d t`. -/
theorem statChain_azuma : StatAzumaStmt d :=
  N.stat_azuma hd (N.stat_ker_bridge hd) (N.stat_coupling_doob hd) N.young_geom_sq

/-- **Target T3** (`sparse.md:259–260`, `pivots.md:85–88`): sub-Gaussian concentration for
block-Lipschitz functionals of the product chain `(I, ξ)`. -/
theorem prodChain_azuma : ProdAzumaStmt d :=
  N.prod_azuma hd (statChain_azuma hd)

/-- **Target T5** (`sparse.md:243–268`, `pivots.md:88–91`): local `(S16)` and `(S17)` at one
observation. -/
theorem s16_s17_local : S16S17LocalStmt d :=
  N.s16_s17_local hd
    (N.emit_lin_quad_mom hd (prodChain_azuma hd) (N.prod_cov_bound hd (statChain_cov hd)))
    N.logseg_rem_diff N.abs_sum_exp_mom

/-- Local helper export: `SCSparse.Fw` is multiaffine, real-positive on `[0,1]^{Y'}` with real `μ`
(`sparse.md:17–23`). -/
theorem fw_real_pos : FwRealPosStmt d := N.fw_real_pos hd

/-- Local helper export: departure owner `ordOwnerNat`, assignment with `lagD = natDist`, and
`|dirD|, |dirE| ≤ 1` (`sparse.md:231,257–258`). -/
theorem ord_owner_asg : OrdOwnerAsgStmt d := N.ord_owner_asg hd

/-- **Target T6 (primary): `SPARSE-EMIT`** (`sparse.md` §7, (S15)–(S17); `chain.md:167`;
`pivots.md:81–91`), for every admissible reference `u` with `u_i = p₀` on `Y'` and arbitrary
omitted-root labels `u_i ∈ [0, 1−a] ∪ {1}` on `X ∖ Y'`, with `L₀, a₀, cZ, C₁, c', C₃, C_15, Z, B, A_ω`
independent of `(b, R, M_R)`. -/
theorem sparse_emit {m : ℕ} (Qd : AH.Quadrature d m)
    (H_core : SCSparse.SparseCoreStmt d) (H_I8 : SCInterp.I8Stmt d Qd) :
    SparseEmitStmt d Qd := by
  intro a ha
  obtain ⟨L₀, hCoreL⟩ := H_core a ha
  obtain ⟨c8, C18, C8, hc8, hC8, hI8⟩ := H_I8
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ, cCore, C1Core, c', C3Core, C5, C6, κ, hτ, hcCore, hc', hC3Core, hC5, hC6, hκ, hCore⟩ :=
    hCoreL L hL
  refine ⟨τ, hτ, fun aT haT haTτ => ?_⟩
  set Clin : ℝ := 1 / aT + (aT / 2) * C8 + C5 * aT with hClin_def
  have hClin0 : 0 ≤ Clin := by positivity
  set C15 : ℝ := max (2 * Clin) (3 * C8) with hC15_def
  have hC15 : 0 ≤ C15 := le_trans (by positivity) (le_max_left _ _)
  let hpack : ∀ (b R : ℕ) (M_R : ℝ),
      ∃ p : ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
        0 < p.1 ∧ 0 ≤ p.2.1 ∧
        (0 ≤ M_R →
          ∀ (t : ℕ) (V β : Type) [Fintype V] [DecidableEq V] [Fintype β]
            (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
            ∀ (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ)
              (N K : V → V → ℝ) (kS : V → ℝ) (Aω : ℝ),
            1 ≤ Aω →
            SCSparse.IsMultiAffine Y' F → RealPosOn Y' F →
            (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) →
            SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C5 Aω →
            (∀ i ∈ Y', own i < t) →
            (∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ d) →
            (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i j, 0 ≤ K i j) →
            (∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) →
            ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω →
            ∑ i ∈ Y', kS i ^ 2 ≤ C6 * Aω →
            (∀ q : ℝ, 0 ≤ q → q < 1 →
              ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (own i) (own j) * K i j ≤ C6 / (1 - q) * Aω) →
            (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
            ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
            (∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1) →
            (∀ i ∈ Y', emitMean d t R ν own Y0 i = u i) →
            ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
            (∀ r, ∀ i ∈ Y', ∀ x w, |Rvec r i x w| ≤ M_R) →
            S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) N
              (fun r i => emitMean d t R ν own (Rvec r) i) C15 Aω →
            S16S17Concl d t R b ν Y' F u own Y0 Rvec Aω p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.1) :=
    fun b R M_R => by
      by_cases hM : 0 ≤ M_R
      · obtain ⟨c_v, C_T, C_f, C_tilt, C_17, hcv, hC17, hLoc⟩ :=
          s16_s17_local hd b R d τ C5 C6 C15 M_R hτ hC5 hC6 hC15 hM
        exact ⟨(c_v, C_17, C_T, C_f, C_tilt), hcv, hC17, fun _ => hLoc⟩
      · exact ⟨(1, 0, fun _ => 0, fun _ => 0, fun _ => 0), zero_lt_one, le_rfl,
          fun h => absurd h hM⟩
  let pkg : ℕ → ℕ → ℝ → ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) := fun b R M_R => (hpack b R M_R).choose
  refine ⟨min cCore c8 / 2, max C1Core C18, c', max C3Core c', C15,
    fun b R M_R => (pkg b R M_R).1,
    fun b R M_R => (pkg b R M_R).2.1,
    fun b R M_R => (pkg b R M_R).2.2.1,
    fun b R M_R => (pkg b R M_R).2.2.2.1,
    fun b R M_R => (pkg b R M_R).2.2.2.2,
    by have := lt_min hcCore hc8; linarith, hc', le_trans hC3Core (le_max_left _ _), hC15,
    fun b R M_R _ => ⟨(hpack b R M_R).choose_spec.1, (hpack b R M_R).choose_spec.2.1⟩, ?_⟩
  intro V _ _ P n hn t
  obtain ⟨Zcore, hZcore, hZcoreW⟩ := hCore V P n hn t
  obtain ⟨Z8, hZ8, hZ8W⟩ := hI8 V P n hn t
  have hZcoreA := augCharge_of_isCharge hd Qd hZcore
  have hZ := augCharge_add hcCore hc8 hZcoreA hZ8
  refine ⟨fun w ρ => Zcore w + Z8 w ρ, hZ, ?_⟩
  intro w hw ρ
  dsimp only
  intro par hpar Y' hY' hFar u huY' huAdm
  have hY'X : Y' ⊆ SCForest.exX P (SCGreen.barePath P w) := hY'.trans (SCInterp.ordRoots_subset P w)
  have hpre : SCGreen.wpre w t le_rfl = w := SCInterp.wpre_self w
  have hwpre : P.bareLiveP t (SCGreen.wpre w t le_rfl) := by rwa [hpre]
  obtain ⟨Bcore, hBcore1, hBcore3, hBcoreω⟩ :=
    hZcoreW w t le_rfl hwpre par (by rwa [hpre]) Y' Y' subset_rfl (by rwa [hpre]) (by rwa [hpre])
      u (by rwa [hpre])
  simp only [hpre] at hBcore1 hBcore3 hBcoreω
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set Dset := SCArms.crowdSet H X par L
  obtain ⟨hOwnLt, hOwnCap, ⟨asg, hAsg, hLagEq⟩, hDEbd⟩ := N.ord_owner_asg hd V P w hw
  refine ⟨fun ω => Bcore ω + Z8 w ρ, fun ω => by linarith [hBcore1 ω], ?_, ?_⟩
  · -- (S3) moment for `B ω = Bcore ω + Z8 w ρ`
    have hfun : (fun I : Finset V => Real.exp (c' * (Bcore (I ∩ Dset) + Z8 w ρ))) =
        (fun I : Finset V => Real.exp (c' * Z8 w ρ) * Real.exp (c' * Bcore (I ∩ Dset))) := by
      funext I; rw [← Real.exp_add]; ring_nf
    rw [hfun, hcE_mul_left]
    refine (mul_le_mul_of_nonneg_left hBcore3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hZ8_0 : (0 : ℝ) ≤ Z8 w ρ := by linarith [hZ8.1 w ρ]
    have hZc_0 : (0 : ℝ) ≤ Zcore w + ((X \ Y').card : ℝ) := by
      linarith [hZcore.1 w, Nat.cast_nonneg (α := ℝ) (X \ Y').card]
    have h1 : c' * Z8 w ρ ≤ max C3Core c' * Z8 w ρ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hZ8_0
    have h2 : C3Core * (Zcore w + ((X \ Y').card : ℝ)) ≤
        max C3Core c' * (Zcore w + ((X \ Y').card : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hZc_0
    linarith
  · -- Per-observation (S15) and (S16)–(S17)
    intro ω
    dsimp only
    intro b R M_R hMR β _ ν hν Y0 hY0 hY0m Rvec hRbd hRmean
    set F := SCSparse.Fw H X d u Y' Dset ω
    set A0 := Bcore ω + ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2
    set psum := probeSum P Qd w ρ par L u Y' ω aT
    set Aω := Bcore ω + Z8 w ρ + ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 + psum
    have hpsum0 : 0 ≤ psum := probeSum_nonneg P Qd w ρ par L u Y' ω aT
    have hμsq0 : 0 ≤ ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hZcore1 : 1 ≤ Zcore w := hZcore.1 w
    have hZ81 : 1 ≤ Z8 w ρ := hZ8.1 w ρ
    have hcard0 : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    have hBcore_ge : 1 ≤ Bcore ω := by linarith [hBcore1 ω]
    have hA0_nonneg : 0 ≤ A0 := by linarith
    have hA0_le : A0 ≤ Aω := by dsimp only [A0, Aω]; linarith
    have hAω1 : 1 ≤ Aω := by dsimp only [Aω]; linarith
    have hZ8card_le : Z8 w ρ + ((X \ Y').card : ℝ) ≤ Aω := by
      dsimp only [Aω]; linarith [hBcore1 ω]
    have hBcore_le : Bcore ω ≤ Aω := by dsimp only [Aω]; linarith
    have hμsq_le : ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω := by
      dsimp only [Aω]; linarith
    obtain ⟨hCoreAt, -, hK2, hLag⟩ := hBcoreω ω
    have hne : ∀ y, SCSparse.InDom τ Y' y → F y ≠ 0 := hCoreAt.1
    have hS5_0 : SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τ C5 A0 :=
      hCoreAt.2.2.2.2.1
    have hS5 : SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τ C5 Aω :=
      s5Shape_mono hC5 hA0_le hS5_0
    have hact0 : ∀ v, 0 ≤ SCArms.extAct d X u v := extAct_nonneg_of_labelsAdm hd ha huAdm
    have hu01 : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 := fun i hi =>
      ⟨(huAdm.1 i hi).1, by linarith [(huAdm.1 i hi).2]⟩
    obtain ⟨hMA, hRPos, hGradIm⟩ := N.fw_real_pos hd V H X u Y' Dset ω hact0 hu01
    have hQ : ∀ α β_c : ℝ, |α| ≤ 1 → |β_c| ≤ 1 →
        |∑ i ∈ Y', ∑ j ∈ Y', (α * SCInterp.dirD P Qd w ρ i + β_c * SCInterp.dirE P Qd w ρ i) *
          SCForest.NMat H X d par i j *
          (α * SCInterp.dirD P Qd w ρ j + β_c * SCInterp.dirE P Qd w ρ j)| ≤ C8 * Aω := by
      intro α β_c hα hβ_c
      have h8 := hZ8W w hw ρ par hpar Y' hY' 0 α β_c (by norm_num) hα hβ_c
      simp only [zero_add] at h8
      exact h8.trans (mul_le_mul_of_nonneg_left hZ8card_le hC8)
    have hD_lin : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
      have hp := s15_probe_local V Y' F u (SCForest.NMat H X d par) τ C5 A0 aT hτ hC5
        hA0_nonneg haT haTτ (fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩) hGradIm hS5_0
        (SCInterp.dirD P Qd w ρ) (fun i hi => (hDEbd Qd ρ i (hY' hi)).1)
      have hqD : |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirD P Qd w ρ i * SCForest.NMat H X d par i j *
          SCInterp.dirD P Qd w ρ j| ≤ C8 * Aω := by
        simpa using hQ 1 0 (by norm_num) (by norm_num)
      have hterm0 : max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) *
            (SCInterp.dirD P Qd w ρ i : ℂ))‖) +
          max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) *
            (SCInterp.dirD P Qd w ρ i : ℂ))‖) ≤ psum := by
        dsimp only [psum, probeSum]
        rw [Fin.sum_univ_four]
        have h0 : (fun i => (u i : ℂ) + ((SCInterp.testPt aT 0).1 : ℂ) *
              (SCInterp.dirD P Qd w ρ i : ℂ) + ((SCInterp.testPt aT 0).2 : ℂ) *
              (SCInterp.dirE P Qd w ρ i : ℂ)) =
            (fun i => (u i : ℂ) + (aT : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ)) := by
          funext i; simp [SCInterp.testPt]
        have h1 : (fun i => (u i : ℂ) + ((SCInterp.testPt aT 1).1 : ℂ) *
              (SCInterp.dirD P Qd w ρ i : ℂ) + ((SCInterp.testPt aT 1).2 : ℂ) *
              (SCInterp.dirE P Qd w ρ i : ℂ)) =
            (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ)) := by
          funext i; simp [SCInterp.testPt]
        rw [h0, h1]
        linarith [le_max_left (0 : ℝ) (Real.log ‖F (fun i => (u i : ℂ) +
            ((SCInterp.testPt aT 2).1 : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
            ((SCInterp.testPt aT 2).2 : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ))‖),
          le_max_left (0 : ℝ) (Real.log ‖F (fun i => (u i : ℂ) +
            ((SCInterp.testPt aT 3).1 : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
            ((SCInterp.testPt aT 3).2 : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ))‖)]
      have hpsum_le : psum ≤ Aω := by dsimp only [Aω]; linarith
      calc _ ≤ (1 / aT) * psum + (aT / 2) * (C8 * Aω) + C5 * aT * A0 := by
            nlinarith [div_pos one_pos haT, hp, hterm0, hqD]
        _ ≤ (1 / aT) * Aω + (aT / 2) * (C8 * Aω) + C5 * aT * Aω := by
            have h1 : (1 / aT) * psum ≤ (1 / aT) * Aω :=
              mul_le_mul_of_nonneg_left hpsum_le (by positivity)
            have h2 : C5 * aT * A0 ≤ C5 * aT * Aω :=
              mul_le_mul_of_nonneg_left hA0_le (by positivity)
            linarith
        _ = Clin * Aω := by rw [hClin_def]; ring
    have hE_lin : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
      have hp := s15_probe_local V Y' F u (SCForest.NMat H X d par) τ C5 A0 aT hτ hC5
        hA0_nonneg haT haTτ (fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩) hGradIm hS5_0
        (SCInterp.dirE P Qd w ρ) (fun i hi => (hDEbd Qd ρ i (hY' hi)).2)
      have hqE : |∑ i ∈ Y', ∑ j ∈ Y', SCInterp.dirE P Qd w ρ i * SCForest.NMat H X d par i j *
          SCInterp.dirE P Qd w ρ j| ≤ C8 * Aω := by
        simpa using hQ 0 1 (by norm_num) (by norm_num)
      have hterm0 : max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) *
            (SCInterp.dirE P Qd w ρ i : ℂ))‖) +
          max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) *
            (SCInterp.dirE P Qd w ρ i : ℂ))‖) ≤ psum := by
        dsimp only [psum, probeSum]
        rw [Fin.sum_univ_four]
        have h2 : (fun i => (u i : ℂ) + ((SCInterp.testPt aT 2).1 : ℂ) *
              (SCInterp.dirD P Qd w ρ i : ℂ) + ((SCInterp.testPt aT 2).2 : ℂ) *
              (SCInterp.dirE P Qd w ρ i : ℂ)) =
            (fun i => (u i : ℂ) + (aT : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ)) := by
          funext i; simp [SCInterp.testPt]
        have h3 : (fun i => (u i : ℂ) + ((SCInterp.testPt aT 3).1 : ℂ) *
              (SCInterp.dirD P Qd w ρ i : ℂ) + ((SCInterp.testPt aT 3).2 : ℂ) *
              (SCInterp.dirE P Qd w ρ i : ℂ)) =
            (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ)) := by
          funext i; simp [SCInterp.testPt]
        rw [h2, h3]
        linarith [le_max_left (0 : ℝ) (Real.log ‖F (fun i => (u i : ℂ) +
            ((SCInterp.testPt aT 0).1 : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
            ((SCInterp.testPt aT 0).2 : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ))‖),
          le_max_left (0 : ℝ) (Real.log ‖F (fun i => (u i : ℂ) +
            ((SCInterp.testPt aT 1).1 : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
            ((SCInterp.testPt aT 1).2 : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ))‖)]
      have hpsum_le : psum ≤ Aω := by dsimp only [Aω]; linarith
      calc _ ≤ (1 / aT) * psum + (aT / 2) * (C8 * Aω) + C5 * aT * A0 := by
            nlinarith [div_pos one_pos haT, hp, hterm0, hqE]
        _ ≤ (1 / aT) * Aω + (aT / 2) * (C8 * Aω) + C5 * aT * Aω := by
            have h1 : (1 / aT) * psum ≤ (1 / aT) * Aω :=
              mul_le_mul_of_nonneg_left hpsum_le (by positivity)
            have h2 : C5 * aT * A0 ≤ C5 * aT * Aω :=
              mul_le_mul_of_nonneg_left hA0_le (by positivity)
            linarith
        _ = Clin * Aω := by rw [hClin_def]; ring
    have hS15 : S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) (SCForest.NMat H X d par)
        (fun r i => emitMean d t R ν (ordOwnerNat P w) (Rvec r) i) C15 Aω := by
      refine ⟨fun r => ?_, fun r₁ r₂ => ?_⟩
      · obtain ⟨α_r, β_r, hα, hβ, hrm⟩ := hRmean r
        have heq : ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (emitMean d t R ν (ordOwnerNat P w) (Rvec r) i : ℂ) =
            (α_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                (SCInterp.dirD P Qd w ρ i : ℂ) +
              (β_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                (SCInterp.dirE P Qd w ρ i : ℂ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hrm i hi]; push_cast; ring
        rw [heq]
        have h1 : ‖(α_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |α_r| * ‖_‖ ≤ 1 * (Clin * Aω) :=
                mul_le_mul hα hD_lin (norm_nonneg _) zero_le_one
            _ = Clin * Aω := one_mul _
        have h2 : ‖(β_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |β_r| * ‖_‖ ≤ 1 * (Clin * Aω) :=
                mul_le_mul hβ hE_lin (norm_nonneg _) zero_le_one
            _ = Clin * Aω := one_mul _
        calc _ ≤ ‖(α_r : ℂ) * _‖ + ‖(β_r : ℂ) * _‖ := norm_add_le _ _
          _ ≤ 2 * Clin * Aω := by linarith
          _ ≤ C15 * Aω := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      · obtain ⟨α₁, β₁, hα₁, hβ₁, hrm₁⟩ := hRmean r₁
        obtain ⟨α₂, β₂, hα₂, hβ₂, hrm₂⟩ := hRmean r₂
        have heq : ∑ i ∈ Y', ∑ j ∈ Y', emitMean d t R ν (ordOwnerNat P w) (Rvec r₁) i *
            SCForest.NMat H X d par i j * emitMean d t R ν (ordOwnerNat P w) (Rvec r₂) j =
            ∑ i ∈ Y', ∑ j ∈ Y', (α₁ * SCInterp.dirD P Qd w ρ i + β₁ * SCInterp.dirE P Qd w ρ i) *
              SCForest.NMat H X d par i j *
              (α₂ * SCInterp.dirD P Qd w ρ j + β₂ * SCInterp.dirE P Qd w ρ j) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [hrm₁ i hi, hrm₂ j hj]
        rw [heq]
        have hp := symm_quad_polar Y' (SCForest.NMat H X d par) (NMat_symm H X d par)
          (SCInterp.dirD P Qd w ρ) (SCInterp.dirE P Qd w ρ) (C8 * Aω) hQ hα₁ hβ₁ hα₂ hβ₂
        calc _ ≤ 3 * (C8 * Aω) := hp
          _ = 3 * C8 * Aω := by ring
          _ ≤ C15 * Aω := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    refine ⟨hS15, ?_⟩
    -- Apply `s16_s17_local` via `pkg b R M_R`
    refine (hpack b R M_R).choose_spec.2.2 hMR t V β ν hν Y' F u (ordOwnerNat P w)
      (SCForest.NMat H X d par) (SCSparse.KMat H X d par 0) (SCSparse.kStar H X d par 0) Aω hAω1
      hMA hRPos hne hS5
      (fun i hi => hOwnLt i (hY' hi))
      (fun k => (Finset.card_le_card (Finset.filter_subset_filter _ hY')).trans (hOwnCap k))
      (NMat_symm H X d par) (abs_NMat_le_KMat H X d par) (KMat_nonneg H X d par 0)
      (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hY'X fun j _ _ => KMat_nonneg H X d par 0 i j)
      hμsq_le ?_ ?_ (fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩)
      Y0 hY0 (fun i hi => by rw [hY0m i hi, huY' i hi]) Rvec hRbd hS15
    · -- `Σ_{Y'} (kStar 0)² ≤ C6 * Aω`
      have hk := hK2 0
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero] at hk
      calc ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2
          ≤ ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hY'X fun _ _ _ => sq_nonneg _
        _ ≤ C6 * Bcore ω := hk
        _ ≤ C6 * Aω := mul_le_mul_of_nonneg_left hBcore_le hC6
    · -- Lag sum on `Y'`
      intro q hq0 hq1
      have hlag := hLag asg hAsg q hq0 hq1
      have hcongr : ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (ordOwnerNat P w i) (ordOwnerNat P w j) *
            SCSparse.KMat H X d par 0 i j =
          ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          rw [hLagEq i (hY' hi) j (hY' hj)]
      rw [hcongr]
      have hsub : ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j ≤
          ∑ i ∈ X, ∑ j ∈ X, q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hY'X ?_ |> fun h1 =>
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hY'X fun j _ _ =>
            mul_nonneg (pow_nonneg hq0 _) (KMat_nonneg H X d par 0 i j)).trans h1
        intro i _ _
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (pow_nonneg hq0 _) (KMat_nonneg H X d par 0 i j)
      calc _ ≤ C6 / (1 - q) * Bcore ω := hsub.trans hlag
        _ ≤ C6 / (1 - q) * Aω :=
          mul_le_mul_of_nonneg_left hBcore_le (div_nonneg hC6 (by linarith))

/-- **Target T7 (`(I9)`-pin interface)**: `SPARSE-EMIT` on hard pins `U ⊆ X ∖ Y'`, consuming
`SCInterp.I9Stmt` and `SCInterp.I8CStmt` directly alongside `SCSparse.SparseCoreStmt`, including
the `(S3)` Gibbs moment bound on `B` and `(b, R, M_R)`-independent `L₀, a₀, Z, B, A_ω`. -/
theorem sparse_emit_i9 {m : ℕ} (Qd : AH.Quadrature d m)
    (H_core : SCSparse.SparseCoreStmt d) (H_I8C : SCInterp.I8CStmt d Qd)
    (H_I9 : SCInterp.I9Stmt d Qd) : SparseEmitI9Stmt d Qd := by
  obtain ⟨L₀c, hCoreL⟩ := H_core (1 / 2) (by norm_num)
  obtain ⟨c8, C18, C8, hc8, hC8, hI8C⟩ := H_I8C
  obtain ⟨L₀9, hI9L⟩ := H_I9
  refine ⟨max L₀c L₀9, fun L hL => ?_⟩
  obtain ⟨τ, cCore, C1Core, c', C3Core, C5, C6, κ, hτ, hcCore, hc', hC3Core, hC5, hC6, hκ, hCore⟩ :=
    hCoreL L (le_of_max_le_left hL)
  obtain ⟨a₀, ha₀, hI9a⟩ := hI9L L (le_of_max_le_right hL)
  refine ⟨a₀, ha₀, fun aT haT haTa => ?_⟩
  obtain ⟨c9, C19, c'9, C39, Clin, v₀, hc9, hc'9, hC39, hClin, hv₀, hI9⟩ := hI9a aT haT haTa
  set C15 : ℝ := max (2 * Clin) (3 * C8) with hC15_def
  have hC15 : 0 ≤ C15 := le_trans (by positivity) (le_max_left _ _)
  let hpack : ∀ (b R : ℕ) (M_R : ℝ),
      ∃ p : ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
        0 < p.1 ∧ 0 ≤ p.2.1 ∧
        (0 ≤ M_R →
          ∀ (t : ℕ) (V β : Type) [Fintype V] [DecidableEq V] [Fintype β]
            (ν : Fin (t + R) → β → ℝ), IsProbFamily ν →
            ∀ (Y' : Finset V) (F : (V → ℂ) → ℂ) (u : V → ℝ) (own : V → ℕ)
              (N K : V → V → ℝ) (kS : V → ℝ) (Aω : ℝ),
            1 ≤ Aω →
            SCSparse.IsMultiAffine Y' F → RealPosOn Y' F →
            (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) →
            SCSparse.S5Shape Y' F (SCSparse.cl u) N τ C5 Aω →
            (∀ i ∈ Y', own i < t) →
            (∀ l : Fin t, (Y'.filter (fun i => own i = l.1)).card ≤ d) →
            (∀ i j, N i j = N j i) → (∀ i j, |N i j| ≤ K i j) → (∀ i j, 0 ≤ K i j) →
            (∀ i ∈ Y', ∑ j ∈ Y', K i j ≤ kS i) →
            ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω →
            ∑ i ∈ Y', kS i ^ 2 ≤ C6 * Aω →
            (∀ q : ℝ, 0 ≤ q → q < 1 →
              ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (own i) (own j) * K i j ≤ C6 / (1 - q) * Aω) →
            (∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) →
            ∀ (Y0 : V → Bool → (Fin R → β) → ℝ),
            (∀ i ∈ Y', ∀ x w, 0 ≤ Y0 i x w ∧ Y0 i x w ≤ 1) →
            (∀ i ∈ Y', emitMean d t R ν own Y0 i = u i) →
            ∀ (Rvec : Fin b → V → Bool → (Fin R → β) → ℝ),
            (∀ r, ∀ i ∈ Y', ∀ x w, |Rvec r i x w| ≤ M_R) →
            S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) N
              (fun r i => emitMean d t R ν own (Rvec r) i) C15 Aω →
            S16S17Concl d t R b ν Y' F u own Y0 Rvec Aω p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.1) :=
    fun b R M_R => by
      by_cases hM : 0 ≤ M_R
      · obtain ⟨c_v, C_T, C_f, C_tilt, C_17, hcv, hC17, hLoc⟩ :=
          s16_s17_local hd b R d τ C5 C6 C15 M_R hτ hC5 hC6 hC15 hM
        exact ⟨(c_v, C_17, C_T, C_f, C_tilt), hcv, hC17, fun _ => hLoc⟩
      · exact ⟨(1, 0, fun _ => 0, fun _ => 0, fun _ => 0), zero_lt_one, le_rfl,
          fun h => absurd h hM⟩
  let pkg : ℕ → ℕ → ℝ → ℝ × ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) := fun b R M_R => (hpack b R M_R).choose
  have hcCore9 : 0 < min cCore c9 / 2 := by have := lt_min hcCore hc9; linarith
  set c'tot : ℝ := min c' c'9 / 2 with hc'tot_def
  have hc'tot : 0 < c'tot := by have := lt_min hc' hc'9; linarith
  set C3tot : ℝ := C3Core + C39 + c'tot with hC3tot_def
  have hC3tot : 0 ≤ C3tot := by linarith
  refine ⟨min (min cCore c9 / 2) c8 / 2, max (max C1Core C19) C18, c'tot, C3tot, C15,
    fun b R M_R => (pkg b R M_R).1,
    fun b R M_R => (pkg b R M_R).2.1,
    fun b R M_R => (pkg b R M_R).2.2.1,
    fun b R M_R => (pkg b R M_R).2.2.2.1,
    fun b R M_R => (pkg b R M_R).2.2.2.2,
    by have := lt_min hcCore9 hc8; linarith, hc'tot, hC3tot, hC15,
    fun b R M_R _ => ⟨(hpack b R M_R).choose_spec.1, (hpack b R M_R).choose_spec.2.1⟩, ?_⟩
  intro V _ _ P n hn t
  obtain ⟨Zcore, hZcore, hZcoreW⟩ := hCore V P n hn t
  obtain ⟨Z9, hZ9, hZ9W⟩ := hI9 V P n hn t
  obtain ⟨Z8, hZ8, hZ8W⟩ := hI8C V P n hn t
  have hZcoreA := augCharge_of_isCharge hd Qd hZcore
  have hZ := augCharge_add hcCore9 hc8 (augCharge_add hcCore hc9 hZcoreA hZ9) hZ8
  refine ⟨fun w ρ => Zcore w + Z9 w ρ + Z8 w ρ, hZ, ?_⟩
  intro w hw ρ
  dsimp only
  intro par hpar Y' hY' hFar U hU
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set Dset := SCArms.crowdSet H X par L
  set u := SCInterp.pinGlue Y' (SCInterp.rootLabR P Qd w ρ 0 0) U
  have hY'X : Y' ⊆ X := hY'.trans (SCInterp.ordRoots_subset P w)
  have hpre : SCGreen.wpre w t le_rfl = w := SCInterp.wpre_self w
  have hwpre : P.bareLiveP t (SCGreen.wpre w t le_rfl) := by rwa [hpre]
  have huAdm : SCArms.LabelsAdm (1 / 2) X Y' Y' u := labelsAdm_pinGlue_p0 hd P Qd w ρ X Y' U
  obtain ⟨Bcore, hBcore1, hBcore3, hBcoreω⟩ :=
    hZcoreW w t le_rfl hwpre par (by rwa [hpre]) Y' Y' subset_rfl (by rwa [hpre]) (by rwa [hpre])
      u (by rwa [hpre])
  simp only [hpre] at hBcore1 hBcore3 hBcoreω
  obtain ⟨B9, hB91, hB93, hB9ω⟩ := hZ9W w hw ρ par hpar Y' hY' hFar 0 le_rfl zero_le_one U hU
  obtain ⟨hOwnLt, hOwnCap, ⟨asg, hAsg, hLagEq⟩, -⟩ := N.ord_owner_asg hd V P w hw
  have hact0 : ∀ v, 0 ≤ SCArms.extAct d X u v := extAct_nonneg_of_labelsAdm hd (by norm_num) huAdm
  refine ⟨fun ω => Bcore ω + B9 ω + Z8 w ρ, fun ω => ?_, ?_, ?_⟩
  · have hμ9 : 0 ≤ ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' Dset ω) i (SCSparse.cl u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc0 : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    linarith [hBcore1 ω, hB91 ω]
  · -- (S3) Gibbs moment for `B ω = Bcore ω + B9 ω + Z8 w ρ`
    set S_u := ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2
    have hSu0 : 0 ≤ S_u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcard0 : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    have hZcore1 : 1 ≤ Zcore w := hZcore.1 w
    have hZ91 : 1 ≤ Z9 w ρ := hZ9.1 w ρ
    have hZ81 : 1 ≤ Z8 w ρ := hZ8.1 w ρ
    have hBcore_nn : ∀ J : Finset V, 0 ≤ Bcore (J ∩ Dset) := fun J => by linarith [hBcore1 (J ∩ Dset)]
    have hB9_nn : ∀ J : Finset V, 0 ≤ B9 (J ∩ Dset) := fun J => by
      have hμ := Finset.sum_nonneg (s := Y') fun i _ =>
        sq_nonneg ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' Dset (J ∩ Dset)) i (SCSparse.cl u)‖
      linarith [hB91 (J ∩ Dset)]
    have hM1_0 : 0 ≤ C3Core * (Zcore w + ((X \ Y').card : ℝ)) := mul_nonneg hC3Core (by linarith)
    have hM2_0 : 0 ≤ C39 * (Z9 w ρ + ((X \ Y').card : ℝ) + S_u) := mul_nonneg hC39 (by linarith)
    have hcomb := hcE_exp_add H (SCArms.extAct d X u) hact0 hc' hc'9 hM1_0 hM2_0
      hBcore_nn hB9_nn hBcore3 hB93
    have hfun : (fun I : Finset V => Real.exp (c'tot * (Bcore (I ∩ Dset) + B9 (I ∩ Dset) + Z8 w ρ))) =
        (fun I : Finset V => Real.exp (c'tot * Z8 w ρ) *
          Real.exp ((min c' c'9 / 2) * (Bcore (I ∩ Dset) + B9 (I ∩ Dset)))) := by
      funext I; rw [← Real.exp_add, hc'tot_def]; ring_nf
    rw [hfun, hcE_mul_left]
    refine (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : C3Core * (Zcore w + ((X \ Y').card : ℝ)) ≤
        C3Core * (Zcore w + Z9 w ρ + Z8 w ρ + ((X \ Y').card : ℝ) + S_u) :=
      mul_le_mul_of_nonneg_left (by linarith) hC3Core
    have h2 : C39 * (Z9 w ρ + ((X \ Y').card : ℝ) + S_u) ≤
        C39 * (Zcore w + Z9 w ρ + Z8 w ρ + ((X \ Y').card : ℝ) + S_u) :=
      mul_le_mul_of_nonneg_left (by linarith) hC39
    have h3 : c'tot * Z8 w ρ ≤
        c'tot * (Zcore w + Z9 w ρ + Z8 w ρ + ((X \ Y').card : ℝ) + S_u) :=
      mul_le_mul_of_nonneg_left (by linarith) hc'tot.le
    rw [hC3tot_def]; linarith
  · intro ω
    dsimp only
    intro b R M_R hMR β _ ν hν Y0 hY0 hY0m Rvec hRbd hRmean
    set F := SCSparse.Fw H X d u Y' Dset ω
    set psum := probeSum P Qd w ρ par L u Y' ω aT
    set Aω := Bcore ω + B9 ω + Z8 w ρ +
      ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 + psum
    have hpsum0 : 0 ≤ psum := probeSum_nonneg P Qd w ρ par L u Y' ω aT
    have hμsq0 : 0 ≤ ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcard0 : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    have hZcore1 : 1 ≤ Zcore w := hZcore.1 w
    have hZ91 : 1 ≤ Z9 w ρ := hZ9.1 w ρ
    have hZ81 : 1 ≤ Z8 w ρ := hZ8.1 w ρ
    have hBcore_ge : 1 ≤ Bcore ω := by linarith [hBcore1 ω]
    have hB9_ge : 1 ≤ B9 ω := by linarith [hB91 ω]
    have hAω1 : 1 ≤ Aω := by dsimp only [Aω]; linarith
    have hBcore_le : Bcore ω ≤ Aω := by dsimp only [Aω]; linarith
    have hA0_le : Bcore ω + ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω := by
      dsimp only [Aω]; linarith
    have hB9p_le : B9 ω + psum ≤ Aω := by dsimp only [Aω]; linarith
    have hZ8card_le : Z8 w ρ + ((X \ Y').card : ℝ) ≤ Aω := by
      dsimp only [Aω]; linarith [hBcore1 ω]
    have hμsq_le : ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω := by
      dsimp only [Aω]; linarith
    obtain ⟨hCoreAt, -, hK2, hLag⟩ := hBcoreω ω
    have hne : ∀ y, SCSparse.InDom τ Y' y → F y ≠ 0 := hCoreAt.1
    have hS5 : SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τ C5 Aω :=
      s5Shape_mono hC5 hA0_le hCoreAt.2.2.2.2.1
    have hu01 : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 := fun i hi =>
      ⟨(huAdm.1 i hi).1, by linarith [(huAdm.1 i hi).2]⟩
    obtain ⟨hMA, hRPos, -⟩ := N.fw_real_pos hd V H X u Y' Dset ω hact0 hu01
    have hlin9 : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirD P Qd w ρ i : ℂ)‖ +
        ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * (B9 ω + psum) := (hB9ω ω).1
    have hD_lin : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
      have h1 : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
          (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ Clin * (B9 ω + psum) := by
        have hnn : 0 ≤ ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirE P Qd w ρ i : ℂ)‖ := norm_nonneg _
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hB9p_le hClin)
    have hE_lin : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
      have h1 : ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
          (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * (B9 ω + psum) := by
        have hnn : 0 ≤ ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirD P Qd w ρ i : ℂ)‖ := norm_nonneg _
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hB9p_le hClin)
    have hQ : ∀ α β_c : ℝ, |α| ≤ 1 → |β_c| ≤ 1 →
        |∑ i ∈ Y', ∑ j ∈ Y', (α * SCInterp.dirD P Qd w ρ i + β_c * SCInterp.dirE P Qd w ρ i) *
          SCForest.NMat H X d par i j *
          (α * SCInterp.dirD P Qd w ρ j + β_c * SCInterp.dirE P Qd w ρ j)| ≤ C8 * Aω := by
      intro α β_c hα hβ_c
      have h8 := hZ8W w hw ρ par hpar Y' hY' 0 (α : ℂ) (β_c : ℂ) (by simp)
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hα)
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hβ_c)
      have hcast : ‖∑ i ∈ Y', ∑ j ∈ Y',
            ((0 : ℂ) + (α : ℂ) * (SCInterp.dirD P Qd w ρ i : ℂ) +
              (β_c : ℂ) * (SCInterp.dirE P Qd w ρ i : ℂ)) *
            (SCForest.NMat H X d par i j : ℂ) *
            ((0 : ℂ) + (α : ℂ) * (SCInterp.dirD P Qd w ρ j : ℂ) +
              (β_c : ℂ) * (SCInterp.dirE P Qd w ρ j : ℂ))‖ =
          |∑ i ∈ Y', ∑ j ∈ Y', (α * SCInterp.dirD P Qd w ρ i + β_c * SCInterp.dirE P Qd w ρ i) *
            SCForest.NMat H X d par i j *
            (α * SCInterp.dirD P Qd w ρ j + β_c * SCInterp.dirE P Qd w ρ j)| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        congr 1; push_cast; simp
      rw [← hcast]
      exact h8.trans (mul_le_mul_of_nonneg_left hZ8card_le hC8)
    have hS15 : S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) (SCForest.NMat H X d par)
        (fun r i => emitMean d t R ν (ordOwnerNat P w) (Rvec r) i) C15 Aω := by
      refine ⟨fun r => ?_, fun r₁ r₂ => ?_⟩
      · obtain ⟨α_r, β_r, hα, hβ, hrm⟩ := hRmean r
        have heq : ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (emitMean d t R ν (ordOwnerNat P w) (Rvec r) i : ℂ) =
            (α_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                (SCInterp.dirD P Qd w ρ i : ℂ) +
              (β_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
                (SCInterp.dirE P Qd w ρ i : ℂ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hrm i hi]; push_cast; ring
        rw [heq]
        have h1 : ‖(α_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirD P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |α_r| * ‖_‖ ≤ 1 * (Clin * Aω) :=
                mul_le_mul hα hD_lin (norm_nonneg _) zero_le_one
            _ = Clin * Aω := one_mul _
        have h2 : ‖(β_r : ℂ) * ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
            (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ Clin * Aω := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |β_r| * ‖_‖ ≤ 1 * (Clin * Aω) :=
                mul_le_mul hβ hE_lin (norm_nonneg _) zero_le_one
            _ = Clin * Aω := one_mul _
        calc _ ≤ ‖(α_r : ℂ) * _‖ + ‖(β_r : ℂ) * _‖ := norm_add_le _ _
          _ ≤ 2 * Clin * Aω := by linarith
          _ ≤ C15 * Aω := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      · obtain ⟨α₁, β₁, hα₁, hβ₁, hrm₁⟩ := hRmean r₁
        obtain ⟨α₂, β₂, hα₂, hβ₂, hrm₂⟩ := hRmean r₂
        have heq : ∑ i ∈ Y', ∑ j ∈ Y', emitMean d t R ν (ordOwnerNat P w) (Rvec r₁) i *
            SCForest.NMat H X d par i j * emitMean d t R ν (ordOwnerNat P w) (Rvec r₂) j =
            ∑ i ∈ Y', ∑ j ∈ Y', (α₁ * SCInterp.dirD P Qd w ρ i + β₁ * SCInterp.dirE P Qd w ρ i) *
              SCForest.NMat H X d par i j *
              (α₂ * SCInterp.dirD P Qd w ρ j + β₂ * SCInterp.dirE P Qd w ρ j) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [hrm₁ i hi, hrm₂ j hj]
        rw [heq]
        have hp := symm_quad_polar Y' (SCForest.NMat H X d par) (NMat_symm H X d par)
          (SCInterp.dirD P Qd w ρ) (SCInterp.dirE P Qd w ρ) (C8 * Aω) hQ hα₁ hβ₁ hα₂ hβ₂
        calc _ ≤ 3 * (C8 * Aω) := hp
          _ = 3 * C8 * Aω := by ring
          _ ≤ C15 * Aω := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    refine ⟨hS15, ?_⟩
    refine (hpack b R M_R).choose_spec.2.2 hMR t V β ν hν Y' F u (ordOwnerNat P w)
      (SCForest.NMat H X d par) (SCSparse.KMat H X d par 0) (SCSparse.kStar H X d par 0) Aω hAω1
      hMA hRPos hne hS5
      (fun i hi => hOwnLt i (hY' hi))
      (fun k => (Finset.card_le_card (Finset.filter_subset_filter _ hY')).trans (hOwnCap k))
      (NMat_symm H X d par) (abs_NMat_le_KMat H X d par) (KMat_nonneg H X d par 0)
      (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hY'X fun j _ _ => KMat_nonneg H X d par 0 i j)
      hμsq_le ?_ ?_ (fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩)
      Y0 hY0 (fun i hi => by
        rw [hY0m i hi]
        simp [u, SCInterp.pinGlue, SCInterp.rootLabR, hi, pZero_eq_p0]) Rvec hRbd hS15
    · have hk := hK2 0
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero] at hk
      calc ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2
          ≤ ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hY'X fun _ _ _ => sq_nonneg _
        _ ≤ C6 * Bcore ω := hk
        _ ≤ C6 * Aω := mul_le_mul_of_nonneg_left hBcore_le hC6
    · intro q hq0 hq1
      have hlag := hLag asg hAsg q hq0 hq1
      have hcongr : ∑ i ∈ Y', ∑ j ∈ Y', q ^ natDist (ordOwnerNat P w i) (ordOwnerNat P w j) *
            SCSparse.KMat H X d par 0 i j =
          ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          rw [hLagEq i (hY' hi) j (hY' hj)]
      rw [hcongr]
      have hsub : ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j ≤
          ∑ i ∈ X, ∑ j ∈ X, q ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par 0 i j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hY'X ?_ |> fun h1 =>
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hY'X fun j _ _ =>
            mul_nonneg (pow_nonneg hq0 _) (KMat_nonneg H X d par 0 i j)).trans h1
        intro i _ _
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (pow_nonneg hq0 _) (KMat_nonneg H X d par 0 i j)
      calc _ ≤ C6 / (1 - q) * Bcore ω := hsub.trans hlag
        _ ≤ C6 / (1 - q) * Aω :=
          mul_le_mul_of_nonneg_left hBcore_le (div_nonneg hC6 (by linarith))

end Targets

end SCSparseEmit
end CritFPTAS
