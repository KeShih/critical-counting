import CritFPTAS.SCV6N_win_perturb_bound
import CritFPTAS.SCV6N_pushforward_v7_bern
import CritFPTAS.SCV6N_holder_r5_step
import CritFPTAS.SCV6N_mv_v7_coupling
import CritFPTAS.SCV6N_basis_expand_1d
import CritFPTAS.SCV6N_stat_marginal_mean
import CritFPTAS.SCV6N_stat_law_path_act
import CritFPTAS.SCV6N_bare_path_decomp
import CritFPTAS.SCV6N_ext_gibbs_fw
import CritFPTAS.SCV6N_ze_norm_bound
import CritFPTAS.SCV6N_cpoly_v4_v5_poly
import CritFPTAS.SCV6N_exc_expand_bound
import CritFPTAS.SCV6N_emit_decomp_s17

/-!
# SC-V6 assembly (`SCV6Final`)

Restates the 13 frozen nodes of `SCV6Nodes.lean` verbatim, each proved from `SCV6N_<node>.lean` (`<node>_proof`), then the frozen targets of `SCV6.lean`; never imports a skeleton. Design report: `formalization/reports/SCV6-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

section Generic

/-- Window product norm and perturbation bound `|∏ x_r − ∏ b_r| ≤ R(1+ε)^{R−1}ε` (`proof/pivots.md:78`). -/
theorem win_perturb_bound : WinPerturbBoundStmt :=
  win_perturb_bound_proof

/-- Pushforward of the i.i.d. `(V7)` coupling law along `ξ ↦ b ∘ ξ` equals `bernProd s` (`proof/pivots.md:78,88`). -/
theorem pushforward_v7_bern : PushforwardV7BernStmt :=
  pushforward_v7_bern_proof

/-- Finite-space Hölder + Jensen bound for `(R4)/(R5)` and reciprocal power bound (`proof/pivots.md:94–101`). -/
theorem holder_r5_step : HolderR5StepStmt :=
  holder_r5_step_proof

/-- Multivariate extension of `AH.v7_coupling` to independent raw bits of individual degree `≤ D` (`proof/pivots.md:61–72,77–78`). -/
theorem mv_v7_coupling : MvV7CouplingStmt :=
  mv_v7_coupling_proof

end Generic

section Degree

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- One-site and tensor-product expansion in `{1, ℓ_{ε₀}}` with uniform coefficient bounds (`proof/pivots.md:78–80`). -/
theorem basis_expand_1d : BasisExpand1dStmt d :=
  basis_expand_1d_proof hd

/-- Exact marginal mean `p₀` for every coordinate of the stationary pivot chain `AH.statLaw` (`proof/chain.md:50`, `proof/pivots.md:83–85`). -/
theorem stat_marginal_mean : StatMarginalMeanStmt d :=
  stat_marginal_mean_proof hd

/-- Exact path Gibbs activity identity `∏ (λ_c q^{d+1−nPathNb})^{a_k} = (q^{−t}/c_*) statLaw` (`proof/chain.md:99–101`, `proof/pivots.md:74`). -/
theorem stat_law_path_act : StatLawPathActStmt d :=
  stat_law_path_act_proof hd

/-- Live bare-path decomposition, unique ordinary owners, deficit/chord/bad-pivot counts (`proof/pivots.md:3–8,74–76`, `proof/interpolation.md:91`). -/
theorem bare_path_decomp : BarePathDecompStmt d :=
  bare_path_decomp_proof hd

/-- Exterior Gibbs sum equals `Ze · E_ν[Fw(y)]`, plus `IsMultiAffine`, `RealPosOn`, `0 < Ze` (`proof/pivots.md:80–81`, `proof/sparse.md:13–17`). -/
theorem ext_gibbs_fw (H_fwc : SCSparse.FwCondStmt d) : ExtGibbsFwStmt d :=
  ext_gibbs_fw_proof hd H_fwc

/-- Auxiliary partition ratio `q^{−t} Z_e(u)/(c_* Z(G[S])) ≤ exp(C_aux · b_*) / N` and `0 < N` (`proof/pivots.md:81`, `proof/chain.md:94–103`). -/
theorem ze_norm_bound (hPath : StatLawPathActStmt d) (hDecomp : BarePathDecompStmt d)
    (hExt : ExtGibbsFwStmt d) : ZeNormBoundStmt d :=
  ze_norm_bound_proof hd hPath hDecomp hExt

/-- `(V4)+(V5)` rewrite of `Cpoly` as Bernoulli(`ζ`) average of `pivPoly` of bit degree `≤ (8d+2)R` (`proof/pivots.md:74–78`). -/
theorem cpoly_v4_v5_poly (hPath : StatLawPathActStmt d) (hDecomp : BarePathDecompStmt d) :
    CpolyV4V5PolyStmt d :=
  cpoly_v4_v5_poly_proof hd hPath hDecomp

/-- Substituting `(V7)` into `pivPoly`, bounding exceptional factors, and expanding in `{1, ℓ_{ε₀}}` (`proof/pivots.md:78–81`). -/
theorem exc_expand_bound (hWin : WinPerturbBoundStmt) (hBasis : BasisExpand1dStmt d)
    (hMv : MvV7CouplingStmt) (hDecomp : BarePathDecompStmt d) (hExt : ExtGibbsFwStmt d)
    (hPoly : CpolyV4V5PolyStmt d) : ExcExpandBoundStmt d :=
  exc_expand_bound_proof hd hWin hBasis hMv hDecomp hExt hPoly

/-- Encoding `ỹ − Y^0` via 6 bounded real emissions and combining `(S17)` with `(R4)` (`proof/pivots.md:83–91`). -/
theorem emit_decomp_s17 (hWin : WinPerturbBoundStmt) (hPush : PushforwardV7BernStmt)
    (hMean : StatMarginalMeanStmt d) (hDecomp : BarePathDecompStmt d) (hExt : ExtGibbsFwStmt d) :
    EmitDecompS17Stmt d :=
  emit_decomp_s17_proof hd hWin hPush hMean hDecomp hExt

end Degree

end N
end SCV6
end CritFPTAS

end

/-!
# SC-V6 (obligation `scv6`): target theorems proved from the 13 node theorems (sorry-free apart from nodes)

Design report: `formalization/reports/SCV6-design.md`. Source: `proof/pivots.md:50–101` (`(V6)`).

Targets:
* `scv6_strong : V6HypqStrong d Qd` — window-universal `(V6)`: `(cZ, CZ)` before `δ`, and for every
  `δ > 0` some `R₀ ≥ 1` such that `AH.V6Atq d Qd cZ CZ δ R` holds for every `R ≥ R₀`.
* `scv6_v6Hypq : V6Hypq d Qd` — primed `(V6)` (direct primed analogue of `AH.V6Hyp`).
* `scv6_v6ReadoutHyp2Onq` — consumer bridge composing `scv6_strong` with a window-universal
  `ReadoutHyp2On … AH.admCard` to produce `AH.V6ReadoutHyp2Onq d hd Qd AH.admCard` (input `hV6R` of
  `CritFPTAS.proposition_accuracy_live`).

## INTERFACE hypotheses (LOCAL_WORKFLOW §4c)

* `H_fwc : SCSparse.FwCondStmt d` — frozen `frozen/scsparse/SCSparseDefs.lean` (sha256 `609a6f1f…`)
* `H_excCnt : SCInterp.ExcCountStmt d` — frozen `frozen/scinterp/SCInterpDefs.lean` (sha256 `94e86bb5…`)
* `H_s17 : S17LocalHyp d` — INTERFACE-PENDING (`SPARSE-EMIT`, `proof/sparse.md:243–268`)
* `H_chain : ChainR4R5Hyp d Qd` — INTERFACE-PENDING (`SC-CHAIN`, `proof/chain.md:5,70–92,167`)

Root theorems used directly: `AH.v7_coupling`, `AH.va_dampCharge_mono`, `DirectedProblem.sdl_sandwich_bounds`,
`sdl_cumSum_nonneg`, `DirectedProblem.sdl_charge_nonneg`, `SCClock.Zw_pos`, `SCClock.hcE_const`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6

open Finset AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

private lemma extAct_nonneg {V : Type*} [DecidableEq V] (X Y' S : Finset V) (ε0 : ℝ)
    (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2) (v : V) :
    0 ≤ SCArms.extAct d X (omitLab d ε0 Y' S) v := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  unfold SCArms.extAct SCArms.rootAct omitLab
  split_ifs with h1 h2 h3
  · have hp0 : AH.p0 d ≤ 1 / 2 := by
      unfold AH.p0; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hp00 : 0 ≤ AH.p0 d := (AH.p0_pos d).le
    have hden : 0 < 1 + AH.p0 d / ((d : ℝ) - 1) := by
      have : 0 < (d : ℝ) - 1 := by linarith
      have : 0 ≤ AH.p0 d / ((d : ℝ) - 1) := div_nonneg hp00 this.le
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · have hden : 0 < 1 + ε0 / ((d : ℝ) - 1) := by
      have : 0 < (d : ℝ) - 1 := by linarith
      have : 0 ≤ ε0 / ((d : ℝ) - 1) := div_nonneg hε0.le this.le
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · simp [hlam]
  · exact hlam

private lemma chainJ_pos_of_realPos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (u : V → ℝ) (Y' D ω : Finset V)
    (hPos : RealPosOn Y' (SCSparse.Fw H X d u Y' D ω)) :
    0 < chainJ H X d P w u Y' D ω := by
  unfold chainJ
  have hpos_val : ∀ I : Fin t → Bool,
      0 < (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (fun i =>
        if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0))).re := by
    intro I
    refine (hPos _ fun i _ => ?_).2
    split_ifs
    · cases I _ <;> simp [AH.b2r]
    · exact ⟨le_rfl, zero_le_one⟩
  have hnn : ∀ I : Fin t → Bool,
      0 ≤ AH.statLaw d t I * (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (fun i =>
        if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0))).re :=
    fun I => mul_nonneg (AH.statLaw_nonneg hd t I) (hpos_val I).le
  have hex : ∃ I : Fin t → Bool, 0 < AH.statLaw d t I := by
    by_contra h
    push Not at h
    have h0 : ∑ I : Fin t → Bool, AH.statLaw d t I = 0 :=
      Finset.sum_eq_zero fun I _ => le_antisymm (h I) (AH.statLaw_nonneg hd t I)
    have h1 := AH.statLaw_sum hd t
    linarith
  obtain ⟨I₀, hI₀⟩ := hex
  exact Finset.sum_pos' (fun I _ => hnn I) ⟨I₀, Finset.mem_univ _, mul_pos hI₀ (hpos_val I₀)⟩

/-- **PRIMARY TARGET (window-universal `(V6)`)** (`proof/pivots.md:50–101`): `(cZ, CZ)` fixed
before `δ`; for every `δ > 0` some `R₀ ≥ 1` such that `AH.V6Atq d Qd cZ CZ δ R` holds for every
window `R ≥ R₀`. Proved from the 13 node theorems and the four interface hypotheses. -/
theorem scv6_strong {m : ℕ} (Qd : AH.Quadrature d m)
    (H_fwc : SCSparse.FwCondStmt d) (H_excCnt : SCInterp.ExcCountStmt d)
    (H_s17 : S17LocalHyp d) (H_chain : ChainR4R5Hyp d Qd) :
    V6HypqStrong d Qd := by
  have hWin := N.win_perturb_bound
  have hPush := N.pushforward_v7_bern
  have hHold := N.holder_r5_step
  have hMv := N.mv_v7_coupling
  have hBasis := N.basis_expand_1d hd
  have hMean := N.stat_marginal_mean hd
  have hPath := N.stat_law_path_act hd
  have hDecomp := N.bare_path_decomp hd
  have hExt := N.ext_gibbs_fw hd H_fwc
  have hZe := N.ze_norm_bound hd hPath hDecomp hExt
  have hPoly : CpolyV4V5PolyStmt d := N.cpoly_v4_v5_poly hd hPath hDecomp
  have hExc : ExcExpandBoundStmt d := N.exc_expand_bound hd hWin hBasis hMv hDecomp hExt hPoly
  have hEmit : EmitDecompS17Stmt d := N.emit_decomp_s17 hd hWin hPush hMean hDecomp hExt
  obtain ⟨ε0, L, cZ, CZ, CΦ, cA, CA, CN, CR4, τs, C5, C6, C15, rf0,
    hε0, hε0', hcZ, hCΦ, hcA, hCA, hCN, hCR4, hτs, hC5, hC6, hC15, hCh⟩ := H_chain
  obtain ⟨C_aux, hC_aux, hZeB⟩ := hZe
  obtain ⟨r_exc, C_exc, hC_exc, hExcCnt⟩ := H_excCnt
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  -- Choose `ξ > 0` so that `ξ ≤ cA` and `(CA / cA) * ξ ≤ δ`.
  set ξ : ℝ := min cA (δ * cA / (CA + 1)) with hξ_def
  have hξ_pos : 0 < ξ := lt_min hcA (by positivity)
  have hξ_le_cA : ξ ≤ cA := min_le_left _ _
  have hCA_ξ : (CA / cA) * ξ ≤ δ := by
    have h1 : ξ ≤ δ * cA / (CA + 1) := min_le_right _ _
    have h2 : (CA / cA) * ξ ≤ (CA / cA) * (δ * cA / (CA + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (CA / cA) * (δ * cA / (CA + 1)) = δ * (CA / (CA + 1)) := by
      field_simp
    have h4 : CA / (CA + 1) ≤ 1 := (div_le_one (by linarith only [hCA])).2 (by linarith only [hCA])
    calc (CA / cA) * ξ ≤ δ * (CA / (CA + 1)) := by linarith only [h2, h3]
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h4 hδ.le
      _ = δ := mul_one δ
  -- Choose `R₀ ≥ 1` so that `CR4 / R ≤ ξ / 3` for all `R ≥ R₀`.
  set R₀ : ℕ := max 1 (Nat.ceil (3 * CR4 / ξ) + 1) with hR₀_def
  refine ⟨R₀, le_max_left _ _, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hCR4_R : CR4 / (R : ℝ) ≤ ξ / 3 := by
    have h1 : (Nat.ceil (3 * CR4 / ξ) + 1 : ℕ) ≤ R := le_trans (le_max_right _ _) hR
    have h2 : 3 * CR4 / ξ ≤ (R : ℝ) := by
      have hceil := Nat.le_ceil (3 * CR4 / ξ)
      have h1r : ((Nat.ceil (3 * CR4 / ξ) + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
      push_cast at h1r
      linarith
    rw [div_le_iff₀ hRpos]
    have h3 : 3 * CR4 ≤ (R : ℝ) * ξ := (div_le_iff₀ hξ_pos).1 h2
    linarith
  -- Fix omission parameters `(Cm, rm)` at `(R, ξ / 3)` from `SC-CHAIN`.
  obtain ⟨Cm, rm, hCm, hChR⟩ := hCh R hR1 (ξ / 3) (by positivity)
  -- Fix `(S17)` parameters `(c_v, C_17)` at `(b = 6, R, m_cap = d, M = emitBound R)`.
  obtain ⟨c_v, C_17, hc_v, hC_17, hS17⟩ :=
    H_s17 6 R d τs C5 C6 C15 (emitBound R) hτs hC5 hC6 hC15 (emitBound_nonneg R)
  -- Fix exceptional expansion constant `C_exp` at `(R, ε0)`.
  obtain ⟨C_exp, hC_exp, hExcR⟩ := hExc R hR1 ε0 hε0 hε0'
  -- Choose `ε ∈ (0, 1/2)` with `ε ≤ c_v` and `C_17 * ε ≤ ξ / 3`.
  set ε : ℝ := min (1 / 4) (min c_v (ξ / (3 * (C_17 + 1)))) with hε_def
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hc_v (by positivity))
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_cv : ε ≤ c_v := (min_le_right _ _).trans (min_le_left _ _)
  have hC17_ε : C_17 * ε ≤ ξ / 3 := by
    have h1 : ε ≤ ξ / (3 * (C_17 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C_17 * ε ≤ C_17 * (ξ / (3 * (C_17 + 1))) := mul_le_mul_of_nonneg_left h1 hC_17
    have h3 : C_17 / (C_17 + 1) ≤ 1 := (div_le_one (by linarith only [hC_17])).2 (by linarith only [hC_17])
    have h4 : C_17 * (ξ / (3 * (C_17 + 1))) = (ξ / 3) * (C_17 / (C_17 + 1)) := by field_simp
    calc C_17 * ε ≤ (ξ / 3) * (C_17 / (C_17 + 1)) := by linarith only [h2, h4]
      _ ≤ (ξ / 3) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ξ / 3 := mul_one _
  -- Choose `(V7)` disk radius `c_V7 > 0` at `D = bitDegBound d R = (8 d + 2) R`.
  have hD1 : 1 ≤ bitDegBound d R := by
    unfold bitDegBound
    have : 1 ≤ 8 * d + 2 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨c_V7, hc_V7, hV7⟩ := AH.v7_coupling (bitDegBound d R) hD1 ε hε_pos hε_half
  -- Choose tube radius `τ := min ε c_V7`, flag radius `rf`, and `Cδ`.
  set τ : ℝ := min ε c_V7 with hτ_def
  have hτ_pos : 0 < τ := lt_min hε_pos hc_V7
  have hτ_le_ε : τ ≤ ε := min_le_left _ _
  have hτ_le_V7 : τ ≤ c_V7 := min_le_right _ _
  set rf : ℕ := max rf0 (max rm r_exc) with hrf_def
  set Cδ : ℝ := (C_exp + C_aux + CN + δ) * (1 + C_exc + Cm) + CN with hCδ_def
  have hCδ_nn : 0 ≤ Cδ := by
    have : 0 ≤ C_exp + C_aux + CN + δ := by linarith
    have : 0 ≤ 1 + C_exc + Cm := by linarith
    positivity
  refine ⟨τ, Cδ, CΦ, rf, hτ_pos, fun V _ _ P Dp n hSn hVn hSand => ?_⟩
  let Dpr : V → ℝ := fun v => (Dp v : ℝ)
  have hDp01 : ∀ v, 0 ≤ Dpr v ∧ Dpr v ≤ 1 := fun v => P.sdl_sandwich_bounds hSand v
  obtain ⟨Φ, Zf, hΦZ, hΦ16, hZexp, hMain⟩ := hChR V P Dpr n hSn hVn hSand
  refine ⟨Φ, Zf, fun t w ρ => ⟨by linarith [(hΦZ t w ρ).1], (hΦZ t w ρ).2⟩, hΦ16, hZexp, ?_⟩
  intro t w ρ hlive ζ x y hζ hx hy
  -- Handle the empty path `t = 0` directly.
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hC0 : AH.evalC3 ζ x y (AH.Cpoly P Qd R 0 w ρ) = ((AH.cstar d)⁻¹ : ℂ) := by
      unfold AH.Cpoly AH.evalC3
      simp
    rw [hC0]
    have hnorm : ‖((AH.cstar d)⁻¹ : ℂ)‖ ≤ 1 := cstar_inv_norm_le_one hd
    have hΦ1 : 1 ≤ Φ 0 w ρ := (hΦZ 0 w ρ).1
    have hZ0 : 0 ≤ Zf 0 w ρ := (hΦZ 0 w ρ).2
    have hY0 : 0 ≤ AH.biasCharge P 0 w := by simp [AH.biasCharge, cumSum]
    have hR0' : 0 ≤ P.dampCharge Dpr rf 0 w := by simp [DirectedProblem.dampCharge, cumSum]
    have hexp1 : 1 ≤ Real.exp (δ * (Zf 0 w ρ + AH.biasCharge P 0 w) +
        Cδ * (1 + P.dampCharge Dpr rf 0 w)) :=
      Real.one_le_exp (add_nonneg (mul_nonneg hδ.le (add_nonneg hZ0 hY0))
        (mul_nonneg hCδ_nn (by linarith only [hR0'])))
    calc ‖((AH.cstar d)⁻¹ : ℂ)‖ ≤ 1 := hnorm
      _ = 1 * 1 := by ring
      _ ≤ Φ 0 w ρ * Real.exp (δ * (Zf 0 w ρ + AH.biasCharge P 0 w) +
            Cδ * (1 + P.dampCharge Dpr rf 0 w)) :=
          mul_le_mul hΦ1 hexp1 zero_le_one (by linarith)
  -- Main case: `1 ≤ t`.
  obtain ⟨s, hs0, hs1, hζs⟩ := hζ
  obtain ⟨N, wt, b, bt, hwt0, hwt1, hwtb, hbt_err, hQ⟩ :=
    hV7 s hs0 hs1 ζ (hζs.le.trans hτ_le_V7)
  have hmax_le_ε : max (max ‖x‖ ‖y‖) ε ≤ ε :=
    max_le (max_le (hx.le.trans hτ_le_ε) (hy.le.trans hτ_le_ε)) le_rfl
  have hx1 : ‖x‖ ≤ 1 := hx.le.trans (hτ_le_ε.trans (by linarith))
  have hy1 : ‖y‖ ≤ 1 := hy.le.trans (hτ_le_ε.trans (by linarith))
  obtain ⟨par, Y', hpar, hY'ord, hFar, hCard, hSall⟩ := hMain t ht w ρ hlive
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L
  set γ : ℝ := 1 - s ^ R
  have hγ0 : 0 ≤ γ := by
    have : s ^ R ≤ 1 := pow_le_one₀ hs0 hs1
    linarith
  have hγ1 : γ ≤ 1 := by
    have : 0 ≤ s ^ R := pow_nonneg hs0 R
    linarith
  -- Step 1: apply `exc_expand_bound` to express `‖Cpoly‖` via `E_ν E_{I,ξ} ‖Fw_S(ỹ)‖`.
  have hStep1 := hExcR Qd V P ht w hlive ρ Y' D hY'ord hFar ε ζ x y hε_pos hε_half hx1 hy1
    N wt b bt hwt0 hwt1 hbt_err hQ
  -- Step 2: uniform bound on each `S ∈ (X \ Y').powerset` summand.
  set B_unif : ℝ := Φ t w ρ * Real.exp ((C_aux + CN + δ) * bStar P w Y' +
      CN * (1 + P.dampCharge Dpr rf0 t w) + δ * (Zf t w ρ + AH.biasCharge P t w))
  have hSbound : ∀ S ∈ (X \ Y').powerset,
      ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
        SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
          (fun J => prodChainExp d t R (fun _ => wt)
            (fun p => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
              (yTildeFromPair P Qd w ρ bt x y p)‖)) ≤ B_unif := by
    intro S hSmem
    have hSsub : S ⊆ X \ Y' := Finset.mem_powerset.1 hSmem
    set u := omitLab d ε0 Y' S
    set Z0 := Zf t w ρ + bStar P w Y' + AH.biasCharge P t w
    have hY'X : Y' ⊆ X := hY'ord.trans (SCInterp.ordRoots_subset P w)
    have hExtS := hExt V P w hlive Y' D S ε0 hY'X hFar hSsub hε0 hε0'
    obtain ⟨hNpos, hZeRatio⟩ := hZeB V P ht w hlive Y' D S ε0 hY'ord hFar hSsub hε0 hε0'
    obtain ⟨A, hA1, hAloc, hR4, hR5a, hR5b, hR5inv⟩ := hSall S hSsub
    have hact0 : ∀ v, 0 ≤ SCArms.extAct d X u v := extAct_nonneg hd X Y' S ε0 hε0 hε0'
    have hZwPos : 0 < SCClock.Zw H (SCArms.extAct d X u) univ := SCClock.Zw_pos hact0 univ
    -- Pointwise over `ω`, combine `(S17)` + `(R4)` via `emit_decomp_s17`.
    have hObs : ∀ ω : Finset V,
        prodChainExp d t R (fun _ => wt)
            (fun p => ‖SCSparse.Fw H X d u Y' D ω (yTildeFromPair P Qd w ρ bt x y p)‖) ≤
          chainJ H X d P w u Y' D ω ^ γ * Real.exp (ξ * A ω) := by
      intro ω
      obtain ⟨hNZ, hS5, hGrad, hKS, hLag, hDlin, hElin, hDD, hDE, hED, hEE⟩ := hAloc ω
      have hEm := hEmit Qd R hR1 τs C5 C6 C15 c_v C_17 hτs hC5 hC6 hC15 hc_v hC_17
        V P ht w hlive ρ par Y' D S ε0 ω hY'ord hFar hSsub hε0 hε0'
        (A ω) CR4 (ξ / 3) (hA1 ω) hCR4 (by positivity)
        hNZ hS5 hGrad hKS hLag hDlin hElin hDD hDE hED hEE
        s ε x y hs0 hs1 hε_pos hε_half (hmax_le_ε.trans hε_cv)
        (hR4 ω s hs0 hs1) N wt b bt hwt0 hwt1 hwtb hbt_err hS17
      refine hEm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (Real.rpow_nonneg (chainJ_pos_of_realPos hd H X P w u Y' D ω (hExtS.2.1 ω).2).le _))
      have hcoeff : CR4 / (R : ℝ) + ξ / 3 + C_17 * max (max ‖x‖ ‖y‖) ε ≤ ξ := by
        have h3 : C_17 * max (max ‖x‖ ‖y‖) ε ≤ C_17 * ε :=
          mul_le_mul_of_nonneg_left hmax_le_ε hC_17
        linarith
      exact mul_le_mul_of_nonneg_right hcoeff (by linarith [hA1 ω])
    -- Average over `J` under the hard-core probability law `hcE H (extAct d X u) univ`.
    let wLaw : Finset V → ℝ := fun J =>
      if J ∈ indepSets H univ then (∏ v ∈ J, SCArms.extAct d X u v) / SCClock.Zw H (SCArms.extAct d X u) univ else 0
    have hwLaw0 : ∀ J, 0 ≤ wLaw J := fun J => by
      dsimp only [wLaw]; split_ifs
      · exact div_nonneg (Finset.prod_nonneg fun v _ => hact0 v) hZwPos.le
      · exact le_rfl
    have hwLaw_eq : ∀ g : Finset V → ℝ,
        ∑ J : Finset V, wLaw J * g J = SCClock.hcE H (SCArms.extAct d X u) univ g := fun g => by
      unfold SCClock.hcE
      rw [Finset.sum_div]
      dsimp only [wLaw]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hflt : (univ : Finset (Finset V)).filter (fun J => J ∈ indepSets H univ) =
          indepSets H univ := by
        ext J; simp
      rw [hflt]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [div_mul_eq_mul_div]
    have hwLaw1 : ∑ J : Finset V, wLaw J = 1 := by
      have := hwLaw_eq (fun _ => 1)
      simp only [mul_one] at this
      rw [this, SCClock.hcE_const hact0 univ 1]
    have hJpos : ∀ J : Finset V, 0 < chainJ H X d P w u Y' D (J ∩ D) :=
      fun J => chainJ_pos_of_realPos hd H X P w u Y' D (J ∩ D) (hExtS.2.1 (J ∩ D)).2
    have hA0 : ∀ J : Finset V, 0 ≤ A (J ∩ D) := fun J => by linarith [hA1 (J ∩ D)]
    have hZ0_nn : 0 ≤ Z0 := by
      have h1 : 0 ≤ Zf t w ρ := (hΦZ t w ρ).2
      have h2 : 0 ≤ bStar P w Y' := by linarith [bStar_pos P w Y']
      have h3 : 0 ≤ AH.biasCharge P t w := by
        unfold AH.biasCharge
        exact sdl_cumSum_nonneg _ _ (fun _ u => by
          split
          · exact AH.vertexCost_nonneg P _
          · exact le_rfl) t w
      linarith
    have hHold_app := hHold.1 (Finset V) wLaw
      (fun J => chainJ H X d P w u Y' D (J ∩ D)) (fun J => A (J ∩ D))
      γ ξ cA CA Z0 hwLaw0 hwLaw1 hJpos hA0 hγ0 hγ1 hξ_pos hξ_le_cA hCA hZ0_nn
      (by rw [hwLaw_eq]; exact hR5a)
      (by rw [hwLaw_eq, hwLaw_eq]; exact hR5b)
    rw [hwLaw_eq, hwLaw_eq] at hHold_app
    have hhcE_le : SCClock.hcE H (SCArms.extAct d X u) univ
          (fun J => prodChainExp d t R (fun _ => wt)
            (fun p => ‖SCSparse.Fw H X d u Y' D (J ∩ D) (yTildeFromPair P Qd w ρ bt x y p)‖)) ≤
        chainN H X d P w u Y' D ^ γ * Real.exp (δ * Z0) := by
      have hmono : SCClock.hcE H (SCArms.extAct d X u) univ
            (fun J => prodChainExp d t R (fun _ => wt)
              (fun p => ‖SCSparse.Fw H X d u Y' D (J ∩ D) (yTildeFromPair P Qd w ρ bt x y p)‖)) ≤
          SCClock.hcE H (SCArms.extAct d X u) univ
            (fun J => chainJ H X d P w u Y' D (J ∩ D) ^ γ * Real.exp (ξ * A (J ∩ D))) := by
        rw [← hwLaw_eq, ← hwLaw_eq]
        exact Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hObs (J ∩ D)) (hwLaw0 J)
      refine hmono.trans (hHold_app.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCA_ξ hZ0_nn))
        (Real.rpow_nonneg hNpos.le _)
    -- Combine with `ze_norm_bound` and the reciprocal bound of `(R5)`.
    have hPref_nn : 0 ≤ (qd d)⁻¹ ^ t * Ze P w u / (AH.cstar d * Z P.G (lamc d) P.S) := by
      have hq0 : 0 ≤ (qd d)⁻¹ := inv_nonneg.2 (qd_pos hd).le
      have hcs0 : 0 < AH.cstar d := by
        have h := AH.cstar_mul_eq hd
        have h1 : 0 < (1 - AH.p0 d)⁻¹ := inv_pos.2 (by linarith [AH.p0_lt_one (by omega : 1 ≤ d)])
        have h2 : 0 < qd d := qd_pos hd
        by_contra hc
        push Not at hc
        have : AH.cstar d * (1 - AH.p0 d)⁻¹ * qd d ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc h1.le) h2.le
        linarith
      exact div_nonneg (mul_nonneg (pow_nonneg hq0 t) hExtS.1.le)
        (mul_pos hcs0 (Z_pos (G := P.G) (lamc_pos hd).le P.S)).le
    have hM1 : 1 ≤ Φ t w ρ * Real.exp (CN * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w)) := by
      have hR0_nn : 0 ≤ P.dampCharge Dpr rf0 t w :=
        sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dpr (fun v => (hDp01 v).1) rf0) t w
      have hb_nn : 0 ≤ bStar P w Y' := by linarith [bStar_pos P w Y']
      have he1 : 1 ≤ Real.exp (CN * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w)) :=
        Real.one_le_exp (add_nonneg (mul_nonneg hCN hb_nn)
          (mul_nonneg hCN (by linarith only [hR0_nn])))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Φ t w ρ * Real.exp (CN * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w)) :=
            mul_le_mul (hΦZ t w ρ).1 he1 zero_le_one (by linarith only [(hΦZ t w ρ).1])
    have hNpow : chainN H X d P w u Y' D ^ γ / chainN H X d P w u Y' D ≤
        Φ t w ρ * Real.exp (CN * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w)) :=
      hHold.2 _ _ γ hNpos hM1 hR5inv hγ0 hγ1
    calc ((qd d)⁻¹ ^ t * Ze P w u / (AH.cstar d * Z P.G (lamc d) P.S)) *
          SCClock.hcE H (SCArms.extAct d X u) univ
            (fun J => prodChainExp d t R (fun _ => wt)
              (fun p => ‖SCSparse.Fw H X d u Y' D (J ∩ D) (yTildeFromPair P Qd w ρ bt x y p)‖))
        ≤ ((qd d)⁻¹ ^ t * Ze P w u / (AH.cstar d * Z P.G (lamc d) P.S)) *
            (chainN H X d P w u Y' D ^ γ * Real.exp (δ * Z0)) :=
          mul_le_mul_of_nonneg_left hhcE_le hPref_nn
      _ ≤ (Real.exp (C_aux * bStar P w Y') / chainN H X d P w u Y' D) *
            (chainN H X d P w u Y' D ^ γ * Real.exp (δ * Z0)) :=
          mul_le_mul_of_nonneg_right hZeRatio
            (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.exp_pos _).le)
      _ = Real.exp (C_aux * bStar P w Y') *
            (chainN H X d P w u Y' D ^ γ / chainN H X d P w u Y' D) * Real.exp (δ * Z0) := by
          ring
      _ ≤ Real.exp (C_aux * bStar P w Y') *
            (Φ t w ρ * Real.exp (CN * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w))) *
            Real.exp (δ * Z0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNpow (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = B_unif := by
          dsimp only [B_unif, Z0]
          rw [mul_comm (Real.exp (C_aux * bStar P w Y')), mul_assoc, mul_assoc,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  -- Step 3: sum `B_unif` over `S ∈ (X \ Y').powerset` and absorb `bStar` and `rf0` into `Cδ (1 + R_t^{(rf)})`.
  have hsum : ∑ S ∈ (X \ Y').powerset,
        ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
          SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
            (fun J => prodChainExp d t R (fun _ => wt)
              (fun p => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                (yTildeFromPair P Qd w ρ bt x y p)‖)) ≤
      (2 : ℝ) ^ (X \ Y').card * B_unif := by
    calc _ ≤ ∑ _S ∈ (X \ Y').powerset, B_unif := Finset.sum_le_sum hSbound
      _ = ((X \ Y').powerset.card : ℝ) * B_unif := by simp
      _ = (2 : ℝ) ^ (X \ Y').card * B_unif := by rw [Finset.card_powerset]; push_cast; rfl
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (X \ Y').card := by positivity
  have hComb : ‖AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ)‖ ≤
      Real.exp (C_exp * bStar P w Y') * B_unif := by
    calc ‖AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ)‖
        ≤ Real.exp (C_exp * bStar P w Y') / (2 : ℝ) ^ (X \ Y').card *
            ((2 : ℝ) ^ (X \ Y').card * B_unif) :=
          hStep1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = Real.exp (C_exp * bStar P w Y') * B_unif := by
          field_simp
  -- Bound `bStar P w Y' ≤ (1 + C_exc + Cm) * (1 + dampCharge Dpr rf t w)` and `dampCharge rf0 ≤ dampCharge rf`.
  have hR_rf0 : P.dampCharge Dpr rf0 t w ≤ P.dampCharge Dpr rf t w :=
    AH.va_dampCharge_mono P (le_max_left _ _) t w
  have hR_rm : P.dampCharge Dpr rm t w ≤ P.dampCharge Dpr rf t w :=
    AH.va_dampCharge_mono P ((le_max_left _ _).trans (le_max_right _ _)) t w
  have hR_exc : P.dampCharge Dpr r_exc t w ≤ P.dampCharge Dpr rf t w :=
    AH.va_dampCharge_mono P ((le_max_right _ _).trans (le_max_right _ _)) t w
  have hR_nn : 0 ≤ P.dampCharge Dpr rf t w :=
    sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dpr (fun v => (hDp01 v).1) rf) t w
  have hnExc_le : (SCInterp.nExc P w : ℝ) ≤ C_exc * (1 + P.dampCharge Dpr rf t w) := by
    have h1 := (hExcCnt V P Dpr (fun v => (hDp01 v).1) r_exc le_rfl t w hlive).1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC_exc)
  have hCard_le : ((X \ Y').card : ℝ) ≤ Cm * (1 + P.dampCharge Dpr rf t w) :=
    hCard.trans (mul_le_mul_of_nonneg_left (by linarith) hCm)
  have hbStar_le : bStar P w Y' ≤ (1 + C_exc + Cm) * (1 + P.dampCharge Dpr rf t w) := by
    unfold bStar
    linarith only [hR_nn, hnExc_le, hCard_le]
  have hExp_le : C_exp * bStar P w Y' +
        ((C_aux + CN + δ) * bStar P w Y' + CN * (1 + P.dampCharge Dpr rf0 t w) +
          δ * (Zf t w ρ + AH.biasCharge P t w)) ≤
      δ * (Zf t w ρ + AH.biasCharge P t w) + Cδ * (1 + P.dampCharge Dpr rf t w) := by
    have hsumC : 0 ≤ C_exp + C_aux + CN + δ := by linarith only [hC_exp, hC_aux, hCN, hδ]
    have h1 : (C_exp + C_aux + CN + δ) * bStar P w Y' ≤
        (C_exp + C_aux + CN + δ) * ((1 + C_exc + Cm) * (1 + P.dampCharge Dpr rf t w)) :=
      mul_le_mul_of_nonneg_left hbStar_le hsumC
    have h2 : CN * (1 + P.dampCharge Dpr rf0 t w) ≤ CN * (1 + P.dampCharge Dpr rf t w) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR_rf0]) hCN
    dsimp only [Cδ]
    linarith only [h1, h2]
  refine hComb.trans ?_
  dsimp only [B_unif]
  rw [← mul_assoc, mul_comm (Real.exp (C_exp * bStar P w Y')) (Φ t w ρ), mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hExp_le) (by linarith only [(hΦZ t w ρ).1])

/-- **TARGET (`V6Hypq`)** (`proof/pivots.md:50–57`): primed `(V6)` (projection of `scv6_strong`). -/
theorem scv6_v6Hypq {m : ℕ} (Qd : AH.Quadrature d m)
    (H_fwc : SCSparse.FwCondStmt d) (H_excCnt : SCInterp.ExcCountStmt d)
    (H_s17 : S17LocalHyp d) (H_chain : ChainR4R5Hyp d Qd) :
    V6Hypq d Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := scv6_strong hd Qd H_fwc H_excCnt H_s17 H_chain
  exact ⟨cZ, CZ, hcZ, fun δ hδ => let ⟨R₀, _, hR⟩ := h δ hδ; ⟨R₀, hR R₀ le_rfl⟩⟩

/-- **Consumer pairing bridge** (`RQ1Bridgev2q.V6ReadoutHyp2Onq`): pairing `scv6_strong` with
`ReadoutHyp2On … AH.admCard` for all sufficiently large windows `R` yields the exact `hV6R`
hypothesis of `CritFPTAS.proposition_accuracy_live`. -/
theorem scv6_v6ReadoutHyp2Onq {m : ℕ} (Qd : AH.Quadrature d m)
    (H_fwc : SCSparse.FwCondStmt d) (H_excCnt : SCInterp.ExcCountStmt d)
    (H_s17 : S17LocalHyp d) (H_chain : ChainR4R5Hyp d Qd)
    (H_read : ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard) :
    AH.V6ReadoutHyp2Onq d hd Qd AH.admCard := by
  obtain ⟨cZ, CZ, hcZ, hV6⟩ := scv6_strong hd Qd H_fwc H_excCnt H_s17 H_chain
  obtain ⟨R_rd, hRd⟩ := H_read
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R₀, _, hR⟩ := hV6 δ hδ
  exact ⟨max R₀ R_rd, hR _ (le_max_left _ _), hRd _ (le_max_right _ _)⟩

end SCV6
end CritFPTAS
