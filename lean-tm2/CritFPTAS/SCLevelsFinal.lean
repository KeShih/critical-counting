import CritFPTAS.SCLevelsBasic
import CritFPTAS.SCLevelsK3Stmts
import CritFPTAS.SCLevelsN_n5_cyc
import CritFPTAS.SCLevelsN_n5_lag
import CritFPTAS.SCLevelsN_n6_nce
import CritFPTAS.SCLevelsN_n6_col
import CritFPTAS.SCLevelsN_n6_row
import CritFPTAS.SCLevelsN_capret
import CritFPTAS.SCLevelsN_tree
import CritFPTAS.SCLevelsN_norm
import CritFPTAS.SCLevelsN_ind
import CritFPTAS.SCLevelsN_win
import CritFPTAS.SCLevelsN_n3_sum
import CritFPTAS.SCLevelsN_n17_glue
import CritFPTAS.SCLevelsN_k3_bridge

/-!
# SC-LEVELS (obligation `sclevels`): final assembly (13 nodes, 8 targets)

Design report: `formalization/reports/SCLEVELS-design.md`. Restates all 13 frozen node statements
of `SCLevelsNodes.lean` verbatim in `CritFPTAS.SCLevels.N` (proved from `SCLevelsN_*.lean`) and
all 8 target theorems of `SCLevels.lean` verbatim in `CritFPTAS.SCLevels` with their frozen proofs.
`lv_mono`, `n18_count_of_record`, `lv_kappa0_pos`, and `lv_n15_engine_witness_pos` are re-exported
from `SCLevelsBasic.lean`. Never imports `SCLevelsNodes` or `SCLevels`.

## Remaining interface hypotheses (`LOCAL_WORKFLOW.md` §2.6, §4c)
* `P4Iface` (`SCCutsPre.P4Stmt`), `CutMarkovIface` (`SCCutsPre.CutMarkovStmt`): CUTS-PRE (frozen).
* `P2Iface` (`SCCutsP2.P2FFullPCStmt`), `FrowFwdIface` (`SCCutsP2.FrowEqFwdPartStmt`): CUTS-P2 (frozen).
* `K3Iface`: discharged by `lv_k3` from `K3GraphProp`, `K3COmitProp` (SC-PROJ, frozen) and
  `K6FirstBalProp` (INTERFACE-PENDING, owner SC-PROJECTION).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

/-- **[N5-CYC]** (`SCLevelsNodes.lean:43`; `proof/levels.md:57`): cycle part of `(N5)`. -/
theorem n5_cyc {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : N5CycStmt d :=
  n5_cyc_proof hd hP4

/-- **[N5-LAG]** (`SCLevelsNodes.lean:51`; `proof/levels.md:57`): lag part of `(N5)`. -/
theorem n5_lag {d : ℕ} (hd : 2 ≤ d) : N5LagStmt d :=
  n5_lag_proof hd

/-- **[N6-NCE]** (`SCLevelsNodes.lean:57`; `proof/levels.md:59–62`): no common arm endpoint. -/
theorem n6_nce {d : ℕ} (hd : 2 ≤ d) : N6NceStmt d :=
  n6_nce_proof hd

/-- **[N6-COL]** (`SCLevelsNodes.lean:63`; `proof/levels.md:62`): arm column bound. -/
theorem n6_col {d : ℕ} (hd : 2 ≤ d) (hNce : N6NceStmt d) : N6ColStmt d :=
  n6_col_proof hd hNce

/-- **[N6-ROW]** (`SCLevelsNodes.lean:67`; `proof/levels.md:59`): arm row bound. -/
theorem n6_row {d : ℕ} (hd : 2 ≤ d) : N6RowStmt d :=
  n6_row_proof hd

/-- **[CAP-RET]** (`SCLevelsNodes.lean:75`; `reports/SCLEVELS-design.md`): cycle-cap retention. -/
theorem capret {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : LVCapRetStmt d :=
  capret_proof hd hP4

/-- **[TREE]** (`SCLevelsNodes.lean:84`; `proof/levels.md:71–94`): `(N7)+(N8)` residual expansion. -/
theorem tree {d : ℕ} (hd : 2 ≤ d) (hK3 : K3Iface d) (hCM : CutMarkovIface d) : TreeStmt d :=
  tree_proof hd hK3 hCM

/-- **[NORM]** (`SCLevelsNodes.lean:93`; `proof/levels.md:104`): bilinear norm bound for `(N9w)`. -/
theorem norm {d : ℕ} (hd : 2 ≤ d) (hCol : N6ColStmt d) (hRow : N6RowStmt d) : NormStmt d :=
  norm_proof hd hCol hRow

/-- **[IND]** (`SCLevelsNodes.lean:100`; `proof/levels.md:82,115`): individual row bound. -/
theorem ind {d : ℕ} (hd : 2 ≤ d) : IndStmt d :=
  ind_proof hd

/-- **[WIN]** (`SCLevelsNodes.lean:111`; `proof/levels.md:69`): truncated-row depth window. -/
theorem win {d : ℕ} (hd : 2 ≤ d) : WinStmt d :=
  win_proof hd

/-- **[N3-SUM]** (`SCLevelsNodes.lean:121`; `proof/levels.md:253`): summed `(P2)` price of a window. -/
theorem n3_sum {d : ℕ} (hd : 2 ≤ d) (hN5 : LVN5Stmt d) : N3SumStmt d :=
  n3_sum_proof hd hN5

/-- **[N17-GLUE]** (`SCLevelsNodes.lean:133`; `proof/levels.md:253–255`): `(N17)` moment assembly. -/
theorem n17_glue {d : ℕ} (hd : 2 ≤ d) : N17GlueStmt d :=
  n17_glue_proof hd

/-- **[K3-BRIDGE]** (`SCLevelsNodes.lean:143`; `proof/projection.md:12,62,83`): SC-PROJ to `K3Iface`. -/
theorem k3_bridge {d : ℕ} (hd : 2 ≤ d) : K3BridgeStmt d :=
  k3_bridge_proof hd

end CritFPTAS.SCLevels.N

namespace CritFPTAS.SCLevels

open CritFPTAS.SCCutsPre (Cut)

/-! ## LV-N5 -/

/-- **LV-N5** (`SCLevels.lean:43`; `proof/levels.md:55`), from [N5-CYC] and [N5-LAG]. -/
theorem lv_n5 {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : LVN5Stmt d := by
  classical
  obtain ⟨C1, hC1, h1⟩ := N.n5_cyc hd hP4
  obtain ⟨C2, hC2, h2⟩ := N.n5_lag hd
  refine ⟨C1 + C2, by linarith, fun V _ _ G _ hdeg v N hbb h => ?_⟩
  have hc := h1 V G hdeg v N hbb h
  have hl := h2 V G hdeg v N hbb h
  set cyc := (range (N + 1)).filter (fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧
    ¬ (G.induce (SC.Phi.Geo3.ballLv G (v i) h')).IsAcyclic) with hcyc
  set lag := (range (N + 1)).filter (fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧ ∃ j, j ≤ N ∧
    (j + h' < i ∨ i + h' < j) ∧ v j ∈ SC.Phi.Geo3.ballLv G (v i) h') with hlag
  set w : ℝ := (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) with hw
  have hw0 : 0 ≤ w := by positivity
  have hS0 : 0 ≤ ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x :=
    Finset.sum_nonneg fun x _ => V0c_nonneg G hd hdeg x
  have hP0 : 0 ≤ SCPathCount.pcN1a d V G (bbList v N) :=
    le_trans zero_le_one (pcN1a_ge_one G hd hdeg _)
  have hbound : ∀ T : Finset ℕ, T ⊆ cyc ∪ lag →
      (T.card : ℝ) ≤ (C1 + C2) * w * zN5 G d (bbList v N) := by
    intro T hT
    have hcard : (T.card : ℝ) ≤ (cyc.card : ℝ) + lag.card := by
      exact_mod_cast le_trans (card_le_card hT) (card_union_le _ _)
    have e1 : C1 * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
        ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x =
        C1 * w * ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x := by rw [hw]; ring
    have e2 : C2 * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
        SCPathCount.pcN1a d V G (bbList v N) = C2 * w * SCPathCount.pcN1a d V G (bbList v N) := by
      rw [hw]; ring
    rw [e1] at hc; rw [e2] at hl
    unfold zN5
    nlinarith [mul_nonneg (mul_nonneg hC1 hw0) hP0, mul_nonneg (mul_nonneg hC2 hw0) hS0]
  have eq : ∀ X : ℝ, (C1 + C2) * w * X = (C1 + C2) * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * X :=
    fun X => by rw [hw]; ring
  constructor
  · rw [← eq]
    refine hbound _ fun i hi => ?_
    rw [mem_filter] at hi
    obtain ⟨hiN, hle⟩ := hi
    obtain ⟨r, hr1, hrh, hp⟩ := aOf_le_imp hle
    rcases hp with hcy | ⟨j, hj, hjb⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hiN, r, hr1, hrh, hcy⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨hiN, r, hr1, hrh, j, ?_, Or.inl hj, hjb⟩)
      have := mem_range.1 hiN; omega
  · rw [← eq]
    refine hbound _ fun i hi => ?_
    rw [mem_filter] at hi
    obtain ⟨hiN, hle⟩ := hi
    obtain ⟨r, hr1, hrh, hp⟩ := aOf_le_imp hle
    rcases hp with hcy | ⟨j, hjN, hj, hjb⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hiN, r, hr1, hrh, hcy⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hiN, r, hr1, hrh, j, hjN, hj, hjb⟩)

/-! ## LV-N6 (strong form) -/

/-- **LV-N6, strong form** (`SCLevels.lean:94`; `proof/levels.md:62`), from [N6-NCE], [N6-COL], [N6-ROW]. -/
theorem lv_n6 {d : ℕ} (hd : 2 ≤ d) : LVN6Stmt d := by
  have hnce := N.n6_nce hd
  have hcol := N.n6_col hd hnce
  have hrow := N.n6_row hd
  intro V _ _ G _ hdeg v N hbb h J hJ
  refine ⟨fun i hi j hj hij A hA B hB => hnce V G hdeg v N hbb h i j (hJ i hi).1 (hJ j hj).1 hij
      (hJ i hi).2 (hJ j hj).2 A hA B hB,
    fun r hr z => hcol V G hdeg v N hbb h J hJ r hr z,
    fun i r => hrow V G hdeg v i r, fun r hr x y => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  set s : ℝ := ((Real.sqrt d)⁻¹) ^ h with hs
  have hs0 : 0 < s := by positivity
  have hss : s * s = ((d : ℝ)⁻¹) ^ h := by
    rw [hs, ← mul_pow, ← mul_inv, Real.mul_self_sqrt hd0.le]
  have key := schur_rect J (fun i z => armT G d v i r z) (fun i z => armT_nonneg G d v i r z)
    (R := ((d : ℝ) + 1) / d) (Cc := ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h) hs0
    (fun i _ => hrow V G hdeg v i r) (fun z => hcol V G hdeg v N hbb h J hJ r hr z) x y
  have e : ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h / s = ((d : ℝ) + 1) / d * s := by
    rw [← hss]; field_simp
  rw [e] at key
  calc ∑ i ∈ J, ∑ z, |x i| * armT G d v i r z * |y z|
      ≤ (s * (((d : ℝ) + 1) / d) * ∑ i ∈ J, x i ^ 2 + ((d : ℝ) + 1) / d * s * ∑ z, y z ^ 2) / 2 :=
        key
    _ = ((d : ℝ) + 1) / d * s * ((∑ i ∈ J, x i ^ 2) + ∑ z, y z ^ 2) / 2 := by ring

/-! ## LV-CAPRET, LV-N3-SUM, LV-N17, LV-K3 -/

/-- **LV-CAPRET** (`SCLevels.lean:123`; `reports/SCLEVELS-design.md`). -/
theorem lv_capret {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : LVCapRetStmt d := N.capret hd hP4

/-- **LV-N3-SUM** (`SCLevels.lean:127`; `proof/levels.md:253`), from [N3-SUM] and LV-N5. -/
theorem lv_n3_sum {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : N3SumStmt d :=
  N.n3_sum hd (lv_n5 hd hP4)

/-- **LV-N17** (`SCLevels.lean:132`; `proof/levels.md:246–255`), from [N17-GLUE], [N3-SUM] and LV-N5. -/
theorem lv_n17 {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) (hP2 : P2Iface d)
    (hFF : FrowFwdIface d) : LVN17Stmt d :=
  N.n17_glue hd hP2 hFF (lv_n3_sum hd hP4) (lv_n5 hd hP4)

/-- **LV-K3** (`SCLevels.lean:138`; `proof/projection.md:12,62,83`), from [K3-BRIDGE]. -/
theorem lv_k3 {d : ℕ} (hd : 2 ≤ d) (hG : K3GraphProp) (hO : K3COmitProp) (hK6 : K6FirstBalProp) :
    K3Iface d :=
  N.k3_bridge hd hG hO hK6

/-! ## LV-N9W -/

/-- Total mass of the critical hard-core law (`SCLevels.lean:144`). -/
theorem muC_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) : ∑ σ, SCCutsPre.muC G d σ = 1 :=
  (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).2

/-- **LV-N9W** (`SCLevels.lean:150`; `proof/levels.md:99–115`), from [TREE], [NORM], [IND] and `Probe3LEVELS.n9w`. -/
theorem lv_n9w {d : ℕ} (hd : 2 ≤ d) (hK3 : K3Iface d) (hCM : CutMarkovIface d) : LVN9WStmt d := by
  have htree := N.tree hd hK3 hCM
  have hnorm := N.norm hd (N.n6_col hd (N.n6_nce hd)) (N.n6_row hd)
  have hind := N.ind hd
  intro K CB m0 Cm ct C0 C1 cH hct1 hct2 hC0 hC1 hCm hcH β hβ hβ1 ε hε hεβ
  obtain ⟨C2, htr⟩ := htree K ct C0 C1 (by linarith)
  obtain ⟨Ce, hCe, htr'⟩ := htr ε hε
  obtain ⟨Cn, hCn, hn⟩ := hnorm K CB m0 Cm C2 ct C0 C1 cH Ce hct1 hct2 hC0 hC1 hCm hcH hCe
    β hβ hβ1 ε hε hεβ
  obtain ⟨Ci, hCi, hI⟩ := hind K C2 ct C0 C1 Ce (by linarith) hct2 hC0 hC1 hCe ε hε
  refine ⟨max (2 * Ci) (8 * Cn), le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg v N hbb ι _ _ F J g r w W hr hW hok hH hmult hw0 hwW ν hν hν1 hac
  have hrep : ∀ i ∈ J, ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        nestS G d (F.a i) (F.T₁ i) (F.T₂ i) σ =
          ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
      (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ →
        |cz z σ| ≤ Ce * Real.exp (ε * r) * lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * r) * xiW d (F.T₁ i)) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
        |nestS G d (F.a i) (F.T₁ i) (F.T₂ i) σ -
            nestS G d (F.a i) (F.T₁ i) (F.T₂ i) (SCProb.flipAt σ z)| ≤
          Ce * Real.exp (ε * r) * qW d (F.a i) (F.T₁ i) (F.T₂ i) z) :=
    fun i hi => htr' V G hdeg (F.a i) (F.T₁ i) (F.T₂ i) r hr (hok i hi).2.1
  choose! cz ξ hrp hom hcz hξ hfl using hrep
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum G hd
  have hu : ∀ i, 0 < F.u i := fun i => by unfold NPRows.u; positivity
  have hκ0 : 0 ≤ Cn * Real.exp (-(c2N9 d ct Cm β ε) * r) := by positivity
  have h9 := Probe3LEVELS.n9w (SCCutsPre.muC G d) hμ hμ1 ν hν hν1 hac J
    (fun i σ => nestS G d (F.a i) (F.T₁ i) (F.T₂ i) σ) ξ cz
    (fun i z => Ce * Real.exp (ε * r) * lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z)
    (fun i z => Ce * Real.exp (ε * r) * qW d (F.a i) (F.T₁ i) (F.T₂ i) z)
    (fun i z => mul_nonneg (by positivity) (lW_nonneg G d _ _ _ _ _))
    (fun i z => mul_nonneg (by positivity) (qW_nonneg d _ _ _ _))
    (fun i => Ce * Real.exp (ε * r) * xiW d (F.T₁ i)) F.u w hu hw0 hwW hκ0
    hrp hom hcz hξ hfl
    (hn V G hdeg v N hbb F J g r hr hok hH hmult)
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) :=
    SCProb.kl_nonneg_of_le ν _ hν hμ hac (by rw [hμ1, hν1])
  have hsum : ∑ i ∈ J, w i ^ 2 *
      (∑ z, (Ce * Real.exp (ε * r) * lW G d (F.a i) (F.T₁ i) (F.T₂ i) (C2 * r) z) *
          (Ce * Real.exp (ε * r) * qW d (F.a i) (F.T₁ i) (F.T₂ i) z) +
        (Ce * Real.exp (ε * r) * xiW d (F.T₁ i)) ^ 2) ≤
      Ci * Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := hI V G hdeg (F.a i) (F.T₁ i) (F.T₂ i) r hr (hok i hi).2.1
    nlinarith [sq_nonneg (w i)]
  set M := max (2 * Ci) (8 * Cn) with hM
  have hM1 : 2 * Ci ≤ M := le_max_left _ _
  have hM2 : 8 * Cn ≤ M := le_max_right _ _
  have hS0 : 0 ≤ Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i _ => sq_nonneg _)
  have hT0 : 0 ≤ W ^ 2 * Real.exp (-(c2N9 d ct Cm β ε) * r) * SCProb.kl ν (SCCutsPre.muC G d) :=
    mul_nonneg (mul_nonneg (sq_nonneg W) (Real.exp_pos _).le) hK0
  calc ∑ σ, ν σ * ∑ i ∈ J, (w i * nestS G d (F.a i) (F.T₁ i) (F.T₂ i) σ) ^ 2
      ≤ 2 * (Ci * Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2) +
          8 * (W ^ 2 * (Cn * Real.exp (-(c2N9 d ct Cm β ε) * r))) *
            SCProb.kl ν (SCCutsPre.muC G d) := by linarith
    _ = (2 * Ci) * (Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2) +
          (8 * Cn) * (W ^ 2 * Real.exp (-(c2N9 d ct Cm β ε) * r) *
            SCProb.kl ν (SCCutsPre.muC G d)) := by ring
    _ ≤ M * (Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2) +
          M * (W ^ 2 * Real.exp (-(c2N9 d ct Cm β ε) * r) * SCProb.kl ν (SCCutsPre.muC G d)) := by
        gcongr
    _ = M * Real.exp (-(c1N9 d ct ε) * r) * ∑ i ∈ J, w i ^ 2 +
          M * W ^ 2 * Real.exp (-(c2N9 d ct Cm β ε) * r) * SCProb.kl ν (SCCutsPre.muC G d) := by
        ring

/-! ## LV-N15 -/

section N15Helpers

/-- Product-filter multiplicity bound (`SCLevels.lean:223`). -/
theorem card_filter_prod_le {ι : Type} [Fintype ι] [DecidableEq ι] (pos : ι → ℕ) (m0 : ℕ)
    (hm : ∀ p, (univ.filter (fun i => pos i = p)).card ≤ m0) (J : Finset (ι × Fin 3)) (p : ℕ) :
    (J.filter (fun x => pos x.1 = p)).card ≤ 3 * m0 := by
  calc (J.filter (fun x => pos x.1 = p)).card
      ≤ ((univ.filter (fun i => pos i = p)) ×ˢ (univ : Finset (Fin 3))).card := by
        refine card_le_card fun x hx => ?_
        rw [mem_filter] at hx
        rw [mem_product, mem_filter]
        exact ⟨⟨mem_univ _, hx.2⟩, mem_univ _⟩
    _ = (univ.filter (fun i => pos i = p)).card * 3 := by
        rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ m0 * 3 := Nat.mul_le_mul_right 3 (hm p)
    _ = 3 * m0 := by ring

/-- Indicator sum on `Fin (N + 1)` equals filtered cardinality (`SCLevels.lean:236`). -/
theorem sum_ind_fin (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ p : Fin (N + 1), Probe3LEVELS.ind (P p) = (((range (N + 1)).filter P).card : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun p => Probe3LEVELS.ind (P p)) (N + 1)]
  have e : ∀ i, Probe3LEVELS.ind (P i) = if P i then (1 : ℝ) else 0 := fun i => by
    unfold Probe3LEVELS.ind; split_ifs <;> simp_all
  rw [sum_congr rfl fun i _ => e i, Finset.sum_boole]

/-- Monotonicity of `epsN9` in `β` (`SCLevels.lean:243`). -/
theorem epsN9_mono {d : ℕ} (hd : 2 ≤ d) {ct : ℝ} {Cm : ℕ} {β β' : ℝ} (h : β ≤ β') :
    epsN9 d ct Cm β ≤ epsN9 d ct Cm β' := by
  unfold epsN9
  have hL : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  refine min_le_min le_rfl ?_
  have h24 : (0 : ℝ) ≤ 24 * Cm := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hL) h24

/-- Unweighting step for bilinear bounds (`SCLevels.lean:253`). -/
theorem unweight {χ Z : Type*} [Fintype Z] (L B : χ → Z → ℝ) (J : Finset χ) (u : χ → ℝ)
    (hu : ∀ x, 0 < u x) {m : ℝ} (hm : 0 < m) (hmu : ∀ x ∈ J, m ≤ u x) {κ : ℝ} (hκ : 0 ≤ κ)
    (hn : ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, (u x * L x z) * (u x' * B x' z)) * y x' ≤
        κ * ∑ x ∈ J, y x ^ 2) :
    ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, L x z * B x' z) * y x' ≤
        ((m⁻¹) ^ 2 * κ) * ∑ x ∈ J, y x ^ 2 := by
  intro y hy
  have h := Probe3LEVELS.hnorm_weight L B J u (fun _ => 1) hu (fun _ => zero_le_one)
    (W := m⁻¹) (fun x hx => by
      rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]; exact hmu x hx) hκ hn y hy
  simpa only [one_mul] using h

end N15Helpers

/-- **LV-N15** (`SCLevels.lean:273`; `proof/levels.md:227–240`), from `Probe3LEVELS.n15_level`, LV-N5, [TREE], [NORM], [IND], and [WIN]. -/
theorem lv_n15 {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) (hK3 : K3Iface d)
    (hCM : CutMarkovIface d) : LVN15Stmt d := by
  classical
  obtain ⟨C5', hC5', hn5⟩ := lv_n5 hd hP4
  have htree := N.tree hd hK3 hCM
  have hnorm := N.norm hd (N.n6_col hd (N.n6_nce hd)) (N.n6_row hd)
  have hind := N.ind hd
  have hwin := N.win hd
  intro K Cadm A0 CB m0 hA0 hCBA Cm M0 hCm hM0 ε hε hεM
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hL : 0 < Real.log d := Real.log_pos hd1
  set ct : ℝ := 1 / 2 - 1 / (A0 : ℝ) with hct
  have hA0r : (4 : ℝ) ≤ A0 := by exact_mod_cast hA0
  have hct1 : 1 / 4 ≤ ct := by
    rw [hct]
    have : 1 / (A0 : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hct2 : ct ≤ 1 / 2 := by
    rw [hct]; have : 0 ≤ 1 / (A0 : ℝ) := by positivity
    linarith
  have hct0 : 0 < ct := by linarith
  have hM0r : (0 : ℝ) < M0 := by exact_mod_cast (by omega : 0 < M0)
  have hβM : 1 / (M0 : ℝ) ≤ 1 := by rw [div_le_one hM0r]; exact_mod_cast hM0
  have hε1 : ε ≤ epsN9 d ct Cm 1 := le_trans hεM (epsN9_mono hd hβM)
  obtain ⟨C0, hC0, hW⟩ := hwin K Cadm A0 CB hA0 hCBA
  obtain ⟨C2t, htr⟩ := htree (2 * K) ct C0 2 hct0
  obtain ⟨Ce, hCe, htr'⟩ := htr ε hε
  obtain ⟨Cn1, hCn1, hn1⟩ := hnorm (2 * K) (CB + 1) (3 * m0) Cm C2t ct C0 2 0 Ce hct1 hct2 hC0
    (by norm_num) hCm le_rfl hCe 1 one_pos le_rfl ε hε hε1
  obtain ⟨Cn2, hCn2, hn2⟩ := hnorm (2 * K) (CB + 1) (3 * m0) Cm C2t ct C0 2 0 Ce hct1 hct2 hC0
    (by norm_num) hCm le_rfl hCe (1 / (M0 : ℝ)) (by positivity) hβM ε hε hεM
  obtain ⟨Ci, hCi, hI⟩ := hind (2 * K) C2t ct C0 2 Ce hct0 hct2 hC0 (by norm_num) hCe ε hε
  set C5 : ℝ := C5' * d * (Nat.factorial 6) * Real.exp (Real.log d) / (Real.log d) ^ 6 with hC5d
  have hC5 : 0 ≤ C5 := by rw [hC5d]; positivity
  refine ⟨C5, Ci, Cn1, Cn2, hC5, hCi, hCn1, hCn2, ?_⟩
  intro Cp hCp Csel C13 g13 C14 c14 Ccand bcand δ hCsel hC13 hg13 hC14 hCcand hbcand
    V _ _ G _ hdeg v N hbb ι ρ _ _ _ _ F g M Nstar r hA0M hrN hrow hmult ν hν hν1 hac
    ell Rec sel sz U a hsel hsz hsz0 hN13 ha0 ha hA3pt hN14
  have hμ := muC_nonneg G hd
  have hμ1 := muC_sum G hd
  have hrA : A0 * (1 + g) ≤ r :=
    le_trans (Nat.mul_le_mul_right _ hA0M) (le_trans (Nat.le_add_right _ _) hrN)
  have hr1 : 1 ≤ r := le_trans (by nlinarith) hrA
  -- the pivots
  let piv : ι → Fin (N + 1) := fun i => ⟨F.pos i, Nat.lt_succ_of_le (hrow i).pos_le⟩
  let am : Fin (N + 1) → ℕ∞ := fun p => SC.Phi.Geo3.aMinus G v p.val
  let ap : Fin (N + 1) → ℕ∞ := fun p => SC.Phi.Geo3.aPlus G v N p.val
  -- the pairs, their representation
  set NP := F.toNP v r with hNP
  have hok : ∀ x : ι × Fin 3, r < F.R x.1 →
      NPRowOK G d v N (2 * K) (CB + 1) ct C0 2 g r NP x := fun x hx =>
    hW V G hdeg v N hbb F g r x.1 (hrow x.1) hrA hx x.2
  have hrep : ∀ x : ι × Fin 3, r < F.R x.1 → ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        nestS G d (NP.a x) (NP.T₁ x) (NP.T₂ x) σ =
          ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
      (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ →
        |cz z σ| ≤ Ce * Real.exp (ε * r) * lW G d (NP.a x) (NP.T₁ x) (NP.T₂ x) (C2t * r) z) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → |ξ σ| ≤ Ce * Real.exp (ε * r) * xiW d (NP.T₁ x)) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
        |nestS G d (NP.a x) (NP.T₁ x) (NP.T₂ x) σ -
            nestS G d (NP.a x) (NP.T₁ x) (NP.T₂ x) (SCProb.flipAt σ z)| ≤
          Ce * Real.exp (ε * r) * qW d (NP.a x) (NP.T₁ x) (NP.T₂ x) z) :=
    fun x hx => htr' V G hdeg (NP.a x) (NP.T₁ x) (NP.T₂ x) r hr1 (hok x hx).2.1
  choose! cz ξ hrp hom hcz hξ hfl using hrep
  set Lm : ι × Fin 3 → V → ℝ := fun x z =>
    Ce * Real.exp (ε * r) * lW G d (NP.a x) (NP.T₁ x) (NP.T₂ x) (C2t * r) z with hLm
  set Bm : ι × Fin 3 → V → ℝ := fun x z =>
    Ce * Real.exp (ε * r) * qW d (NP.a x) (NP.T₁ x) (NP.T₂ x) z with hBm
  have hLm0 : ∀ x z, 0 ≤ Lm x z := fun x z => mul_nonneg (by positivity) (lW_nonneg G d _ _ _ _ _)
  have hBm0 : ∀ x z, 0 ≤ Bm x z := fun x z => mul_nonneg (by positivity) (qW_nonneg d _ _ _ _)
  have hSeq : ∀ x σ, rowS G v F r x σ =
      rowSign x.2 * nestS G d (NP.a x) (NP.T₁ x) (NP.T₂ x) σ := fun x σ => rowS_eq G v F r x σ
  have hsg : ∀ k : Fin 3, |rowSign k| = 1 := fun k => by unfold rowSign; split_ifs <;> simp
  -- the scale `u ≥ d^{-(g+C_B+1)}` on every row
  set mW : ℝ := ((d : ℝ)⁻¹) ^ (g + CB + 1) with hmW
  have hmW0 : 0 < mW := by positivity
  have hu : ∀ x, 0 < NP.u x := fun x => by unfold NPRows.u; positivity
  have hmu : ∀ x : ι × Fin 3, mW ≤ NP.u x := by
    intro x
    have hlen : (NP.yR x).length - 1 = (F.y x.1).length + 1 := by
      show (F.yR v x.1).length - 1 = _
      unfold LvRows.yR SCCutsPre.route
      simp
    unfold NPRows.u
    rw [hlen, hmW]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1.le)
      (by have := (hrow x.1).ylen; omega)
  have hmW2 : (mW⁻¹) ^ 2 = (d : ℝ) ^ (2 * (g + CB + 1)) := by
    rw [hmW, ← inv_pow, inv_inv, ← pow_mul, Nat.mul_comm]
  -- the norm inputs at `β = 1` and `β = 1/M₀`
  have hnorm1 := unweight Lm Bm
    (Probe3LEVELS.gateSet (Probe3LEVELS.gH1 r F.R (fun i => Probe3LEVELS.capH Cm (am (piv i)))))
    NP.u hu hmW0 (fun x _ => hmu x) (by positivity)
    (hn1 V G hdeg v N hbb NP _ g r hr1
      (fun x hx => hok x (Probe3LEVELS.gateSet_R (fun i h => h.1) hx))
      (fun x hx => by
        have hx' := (mem_filter.1 hx).2
        have : ⌈(1 : ℝ) * r - 0⌉₊ = r := by simp
        rw [this]
        exact le_of_lt hx'.2)
      (fun p => card_filter_prod_le F.pos m0 hmult _ p))
  have hnorm2 := unweight Lm Bm
    (Probe3LEVELS.gateSet (Probe3LEVELS.gA2 r F.R (fun i => Probe3LEVELS.capH Cm (am (piv i))) M0))
    NP.u hu hmW0 (fun x _ => hmu x) (by positivity)
    (hn2 V G hdeg v N hbb NP _ g r hr1
      (fun x hx => hok x (Probe3LEVELS.gateSet_R (fun i h => h.1) hx))
      (fun x hx => by
        have hx' := (mem_filter.1 hx).2
        obtain ⟨_, hHr, hrMH⟩ := hx'
        beta_reduce at hHr hrMH
        show ((⌈1 / (M0 : ℝ) * r - 0⌉₊ : ℕ) : ℕ∞) ≤ Probe3LEVELS.capH Cm (am (piv x.1))
        generalize Probe3LEVELS.capH Cm (am (piv x.1)) = H at hHr hrMH ⊢
        induction H using ENat.recTopCoe with
        | top => exact le_top
        | coe n =>
          have hrn : r ≤ M0 * n := by exact_mod_cast hrMH
          have : ⌈1 / (M0 : ℝ) * r - 0⌉₊ ≤ n := by
            rw [sub_zero, Nat.ceil_le, div_mul_eq_mul_div, one_mul, div_le_iff₀ hM0r]
            have : (r : ℝ) ≤ M0 * n := by exact_mod_cast hrn
            linarith
          exact_mod_cast this)
      (fun p => card_filter_prod_le F.pos m0 hmult _ p))
  -- (N5) in the exponential form
  have hcnt : ∀ (P : ℕ → Prop) [DecidablePred P] (C X : ℝ),
      (∀ h : ℕ, (((range (N + 1)).filter (fun i => P i ∧ True)).card : ℝ) ≤ X) → True :=
    fun _ _ _ _ _ => trivial
  have hN5gen : ∀ (cnt : ℕ → ℝ), (∀ h : ℕ, cnt h ≤ C5' * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
      zN5 G d (bbList v N)) → ∀ h : ℕ, cnt h ≤ C5 * Real.exp (b5N5 d * h) * zN5 G d (bbList v N) := by
    intro cnt hc h
    have := Probe3LEVELS.n5_exp_of_poly hC5' hd1.le
      (le_trans zero_le_one (zN5_ge_one G hd hdeg _)) hL hc h
    have e : (2 * Real.log d + Real.log d) * (h : ℝ) = b5N5 d * h := by unfold b5N5; ring
    rw [e] at this
    exact this
  have hN5m : ∀ h : ℕ, ∑ p, Probe3LEVELS.ind (am p ≤ (h : ℕ∞)) ≤
      C5 * Real.exp (b5N5 d * h) * zN5 G d (bbList v N) := by
    intro h
    have e := sum_ind_fin N (fun i => SC.Phi.Geo3.aMinus G v i ≤ (h : ℕ∞))
    refine le_of_eq_of_le e ?_
    exact hN5gen (fun h => (capCntM G v N h : ℝ)) (fun h => (hn5 V G hdeg v N hbb h).1) h
  have hN5p : ∀ h : ℕ, ∑ p, Probe3LEVELS.ind (ap p ≤ (h : ℕ∞)) ≤
      C5 * Real.exp (b5N5 d * h) * zN5 G d (bbList v N) := by
    intro h
    have e := sum_ind_fin N (fun i => SC.Phi.Geo3.aPlus G v N i ≤ (h : ℕ∞))
    refine le_of_eq_of_le e ?_
    exact hN5gen (fun h => (capCntP G v N h : ℝ)) (fun h => (hn5 V G hdeg v N hbb h).2) h
  have hmultP : ∀ p : Fin (N + 1), ∑ i, Probe3LEVELS.ind (piv i = p) ≤ (m0 : ℝ) := by
    intro p
    have e : ∑ i, Probe3LEVELS.ind (piv i = p) =
        ((univ.filter (fun i => F.pos i = p.val)).card : ℝ) := by
      have e1 : ∀ i, Probe3LEVELS.ind (piv i = p) = if F.pos i = p.val then (1 : ℝ) else 0 :=
        fun i => by
          have hiff : (piv i = p) ↔ F.pos i = p.val := Fin.ext_iff
          unfold Probe3LEVELS.ind
          by_cases h : F.pos i = p.val
          · rw [if_pos (hiff.2 h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      rw [sum_congr rfl fun i _ => e1 i, Finset.sum_boole]
    rw [e]; exact_mod_cast hmult p.val
  have hb5 : 0 ≤ b5N5 d := by unfold b5N5; positivity
  have hres := Probe3LEVELS.n15_level (P := Fin (N + 1)) (ρ := ρ) (Z := V)
    (Cm := Cm) (Cp := Cp) (M0 := M0) (by omega) (by omega) hM0
    (C5 := C5) (b5 := b5N5 d) (mult := (m0 : ℝ)) (C1 := Ci) (c1 := c1N9 d ct ε)
    (C2 := Cn1 * (d : ℝ) ^ (2 * (g + CB + 1))) (c2 := c2N9 d ct Cm 1 ε)
    (C3 := Cn2 * (d : ℝ) ^ (2 * (g + CB + 1))) (c3 := c2N9 d ct Cm (1 / (M0 : ℝ)) ε)
    (Csel := Csel) (C13 := C13) (g13 := g13) (C14 := C14) (c14 := c14) (Ccand := Ccand)
    (bcand := bcand) (δ := δ)
    hC5 hb5 (Nat.cast_nonneg _) hCi (by positivity) (by positivity) hCsel hC13 hg13 hC14
    hCcand hbcand (g := g) (A0 := A0) (M := M) (Nstar := Nstar) hA0M
    (SCCutsPre.muC G d) hμ hμ1 ν hν hν1 hac r hrN (Zc := zN5 G d (bbList v N))
    (le_trans zero_le_one (zN5_ge_one G hd hdeg _))
    piv am ap F.R ell (rowS G v F r)
    (fun x σ => rowSign x.2 * ξ x σ) (fun x z σ => rowSign x.2 * cz x z σ) Lm Bm hLm0 hBm0
    (fun x => Ce * Real.exp (ε * r) * xiW d (NP.T₁ x)) Rec sel sz U
    (κ1 := (mW⁻¹) ^ 2 * (Cn1 * Real.exp (-(c2N9 d ct Cm 1 ε) * r)))
    (κ2 := (mW⁻¹) ^ 2 * (Cn2 * Real.exp (-(c2N9 d ct Cm (1 / (M0 : ℝ)) ε) * r))) (a := a)
    hN5m hN5p hmultP
    (fun x hx σ hσ => by
      rw [hSeq, hrp x hx σ hσ, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun z _ => by ring)
    (fun x hx z σ => by rw [hom x hx z σ])
    (fun x hx z σ hσ => by rw [abs_mul, hsg, one_mul]; exact hcz x hx z σ hσ)
    (fun x hx σ hσ => by rw [abs_mul, hsg, one_mul]; exact hξ x hx σ hσ)
    (fun x hx z σ h1 h2 => by
      rw [hSeq, hSeq, ← mul_sub, abs_mul, hsg, one_mul]; exact hfl x hx z σ h1 h2)
    (fun x hx _ => hI V G hdeg (NP.a x) (NP.T₁ x) (NP.T₂ x) r hr1 (hok x hx).2.1)
    (by positivity) (by rw [hmW2]; exact le_of_eq (by ring)) hnorm1
    (by positivity) (by rw [hmW2]; exact le_of_eq (by ring)) hnorm2
    hsel hsz hsz0 hN13 (fun x σ => rowS_abs_le_one G hd v F r x σ) ha0 ha hA3pt hN14
  exact hres

end CritFPTAS.SCLevels
