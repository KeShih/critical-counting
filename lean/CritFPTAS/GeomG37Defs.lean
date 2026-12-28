import CritFPTAS.GeomG2Defs
import CritFPTAS.SCLevelsN_n6_row
import CritFPTAS.SCHrelFinal

/-!
# F7a (`G3Steps` / `G7Steps`, GEOM-G2 line): definitions and shared helpers (`GeomG37Defs`, sorry-free)

Obligation `g37steps`: producer of the unowned input **F7a** (`SCGeom.G3Steps`, `SCGeom.G7Steps`,
`SCGeomRates.lean:86, :271`) consumed by `SCGeom.g7_C1G7`, `g5_chain`, `g5_second_chain`,
`h101_shape`, `g11_class2_shape`, `g11_class3_shape` (`SCGeomFinal.lean`, `SCGeomShape.lean`,
`SCGeomG11.lean`). Design log: `formalization/reports/G37STEPS-design.md`.

Source: `proof/geometry.md:30–46` (the two `(G3)` tests and the proof of the second bound of `(G3)`),
`proof/geometry.md:58–79` (`(G6)` and `(G7)` for loops, scalar cycles, and determinant cycles).

This module holds **only fixed definitions** and proved elementary helpers (no `sorry`). The node
statements are in `GeomG37Nodes.lean`, the target assembly in `GeomG37.lean`, and the proved nodes
in `GeomG37N_*.lean`.

## Objects (fixed definitions)

* `Param`: the constant-before-input parameter bundle `θ = (D0, Cdisp, Csup, Cext, Cpiv, Cf, Cb)`
  carrying the contact radius `D0`, cap displacement `Cdisp`, kernel sup bound `Csup`, extension-mass
  constant `Cext` (`SC.Hrel.HExt`), pivot-mass constant `Cpiv` (`SC.Hrel.HPiv`), and forward/backward
  `(G4)` constants `Cf`, `Cb`. `Param.D0 : Param → ℕ` matches the `D0 : Θ → ℕ` argument of
  `SCGeom.G3Steps`.
* `UnPair d Cm θ r s` (`geometry.md:33, :36–38`): an unshifted `(G3)` pair instance at lengths
  `(r, s)` with symmetric squared row+column sum `u.sqSum` and normalized ratio `u.ratio = u.sqSum / Z`,
  where `Z = GeomG2.zG X.G d X.v X.N = SCLevels.zN5 X.G d (bbList X.v X.N)`.
* `ShPair d Cm θ r` (`geometry.md:34, :36–38`): a shifted `(G3)` pair instance at target length `0`
  with squared row+column sum `u.sqSum` and normalized ratio `u.ratio = u.sqSum / Z`.
* `g3Q d Cm θ r s`: `sSup` of the normalized ratios over all `UnPair` (and, at `s = 0`, `ShPair`)
  instances at `(d, Cm, θ, r, s)`.
* `ReceiverProxStmt d`: the shared `(G3)_2` receiver-proximity bound (row C11 of `COMP-OWNERS.md`,
  `geometry.md:44`), proved for all simple-path arms (`SC.Hrel.IsArm`) using `GeomG2.badT` at scale
  `6a` and `GeomG2.list_eq_of_acyclic_induce` (multiplicity 1 in an acyclic `6a`-ball).
* `g7Sum D ℓ₀ C R pivR`: `∑ i, (∑ ℓ with pivR ℓ = i, D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2` —
  definitionally identical to the LHS of `hG7` in `g5_chain`, `g5_second_chain`, `h101_shape`,
  `g11_class2_shape`, `g11_class3_shape`.
* `LoopCycle d Cm θ A` (`k = 1, B = 0`) and `LongCycle d Cm θ m A B` (`k = m + 2 ≥ 2`, with 3-way
  `RetainedPair` covering scalar cycles with unshifted or shifted outgoing contact and determinant
  cycles retaining either the outgoing or the incoming leg of `R`): the cycle families of `(G7)`.
* `g7F d Cm θ k A B`: `sSup` of `g7Sum / Z` over `LoopCycle` (`k = 1, B = 0`) and `LongCycle`
  (`k = m + 2`); empty (`sSup ∅ = 0`) at `k = 0`.

## Shared helpers proved here

* `pcN1a_ge_one`, `pcN1a_le_zG`, `zG_ge_one`, `zG_pos` (`Z ≥ pcN1a ≥ 1 > 0`).
* `fiber_mass_le_of_hext`, `card_arms_mul_le`, `hpiv_of_hext`, `LVN6_of_isBackbone`,
  `arm_col_of_hext` (deriving fiber mass, `HPiv`, and `(G1)` column bounds directly from `HExt`).
* `edist_le_of_isChain`, `edist_mem_le_of_isChain`, `edist_mem_last_le_of_isChain`,
  `edist_last_of_relUn`, `edist_last_of_g3Sh`, `not_capTestP_of_good`, `card_good_near_6a`.
* `UnPair.transpose`, `UnPair.transpose_ratio`, `UnPair.sum_P_eq_total`, `UnPair.row_sum_eq`,
  `UnPair.col_sum_eq`; `ShPair.sum_P_eq_total`, `ShPair.row_sum_eq`, `ShPair.col_sum_eq`.
* `g7Sum_le_of_inj`, `cyc_pin_le_out`, `cyc_pin_le_in`.

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)
open CritFPTAS.SCGen (Diagram cycMass)

/-! ## 1. Parameter bundle `Param` -/

/-- Parameter bundle `θ` quantified before graph instances in `G3Steps` and `G7Steps`
(constants before inputs, `LOCAL_WORKFLOW.md` §2). -/
structure Param where
  /-- Contact / connector / offshoot radius `D₀` (`geometry.md:33–34`). -/
  D0 : ℕ
  /-- Cap displacement `Cdisp` in `H_i ≥ r − Cdisp` (`geometry.md:7`). -/
  Cdisp : ℕ
  /-- Pointwise upper bound on contact kernels (`geometry.md:49`). -/
  Csup : ℝ
  /-- Extension-mass constant of `SC.Hrel.HExt` (`geometry.md:12, :42, :58`). -/
  Cext : ℝ
  /-- Pivot-mass constant of `SC.Hrel.HPiv` (`geometry.md:7, :36`). -/
  Cpiv : ℝ
  /-- Forward `(G4)` constant on cycle arrows (`geometry.md:51, :58`). -/
  Cf : ℝ
  /-- Backward `(G4)` constant on cycle arrows (`geometry.md:53, :58`). -/
  Cb : ℝ
  hCsup : 0 ≤ Csup
  hCext : 0 ≤ Cext
  hCpiv : 0 ≤ Cpiv
  hCf : 0 ≤ Cf
  hCb : 0 ≤ Cb

/-! ## 2. Path cost `zG` positivity and `(N1a)` comparison -/

section PathCost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `SC.Hrel.bb X` and `SCLevels.bbList X.v X.N` are definitionally equal. -/
theorem bb_eq_bbList (X : FGeom V) : SC.Hrel.bb X = SCLevels.bbList X.v X.N := rfl

private lemma wd_nonneg (d : ℕ) (π : List V) : 0 ≤ Walks.wd d π := by
  unfold Walks.wd
  positivity

private lemma tlen_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V)
    (a b : SCPathCount.Label V) (l : ℕ) : 0 ≤ SCPathCount.Tlen G d P a b l := by
  unfold SCPathCount.Tlen
  cases SCPathCount.img P a <;> cases SCPathCount.img P b
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact sum_nonneg fun π _ => wd_nonneg d π

private lemma pairLen_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V)
    (l : ℕ) : 0 ≤ SCPathCount.pairLen G d P l := by
  unfold SCPathCount.pairLen SCPathCount.pairLenOn
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => tlen_nonneg G d P a b l

/-- `pcN1a d V G P ≥ 1` always (the `sup'` is bounded below by the nonnegative `l = 0` term). -/
theorem pcN1a_ge_one (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) :
    1 ≤ SCPathCount.pcN1a d V G P := by
  unfold SCPathCount.pcN1a
  have h0 : 0 ≤ SCPathCount.pairLen G d P 0 / ((1 : ℝ) + (0 : ℕ)) ^ 2 := by
    have hp := pairLen_nonneg G d P 0
    positivity
  have hmem : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
  have hle := Finset.le_sup' (f := fun l : ℕ => SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2)
    hmem
  linarith

/-- `pcN1a ≤ zG = pcN1a + ∑ V₀` on a graph of max degree `≤ d + 1`. -/
theorem pcN1a_le_zG {d : ℕ} (hd : 2 ≤ d) (X : FGeom V) [DecidableRel X.G.Adj]
    (hdeg : ∀ u, X.G.degree u ≤ d + 1) :
    SCPathCount.pcN1a d V X.G (SC.Hrel.bb X) ≤ GeomG2.zG X.G d X.v X.N := by
  rw [bb_eq_bbList]
  unfold GeomG2.zG SCLevels.zN5
  have hV : 0 ≤ ∑ x ∈ (SCLevels.bbList X.v X.N).toFinset, SCCutsPre.V0c X.G d x :=
    sum_nonneg fun x _ => by
      unfold SCCutsPre.V0c
      exact SCLarge.V0_nonneg' X.G d (SCCutsPre.N.cutCharge_nonneg hd X.G hdeg) x
  linarith

/-- `zG ≥ 1` on any graph of max degree `≤ d + 1`. -/
theorem zG_ge_one {d : ℕ} (hd : 2 ≤ d) (X : FGeom V) [DecidableRel X.G.Adj]
    (hdeg : ∀ u, X.G.degree u ≤ d + 1) :
    1 ≤ GeomG2.zG X.G d X.v X.N :=
  (pcN1a_ge_one d X.G (SC.Hrel.bb X)).trans (pcN1a_le_zG hd X hdeg)

/-- `0 < zG` on any graph of max degree `≤ d + 1`. -/
theorem zG_pos {d : ℕ} (hd : 2 ≤ d) (X : FGeom V) [DecidableRel X.G.Adj]
    (hdeg : ∀ u, X.G.degree u ≤ d + 1) :
    0 < GeomG2.zG X.G d X.v X.N :=
  lt_of_lt_of_le zero_lt_one (zG_ge_one hd X hdeg)

end PathCost

/-! ## 3. Arm-family bounds derived directly from `HExt` -/

section ArmHExt

variable {V : Type} [Fintype V] [DecidableEq V]

/-- From `HExt` at length `r`, every single arm fiber carries mass at most `Cext · d^{-r}`. -/
theorem fiber_mass_le_of_hext {d : ℕ} {Cext : ℝ} (hCext : 0 ≤ Cext) {Λ : Type} [Fintype Λ]
    {arm : Λ → List V} {μ : Λ → ℝ} (r : ℕ) (hμ : ∀ ℓ, 0 ≤ μ ℓ)
    (hlen : ∀ ℓ, (arm ℓ).length = r + 1) (hext : SC.Hrel.HExt d Cext arm μ) (a : List V) :
    ∑ ℓ ∈ univ.filter (fun ℓ => arm ℓ = a), μ ℓ ≤ Cext * ((d : ℝ)⁻¹) ^ r := by
  classical
  by_cases ha : a.length = r + 1
  · refine le_trans ?_ (hext a r ha)
    refine sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ => hμ ℓ
    rw [mem_filter] at hℓ ⊢
    exact ⟨mem_univ _, hℓ.2 ▸ List.prefix_rfl⟩
  · have hemp : univ.filter (fun ℓ => arm ℓ = a) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ℓ _ hEq
      exact ha (hEq ▸ hlen ℓ)
    rw [hemp, sum_empty]
    positivity

/-- Forward arm count bound `(N6-ROW)`: `(#arms_r(i)) · d^{-r} ≤ (d+1)/d`. -/
theorem card_arms_mul_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ d + 1) (v : ℕ → V) (i r : ℕ) :
    ((SCLevels.arms G v i r).card : ℝ) * ((d : ℝ)⁻¹) ^ r ≤ ((d : ℝ) + 1) / d := by
  classical
  have hrow := SCLevels.N.n6_row_proof hd V G hdeg v i r
  have hsum : ∑ z, SCLevels.armT G d v i r z =
      ((SCLevels.arms G v i r).card : ℝ) * ((d : ℝ)⁻¹) ^ r := by
    simp only [SCLevels.armT, ← Finset.sum_mul]
    congr 1
    norm_cast
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun A : List V => A.getLastD (v i)) (t := (univ : Finset V))
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.filter_congr fun A hA => ?_
    have hlen := ((SCLevels.mem_arms G).1 hA).2
    have hne : A ≠ [] := by intro h; subst h; simp at hlen
    simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  rwa [← hsum]

/-- `HExt` on eligible arms of length `r` implies `HPiv` at their issuing pivots with constant
`Cext · (d+1)/d`. -/
theorem hpiv_of_hext {d : ℕ} (hd : 2 ≤ d) (X : FGeom V) [DecidableRel X.G.Adj]
    (hdeg : ∀ u, X.G.degree u ≤ d + 1) {Cext : ℝ} (hCext : 0 ≤ Cext) {Λ : Type} [Fintype Λ]
    {r : ℕ} (ipos : Λ → ℕ) (arm : Λ → List V) (μ : Λ → ℝ) (hμ : ∀ ℓ, 0 ≤ μ ℓ)
    (harm : ∀ ℓ, SC.Hrel.IsArm X (ipos ℓ) (arm ℓ) ∧ (arm ℓ).length = r + 1)
    (hext : SC.Hrel.HExt d Cext arm μ) :
    SC.Hrel.HPiv (Cext * (((d : ℝ) + 1) / d)) ipos μ := by
  classical
  intro i
  set S := univ.filter (fun ℓ => ipos ℓ = i) with hS
  have hmaps : ∀ ℓ ∈ S, arm ℓ ∈ SCLevels.arms X.G X.v i r := by
    intro ℓ hℓ
    have hi : ipos ℓ = i := (mem_filter.1 hℓ).2
    rw [SCLevels.mem_arms]
    have h1 := (harm ℓ).1
    rw [hi] at h1
    exact ⟨h1, (harm ℓ).2⟩
  calc ∑ ℓ ∈ S, μ ℓ
      = ∑ a ∈ SCLevels.arms X.G X.v i r, ∑ ℓ ∈ S.filter (fun ℓ => arm ℓ = a), μ ℓ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ a ∈ SCLevels.arms X.G X.v i r, ∑ ℓ ∈ univ.filter (fun ℓ => arm ℓ = a), μ ℓ := by
        refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ => hμ ℓ
        rw [mem_filter] at hℓ ⊢
        exact ⟨mem_univ _, hℓ.2⟩
    _ ≤ ∑ _a ∈ SCLevels.arms X.G X.v i r, Cext * ((d : ℝ)⁻¹) ^ r :=
        sum_le_sum fun a _ => fiber_mass_le_of_hext hCext r hμ (fun ℓ => (harm ℓ).2) hext a
    _ = Cext * (((SCLevels.arms X.G X.v i r).card : ℝ) * ((d : ℝ)⁻¹) ^ r) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ Cext * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_left (card_arms_mul_le hd X.G hdeg X.v i r) hCext

/-- Discharge `SCGeom.LVN6` directly from `SCLevels.LVN6Stmt` and `IsBackbone` (no `FFacts` needed). -/
theorem LVN6_of_isBackbone (X : FGeom V) [DecidableRel X.G.Adj] {d : ℕ}
    (hdeg : ∀ u, X.G.degree u ≤ d + 1) (hbb : SCLevels.IsBackbone X.G X.v X.N)
    (hN6 : SCLevels.LVN6Stmt d) : SCGeom.LVN6 X d (((d : ℝ) + 1) / d) := by
  intro J h r hhr hJ z
  simp_rw [SCGeom.armT_eq_sclevels]
  exact (hN6 V X.G hdeg X.v X.N hbb h J hJ).2.1 r hhr z

/-- `(G1)` column bound for any `HExt` arm family (works for scalar rows, named prefixes, and
marginalized determinant rows alike, without a multiplicity parameter `Km`). -/
theorem arm_col_of_hext {d Cm Cdisp r : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (X : FGeom V) [DecidableRel X.G.Adj] (hdeg : ∀ u, X.G.degree u ≤ d + 1)
    (hbb : SCLevels.IsBackbone X.G X.v X.N) (hN6 : SCLevels.LVN6Stmt d)
    {Cext : ℝ} (hCext : 0 ≤ Cext) {Λ : Type} [Fintype Λ]
    (ipos : Λ → ℕ) (arm : Λ → List V) (μ : Λ → ℝ) (hμ : ∀ ℓ, 0 ≤ μ ℓ)
    (harm : ∀ ℓ, SC.Hrel.IsArm X (ipos ℓ) (arm ℓ) ∧ (arm ℓ).length = r + 1)
    (hcap : ∀ ℓ, ipos ℓ ∈ SCGeom.Jcap X Cm Cdisp r) (hext : SC.Hrel.HExt d Cext arm μ) (z : V) :
    ∑ ℓ ∈ univ.filter (fun ℓ => (arm ℓ).getLast? = some z), μ ℓ ≤
      Cext * SCGeom.CG1 d Cdisp (((d : ℝ) + 1) / d) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := by
  classical
  set S := univ.filter (fun ℓ => (arm ℓ).getLast? = some z) with hS
  set Sig := (SCGeom.Jcap X Cm Cdisp r).sigma (fun i => SCGeom.armsTo X i r z) with hSig
  have hmaps : ∀ ℓ ∈ S, (⟨ipos ℓ, arm ℓ⟩ : Σ _ : ℕ, List V) ∈ Sig := by
    intro ℓ hℓ
    rw [hSig, mem_sigma]
    exact ⟨hcap ℓ, (SCGeom.mem_armsTo X).2 ⟨(harm ℓ).1, (harm ℓ).2, (mem_filter.1 hℓ).2⟩⟩
  have hstep1 : ∑ ℓ ∈ S, μ ℓ ≤ Cext * ∑ i ∈ SCGeom.Jcap X Cm Cdisp r, SCGeom.armT X d i r z := by
    calc ∑ ℓ ∈ S, μ ℓ
        = ∑ p ∈ Sig, ∑ ℓ ∈ S.filter (fun ℓ => (⟨ipos ℓ, arm ℓ⟩ : Σ _ : ℕ, List V) = p), μ ℓ :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ Sig, ∑ ℓ ∈ univ.filter (fun ℓ => arm ℓ = p.2), μ ℓ := by
          refine sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ => hμ ℓ
          rw [mem_filter] at hℓ ⊢
          refine ⟨mem_univ _, ?_⟩
          have hp := congrArg Sigma.snd hℓ.2
          simpa using hp
      _ ≤ ∑ _p ∈ Sig, Cext * ((d : ℝ)⁻¹) ^ r :=
          sum_le_sum fun p _ => fiber_mass_le_of_hext hCext r hμ (fun ℓ => (harm ℓ).2) hext p.2
      _ = Cext * (((Sig.card : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ r) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ = Cext * ∑ i ∈ SCGeom.Jcap X Cm Cdisp r, SCGeom.armT X d i r z := by
          congr 1
          rw [hSig, card_sigma, Nat.cast_sum, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          unfold SCGeom.armT; ring
  have hN6' : SCGeom.LVN6 X d (((d : ℝ) + 1) / d) := LVN6_of_isBackbone X hdeg hbb hN6
  have hCN6 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  have hg1 := SCGeom.g1_col hd hCm Cdisp hCN6 X hN6' r z
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [← SCGeom.rpow_neg_eq_dneg hd0] at hg1
  calc ∑ ℓ ∈ S, μ ℓ
      ≤ Cext * ∑ i ∈ SCGeom.Jcap X Cm Cdisp r, SCGeom.armT X d i r z := hstep1
    _ ≤ Cext * (SCGeom.CG1 d Cdisp (((d : ℝ) + 1) / d) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
        mul_le_mul_of_nonneg_left hg1 hCext
    _ = _ := by ring

end ArmHExt

/-! ## 4. Graph distances, contact proximity, and acyclic `6a`-balls -/

section MetricHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every adjacent pair has `edist ≤ 1`. -/
lemma edist_le_one_of_adj {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    G.edist u w ≤ 1 := by
  have := SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

/-- Along a walk `L`, `edist (head L) (last L) ≤ L.length - 1`. -/
theorem edist_le_of_isChain {G : SimpleGraph V} :
    ∀ {L : List V} {u w : V}, L.IsChain G.Adj → L.head? = some u → L.getLast? = some w →
      G.edist u w ≤ ((L.length - 1 : ℕ) : ℕ∞)
  | [], _, _, _, hu, _ => by simp at hu
  | [x], u, w, _, hu, hw => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hw
    subst hu; subst hw
    simp
  | x :: y :: t, u, w, hc, hu, hw => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hc
    have hw' : (y :: t).getLast? = some w := by simpa using hw
    have ih := edist_le_of_isChain hc.2 rfl hw'
    have h1 : G.edist x y ≤ 1 := edist_le_one_of_adj hc.1
    have htri : G.edist x w ≤ G.edist x y + G.edist y w := SimpleGraph.edist_triangle
    have hlen : ((x :: y :: t).length - 1 : ℕ) = 1 + ((y :: t).length - 1) := by simp; omega
    rw [hlen, Nat.cast_add, Nat.cast_one]
    exact htri.trans (add_le_add h1 ih)

/-- Every vertex `x` on a walk `L` starting at `u` has `edist u x ≤ L.length - 1`. -/
theorem edist_mem_le_of_isChain {G : SimpleGraph V} :
    ∀ {L : List V} {u x : V}, L.IsChain G.Adj → L.head? = some u → x ∈ L →
      G.edist u x ≤ ((L.length - 1 : ℕ) : ℕ∞)
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, x, _, hu, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.mem_singleton] at hx
    subst hu; subst hx; simp
  | a :: b :: t, u, x, hc, hu, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp
    · have ih := edist_mem_le_of_isChain hc.2 rfl hx'
      have h1 : G.edist a b ≤ 1 := edist_le_one_of_adj hc.1
      have htri : G.edist a x ≤ G.edist a b + G.edist b x := SimpleGraph.edist_triangle
      have hlen : ((a :: b :: t).length - 1 : ℕ) = 1 + ((b :: t).length - 1) := by simp; omega
      rw [hlen, Nat.cast_add, Nat.cast_one]
      exact htri.trans (add_le_add h1 ih)

/-- Every vertex `x` on a walk `L` ending at `w` has `edist x w ≤ L.length - 1`. -/
theorem edist_mem_last_le_of_isChain {G : SimpleGraph V} {L : List V} {w x : V}
    (hc : L.IsChain G.Adj) (hw : L.getLast? = some w) (hx : x ∈ L) :
    G.edist x w ≤ ((L.length - 1 : ℕ) : ℕ∞) := by
  have hcr : L.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hc.imp fun _ _ hab => hab.symm
  have hhr : L.reverse.head? = some w := by rwa [List.head?_reverse]
  have hxr : x ∈ L.reverse := List.mem_reverse.2 hx
  have h := edist_mem_le_of_isChain hcr hhr hxr
  rw [List.length_reverse] at h
  rwa [SimpleGraph.edist_comm]

/-- `RelUn` gives positions `≤ N` and endpoints at distance `≤ D0`. -/
theorem edist_last_of_relUn (X : FGeom V) {D0 e l : ℕ} {E L : List V}
    (h : SC.Hrel.RelUn X D0 e E l L) :
    e ≤ X.N ∧ l ≤ X.N ∧ ∃ w₁ w₂, E.getLast? = some w₁ ∧ L.getLast? = some w₂ ∧
      X.G.edist w₁ w₂ ≤ (D0 : ℕ∞) := by
  rcases h with ⟨hlt, hlN, -, -, ⟨κ, hκw, hκ0, hκ1, hκl⟩, -⟩ |
    ⟨hlt, heN, -, -, ⟨κ, hκw, hκ0, hκ1, hκl⟩, -⟩
  · refine ⟨by omega, hlN, ?_⟩
    cases hκ : κ with
    | nil => exact absurd hκ hκw.1
    | cons a t =>
      have hne : a :: t ≠ [] := List.cons_ne_nil a t
      refine ⟨a, (a :: t).getLast hne, ?_, ?_, ?_⟩
      · rw [← hκ0, hκ]; rfl
      · rw [← hκ1, hκ, List.getLast?_eq_some_getLast hne]
      · have hd := edist_le_of_isChain (hκ ▸ hκw.2) rfl (List.getLast?_eq_some_getLast hne)
        have hlen : (a :: t).length - 1 ≤ D0 := by rw [← hκ]; omega
        exact hd.trans (by exact_mod_cast hlen)
  · refine ⟨heN, by omega, ?_⟩
    cases hκ : κ with
    | nil => exact absurd hκ hκw.1
    | cons a t =>
      have hne : a :: t ≠ [] := List.cons_ne_nil a t
      refine ⟨(a :: t).getLast hne, a, ?_, ?_, ?_⟩
      · rw [← hκ1, hκ, List.getLast?_eq_some_getLast hne]
      · rw [← hκ0, hκ]; rfl
      · have hd := edist_le_of_isChain (hκ ▸ hκw.2) rfl (List.getLast?_eq_some_getLast hne)
        have hlen : (a :: t).length - 1 ≤ D0 := by rw [← hκ]; omega
        rw [SimpleGraph.edist_comm]
        exact hd.trans (by exact_mod_cast hlen)

/-- `G3Sh` gives positions `≤ N` and arm endpoint within distance `≤ D0` of `v k`. -/
theorem edist_last_of_g3Sh (X : FGeom V) {D0 i k : ℕ} {A : List V}
    (h : SC.Hrel.G3Sh X D0 i k A) :
    i ≤ X.N ∧ k ≤ X.N ∧ ∃ w, A.getLast? = some w ∧ X.G.edist w (X.v k) ≤ (D0 : ℕ∞) := by
  obtain ⟨hiN, hkN, -, ⟨O, z, hO, hlast, hzO⟩, -⟩ := h
  refine ⟨hiN, hkN, z, hlast, ?_⟩
  have hd := edist_mem_le_of_isChain hO.2.2.1 hO.1 hzO
  have hlen : O.length - 1 ≤ D0 := by have := hO.2.2.2.1; omega
  rw [SimpleGraph.edist_comm]
  exact hd.trans (by exact_mod_cast hlen)

/-- A receiver `j ≤ N` outside `badT G v N m` (with `1 ≤ m`) fails `capTestP` at radius `m`:
its `m`-ball is acyclic and contains no pivot at lag `> m`. -/
theorem not_capTestP_of_good (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) {N j m : ℕ}
    (hjN : j ≤ N) (hm : 1 ≤ m) (hgood : j ∉ GeomG2.badT G v N m) :
    ¬ SC.Phi.Geo3.capTestP G v N j m := by
  classical
  intro htest
  apply hgood
  unfold GeomG2.badT
  rw [mem_filter]
  refine ⟨mem_range.2 (Nat.lt_succ_of_le hjN), ?_⟩
  unfold SC.Phi.Geo3.aPlus SC.Phi.Geo3.aOf
  have hex : ∃ r, 1 ≤ r ∧ SC.Phi.Geo3.capTestP G v N j r := ⟨m, hm, htest⟩
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hm, htest⟩

/-- At most `12a + 1` good receivers (at scale `6a`, `1 ≤ a`) lie within distance `3a` of a vertex `u`. -/
theorem card_good_near_6a (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) {N a : ℕ}
    (ha : 1 ≤ a) (u : V) :
    ((range (N + 1)).filter (fun j => j ∉ GeomG2.badT G v N (6 * a) ∧
      G.edist u (v j) ≤ ((3 * a : ℕ) : ℕ∞))).card ≤ 12 * a + 1 := by
  classical
  set S := (range (N + 1)).filter (fun j => j ∉ GeomG2.badT G v N (6 * a) ∧
    G.edist u (v j) ≤ ((3 * a : ℕ) : ℕ∞)) with hS
  by_cases hemp : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hemp
    rw [hS, mem_filter, mem_range] at hj₀
    have hj₀N : j₀ ≤ N := Nat.lt_succ_iff.1 hj₀.1
    have hnot := not_capTestP_of_good G v hj₀N (by omega : 1 ≤ 6 * a) hj₀.2.1
    have hsub : S ⊆ Icc (j₀ - 6 * a) (j₀ + 6 * a) := by
      intro j hj
      rw [hS, mem_filter, mem_range] at hj
      have hjN : j ≤ N := Nat.lt_succ_iff.1 hj.1
      have hdist : G.edist (v j₀) (v j) ≤ ((6 * a : ℕ) : ℕ∞) := by
        have h1 : G.edist (v j₀) u ≤ ((3 * a : ℕ) : ℕ∞) := by
          rw [SimpleGraph.edist_comm]; exact hj₀.2.2
        have h2 : G.edist u (v j) ≤ ((3 * a : ℕ) : ℕ∞) := hj.2.2
        have htri : G.edist (v j₀) (v j) ≤ G.edist (v j₀) u + G.edist u (v j) :=
          SimpleGraph.edist_triangle
        have h6 : ((6 * a : ℕ) : ℕ∞) = ((3 * a : ℕ) : ℕ∞) + ((3 * a : ℕ) : ℕ∞) := by
          norm_cast; omega
        rw [h6]
        exact htri.trans (add_le_add h1 h2)
      have hnolag : ¬ (j + 6 * a < j₀ ∨ j₀ + 6 * a < j) := fun hlag =>
        hnot (Or.inr ⟨j, hjN, hlag, hdist⟩)
      rw [mem_Icc]
      omega
    calc S.card ≤ (Icc (j₀ - 6 * a) (j₀ + 6 * a)).card := card_le_card hsub
      _ = j₀ + 6 * a + 1 - (j₀ - 6 * a) := Nat.card_Icc _ _
      _ ≤ 12 * a + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hemp, card_empty]
    omega

end MetricHelpers

/-! ## 5. `(G3)` pair instances (`UnPair`, `ShPair`) and `g3Q` -/

section G3Defs

/-- **Test 1 (unshifted) `(G3)` pair instance** (`geometry.md:33, :36–38`) at arm lengths `(r, s)`. -/
structure UnPair (d Cm : ℕ) (θ : Param) (r s : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  X : FGeom V
  [dG : DecidableRel X.G.Adj]
  hdeg : ∀ u, X.G.degree u ≤ d + 1
  hbb : SCLevels.IsBackbone X.G X.v X.N
  Λ₁ : Type
  [f₁ : Fintype Λ₁]
  [d₁ : DecidableEq Λ₁]
  Λ₂ : Type
  [f₂ : Fintype Λ₂]
  [d₂ : DecidableEq Λ₂]
  ipos₁ : Λ₁ → ℕ
  arm₁ : Λ₁ → List V
  μ₁ : Λ₁ → ℝ
  ipos₂ : Λ₂ → ℕ
  arm₂ : Λ₂ → List V
  μ₂ : Λ₂ → ℝ
  Aker : Λ₁ → Λ₂ → ℝ
  hμ₁ : ∀ x, 0 ≤ μ₁ x
  hμ₂ : ∀ y, 0 ≤ μ₂ y
  hAker0 : ∀ x y, 0 ≤ Aker x y
  hAkerSup : ∀ x y, Aker x y ≤ θ.Csup
  harm₁ : ∀ x, SC.Hrel.IsArm X (ipos₁ x) (arm₁ x) ∧ (arm₁ x).length = r + 1
  harm₂ : ∀ y, SC.Hrel.IsArm X (ipos₂ y) (arm₂ y) ∧ (arm₂ y).length = s + 1
  hcap₁ : ∀ x, ipos₁ x ∈ SCGeom.Jcap X Cm θ.Cdisp r
  hcap₂ : ∀ y, ipos₂ y ∈ SCGeom.Jcap X Cm θ.Cdisp s
  hext₁ : SC.Hrel.HExt d θ.Cext arm₁ μ₁
  hext₂ : SC.Hrel.HExt d θ.Cext arm₂ μ₂
  hsupp : ∀ x y, Aker x y ≠ 0 → SC.Hrel.RelUn X θ.D0 (ipos₁ x) (arm₁ x) (ipos₂ y) (arm₂ y)

attribute [instance] UnPair.fV UnPair.dV UnPair.dG UnPair.f₁ UnPair.d₁ UnPair.f₂ UnPair.d₂

namespace UnPair

variable {d Cm : ℕ} {θ : Param} {r s : ℕ}

/-- Pair matrix entry `P_{ij}` of an unshifted `(G3)` instance (`geometry.md:36`). -/
def P (u : UnPair d Cm θ r s) (i j : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
    ∑ y ∈ univ.filter (fun y => u.ipos₂ y = j), u.μ₁ x * u.μ₂ y * u.Aker x y

/-- Squared row+column sums `∑_i (∑_j P_{ij})² + ∑_j (∑_i P_{ij})²` (`geometry.md:38`). -/
def sqSum (u : UnPair d Cm θ r s) : ℝ :=
  ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 +
    ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2

/-- Normalized ratio `sqSum / Z`. -/
def ratio (u : UnPair d Cm θ r s) : ℝ :=
  u.sqSum / GeomG2.zG u.X.G d u.X.v u.X.N

theorem P_nonneg (u : UnPair d Cm θ r s) (i j : ℕ) : 0 ≤ u.P i j :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (u.hμ₁ x) (u.hμ₂ y)) (u.hAker0 x y)

theorem sqSum_nonneg (u : UnPair d Cm θ r s) : 0 ≤ u.sqSum :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem ratio_nonneg {hd : 2 ≤ d} (u : UnPair d Cm θ r s) : 0 ≤ u.ratio :=
  div_nonneg u.sqSum_nonneg (zG_pos hd u.X u.hdeg).le

/-- Transposition of an unshifted pair swaps `(r, s)` and preserves `sqSum` and `ratio`. -/
def transpose (u : UnPair d Cm θ r s) : UnPair d Cm θ s r where
  V := u.V
  X := u.X
  hdeg := u.hdeg
  hbb := u.hbb
  Λ₁ := u.Λ₂
  Λ₂ := u.Λ₁
  ipos₁ := u.ipos₂
  arm₁ := u.arm₂
  μ₁ := u.μ₂
  ipos₂ := u.ipos₁
  arm₂ := u.arm₁
  μ₂ := u.μ₁
  Aker := fun y x => u.Aker x y
  hμ₁ := u.hμ₂
  hμ₂ := u.hμ₁
  hAker0 := fun y x => u.hAker0 x y
  hAkerSup := fun y x => u.hAkerSup x y
  harm₁ := u.harm₂
  harm₂ := u.harm₁
  hcap₁ := u.hcap₂
  hcap₂ := u.hcap₁
  hext₁ := u.hext₂
  hext₂ := u.hext₁
  hsupp := fun y x h => (u.hsupp x y h).symm

theorem transpose_P (u : UnPair d Cm θ r s) (j i : ℕ) : u.transpose.P j i = u.P i j := by
  unfold P transpose
  dsimp only
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem transpose_sqSum (u : UnPair d Cm θ r s) : u.transpose.sqSum = u.sqSum := by
  unfold sqSum
  simp_rw [transpose_P]
  exact add_comm _ _

theorem transpose_ratio (u : UnPair d Cm θ r s) : u.transpose.ratio = u.ratio := by
  unfold ratio
  rw [transpose_sqSum]
  rfl

theorem ipos₁_le (u : UnPair d Cm θ r s) (x : u.Λ₁) : u.ipos₁ x ≤ u.X.N := by
  have h := u.hcap₁ x
  unfold SCGeom.Jcap at h
  rw [mem_filter, mem_range] at h
  omega

theorem ipos₂_le (u : UnPair d Cm θ r s) (y : u.Λ₂) : u.ipos₂ y ≤ u.X.N := by
  have h := u.hcap₂ y
  unfold SCGeom.Jcap at h
  rw [mem_filter, mem_range] at h
  omega

theorem row_sum_eq (u : UnPair d Cm θ r s) (i : ℕ) :
    ∑ j ∈ range (u.X.N + 1), u.P i j =
      ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  unfold P
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact Finset.sum_fiberwise_of_maps_to (fun y _ => mem_range.2 (Nat.lt_succ_of_le (u.ipos₂_le y))) _

theorem col_sum_eq (u : UnPair d Cm θ r s) (j : ℕ) :
    ∑ i ∈ range (u.X.N + 1), u.P i j =
      ∑ y ∈ univ.filter (fun y => u.ipos₂ y = j), ∑ x, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  have h := u.transpose.row_sum_eq j
  simp_rw [transpose_P] at h
  dsimp only [transpose] at h
  rw [h]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem sum_P_eq_total (u : UnPair d Cm θ r s) :
    ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j =
      ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  simp_rw [row_sum_eq]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => mem_range.2 (Nat.lt_succ_of_le (u.ipos₁_le x))) _

end UnPair

/-- **Test 2 (shifted) `(G3)` pair instance** (`geometry.md:34, :36–38`) at arriving length `r`
and target length `0`. -/
structure ShPair (d Cm : ℕ) (θ : Param) (r : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  X : FGeom V
  [dG : DecidableRel X.G.Adj]
  hdeg : ∀ u, X.G.degree u ≤ d + 1
  hbb : SCLevels.IsBackbone X.G X.v X.N
  Λ₁ : Type
  [f₁ : Fintype Λ₁]
  [d₁ : DecidableEq Λ₁]
  Λ₂ : Type
  [f₂ : Fintype Λ₂]
  [d₂ : DecidableEq Λ₂]
  ipos₁ : Λ₁ → ℕ
  arm₁ : Λ₁ → List V
  μ₁ : Λ₁ → ℝ
  k₂ : Λ₂ → ℕ
  μ₂ : Λ₂ → ℝ
  Aker : Λ₁ → Λ₂ → ℝ
  hμ₁ : ∀ x, 0 ≤ μ₁ x
  hμ₂ : ∀ y, 0 ≤ μ₂ y
  hAker0 : ∀ x y, 0 ≤ Aker x y
  hAkerSup : ∀ x y, Aker x y ≤ θ.Csup
  harm₁ : ∀ x, SC.Hrel.IsArm X (ipos₁ x) (arm₁ x) ∧ (arm₁ x).length = r + 1
  hcap₁ : ∀ x, ipos₁ x ∈ SCGeom.Jcap X Cm θ.Cdisp r
  hext₁ : SC.Hrel.HExt d θ.Cext arm₁ μ₁
  hpiv₂ : SC.Hrel.HPiv (max 1 θ.Cpiv) k₂ μ₂
  hsupp : ∀ x y, Aker x y ≠ 0 → SC.Hrel.G3Sh X θ.D0 (ipos₁ x) (k₂ y) (arm₁ x)

attribute [instance] ShPair.fV ShPair.dV ShPair.dG ShPair.f₁ ShPair.d₁ ShPair.f₂ ShPair.d₂

namespace ShPair

variable {d Cm : ℕ} {θ : Param} {r : ℕ}

/-- Pair matrix entry `P_{ij}` of a shifted `(G3)` instance (`geometry.md:36`). -/
def P (u : ShPair d Cm θ r) (i j : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
    ∑ y ∈ univ.filter (fun y => u.k₂ y = j), u.μ₁ x * u.μ₂ y * u.Aker x y

/-- Squared row+column sums `∑_i (∑_j P_{ij})² + ∑_j (∑_i P_{ij})²` (`geometry.md:38`). -/
def sqSum (u : ShPair d Cm θ r) : ℝ :=
  ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 +
    ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2

/-- Normalized ratio `sqSum / Z`. -/
def ratio (u : ShPair d Cm θ r) : ℝ :=
  u.sqSum / GeomG2.zG u.X.G d u.X.v u.X.N

theorem P_nonneg (u : ShPair d Cm θ r) (i j : ℕ) : 0 ≤ u.P i j :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (u.hμ₁ x) (u.hμ₂ y)) (u.hAker0 x y)

theorem sqSum_nonneg (u : ShPair d Cm θ r) : 0 ≤ u.sqSum :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem ratio_nonneg {hd : 2 ≤ d} (u : ShPair d Cm θ r) : 0 ≤ u.ratio :=
  div_nonneg u.sqSum_nonneg (zG_pos hd u.X u.hdeg).le

theorem ipos₁_le (u : ShPair d Cm θ r) (x : u.Λ₁) : u.ipos₁ x ≤ u.X.N := by
  have h := u.hcap₁ x
  unfold SCGeom.Jcap at h
  rw [mem_filter, mem_range] at h
  omega

theorem row_sum_eq (u : ShPair d Cm θ r) (i : ℕ) :
    ∑ j ∈ range (u.X.N + 1), u.P i j =
      ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  unfold P
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hfilt : ∑ y ∈ univ.filter (fun y => u.k₂ y ∈ range (u.X.N + 1)),
      u.μ₁ x * u.μ₂ y * u.Aker x y = ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y := by
    refine Finset.sum_subset (filter_subset _ _) fun y _ hy => ?_
    by_cases hA : u.Aker x y = 0
    · rw [hA, mul_zero]
    · exfalso
      apply hy
      rw [mem_filter, mem_range]
      exact ⟨mem_univ _, Nat.lt_succ_of_le (u.hsupp x y hA).2.1⟩
  rw [← hfilt]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter (fun y => u.k₂ y ∈ range (u.X.N + 1))) (t := range (u.X.N + 1))
    (g := u.k₂) (f := fun y => u.μ₁ x * u.μ₂ y * u.Aker x y) (fun y hy => (mem_filter.1 hy).2)
  rw [← hfib]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ hj, h⟩, fun h => h.2⟩

theorem col_sum_eq (u : ShPair d Cm θ r) (j : ℕ) :
    ∑ i ∈ range (u.X.N + 1), u.P i j =
      ∑ y ∈ univ.filter (fun y => u.k₂ y = j), ∑ x, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  unfold P
  rw [Finset.sum_comm]
  have h1 : ∀ i, ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
      ∑ y ∈ univ.filter (fun y => u.k₂ y = j), u.μ₁ x * u.μ₂ y * u.Aker x y =
      ∑ y ∈ univ.filter (fun y => u.k₂ y = j),
        ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), u.μ₁ x * u.μ₂ y * u.Aker x y :=
    fun i => Finset.sum_comm
  rw [← Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => mem_range.2 (Nat.lt_succ_of_le (u.ipos₁_le x))) _

theorem sum_P_eq_total (u : ShPair d Cm θ r) :
    ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j =
      ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y := by
  simp_rw [row_sum_eq]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => mem_range.2 (Nat.lt_succ_of_le (u.ipos₁_le x))) _

end ShPair

/-- Set of normalized `(G3)` squared row+column ratios at `(d, Cm, θ, r, s)`. -/
def g3RatioSet (d Cm : ℕ) (θ : Param) (r s : ℕ) : Set ℝ :=
  { q : ℝ | (∃ u : UnPair d Cm θ r s, u.ratio = q) ∨
    (s = 0 ∧ ∃ u : ShPair d Cm θ r, u.ratio = q) }

/-- **`Q θ r s` for `SCGeom.G3Steps`**: supremum of normalized `(G3)` squared row+column sums. -/
def g3Q (d Cm : ℕ) (θ : Param) (r s : ℕ) : ℝ := sSup (g3RatioSet d Cm θ r s)

theorem g3Q_nonneg {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) (r s : ℕ) : 0 ≤ g3Q d Cm θ r s := by
  apply Real.sSup_nonneg
  rintro q (⟨u, rfl⟩ | ⟨-, u, rfl⟩)
  · exact u.ratio_nonneg (hd := hd)
  · exact u.ratio_nonneg (hd := hd)

/-! ## 6. Shared `(G3)_2` receiver-proximity statement (COMP-OWNERS C11) -/

/-- **Node statement `ReceiverProxStmt`** (`COMP-OWNERS.md` row C11; `geometry.md:44`):
for good receivers `j ∉ badT(6a)` with `s < a`, `D0 + 1 < a`, `a ≤ r`, every fixed arriving
pivot `i ≤ N` has good-receiver row sum at most `Csup · Cext · Cpiv · ((d+1)/d) · (12a+1) · 3 d^{D0} · d^{-a}`.
Covers both Test 1 (`UnPair`, `w₂ = last ∘ arm₂`, `edist ≤ s`) and Test 2 (`ShPair`, `s = 0`, `w₂ = v ∘ k₂`). -/
def ReceiverProxStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : FGeom V) [DecidableRel X.G.Adj],
    (∀ u, X.G.degree u ≤ d + 1) → SCLevels.IsBackbone X.G X.v X.N →
    ∀ {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂] [DecidableEq Λ₂]
      {r a s D0 : ℕ} {Csup Cext Cpiv : ℝ},
      0 ≤ Csup → 0 ≤ Cext → 0 ≤ Cpiv →
      a ≤ r → s < a → D0 + 1 < a →
      ∀ (ipos₁ : Λ₁ → ℕ) (arm₁ : Λ₁ → List V) (μ₁ : Λ₁ → ℝ)
        (j₂ : Λ₂ → ℕ) (w₂ : Λ₂ → V) (μ₂ : Λ₂ → ℝ) (Aker : Λ₁ → Λ₂ → ℝ),
        (∀ x, 0 ≤ μ₁ x) → (∀ y, 0 ≤ μ₂ y) →
        (∀ x y, 0 ≤ Aker x y) → (∀ x y, Aker x y ≤ Csup) →
        (∀ x, SC.Hrel.IsArm X (ipos₁ x) (arm₁ x) ∧ (arm₁ x).length = r + 1) →
        SC.Hrel.HExt d Cext arm₁ μ₁ →
        SC.Hrel.HPiv Cpiv j₂ μ₂ →
        (∀ y, j₂ y ≤ X.N → X.G.edist (X.v (j₂ y)) (w₂ y) ≤ (s : ℕ∞)) →
        (∀ x y, Aker x y ≠ 0 → j₂ y ≤ X.N ∧
          ∃ w₁, (arm₁ x).getLast? = some w₁ ∧ X.G.edist w₁ (w₂ y) ≤ (D0 : ℕ∞)) →
        ∀ i, i ≤ X.N →
          ∑ x ∈ univ.filter (fun x => ipos₁ x = i),
            ∑ y ∈ univ.filter (fun y => j₂ y ≤ X.N ∧ j₂ y ∉ GeomG2.badT X.G X.v X.N (6 * a)),
              μ₁ x * μ₂ y * Aker x y ≤
            Csup * Cext * Cpiv * (((d : ℝ) + 1) / d) * (12 * (a : ℝ) + 1) *
              (3 * (d : ℝ) ^ D0) * ((d : ℝ)⁻¹) ^ a

end G3Defs

/-! ## 7. `(G7)` cycle instances (`LoopCycle`, `LongCycle`) and `g7F` -/

section G7Defs

/-- **The `(G7)` squared pivot sum** `∑_i (∑_{pivR ℓ = i} μ_R(ℓ) F_R(ℓ))²`, definitionally identical
to the LHS of `hG7` in `SCGeom.g5_chain`, `g5_second_chain`, `h101_shape`, `g11_class2_shape`,
`g11_class3_shape`. -/
def g7Sum {ι Λ I : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype I] [DecidableEq I]
    (D : Diagram ι Λ) (ℓ₀ : Λ) (C : Finset ι) (R : ι) (pivR : Λ → I) : ℝ :=
  ∑ i : I, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
    D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2

theorem g7Sum_nonneg {ι Λ I : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype I] [DecidableEq I]
    (D : Diagram ι Λ) (ℓ₀ : Λ) (C : Finset ι) (R : ι) (pivR : Λ → I) :
    0 ≤ g7Sum D ℓ₀ C R pivR :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Any injective relabelling of pivot indices `I ↪ J` preserves `g7Sum` (up to `≤`, in fact `=`). -/
theorem g7Sum_le_of_inj {ι Λ I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : Diagram ι Λ) (ℓ₀ : Λ) (C : Finset ι) (R : ι) (pivR : Λ → I) (e : I → J)
    (he : Function.Injective e) :
    g7Sum D ℓ₀ C R pivR ≤ g7Sum D ℓ₀ C R (e ∘ pivR) := by
  classical
  unfold g7Sum
  have h1 : ∀ i : I, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
      D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 =
      (∑ ℓ ∈ univ.filter (fun ℓ => (e ∘ pivR) ℓ = e i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by
    intro i
    congr 2
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun h => congrArg e h, fun h => he h⟩
  simp_rw [h1]
  rw [← Finset.sum_image (f := fun j : J => (∑ ℓ ∈ univ.filter (fun ℓ => (e ∘ pivR) ℓ = j),
    D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2) (g := e) (fun a _ b _ h => he h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- **Loop cycle (`k = 1, B = 0`)** (`geometry.md:60, :73, :79`). -/
structure LoopCycle (d Cm : ℕ) (θ : Param) (A : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  X : FGeom V
  [dG : DecidableRel X.G.Adj]
  hdeg : ∀ u, X.G.degree u ≤ d + 1
  hbb : SCLevels.IsBackbone X.G X.v X.N
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  Λ : Type
  [fΛ : Fintype Λ]
  [dΛ : DecidableEq Λ]
  D : Diagram ι Λ
  hD : D.Pos
  ℓ₀ : Λ
  R : ι
  hR : D.π R = R
  pivR : Λ → Fin (X.N + 1)
  armR : Λ → List V
  harmR : ∀ ℓ, SC.Hrel.IsArm X (pivR ℓ).val (armR ℓ) ∧ (armR ℓ).length = A + 1
  hcapR : ∀ ℓ, (pivR ℓ).val ∈ SCGeom.Jcap X Cm θ.Cdisp A
  hextR : SC.Hrel.HExt d θ.Cext armR (D.μ R)
  hsupR : ∀ ℓ, D.A R ℓ ℓ ≤ θ.Csup
  hsh : ∀ ℓ, D.A R ℓ ℓ ≠ 0 → ∃ k ≤ X.N, SC.Hrel.G3Sh X θ.D0 (pivR ℓ).val k (armR ℓ)

attribute [instance] LoopCycle.fV LoopCycle.dV LoopCycle.dG LoopCycle.fι LoopCycle.dι
  LoopCycle.fΛ LoopCycle.dΛ

namespace LoopCycle

variable {d Cm : ℕ} {θ : Param} {A : ℕ}

def ratio (u : LoopCycle d Cm θ A) : ℝ :=
  g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR / GeomG2.zG u.X.G d u.X.v u.X.N

theorem ratio_nonneg {hd : 2 ≤ d} (u : LoopCycle d Cm θ A) : 0 ≤ u.ratio :=
  div_nonneg (g7Sum_nonneg _ _ _ _ _) (zG_pos hd u.X u.hdeg).le

end LoopCycle

/-- **Retained `(G3)` pair of a cycle of length `m + 2 ≥ 2`** (`geometry.md:79`):
either the outgoing arrow `c 0 → c 1` is an unshifted or shifted `(G3)` pair with arriving leg
`r₀ ∈ [A/2, A]` (scalar cycle, or determinant cycle whose outgoing leg is longer), or the incoming
arrow `c (m+1) → c 0` is an unshifted `(G3)` pair with receiving leg `s₀ ∈ [A/2, A]` (determinant
cycle whose incoming leg is longer). -/
def RetainedPair {V : Type} [Fintype V] [DecidableEq V] {ι Λ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype Λ] [DecidableEq Λ] {m : ℕ}
    (d Cm : ℕ) (θ : Param) (X : FGeom V) (D : Diagram ι Λ) (c : Fin (m + 2) ↪ ι)
    (pivR : Λ → Fin (X.N + 1)) (A B : ℕ) : Prop :=
  -- Branch 1 (OutUn): outgoing arrow `c 0 → c 1` unshifted
  (∃ (r₀ s₁ : ℕ) (arm₀ arm₁ : Λ → List V) (ipos₁ : Λ → ℕ),
    A ≤ 2 * r₀ ∧ r₀ ≤ A ∧ s₁ ≤ B ∧
    (∀ x, SC.Hrel.IsArm X (pivR x).val (arm₀ x) ∧ (arm₀ x).length = r₀ + 1) ∧
    (∀ x, (pivR x).val ∈ SCGeom.Jcap X Cm θ.Cdisp r₀) ∧
    SC.Hrel.HExt d θ.Cext arm₀ (D.μ (c 0)) ∧
    (∀ y, SC.Hrel.IsArm X (ipos₁ y) (arm₁ y) ∧ (arm₁ y).length = s₁ + 1) ∧
    (∀ y, ipos₁ y ∈ SCGeom.Jcap X Cm θ.Cdisp s₁) ∧
    SC.Hrel.HExt d θ.Cext arm₁ (D.μ (c (finRotate (m + 2) 0))) ∧
    (∀ x y, D.A (c 0) x y ≠ 0 →
      SC.Hrel.RelUn X θ.D0 (pivR x).val (arm₀ x) (ipos₁ y) (arm₁ y))) ∨
  -- Branch 2 (OutSh): outgoing arrow `c 0 → c 1` shifted
  (∃ (r₀ : ℕ) (arm₀ : Λ → List V) (k₁ : Λ → ℕ),
    A ≤ 2 * r₀ ∧ r₀ ≤ A ∧
    (∀ x, SC.Hrel.IsArm X (pivR x).val (arm₀ x) ∧ (arm₀ x).length = r₀ + 1) ∧
    (∀ x, (pivR x).val ∈ SCGeom.Jcap X Cm θ.Cdisp r₀) ∧
    SC.Hrel.HExt d θ.Cext arm₀ (D.μ (c 0)) ∧
    SC.Hrel.HPiv (max 1 θ.Cpiv) k₁ (D.μ (c (finRotate (m + 2) 0))) ∧
    (∀ x y, D.A (c 0) x y ≠ 0 →
      SC.Hrel.G3Sh X θ.D0 (pivR x).val (k₁ y) (arm₀ x))) ∨
  -- Branch 3 (InUn): incoming arrow `c (m+1) → c 0` unshifted
  (∃ (rLast s₀ : ℕ) (armLast arm₀ : Λ → List V) (iposLast : Λ → ℕ),
    A ≤ 2 * s₀ ∧ s₀ ≤ A ∧ rLast ≤ B ∧
    (∀ y, SC.Hrel.IsArm X (iposLast y) (armLast y) ∧ (armLast y).length = rLast + 1) ∧
    (∀ y, iposLast y ∈ SCGeom.Jcap X Cm θ.Cdisp rLast) ∧
    SC.Hrel.HExt d θ.Cext armLast (D.μ (c (Fin.last (m + 1)))) ∧
    (∀ x, SC.Hrel.IsArm X (pivR x).val (arm₀ x) ∧ (arm₀ x).length = s₀ + 1) ∧
    (∀ x, (pivR x).val ∈ SCGeom.Jcap X Cm θ.Cdisp s₀) ∧
    SC.Hrel.HExt d θ.Cext arm₀ (D.μ (c 0)) ∧
    (∀ y x, D.A (c (Fin.last (m + 1))) y x ≠ 0 →
      SC.Hrel.RelUn X θ.D0 (iposLast y) (armLast y) (pivR x).val (arm₀ x)))

/-- **Cycle of length `k = m + 2 ≥ 2`** (`geometry.md:69–79`), covering both scalar and determinant
cycles. -/
structure LongCycle (d Cm : ℕ) (θ : Param) (m A B : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  X : FGeom V
  [dG : DecidableRel X.G.Adj]
  hdeg : ∀ u, X.G.degree u ≤ d + 1
  hbb : SCLevels.IsBackbone X.G X.v X.N
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  Λ : Type
  [fΛ : Fintype Λ]
  [dΛ : DecidableEq Λ]
  D : Diagram ι Λ
  hD : D.Pos
  ℓ₀ : Λ
  c : Fin (m + 2) ↪ ι
  hc : ∀ k, D.π (c k) = c (finRotate (m + 2) k)
  pivR : Λ → Fin (X.N + 1)
  lenV : Fin (m + 2) → ℕ
  rV : Fin (m + 2) → ℕ
  sV : Fin (m + 2) → ℕ
  hlen0 : lenV 0 = A
  hB : (∑ j ∈ univ.filter (fun j : Fin (m + 2) => 1 ≤ (j : ℕ)), lenV j) = B
  hrs : ∀ j : Fin (m + 2), 1 ≤ (j : ℕ) → lenV j ≤ rV j + sV j
  hsup : ∀ k : Fin (m + 2), ∀ x y, D.A (c k) x y ≤ θ.Csup
  hb : ∀ k : Fin (m + 2), (k : ℕ) ≤ m → ∀ x,
    ∑ y, D.A (c k) x y * D.μ (c (finRotate (m + 2) k)) y ≤
      θ.Cb * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (rV (finRotate (m + 2) k) : ℝ))
  ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → ∀ y,
    ∑ x, D.μ (c k) x * D.A (c k) x y ≤
      θ.Cf * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (sV k : ℝ))
  hret : RetainedPair d Cm θ X D c pivR A B

attribute [instance] LongCycle.fV LongCycle.dV LongCycle.dG LongCycle.fι LongCycle.dι
  LongCycle.fΛ LongCycle.dΛ

namespace LongCycle

variable {d Cm : ℕ} {θ : Param} {m A B : ℕ}

def ratio (u : LongCycle d Cm θ m A B) : ℝ :=
  g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR / GeomG2.zG u.X.G d u.X.v u.X.N

theorem ratio_nonneg {hd : 2 ≤ d} (u : LongCycle d Cm θ m A B) : 0 ≤ u.ratio :=
  div_nonneg (g7Sum_nonneg _ _ _ _ _) (zG_pos hd u.X u.hdeg).le

end LongCycle

/-- Set of normalized `(G7)` squared pivot sums at `(d, Cm, θ, k, A, B)`. Empty at `k = 0`. -/
def g7RatioSet (d Cm : ℕ) (θ : Param) (k A B : ℕ) : Set ℝ :=
  { q : ℝ | (k = 1 ∧ B = 0 ∧ ∃ u : LoopCycle d Cm θ A, u.ratio = q) ∨
    (∃ m : ℕ, k = m + 2 ∧ ∃ u : LongCycle d Cm θ m A B, u.ratio = q) }

/-- **`F θ k A B` for `SCGeom.G7Steps`**: supremum of normalized `(G7)` squared pivot sums. -/
def g7F (d Cm : ℕ) (θ : Param) (k A B : ℕ) : ℝ := sSup (g7RatioSet d Cm θ k A B)

theorem g7F_nonneg {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) (k A B : ℕ) : 0 ≤ g7F d Cm θ k A B := by
  apply Real.sSup_nonneg
  rintro q (⟨-, -, u, rfl⟩ | ⟨m, -, u, rfl⟩)
  · exact u.ratio_nonneg (hd := hd)
  · exact u.ratio_nonneg (hd := hd)

theorem g7F_zero (d Cm : ℕ) (θ : Param) (A B : ℕ) : g7F d Cm θ 0 A B = 0 := by
  have hemp : g7RatioSet d Cm θ 0 A B = ∅ := by
    ext q
    simp [g7RatioSet]
  rw [g7F, hemp, Real.sSup_empty]

end G7Defs

/-! ## 8. Pinned cycle reduction to the retained arrow (`cyc_pin_le_out`, `cyc_pin_le_in`) -/

section CycPin

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Pinning `c 0` on `univ.map c` equals `cycMass` with `0` updated to `Pi.single ℓR 1`. -/
theorem pin_massOn_cycle_eq (D : Diagram ι Λ) (ℓ₀ : Λ) {m : ℕ} (c : Fin (m + 2) ↪ ι)
    (hc : ∀ k, D.π (c k) = c (finRotate (m + 2) k)) (ℓR : Λ) :
    (D.pin (c 0) ℓR).massOn ℓ₀ (univ.map c) =
      cycMass (Function.update (fun k => D.μ (c k)) 0 (Pi.single ℓR 1)) (fun k => D.A (c k)) := by
  rw [SCGen.massOn_cycle (D.pin (c 0) ℓR) ℓ₀ c hc]
  congr 1
  funext k ℓ
  show Function.update D.μ (c 0) (Pi.single ℓR 1) (c k) ℓ =
    Function.update (fun j => D.μ (c j)) 0 (Pi.single ℓR 1) k ℓ
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Function.update_of_ne (fun h => hk (c.injective h)), Function.update_of_ne hk]

private lemma fin_rot_castSucc {m : ℕ} (i : Fin (m + 1)) :
    finRotate (m + 2) i.castSucc = i.succ := by
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

private lemma fin_rot_zero {m : ℕ} :
    finRotate (m + 2) 0 = (0 : Fin (m + 1)).succ := by
  have h := fin_rot_castSucc (m := m) 0
  simp only [Fin.castSucc_zero] at h
  exact h

/-- **Retaining the outgoing arrow `0 → 1`** of a pinned cycle `0 → 1 → ⋯ → m+1 → 0`:
sum arrows `1..m` forward with `b`, bound arrow `m+1 → 0` by `s`, leaving `∑ y, A 0 ℓR y * μ 1 y`. -/
theorem cyc_pin_le_out {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s : ℝ} (hs0 : 0 ≤ s)
    (b : Fin (m + 2) → ℝ)
    (hb : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ, ∑ ℓ', A k ℓ ℓ' * μ (finRotate (m + 2) k) ℓ' ≤ b k)
    (hs : ∀ ℓ, A (Fin.last (m + 1)) ℓ ℓR ≤ s) :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      s * (∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), b k) *
        ∑ y : Λ, A 0 ℓR y * μ (finRotate (m + 2) 0) y := by
  -- Split `ℓ = cons x (cons y u)` with `x : Λ`, `y : Λ`, `u : Fin m → Λ`.
  have hsplit : ∀ F : (Fin (m + 2) → Λ) → ℝ,
      ∑ ℓ : Fin (m + 2) → Λ, F ℓ =
        ∑ x : Λ, ∑ y : Λ, ∑ u : Fin m → Λ,
          F (Fin.cons x (Fin.cons y u : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) := by
    intro F
    rw [← (Fin.consEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Λ).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold cycMass
  rw [hsplit]
  have hterm : ∀ (x y : Λ) (u : Fin m → Λ),
      ∏ k, Function.update μ 0 (Pi.single ℓR 1) k
            ((Fin.cons x (Fin.cons y u : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k) *
          A k ((Fin.cons x (Fin.cons y u : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k)
            ((Fin.cons x (Fin.cons y u : Fin (m + 1) → Λ) : Fin (m + 2) → Λ)
              (finRotate (m + 2) k)) =
        (Pi.single ℓR 1 : Λ → ℝ) x *
          (A 0 x y * μ (finRotate (m + 2) 0) y *
            ((∏ j : Fin m, A j.succ.castSucc ((Fin.cons y u : Fin (m + 1) → Λ) j.castSucc) (u j) *
                μ j.succ.succ (u j)) *
              A (Fin.last (m + 1)) ((Fin.cons y u : Fin (m + 1) → Λ) (Fin.last m)) x)) := by
    intro x y u
    set w : Fin (m + 1) → Λ := Fin.cons y u
    have hw0 : w 0 = y := Fin.cons_zero (α := fun _ : Fin (m + 1) => Λ) y u
    have hws : ∀ j : Fin m, w j.succ = u j := fun j =>
      Fin.cons_succ (α := fun _ : Fin (m + 1) => Λ) y u j
    have hmeas : ∏ k, Function.update μ 0 (Pi.single ℓR 1) k
          ((Fin.cons x w : Fin (m + 2) → Λ) k) =
        (Pi.single ℓR 1 : Λ → ℝ) x * μ (finRotate (m + 2) 0) y *
          ∏ j : Fin m, μ j.succ.succ (u j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Function.update_self, Fin.cons_zero, Fin.cons_succ,
        Function.update_of_ne (Fin.succ_ne_zero _), fin_rot_zero, hw0, hws]
      ring
    have harrow : ∏ k, A k ((Fin.cons x w : Fin (m + 2) → Λ) k)
          ((Fin.cons x w : Fin (m + 2) → Λ) (finRotate (m + 2) k)) =
        A 0 x y *
          (∏ j : Fin m, A j.succ.castSucc (w j.castSucc) (u j)) *
          A (Fin.last (m + 1)) (w (Fin.last m)) x := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have hlast : (Fin.cons x w : Fin (m + 2) → Λ) (Fin.last (m + 1)) = w (Fin.last m) := by
        rw [← Fin.succ_last]
        exact Fin.cons_succ (α := fun _ : Fin (m + 2) => Λ) x w (Fin.last m)
      have hmid_arg : ∀ j : Fin m,
          (Fin.cons x w : Fin (m + 2) → Λ) j.succ.castSucc = w j.castSucc := fun j => by
        rw [← Fin.succ_castSucc]
        exact Fin.cons_succ (α := fun _ : Fin (m + 2) => Λ) x w j.castSucc
      have hmid_rot : ∀ j : Fin m,
          (Fin.cons x w : Fin (m + 2) → Λ) (finRotate (m + 2) j.succ.castSucc) = u j := fun j => by
        rw [fin_rot_castSucc j.succ, Fin.cons_succ, hws j]
      simp only [Fin.castSucc_zero, fin_rot_zero, finRotate_last, Fin.cons_zero, Fin.cons_succ,
        hw0, hlast, hmid_arg, hmid_rot]
    rw [prod_mul_distrib, hmeas, harrow, prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single ℓR]
  · simp only [Pi.single_eq_same, one_mul]
    -- Bound the inner `u`-sum using `hs` and `SCGen.chain_fwd_le`.
    have hb' : ∀ (j : Fin m) (ℓ : Λ),
        ∑ ℓ', A j.succ.castSucc ℓ ℓ' * μ j.succ.succ ℓ' ≤ b j.succ.castSucc := by
      intro j ℓ
      have h := hb j.succ.castSucc (by simp) (by simp) ℓ
      rwa [fin_rot_castSucc j.succ] at h
    have hprod : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), b k =
        ∏ j : Fin m, b j.succ.castSucc := by
      rw [prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have h0 : ¬ (1 ≤ ((0 : Fin (m + 2)) : ℕ) ∧ ((0 : Fin (m + 2)) : ℕ) ≤ m) := by simp
      have hL : ¬ (1 ≤ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ∧
          ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ≤ m) := by simp
      have hmid : ∀ j : Fin m, 1 ≤ ((j.succ.castSucc : Fin (m + 2)) : ℕ) ∧
          ((j.succ.castSucc : Fin (m + 2)) : ℕ) ≤ m := fun j => by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [Fin.castSucc_zero, if_neg h0, if_neg hL, one_mul, mul_one]
      refine prod_congr rfl fun j _ => if_pos (hmid j)
    rw [hprod, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    have hy0 : 0 ≤ A 0 ℓR y * μ (finRotate (m + 2) 0) y :=
      mul_nonneg (hA 0 ℓR y) (hμ _ y)
    have hchain := SCGen.chain_fwd_le y (fun j : Fin m => A j.succ.castSucc)
      (fun j : Fin m => μ j.succ.succ) (fun j a b => hA _ a b) (fun j a => hμ _ a)
      (fun j => b j.succ.castSucc) hb'
    have hinner : ∑ u : Fin m → Λ,
        (∏ j : Fin m, A j.succ.castSucc ((Fin.cons y u : Fin (m + 1) → Λ) j.castSucc) (u j) *
          μ j.succ.succ (u j)) *
          A (Fin.last (m + 1)) ((Fin.cons y u : Fin (m + 1) → Λ) (Fin.last m)) ℓR ≤
        s * ∏ j : Fin m, b j.succ.castSucc := by
      calc _ ≤ ∑ u : Fin m → Λ, s *
            (∏ j : Fin m, A j.succ.castSucc ((Fin.cons y u : Fin (m + 1) → Λ) j.castSucc) (u j) *
              μ j.succ.succ (u j)) := by
            refine sum_le_sum fun u _ => ?_
            have hp0 : 0 ≤ ∏ j : Fin m, A j.succ.castSucc
                ((Fin.cons y u : Fin (m + 1) → Λ) j.castSucc) (u j) * μ j.succ.succ (u j) :=
              prod_nonneg fun j _ => mul_nonneg (hA _ _ _) (hμ _ _)
            rw [mul_comm s]
            exact mul_le_mul_of_nonneg_left (hs _) hp0
        _ = s * ∑ u : Fin m → Λ, ∏ j : Fin m, A j.succ.castSucc
              ((Fin.cons y u : Fin (m + 1) → Λ) j.castSucc) (u j) * μ j.succ.succ (u j) := by
            rw [Finset.mul_sum]
        _ ≤ s * ∏ j : Fin m, b j.succ.castSucc := mul_le_mul_of_nonneg_left hchain hs0
    rw [← Finset.mul_sum]
    calc A 0 ℓR y * μ (finRotate (m + 2) 0) y * _
        ≤ A 0 ℓR y * μ (finRotate (m + 2) 0) y * (s * ∏ j : Fin m, b j.succ.castSucc) :=
          mul_le_mul_of_nonneg_left hinner hy0
      _ = s * (∏ j : Fin m, b j.succ.castSucc) * (A 0 ℓR y * μ (finRotate (m + 2) 0) y) := by ring
  · intro x _ hx
    refine sum_eq_zero fun y _ => sum_eq_zero fun u _ => ?_
    rw [Pi.single_eq_of_ne hx, zero_mul]
  · intro h; exact absurd (mem_univ ℓR) h

/-- **Retaining the incoming arrow `m+1 → 0`** of a pinned cycle `0 → 1 → ⋯ → m+1 → 0`:
sum arrows `1..m` backward with `a`, bound arrow `0 → 1` by `s'`, leaving
`∑ y, μ (m+1) y * A (m+1) y ℓR`. -/
theorem cyc_pin_le_in {m : ℕ} (μ : Fin (m + 2) → Λ → ℝ) (A : Fin (m + 2) → Λ → Λ → ℝ)
    (hμ : ∀ k ℓ, 0 ≤ μ k ℓ) (hA : ∀ k ℓ ℓ', 0 ≤ A k ℓ ℓ') (ℓR : Λ) {s' : ℝ} (hs'0 : 0 ≤ s')
    (a : Fin (m + 2) → ℝ)
    (ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ', ∑ ℓ, μ k ℓ * A k ℓ ℓ' ≤ a k)
    (hs' : ∀ ℓ', A 0 ℓR ℓ' ≤ s') :
    cycMass (Function.update μ 0 (Pi.single ℓR 1)) A ≤
      s' * (∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), a k) *
        ∑ y : Λ, μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y ℓR := by
  -- Split `ℓ = cons x (snoc u y)` with `x : Λ`, `y : Λ`, `u : Fin m → Λ`.
  have hsplit : ∀ F : (Fin (m + 2) → Λ) → ℝ,
      ∑ ℓ : Fin (m + 2) → Λ, F ℓ =
        ∑ x : Λ, ∑ y : Λ, ∑ u : Fin m → Λ,
          F (Fin.cons x (Fin.snoc u y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) := by
    intro F
    rw [← (Fin.consEquiv fun _ : Fin (m + 2) => Λ).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Λ).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold cycMass
  rw [hsplit]
  have hterm : ∀ (x y : Λ) (u : Fin m → Λ),
      ∏ k, Function.update μ 0 (Pi.single ℓR 1) k
            ((Fin.cons x (Fin.snoc u y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k) *
          A k ((Fin.cons x (Fin.snoc u y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ) k)
            ((Fin.cons x (Fin.snoc u y : Fin (m + 1) → Λ) : Fin (m + 2) → Λ)
              (finRotate (m + 2) k)) =
        (Pi.single ℓR 1 : Λ → ℝ) x *
          (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y x *
            (A 0 x ((Fin.snoc u y : Fin (m + 1) → Λ) 0) *
              ∏ j : Fin m, μ j.succ.castSucc (u j) *
                A j.succ.castSucc (u j) ((Fin.snoc u y : Fin (m + 1) → Λ) j.succ))) := by
    intro x y u
    set w : Fin (m + 1) → Λ := Fin.snoc u y
    have hwl : w (Fin.last m) = y := Fin.snoc_last (α := fun _ : Fin (m + 1) => Λ) y u
    have hwc : ∀ j : Fin m, w j.castSucc = u j := fun j =>
      Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Λ) y u j
    have hmeas : ∏ k, Function.update μ 0 (Pi.single ℓR 1) k
          ((Fin.cons x w : Fin (m + 2) → Λ) k) =
        (Pi.single ℓR 1 : Λ → ℝ) x * μ (Fin.last (m + 1)) y *
          ∏ j : Fin m, μ j.succ.castSucc (u j) := by
      rw [Fin.prod_univ_succ]
      have hμs : ∀ i : Fin (m + 1),
          Function.update μ 0 (Pi.single ℓR 1) i.succ ((Fin.cons x w : Fin (m + 2) → Λ) i.succ) =
            μ i.succ (w i) := fun i => by
        rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
      simp_rw [hμs]
      rw [Fin.prod_univ_castSucc]
      simp only [Function.update_self, Fin.cons_zero, hwc, hwl, Fin.succ_last, Fin.succ_castSucc]
      ring
    have harrow : ∏ k, A k ((Fin.cons x w : Fin (m + 2) → Λ) k)
          ((Fin.cons x w : Fin (m + 2) → Λ) (finRotate (m + 2) k)) =
        A 0 x (w 0) *
          (∏ j : Fin m, A j.succ.castSucc (u j) (w j.succ)) *
          A (Fin.last (m + 1)) y x := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have hlast : (Fin.cons x w : Fin (m + 2) → Λ) (Fin.last (m + 1)) = y := by
        rw [← Fin.succ_last, Fin.cons_succ, hwl]
      have hmid_arg : ∀ j : Fin m,
          (Fin.cons x w : Fin (m + 2) → Λ) j.succ.castSucc = u j := fun j => by
        rw [← Fin.succ_castSucc, Fin.cons_succ, hwc j]
      have hmid_rot : ∀ j : Fin m,
          (Fin.cons x w : Fin (m + 2) → Λ) (finRotate (m + 2) j.succ.castSucc) = w j.succ := fun j => by
        rw [fin_rot_castSucc j.succ, Fin.cons_succ]
      simp only [Fin.castSucc_zero, fin_rot_zero, finRotate_last, Fin.cons_zero, Fin.cons_succ,
        hlast, hmid_arg, hmid_rot]
    rw [prod_mul_distrib, hmeas, harrow, prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single ℓR]
  · simp only [Pi.single_eq_same, one_mul]
    have ha' : ∀ (j : Fin m) (ℓ' : Λ),
        ∑ ℓ, μ j.succ.castSucc ℓ * A j.succ.castSucc ℓ ℓ' ≤ a j.succ.castSucc := fun j ℓ' =>
      ha j.succ.castSucc (by simp) (by simp) ℓ'
    have hprod : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), a k =
        ∏ j : Fin m, a j.succ.castSucc := by
      rw [prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have h0 : ¬ (1 ≤ ((0 : Fin (m + 2)) : ℕ) ∧ ((0 : Fin (m + 2)) : ℕ) ≤ m) := by simp
      have hL : ¬ (1 ≤ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ∧
          ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ≤ m) := by simp
      have hmid : ∀ j : Fin m, 1 ≤ ((j.succ.castSucc : Fin (m + 2)) : ℕ) ∧
          ((j.succ.castSucc : Fin (m + 2)) : ℕ) ≤ m := fun j => by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [Fin.castSucc_zero, if_neg h0, if_neg hL, one_mul, mul_one]
      refine prod_congr rfl fun j _ => if_pos (hmid j)
    rw [hprod, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    have hy0 : 0 ≤ μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y ℓR :=
      mul_nonneg (hμ _ y) (hA _ y ℓR)
    have hchain := SCGen.chain_bwd_le y (fun j : Fin m => A j.succ.castSucc)
      (fun j : Fin m => μ j.succ.castSucc) (fun j x z => hA _ x z) (fun j x => hμ _ x)
      (fun j => a j.succ.castSucc) ha'
    have hinner : ∑ u : Fin m → Λ,
        A 0 ℓR ((Fin.snoc u y : Fin (m + 1) → Λ) 0) *
          ∏ j : Fin m, μ j.succ.castSucc (u j) *
            A j.succ.castSucc (u j) ((Fin.snoc u y : Fin (m + 1) → Λ) j.succ) ≤
        s' * ∏ j : Fin m, a j.succ.castSucc := by
      calc _ ≤ ∑ u : Fin m → Λ, s' *
            ∏ j : Fin m, μ j.succ.castSucc (u j) *
              A j.succ.castSucc (u j) ((Fin.snoc u y : Fin (m + 1) → Λ) j.succ) := by
            refine sum_le_sum fun u _ => ?_
            have hp0 : 0 ≤ ∏ j : Fin m, μ j.succ.castSucc (u j) *
                A j.succ.castSucc (u j) ((Fin.snoc u y : Fin (m + 1) → Λ) j.succ) :=
              prod_nonneg fun j _ => mul_nonneg (hμ _ _) (hA _ _ _)
            exact mul_le_mul_of_nonneg_right (hs' _) hp0
        _ = s' * ∑ u : Fin m → Λ, ∏ j : Fin m, μ j.succ.castSucc (u j) *
              A j.succ.castSucc (u j) ((Fin.snoc u y : Fin (m + 1) → Λ) j.succ) := by
            rw [Finset.mul_sum]
        _ ≤ s' * ∏ j : Fin m, a j.succ.castSucc := mul_le_mul_of_nonneg_left hchain hs'0
    rw [← Finset.mul_sum]
    calc μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y ℓR * _
        ≤ μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y ℓR * (s' * ∏ j : Fin m, a j.succ.castSucc) :=
          mul_le_mul_of_nonneg_left hinner hy0
      _ = s' * (∏ j : Fin m, a j.succ.castSucc) *
            (μ (Fin.last (m + 1)) y * A (Fin.last (m + 1)) y ℓR) := by ring
  · intro x _ hx
    refine sum_eq_zero fun y _ => sum_eq_zero fun u _ => ?_
    rw [Pi.single_eq_of_ne hx, zero_mul]
  · intro h; exact absurd (mem_univ ℓR) h

end CycPin

end CritFPTAS.GeomG37
