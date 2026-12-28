import CritFPTAS.SCV6Defs
import CritFPTAS.SCChainDefs
import CritFPTAS.SCSparseEmitDefs
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.SCN10Defs

/-!
# COMP-T4 bridge lemmas: `SCChain` objects vs `SCV6` objects (sorry-free)

Task T4 of `reports/COMPOSITION-PLAN.md` §3 (the `ChainR4R5Hyp` adapter). This module proves the
definitional and elementary bridges between the frozen definitions of `SCChainDefs.lean`
(producer `ChainBundleStmt`, `SCChainDefs.lean:443`) and `SCV6Defs.lean` (consumer
`ChainR4R5Hyp`, `SCV6Defs.lean:521`):

* `fw_congr`: `SCSparse.Fw` depends only on the labels on `Y'` (`SCSparseDefs.lean:190–198`);
* `owner_eq`, `lagD_eq`: on ordinary roots, `ownerIdxNat = ordOwnerNat`, `ownerAsg = pivAt`, and
  `lagD (barePath) ownerAsg = natDist ∘ ordOwnerNat` (bare-live words);
* `chainJ_eq_Jval`, `binWin_eq_winChainExp`, `nuExp_eq_hcE`, `chainN_eq_auxN`;
* `card_sdiff_le_bStar`, `bStar_le_two_bStar`: omission counts;
* elementary facts (`r4_of_log_bound`, `le_exp_of_log_add`, damping/bias charge nonnegativity);
* generic field implications `per_omega_fields`, `r4_field`, `r5_fields`, `z0_le`, `recip_field`.

No hypotheses. Imports: the frozen sorry-free `SCV6Defs`, `SCChainDefs`, `SCSparseEmitDefs`
(for its public `s5Shape_mono`, `KMat_nonneg`), and the root modules `ScaleDampLemmas`, `SCN10Defs`.

Reused: `bareAt_spec`/`pivAt_mem_and_pivIdx`/`unique_owner_slot_of_ordRoots` are adapted from the
private lemmas of `SCSparseEmitN_ord_owner_asg.lean` (they are `private` there, so they are restated
here); `nuExp_eq_hcE`, `bStar_le_two_bStar`, `chainLabels_omitLab` from
`scratch/agy-design-scchain/InterfaceCheck.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace CompT4

open Finset AH

/-! ## §1. Generic facts -/

section generic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F_ω` depends only on the test labels on `Y'` (`SCSparseDefs.lean:190–198`). -/
theorem fw_congr (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y' D ω : Finset V) {y y' : V → ℂ} (h : ∀ i ∈ Y', y i = y' i) :
    SCSparse.Fw H X d u Y' D ω y = SCSparse.Fw H X d u Y' D ω y' := by
  unfold SCSparse.Fw SCSparse.fNum
  congr 1
  refine sum_congr rfl fun I _ => ?_
  congr 1
  exact prod_congr rfl fun i hi => by rw [h i hi]

/-- `(R4)` in log form implies `(R4)` in product form: `|log W − e log J| ≤ r A₀`, `J > 0` give
`W ≤ J^e e^{r' A}` for `r ≤ r'`, `0 ≤ A₀ ≤ A` (trivial when `W ≤ 0`). -/
theorem r4_of_log_bound {W J e r r' A₀ A : ℝ} (hJ : 0 < J)
    (hlog : |Real.log W - e * Real.log J| ≤ r * A₀) (hr : 0 ≤ r) (hrr : r ≤ r')
    (hA₀ : 0 ≤ A₀) (hAA : A₀ ≤ A) :
    W ≤ J ^ e * Real.exp (r' * A) := by
  have hpos : 0 < J ^ e * Real.exp (r' * A) :=
    mul_pos (Real.rpow_pos_of_pos hJ e) (Real.exp_pos _)
  rcases le_or_gt W 0 with hW | hW
  · linarith
  · have h2 : r * A₀ ≤ r' * A := mul_le_mul hrr hAA hA₀ (le_trans hr hrr)
    have h1 : Real.log W ≤ Real.log J * e + r' * A := by
      have := (abs_le.1 hlog).2
      linarith
    rw [Real.rpow_def_of_pos hJ, ← Real.exp_add]
    calc W = Real.exp (Real.log W) := (Real.exp_log hW).symm
      _ ≤ Real.exp (Real.log J * e + r' * A) := Real.exp_le_exp.2 h1

/-- Two quantities `≥ 1` whose logarithms sum to at most `K` are each at most `e^K`. -/
theorem le_exp_of_log_add {X Y K : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (h : Real.log X + Real.log Y ≤ K) : X ≤ Real.exp K ∧ Y ≤ Real.exp K := by
  have hlX := Real.log_nonneg hX
  have hlY := Real.log_nonneg hY
  constructor
  · rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  · rw [← Real.log_le_iff_le_exp (by linarith)]; linarith

/-- `nuExp f = E_π[f(J ∩ D)]` (`SCChainDefs.lean:165–172`; InterfaceCheck item 5). -/
theorem nuExp_eq_hcE (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (D : Finset V) (f : Finset V → ℝ) :
    SCChain.nuExp H X d u D f =
      SCClock.hcE H (SCArms.extAct d X u) univ (fun J => f (J ∩ D)) := by
  unfold SCChain.nuExp SCChain.nuLaw SCClock.hcE
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hmem : J ∩ D ∈ D.powerset := mem_powerset.2 inter_subset_right
  rw [← add_sum_erase _ _ hmem]
  have hzero : ∑ ω ∈ D.powerset.erase (J ∩ D),
      (∏ v ∈ J, SCArms.extAct d X u v) * (if J ∩ D = ω then (1 : ℝ) else 0) * f ω = 0 :=
    sum_eq_zero fun ω hω => by
      have hne : J ∩ D ≠ ω := (mem_erase.1 hω).1.symm
      simp [hne]
  simp

end generic

/-! ## §2. Owners, pivot indices and lags on ordinary roots -/

section path

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Bare state at chronological departure `k` along a bare-live word matches `barePath[t - k]`
(adapted from the private lemma of `SCSparseEmitN_ord_owner_asg.lean:21`). -/
theorem bareAt_spec :
    ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w → ∀ k : Fin t,
      ∃ bsk : BareState V,
        AH.bareAt P w k = some bsk ∧ bsk.cur ∈ P.S ∧
        (SCGreen.barePath P w)[t - k.1]? = some bsk.cur
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, -⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : P.bareLiveP t (Fin.tail w) := by
      show (P.bareRun (Fin.tail w)).isSome = true
      rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨hcv0, hvS0⟩ := P.bdc_inv (Fin.tail w) bs0 hb0
      obtain ⟨-, -, hhead0, -, -, -⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], hvS0 hcv0, ?_⟩
      rw [hbp, show t + 1 - (Fin.last t).1 = 1 by simp]
      cases hl : SCGreen.barePath P (Fin.tail w) with
      | nil => simp [hl] at hhead0
      | cons a rest =>
        simp only [hl, List.head?_cons] at hhead0
        simpa using hhead0
    · obtain ⟨bsk, hbak, hcurS, hget⟩ := bareAt_spec (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], hcurS, ?_⟩
      rw [hbp, show t + 1 - k'.castSucc.1 = (t - k'.1) + 1 by simp; omega, List.getElem?_cons_succ]
      exact hget

/-- On a bare-live word, `pivIdx (barePath) (pivAt k) = k` (adapted from the private lemma of
`SCSparseEmitN_ord_owner_asg.lean:53`). -/
theorem pivIdx_pivAt {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    SCForest.pivIdx (SCGreen.barePath P w) (AH.pivAt P w k) = k.1 := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlive, hlen, -, -, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  obtain ⟨bsk, hbak, -, hget⟩ := bareAt_spec P w hw k
  have hpiv : AH.pivAt P w k = bsk.cur := by simp [AH.pivAt, hbak]
  rw [hpiv]
  have hlt : t - k.1 < (SCGreen.barePath P w).length := by omega
  have hget' : (SCGreen.barePath P w)[t - k.1] = bsk.cur := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  unfold SCForest.pivIdx
  have hidx : (SCGreen.barePath P w).idxOf bsk.cur = t - k.1 := by
    rw [← hget']
    exact hlive.2.1.idxOf_getElem (t - k.1) hlt
  rw [hidx, hlen]
  omega

/-- An ordinary root is addressed by exactly one departure `k`, with exactly one slot
(`SCInterpDefs.lean:135`; adapted from `SCSparseEmitN_ord_owner_asg.lean:75`). -/
theorem unique_owner {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ SCInterp.ordRoots P w) :
    ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 ∧
      ∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅ := by
  have hsum : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 :=
    (Finset.mem_filter.1 hi).2.1
  have hne : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card ≠ 0 := by
    by_contra h
    have h0 : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_contra hk
        exact h ⟨k, hk⟩
    omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hsplit : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card =
      (SCInterp.slotsTo P w k₀ i).card +
        ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  have hk0_card : (SCInterp.slotsTo P w k₀ i).card = 1 := by omega
  have hrest_zero : ∑ k ∈ Finset.univ.erase k₀, (SCInterp.slotsTo P w k i).card = 0 := by omega
  refine ⟨k₀, hk0_card, fun k' hk' => ?_⟩
  have h0 : (SCInterp.slotsTo P w k' i).card = 0 :=
    (Finset.sum_eq_zero_iff.1 hrest_zero) k' (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)
  exact Finset.card_eq_zero.1 h0

/-- On an ordinary root: `ordOwnerNat < t`, `ownerIdxNat = ordOwnerNat` and
`ownerAsg = pivAt (ordOwnerNat)` (`SCChainDefs.lean:70–81`, `SCV6Defs.lean:97–99`). -/
theorem owner_eq {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ SCInterp.ordRoots P w) :
    ∃ hk : SCV6.ordOwnerNat P w i < t,
      SCChain.ownerIdxNat P w i = SCV6.ordOwnerNat P w i ∧
      SCChain.ownerAsg P w i = AH.pivAt P w ⟨SCV6.ordOwnerNat P w i, hk⟩ := by
  obtain ⟨k₀, hk₀, hother⟩ := unique_owner P w hi
  have hEx1 : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 := ⟨k₀, hk₀⟩
  have hEx2 : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty :=
    ⟨k₀, Finset.card_pos.1 (by omega)⟩
  have hc1 : hEx1.choose = k₀ := by
    by_contra hne
    have h1 := hEx1.choose_spec
    rw [hother _ hne, Finset.card_empty] at h1
    omega
  have hc2 : Classical.choose hEx2 = k₀ := by
    by_contra hne
    have h1 := Classical.choose_spec hEx2
    rw [hother _ hne] at h1
    exact Finset.not_nonempty_empty h1
  have hown : SCV6.ordOwnerNat P w i = k₀.1 := by
    unfold SCV6.ordOwnerNat
    rw [dif_pos hEx1, hc1]
  have hk : SCV6.ordOwnerNat P w i < t := hown ▸ k₀.isLt
  refine ⟨hk, ?_, ?_⟩
  · unfold SCChain.ownerIdxNat
    rw [dif_pos hEx2, hc2, hown]
  · unfold SCChain.ownerAsg
    rw [dif_pos hEx2, hc2]
    congr 1
    exact Fin.ext hown.symm

/-- On a bare-live word, `lagD (barePath) ownerAsg = natDist ∘ ordOwnerNat` on ordinary roots
(`SCSparseDefs.lean:237`; `OwnerPropsStmt`'s lag clause, proved here). -/
theorem lagD_eq {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) {i j : V}
    (hi : i ∈ SCInterp.ordRoots P w) (hj : j ∈ SCInterp.ordRoots P w) :
    SCSparse.lagD (SCGreen.barePath P w) (SCChain.ownerAsg P w) i j =
      SCV6.natDist (SCV6.ordOwnerNat P w i) (SCV6.ordOwnerNat P w j) := by
  obtain ⟨hki, -, hai⟩ := owner_eq P w hi
  obtain ⟨hkj, -, haj⟩ := owner_eq P w hj
  unfold SCSparse.lagD SCV6.natDist
  rw [hai, haj, pivIdx_pivAt P w hw, pivIdx_pivAt P w hw]

/-! ## §3. Chain averages -/

/-- `SCV6.chainJ = SCChain.Jval` with `kFun = ownerIdxNat` on any `Y' ⊆ ordRoots`
(`SCV6Defs.lean:152`, `SCChainDefs.lean:144`). -/
theorem chainJ_eq_Jval (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {t : ℕ}
    (w : Word d t) (u : V → ℝ) {Y' : Finset V} (hY : Y' ⊆ SCInterp.ordRoots P w)
    (D ω : Finset V) :
    SCV6.chainJ H X d P w u Y' D ω = SCChain.Jval H X d u Y' D (SCChain.ownerIdxNat P w) t ω := by
  unfold SCV6.chainJ SCChain.Jval SCChain.statExp
  refine sum_congr rfl fun I _ => ?_
  rw [fw_congr H X d u Y' D ω (y' := SCSparse.cl
    (SCChain.chainY d u Y' (SCChain.ownerIdxNat P w) (fun _ => 1) I))]
  intro i hi
  obtain ⟨hk, hown, -⟩ := owner_eq P w (hY hi)
  unfold SCSparse.cl SCChain.chainY
  dsimp only
  rw [if_pos hi, hown, dif_pos hk]
  unfold AH.boolSeq
  rw [dif_pos hk]
  unfold AH.b2r
  push_cast
  ring

/-- `binWinExp (y0Bin) = winChainExp` with `kFun = ownerIdxNat` on any `Y' ⊆ ordRoots`
(`SCV6Defs.lean:89,143`, `SCChainDefs.lean:128,150`; `bernProd = bernBitLaw` by `rfl`). -/
theorem binWin_eq_winChainExp (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {t : ℕ}
    (w : Word d t) (u : V → ℝ) {Y' : Finset V} (hY : Y' ⊆ SCInterp.ordRoots P w)
    (D ω : Finset V) (R : ℕ) (s : ℝ) :
    SCV6.binWinExp d t R s (fun I β =>
        (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (SCV6.y0Bin d P w I β))).re) =
      SCChain.winChainExp H X d u Y' D (SCChain.ownerIdxNat P w) t R s ω := by
  unfold SCV6.binWinExp SCChain.winChainExp SCChain.statExp
  simp_rw [mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun β _ => sum_congr rfl fun I _ => ?_
  rw [show SCV6.bernProd s β = SCChain.bernBitLaw s β from rfl]
  rw [fw_congr H X d u Y' D ω (y' := SCSparse.cl
    (SCChain.chainY d u Y' (SCChain.ownerIdxNat P w) (SCChain.winC R β) I))]
  · ring
  intro i hi
  obtain ⟨hk, hown, -⟩ := owner_eq P w (hY hi)
  unfold SCSparse.cl SCChain.chainY SCV6.y0Bin SCChain.winC
  rw [if_pos hi, hown, dif_pos hk]
  unfold AH.boolSeq
  rw [dif_pos hk]
  unfold AH.b2r
  rfl

/-- `SCV6.chainN = SCChain.auxN` on any `Y' ⊆ ordRoots` (`SCV6Defs.lean:160`,
`SCChainDefs.lean:175`). -/
theorem chainN_eq_auxN (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {t : ℕ}
    (w : Word d t) (u : V → ℝ) {Y' : Finset V} (hY : Y' ⊆ SCInterp.ordRoots P w)
    (D : Finset V) :
    SCV6.chainN H X d P w u Y' D = SCChain.auxN H X d u Y' D (SCChain.ownerIdxNat P w) t := by
  unfold SCV6.chainN SCChain.auxN
  rw [nuExp_eq_hcE]
  refine congrArg _ (funext fun J => ?_)
  exact chainJ_eq_Jval P H X w u hY D (J ∩ D)

/-! ## §4. Omission counts and charges -/

/-- `|X ∖ retainRoots| ≤ b_*^{chain}`, since `nExc ≥ |X ∖ ordRoots|` (`SCInterpDefs.lean:146`). -/
theorem card_sdiff_le_bStar {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    ((SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m).card : ℝ) ≤
      SCChain.bStar P w par m := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
        (SCInterp.ordRoots P w \ SCChain.retainRoots P w par m) := by
    intro x hx
    rw [mem_sdiff] at hx
    by_cases hxO : x ∈ SCInterp.ordRoots P w
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxO, hx.2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx.1, hxO⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
      SCInterp.nExc P w := Nat.le_add_left _ _
  have h3 : (SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m).card ≤
      SCInterp.nExc P w + (SCInterp.ordRoots P w \ SCChain.retainRoots P w par m).card := by
    omega
  have h4 : ((SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m).card : ℝ) ≤
      (SCInterp.nExc P w : ℝ) +
        ((SCInterp.ordRoots P w \ SCChain.retainRoots P w par m).card : ℝ) := by
    exact_mod_cast h3
  unfold SCChain.bStar
  linarith

/-- `b_*^{chain} ≤ 2 b_*^{V6}` at `Y' = retainRoots` (InterfaceCheck item 3). -/
theorem bStar_le_two_bStar {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    SCChain.bStar P w par m ≤ 2 * SCV6.bStar P w (SCChain.retainRoots P w par m) := by
  unfold SCChain.bStar SCV6.bStar
  have hsub : SCInterp.ordRoots P w \ SCChain.retainRoots P w par m ⊆
      SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m :=
    sdiff_subset_sdiff (SCInterp.ordRoots_subset P w) subset_rfl
  have hcard : ((SCInterp.ordRoots P w \ SCChain.retainRoots P w par m).card : ℝ) ≤
      ((SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h1 : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤
      ((SCForest.exX P (SCGreen.barePath P w) \ SCChain.retainRoots P w par m).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- `R_t ≥ 0` under the damping sandwich. -/
theorem dampCharge_nonneg {Dp : V → ℝ} {n : ℕ} (hD : P.DampSandwich Dp n) (rb t : ℕ)
    (w : Word d t) : 0 ≤ P.dampCharge Dp rb t w := by
  unfold DirectedProblem.dampCharge
  exact sdl_cumSum_nonneg _ _
    (P.sdl_charge_nonneg Dp (fun v => (P.sdl_sandwich_bounds hD v).1) rb) t w

/-- `𝒴 ≥ 0` (`AHBias.lean:103`). -/
theorem biasCharge_nonneg {t : ℕ} (w : Word d t) : 0 ≤ AH.biasCharge P t w := by
  unfold AH.biasCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  split
  · exact AH.vertexCost_nonneg P _
  · exact le_rfl

end path

/-! ## §5. Generic field implications (`ChainBundleStmt` fields ⇒ `ChainR4R5Hyp` fields) -/

section fields

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `omitLab d (1/2) Y' S` is an admissible chain labelling at `a = 1/2` (InterfaceCheck item 4). -/
theorem chainLabels_omitLab (d : ℕ) (X Y' S : Finset V) :
    SCChain.ChainLabels d (1 / 2) X Y' (SCV6.omitLab d (1 / 2) Y' S) := by
  constructor
  · intro i hi; simp [SCV6.omitLab, hi]
  · intro i hi
    have hiY : i ∉ Y' := (mem_sdiff.1 hi).2
    simp only [SCV6.omitLab, hiY, if_false]
    split_ifs <;> norm_num

/-- `1 ≤ B`, `B + s ≤ A`, `0 ≤ s` give `1 ≤ A`. -/
theorem one_le_of_add {B A s : ℝ} (hB : 1 ≤ B) (h : B + s ≤ A) (hs : 0 ≤ s) : 1 ≤ A := by
  linarith

/-- The per-observation fields `(S5)`, `(S6)`, `(S15)` of `ChainR4R5Hyp` from `CoreAt` and the
`(S6)`/`(S15)` clauses of `ChainBundleStmt`, with `A_ω ≥ B_ω + Σ‖μ_i‖²` (`SCV6Defs.lean:550–572`,
`SCChainDefs.lean:473–510`). -/
theorem per_omega_fields (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (par : V → Option V) (u : V → ℝ) (Y' D ω : Finset V) (lag : V → V → ℕ) (own : V → ℕ)
    (dD dE : V → ℝ) {τ Ccore κ C4 CS15 Bω Aω : ℝ} (hY'X : Y' ⊆ X) (hCcore : 0 ≤ Ccore)
    (hC4 : 0 ≤ C4) (hB1 : 1 ≤ Bω)
    (hBA : Bω + ∑ i ∈ Y',
      ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)‖ ^ 2 ≤ Aω)
    (hCore : SCSparse.CoreAt H X d par u Y' D ω τ Ccore κ Bω)
    (hkS : ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 ≤ C4 * Bω)
    (hlag : ∀ q : ℝ, 0 ≤ q → q < 1 →
      ∑ i ∈ X, ∑ j ∈ X, q ^ lag i j * SCSparse.KMat H X d par 0 i j ≤ C4 / (1 - q) * Bω)
    (hlagEq : ∀ i ∈ Y', ∀ j ∈ Y', lag i j = SCV6.natDist (own i) (own j))
    (hS15a : ‖∑ i ∈ Y', SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) *
        (dD i : ℂ)‖ +
      ‖∑ i ∈ Y', SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) *
        (dE i : ℂ)‖ ≤ CS15 * Aω)
    (hS15b : ∀ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ,
      |α₁| ≤ 1 → |β₁| ≤ 1 → |γ₁| ≤ 1 → |α₂| ≤ 1 → |β₂| ≤ 1 → |γ₂| ≤ 1 →
      |∑ i ∈ Y', ∑ j ∈ Y', (α₁ + β₁ * dD i + γ₁ * dE i) * SCForest.NMat H X d par i j *
        (α₂ + β₂ * dD j + γ₂ * dE j)| ≤ CS15 * Aω) :
    let F := SCSparse.Fw H X d u Y' D ω
    (∀ y, SCSparse.InDom τ Y' y → F y ≠ 0) ∧
    SCSparse.S5Shape Y' F (SCSparse.cl u) (SCForest.NMat H X d par) τ Ccore Aω ∧
    ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ Aω ∧
    ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2 ≤ C4 * Aω ∧
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCV6.natDist (own i) (own j) * SCSparse.KMat H X d par 0 i j ≤
        C4 / (1 - q) * Aω) ∧
    ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (dD i : ℂ)‖ ≤ CS15 * Aω ∧
    ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (dE i : ℂ)‖ ≤ CS15 * Aω ∧
    |∑ i ∈ Y', ∑ j ∈ Y', dD i * SCForest.NMat H X d par i j * dD j| ≤ CS15 * Aω ∧
    |∑ i ∈ Y', ∑ j ∈ Y', dD i * SCForest.NMat H X d par i j * dE j| ≤ CS15 * Aω ∧
    |∑ i ∈ Y', ∑ j ∈ Y', dE i * SCForest.NMat H X d par i j * dD j| ≤ CS15 * Aω ∧
    |∑ i ∈ Y', ∑ j ∈ Y', dE i * SCForest.NMat H X d par i j * dE j| ≤ CS15 * Aω := by
  intro F
  have hsq : 0 ≤ ∑ i ∈ Y', ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hBAω : Bω ≤ Aω := by linarith
  have hB0 : 0 ≤ Bω := by linarith
  obtain ⟨hnz, -, -, -, hS5, -, -⟩ := hCore
  have hab := hS15a
  have hn1 := norm_nonneg (∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (dD i : ℂ))
  have hn2 := norm_nonneg (∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (dE i : ℂ))
  have hbil : ∀ (a b : V → ℝ) (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
      |α₁| ≤ 1 → |β₁| ≤ 1 → |γ₁| ≤ 1 → |α₂| ≤ 1 → |β₂| ≤ 1 → |γ₂| ≤ 1 →
      (∀ i, α₁ + β₁ * dD i + γ₁ * dE i = a i) → (∀ j, α₂ + β₂ * dD j + γ₂ * dE j = b j) →
      |∑ i ∈ Y', ∑ j ∈ Y', a i * SCForest.NMat H X d par i j * b j| ≤ CS15 * Aω := by
    intro a b α₁ β₁ γ₁ α₂ β₂ γ₂ h1 h2 h3 h4 h5 h6 ha hb
    have := hS15b α₁ β₁ γ₁ α₂ β₂ γ₂ h1 h2 h3 h4 h5 h6
    simp only [ha, hb] at this
    exact this
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  refine ⟨hnz, SCSparseEmit.s5Shape_mono hCcore hBA hS5, by linarith, ?_, ?_, by linarith,
    by linarith,
    hbil dD dD 0 1 0 0 1 0 h0 h1 h0 h0 h1 h0 (fun i => by ring) (fun j => by ring),
    hbil dD dE 0 1 0 0 0 1 h0 h1 h0 h0 h0 h1 (fun i => by ring) (fun j => by ring),
    hbil dE dD 0 0 1 0 1 0 h0 h0 h1 h0 h1 h0 (fun i => by ring) (fun j => by ring),
    hbil dE dE 0 0 1 0 0 1 h0 h0 h1 h0 h0 h1 (fun i => by ring) (fun j => by ring)⟩
  · calc ∑ i ∈ Y', SCSparse.kStar H X d par 0 i ^ 2
        ≤ ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hY'X fun _ _ _ => sq_nonneg _
      _ ≤ C4 * Bω := hkS
      _ ≤ C4 * Aω := mul_le_mul_of_nonneg_left hBAω hC4
  · intro q hq0 hq1
    have hterm : ∀ i j, 0 ≤ q ^ lag i j * SCSparse.KMat H X d par 0 i j :=
      fun i j => mul_nonneg (pow_nonneg hq0 _) (SCSparseEmit.KMat_nonneg H X d par 0 i j)
    have hc : 0 ≤ C4 / (1 - q) := div_nonneg hC4 (by linarith)
    calc ∑ i ∈ Y', ∑ j ∈ Y', q ^ SCV6.natDist (own i) (own j) * SCSparse.KMat H X d par 0 i j
        = ∑ i ∈ Y', ∑ j ∈ Y', q ^ lag i j * SCSparse.KMat H X d par 0 i j :=
          sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hlagEq i hi j hj]
      _ ≤ ∑ i ∈ Y', ∑ j ∈ X, q ^ lag i j * SCSparse.KMat H X d par 0 i j :=
          sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hY'X fun j _ _ => hterm i j
      _ ≤ ∑ i ∈ X, ∑ j ∈ X, q ^ lag i j * SCSparse.KMat H X d par 0 i j :=
          sum_le_sum_of_subset_of_nonneg hY'X fun i _ _ => sum_nonneg fun j _ => hterm i j
      _ ≤ C4 / (1 - q) * Bω := hlag q hq0 hq1
      _ ≤ C4 / (1 - q) * Aω := mul_le_mul_of_nonneg_left hBAω hc

/-- The `(R4)` field of `ChainR4R5Hyp` from the log form of `ChainBundleStmt`'s `(R4)`, with
rate `CR4/(R+1) + η ≤ CR4/R + η` and `B_ω + Σ‖μ_i‖² ≤ A_ω`. -/
theorem r4_field {W J Bω S Aω CR4 η s : ℝ} {R : ℕ} (hR : 1 ≤ R) (hη : 0 < η) (hCR4 : 0 ≤ CR4)
    (hJ : 0 < J) (hB1 : 1 ≤ Bω) (hS : 0 ≤ S) (hBA : Bω + S ≤ Aω)
    (hlog : |Real.log W - (1 - s ^ R) * Real.log J| ≤ (CR4 / ((R : ℝ) + 1) + η) * (Bω + S)) :
    W ≤ J ^ (1 - s ^ R) * Real.exp ((CR4 / (R : ℝ) + η) * Aω) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hrate : CR4 / ((R : ℝ) + 1) ≤ CR4 / (R : ℝ) :=
    div_le_div_of_nonneg_left hCR4 hR0 (by linarith)
  have hr0 : 0 ≤ CR4 / ((R : ℝ) + 1) + η := by
    have : 0 ≤ CR4 / ((R : ℝ) + 1) := div_nonneg hCR4 (by linarith)
    linarith
  exact r4_of_log_bound hJ hlog hr0 (by linarith) (by linarith) hBA

/-- The two exponential-moment fields of `(R5)` in `ChainR4R5Hyp` from the log-sum form of
`ChainBundleStmt` (both terms `≥ 1` since `A ≥ 1`, `J > 0`). Here `Jv` is the chain average and
`cj` any pointwise-equal function (`SCV6.chainJ`). -/
theorem r5_fields (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (D : Finset V) (A Jv cj : Finset V → ℝ) {cA K K' : ℝ}
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hA1 : ∀ ω, 1 ≤ A ω) (hcA : 0 < cA)
    (hJ : ∀ ω, 0 < Jv ω) (hcj : ∀ ω, cj ω = Jv ω) (hN : 0 < SCChain.nuExp H X d u D Jv)
    (hR5 : Real.log (SCChain.nuExp H X d u D (fun ω => Real.exp (cA * A ω))) +
      Real.log (SCChain.nuExp H X d u D (fun ω => Jv ω * Real.exp (cA * A ω)) /
        SCChain.nuExp H X d u D Jv) ≤ K)
    (hKK : K ≤ K') :
    SCClock.hcE H (SCArms.extAct d X u) univ (fun J => Real.exp (cA * A (J ∩ D))) ≤
        Real.exp K' ∧
      SCClock.hcE H (SCArms.extAct d X u) univ
          (fun J => cj (J ∩ D) * Real.exp (cA * A (J ∩ D))) /
        SCClock.hcE H (SCArms.extAct d X u) univ (fun J => cj (J ∩ D)) ≤ Real.exp K' := by
  have e1 := nuExp_eq_hcE H X d u D (fun ω => Real.exp (cA * A ω))
  have e2 := nuExp_eq_hcE H X d u D (fun ω => Jv ω * Real.exp (cA * A ω))
  have e3 := nuExp_eq_hcE H X d u D Jv
  have hcjf : (fun J => cj (J ∩ D) * Real.exp (cA * A (J ∩ D))) =
      fun J => Jv (J ∩ D) * Real.exp (cA * A (J ∩ D)) := funext fun J => by rw [hcj]
  have hcjf' : (fun J => cj (J ∩ D)) = fun J => Jv (J ∩ D) := funext fun J => hcj _
  rw [hcjf, hcjf', ← e1, ← e2, ← e3]
  have hexp : ∀ ω, 1 ≤ Real.exp (cA * A ω) := fun ω =>
    Real.one_le_exp (mul_nonneg hcA.le (le_trans zero_le_one (hA1 ω)))
  have hX1 : 1 ≤ SCChain.nuExp H X d u D (fun ω => Real.exp (cA * A ω)) := by
    rw [e1]
    calc (1 : ℝ) = SCClock.hcE H (SCArms.extAct d X u) univ (fun _ => 1) :=
          (SCClock.hcE_const hact _ 1).symm
      _ ≤ _ := SCN10.hcE_mono hact fun J _ => hexp (J ∩ D)
  have hY1 : 1 ≤ SCChain.nuExp H X d u D (fun ω => Jv ω * Real.exp (cA * A ω)) /
      SCChain.nuExp H X d u D Jv := by
    rw [le_div_iff₀ hN, one_mul, e2, e3]
    exact SCN10.hcE_mono hact fun J _ =>
      le_mul_of_one_le_right (hJ (J ∩ D)).le (hexp (J ∩ D))
  obtain ⟨h1, h2⟩ := le_exp_of_log_add hX1 hY1 hR5
  exact ⟨h1.trans (Real.exp_le_exp.2 hKK), h2.trans (Real.exp_le_exp.2 hKK)⟩

/-- The `Z₀` comparison: `CA·Z₀^{chain} ≤ 2CA·Z₀^{V6}` from `Z ≥ 0`, `𝒴 ≥ 0`, `b_*^{chain} ≤ 2 b_*^{V6}`. -/
theorem z0_le {CA Z bS bv Y : ℝ} (hCA : 0 ≤ CA) (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hb : bS ≤ 2 * bv) :
    CA * (Z + bS + Y) ≤ 2 * CA * (Z + bv + Y) := by
  have : Z + bS + Y ≤ 2 * (Z + bv + Y) := by linarith
  calc CA * (Z + bS + Y) ≤ CA * (2 * (Z + bv + Y)) := mul_le_mul_of_nonneg_left this hCA
    _ = 2 * CA * (Z + bv + Y) := by ring

/-- The reciprocal field of `(R5)`: `N⁻¹ ≤ Φ e^{Cb b_* + CR0 (1 + R_t)}` gives the `ChainR4R5Hyp`
form with `CN = max (2 Cb) CR0` and `b_*^{chain} ≤ 2 b_*^{V6}`. -/
theorem recip_field {Ni Φ Cb CR0 bS bv dc : ℝ} (hΦ : 1 ≤ Φ) (hCb : 0 ≤ Cb)
    (hbS : bS ≤ 2 * bv) (hbv : 0 ≤ bv) (hdc : 0 ≤ dc)
    (h : Ni ≤ Φ * Real.exp (Cb * bS + CR0 * (1 + dc))) :
    Ni ≤ Φ * Real.exp (max (2 * Cb) CR0 * bv + max (2 * Cb) CR0 * (1 + dc)) := by
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
  have h1 : Cb * bS ≤ max (2 * Cb) CR0 * bv := by
    calc Cb * bS ≤ Cb * (2 * bv) := mul_le_mul_of_nonneg_left hbS hCb
      _ = (2 * Cb) * bv := by ring
      _ ≤ max (2 * Cb) CR0 * bv := mul_le_mul_of_nonneg_right (le_max_left _ _) hbv
  have h2 : CR0 * (1 + dc) ≤ max (2 * Cb) CR0 * (1 + dc) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  linarith

end fields

end CompT4
end CritFPTAS
