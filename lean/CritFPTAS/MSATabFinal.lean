import CritFPTAS.MSATabMirror
import CritFPTAS.MSATabN_coefReadNat_of_readout
import CritFPTAS.MSATabN_approxReadNat_of_v8Atq
import CritFPTAS.MSATabN_uadat_ref
import CritFPTAS.MSATabN_isTableReading_of_covIso
import CritFPTAS.MSATabN_covIso_append
import CritFPTAS.MSATabN_covIso_dummy
import CritFPTAS.MSATabN_covIso_shift
import CritFPTAS.MSATabN_covIso_req
import CritFPTAS.MSATabN_covIso_rev
import CritFPTAS.MSATabN_covIso_ball
import CritFPTAS.MSATabN_tableRes_tabQ
import CritFPTAS.MSATabN_kOf_ge
import CritFPTAS.MSATabN_kOf_le
import CritFPTAS.MSATabN_tabRowM_val
import CritFPTAS.MSATabN_tabLawM_val
import CritFPTAS.MSATabN_tabRowM_time
import CritFPTAS.MSATabN_tabLawM_time
import CritFPTAS.MSATabN_tabEnum_length

/-!
# MS-A TABLE-CONSTRUCT: sorry-free final assembly (`MSATabFinal`, 18/18 nodes proved)

Design report `reports/MSATAB-design.md`. Restates all 18 frozen node statements of
`MSATabNodes.lean` verbatim (proved from `MSATabN_*.lean`) and all target and transfer theorems of
`MSATab.lean` verbatim with their frozen proofs, with zero `sorry` and standard axioms only.
Never imports `MSATabNodes` or `MSATab`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CriticalCounting.Ising.Cost
open CritFPTAS.MSA (TabParams UADATBodyVQ LiveIn)

/-! ## TC-1, TC-2 -/

/-- **TC-1 (COEFREAD-NAT)** (`MSATabNodes.lean:51`). -/
theorem coefReadNat_of_readout (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
    (h : ShortShared4.ReadoutHyp2OnPos d hd Qd R AH.admCard) : CoefReadNat d hd Qd R :=
  coefReadNat_of_readout_proof d hd Qd R h

/-- **TC-2 (APPROXHYP-READ)** (`MSATabNodes.lean:56`). -/
theorem approxReadNat_of_v8Atq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
    (hV8 : AH.V8StmtAtq d hd Qd R) (hCR : CoefReadNat d hd Qd R) : ApproxReadNat d hd :=
  approxReadNat_of_v8Atq_proof d hd Qd R hV8 hCR

/-! ## TC-3 -/

/-- **TC-3 (UADAT-Q) for the reference family** (`MSATabNodes.lean:63`). -/
theorem uadat_ref {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAR : ApproxReadNat d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a : ℝ) (tp : TabParams),
      ParamOK d tp a ∧ UADATGaugeVQ hd tab Km C (tabQN (d := d)) tp :=
  uadat_ref_proof hd hHYPM hAR

/-! ## TC-4 -/

section Iso

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **TC-4a (LIVE-TRANSFER)** (`MSATabNodes.lean:75`). -/
theorem isTableReading_of_covIso (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d}
    (h : CovIso P 𝔗 𝔗') {g : Fn d} (hg : IsTableReading P 𝔗 g) : IsTableReading P 𝔗' g :=
  isTableReading_of_covIso_proof P h hg

/-- **TC-4e (append)** (`MSATabNodes.lean:80`). -/
theorem covIso_append (P : DirectedProblem V d) {𝔗₁ 𝔗₁' 𝔗₂ 𝔗₂' : PublicTable V d}
    (h₁ : CovIso P 𝔗₁ 𝔗₁') (h₂ : CovIso P 𝔗₂ 𝔗₂') :
    CovIso P (𝔗₁.append 𝔗₂) (𝔗₁'.append 𝔗₂') :=
  covIso_append_proof P h₁ h₂

/-- **TC-4e (dummy)** (`MSATabNodes.lean:86`). -/
theorem covIso_dummy (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d} (h : CovIso P 𝔗 𝔗') :
    CovIso P (AH.dummyTable P 𝔗) (AH.dummyTable P 𝔗') :=
  covIso_dummy_proof P h

/-- **TC-4e (shift)** (`MSATabNodes.lean:91`). -/
theorem covIso_shift (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d} (h : CovIso P 𝔗 𝔗') :
    CovIso P (PublicTable.shiftTable P 𝔗) (shiftTableC P 𝔗') :=
  covIso_shift_proof P h

variable [Fintype V]

/-- **TC-4b (REQ-LIVE)** (`MSATabNodes.lean:98`). -/
theorem covIso_req (P : DirectedProblem V d) (B Q : ℕ) :
    CovIso P (AH.reqTable P B Q) (reqTableC P B Q) :=
  covIso_req_proof P B Q

/-- **TC-4b' (REV-LIVE)** (`MSATabNodes.lean:103`). -/
theorem covIso_rev (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) :
    CovIso P (AH.revTable P H κ c) (revTableC P H κ c) :=
  covIso_rev_proof P H κ c

/-- **TC-4c (BALL-LIVE)** (`MSATabNodes.lean:108`). -/
theorem covIso_ball (P : DirectedProblem V d) (r : ℕ) :
    CovIso P (PublicTable.ballRead P r) (ContactAsm.ballReadQ P r) :=
  covIso_ball_proof P r

end Iso

/-- **TC-4d (TABLERES-Q)** (`MSATabNodes.lean:115`). -/
theorem tableRes_tabQ {d : ℕ} (tp : TabParams) (a : ℝ) (hP : ParamOK d tp a) :
    ∃ C CJ : ℝ, 0 ≤ CJ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (Dp : V → ℚ) (q : ℚ), 0 < q → q < 1 / 2 → ∀ t : ℕ,
        TableRes C a CJ (Fintype.card V) (q : ℝ) (tabQT tp V P Dp (Fintype.card V) q t) :=
  tableRes_tabQ_proof tp a hP

/-! ## The cutoff -/

/-- **`kOf` is at least `X·L + Cv`** (`MSATabNodes.lean:124`). -/
theorem kOf_ge (tp : TabParams) (n : ℕ) {q : ℚ} (hq : 0 < q) :
    (tp.X : ℝ) * scaleL n (q : ℝ) + tp.Cv ≤ (kOf tp n q : ℝ) :=
  kOf_ge_proof tp n hq

/-- **`kOf` is `O(L)`** (`MSATabNodes.lean:129`). -/
theorem kOf_le (tp : TabParams) (n : ℕ) {q : ℚ} (hq : 0 < q) (hq2 : q < 1 / 2) :
    (kOf tp n q : ℝ) ≤ (5 * tp.X + tp.Cv : ℕ) * scaleL n (q : ℝ) :=
  kOf_le_proof tp n hq hq2

/-! ## TABLE-M -/

section TM

variable {d : ℕ}

/-- **TM-VAL** (`MSATabNodes.lean:140`). -/
theorem tabRowM_val (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    (tabRowM tp P n q p c ℓ).val = List.ofFn fun i => (tabQ tp V P Dp n q t).enum.L i t p c ℓ :=
  tabRowM_val_proof tp V P Dp n q t p c ℓ

/-- **TM-LAW** (`MSATabNodes.lean:147`). -/
theorem tabLawM_val (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (tabLawM tp P n q i.val p c ℓ T).val = (tabQ tp V P Dp n q t).tab.law i t p c ℓ T :=
  tabLawM_val_proof tp V P Dp n q t i p c ℓ T

/-- **TM-TIME (rows)** (`MSATabNodes.lean:154`). -/
theorem tabRowM_time (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (p : Option V) (c : V) (ℓ : Letter d),
      (tabRowM tp P n q p c ℓ).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) :=
  tabRowM_time_proof tp

/-- **TM-TIME (law)** (`MSATabNodes.lean:165`). -/
theorem tabLawM_time (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V)
      (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i.val p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) :=
  tabLawM_time_proof tp

/-- **TM-LEN** (`MSATabNodes.lean:175`). -/
theorem tabEnum_length (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V)
      (ℓ : Letter d),
      ((tabQ tp V P Dp n q t).enum.L i t p c ℓ).length ≤ C * (d + 2) ^ (C * kOf tp n q) :=
  tabEnum_length_proof tp

end TM

/-! ## Transfer along `CovIso` and target (`MSATab.lean`) -/

section Transfer

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Gauge on a table transfers along `CovIso` (`MSATab.lean:32`). -/
theorem inGaugeT_of_covIso (P : DirectedProblem V d) {𝔗 𝔗' : PublicTable V d}
    (h : CovIso P 𝔗 𝔗') {N : ℝ} {f : Fn d} (hf : InGaugeT P 𝔗 N f) : InGaugeT P 𝔗' N f := by
  obtain ⟨ι, hι, c, g, hc, hg, hfg⟩ := hf
  exact ⟨ι, hι, c, g, hc, fun i => isTableReading_of_covIso P h (hg i), hfg⟩

/-- Per-level gauge transfers along levelwise `CovIso` (`MSATab.lean:38`). -/
theorem inGaugeL_of_covIso (P : DirectedProblem V d) {tabs tabs' : ℕ → PublicTable V d}
    (h : ∀ t, CovIso P (tabs t) (tabs' t)) {N : ℝ} {f : Fn d} (hf : InGaugeL P tabs N f) :
    InGaugeL P tabs' N f := by
  intro t
  obtain ⟨g, hg, hgf⟩ := hf t
  exact ⟨g, inGaugeT_of_covIso P (h t) hg, hgf⟩

variable [Fintype V]

/-- The readout tables agree on covered contexts (`MSATab.lean:48`). -/
theorem covIso_read (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    CovIso P (AH.readTable P H κ c B Q r₁) (readTableC P H κ c B Q r₁) := by
  have hb : CovIso P (AH.readBase P H κ c B Q r₁) (readBaseC P H κ c B Q r₁) :=
    covIso_append P (covIso_append P (covIso_append P (covIso_append P (covIso_append P
      (covIso_rev P H κ c) (covIso_req P B Q)) (covIso_req P B Q)) (covIso_req P B Q))
      (covIso_req P B Q)) (covIso_ball P r₁)
  exact covIso_append P hb (covIso_dummy P hb)

/-- The UA-DA-T level tables agree on covered contexts (`MSATab.lean:57`). -/
theorem covIso_uada (P : DirectedProblem V d) {𝔄 𝔄' : PublicTable V d} (h : CovIso P 𝔄 𝔄')
    (R t : ℕ) : CovIso P (uadaTable P (fun _ => 𝔄) R t) (uadaTableC P (fun _ => 𝔄') R t) :=
  covIso_append P (covIso_append P h (covIso_ball P (R + 1)))
    (covIso_append P (covIso_append P (covIso_append P h (covIso_shift P h))
      (covIso_ball P (R + 1))) (covIso_ball P (R + 1)))

end Transfer

/-- **The gauge part transfers from the reference family to `tabQ`** (`MSATab.lean:66`). -/
theorem gauge_transfer {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {tab : LocalTable d r} {Km C : ℝ}
    {tp : TabParams} (h : UADATGaugeVQ hd tab Km C (tabQN (d := d)) tp) :
    UADATGaugeVQ hd tab Km C (tabQT (d := d)) tp := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun V _ _ P Dp q hq hq2 hD => ?_⟩
  obtain ⟨av, vv, h0, ha, hv, hLA⟩ := h4 V P Dp q hq hq2 hD
  have hiso : ∀ t, CovIso P (tabQN tp V P Dp (Fintype.card V) q t)
      (tabQT tp V P Dp (Fintype.card V) q t) := fun t =>
    covIso_uada P (covIso_read P _ _ _ _ _ _) tp.R t
  exact ⟨av, vv, h0, inGaugeL_of_covIso P hiso ha, inGaugeL_of_covIso P hiso hv, hLA⟩

/-- `TableRes` is monotone in the constant `C` (`MSATab.lean:78`). -/
theorem tableRes_mono {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {C C' a CJ : ℝ} {n : ℕ}
    {s : ℝ} {𝔗 : PublicTable V d} (h : TableRes C a CJ n s 𝔗) (hCC : C ≤ C')
    (hL0 : 0 ≤ scaleL n s) : TableRes C' a CJ n s 𝔗 := by
  obtain ⟨hk, hT, hS, hB, hJ⟩ := h
  have hL : C * scaleL n s ≤ C' * scaleL n s := mul_le_mul_of_nonneg_right hCC hL0
  have hg : gaugeExp C n s ≤ gaugeExp C' n s := Real.exp_le_exp.2 hL
  exact ⟨hk.trans hCC, hT.mono (Nat.floor_le_floor hL), hS.mono (Nat.floor_le_floor hg),
    hB.mono (Nat.floor_le_floor hg), hJ⟩

/-- **From the live inputs to the explicit-table approximation hypothesis** (`MSATab.lean:89`). -/
theorem approxReadNat_of_live {d : ℕ} (hd : 2 ≤ d) (hL : LiveIn d hd) : ApproxReadNat d hd := by
  obtain ⟨m, Qd, hI2, hV9, hV6R⟩ := hL
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  obtain ⟨δ, hδ, hasm⟩ := AH.v_asm_atq d hd Qd hI2 hV9 cZ CZ hcZ
  -- TC-1 supplies the empty-path reading on the same table.
  obtain ⟨R, hR6, hPos⟩ := h δ hδ
  exact approxReadNat_of_v8Atq d hd Qd R (hasm R hR6) (coefReadNat_of_readout d hd Qd R hPos)

/-- **TARGET: the table half of `MSAKit.OK` for `kitQ.tabQ := tabQ`** (`MSATab.lean:99`). -/
theorem tab_uadat_tabQ {d : ℕ} (hd : 2 ≤ d) (hL : LiveIn d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ (tabQ (d := d)) tp := by
  obtain ⟨r, tab, Km, C, a, tp, hP, hG⟩ := uadat_ref hd (hypm hd) (approxReadNat_of_live hd hL)
  obtain ⟨hKm, hC, hMB, hU⟩ := gauge_transfer hd hG
  obtain ⟨C₂, CJ, hCJ, hR⟩ := tableRes_tabQ tp a hP
  refine ⟨r, tab, Km, max C C₂, a, CJ, tp, hKm, le_trans hC (le_max_left _ _), hP.2.2.1, hCJ,
    hMB, fun V _ _ P Dp q hq hq2 hD => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  have hL0 : 0 ≤ scaleL (Fintype.card V) (q : ℝ) := (AH.scaleL_pos' hq' hq2').le
  obtain ⟨av, vv, h0, ha, hv, hLA⟩ := hU V P Dp q hq hq2 hD
  have hg : gaugeExp C (Fintype.card V) (q : ℝ) ≤ gaugeExp (max C C₂) (Fintype.card V) (q : ℝ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  exact ⟨fun t => tableRes_mono (hR V P Dp q hq hq2 t) (le_max_right _ _) hL0, av, vv, h0,
    ha.mono hg, hv.mono hg, hLA⟩

end CritFPTAS.MSATab
