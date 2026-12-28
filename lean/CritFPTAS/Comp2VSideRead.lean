import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.ReadoutAsm4N_phiAt_model4
import CritFPTAS.ReadoutAsm4N_hol_model4
import CritFPTAS.ReadoutAsm4N_deg_model4
import CritFPTAS.ReadoutAsm4N_cert_model4
import CritFPTAS.ReadoutAsm4N_aux_model4
import CritFPTAS.ReadoutAsm4N_length_model4
import CritFPTAS.ReadoutAsm4N_pcent_model4
import CritFPTAS.RD4V4Final
import CritFPTAS.KID4Final
import CritFPTAS.SCB25V4Final
import CritFPTAS.SCCoverN_proj_vanish
import CritFPTAS.RD14LFinal
import CritFPTAS.SCB26Final
import CritFPTAS.SCTiesFinal
import CritFPTAS.SCWordsFinal
import CritFPTAS.GlueADefs
import CritFPTAS.Comp2VSide
import CritFPTAS.ShortShared4N_refute

/-!
# COMP-2 V side, readout: `H_read` from the READOUT-ASM v4 family and its four owner Props

Task `comp2-vside` (`reports/COMP-2-VSIDE.md`). Optional extension beyond item (c): it reduces `H_read`
further, without `sorry`.

* `long_half4P`, `h_read4_splitP`, `h_read4P` are the frozen targets `long_half4`, `h_read4_split`, `h_read4`
  of `ReadoutAsm4.lean` (frozen `readoutasm4` v1, sha256 `8b0c254b…`), copied verbatim from
  `noncomputable section` on, with only these changes: namespace `CritFPTAS.Comp2` (+ `open
  CritFPTAS.ReadoutAsm4`), the suffix `P` on the three names, and each of the 7 skeleton nodes
  `N.<node>_model4` replaced by its node proof `N.<node>_model4_proof` (files `ReadoutAsm4N_<node>_model4.lean`,
  types identical to the frozen nodes, checked in scratch `ReadCheck.lean`). The skeleton is not imported.
* `hRead_of_concrete4` discharges the 14 interface binders of `h_read4P` with root theorems (and the
  sorry-free SC-COVER node proof `SC.Cover.N.proj_vanish_proof`, not yet root).
* `live_of_concrete4`: the capstone from [SIB-REST] and the four owner Props; conclusion verbatim.

Remaining hypotheses: `H_rest : SCClkSib.SibRestNodeStmt d` (CLOCKS-SIB) and `F : ReadoutAsm4.Fam4 d Qd` with
`ConcreteA4 F 0`, `ConcreteB4 F 0`, `ConcreteC4 F 0`, `ConcreteD4 F 0` (owners ConcreteA–D, v4 re-point
pending). Fragility: the 7 node proofs are line files not yet admitted to the root; a re-proof with the same
type keeps this module valid.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm

/-- **The long half v4** (all `t` with `tS ≤ t`; under Z3 `tS = 0`), in the shared-constant form `LongHalf4`:
one `K = Klong4 F … ε` for every window `R ≥ F.R₀`. -/
theorem long_half4P {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : RD4V4.TgtReqexp) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd) (tS : ℕ)
    (hA : ConcreteA4 F tS) (hB : ConcreteB4 F tS) (hC : ConcreteC4 F tS) (hD : ConcreteD4 F tS) :
    LongHalf4 d hd Qd F tS := by
  obtain ⟨hK2, hWmax, hBmax, hRD12, hAI⟩ := hA
  obtain ⟨hSrc, hrad, hCI⟩ := hC
  obtain ⟨⟨hZ13, hκ13, hCW13, hCBs13, hBdum13, hc17, hC17⟩, ⟨hZ14, hCg14, hC18⟩, hrvFix, hradii,
    hCQs, hDI⟩ := hD
  obtain ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, hKBD⟩ :=
    H_kbd hd F.K2 hK2 (one_le_g hK2) H_B26 H_H60 H_W9 H_KIDdir F.Src hSrc F.rad hrad
  obtain ⟨c19, C19, c26, C26, h19pos, hc26, hC26, h13⟩ :=
    RD13L.rd13_fields_dom hd F.Z13 hZ13 F.κ13 F.CW13 F.CBs13 F.Bdum13 hκ13 hCW13 hCBs13 hBdum13
      F.c17 F.C17 hc17 hC17
  obtain ⟨B10, C10, hC10, h14⟩ :=
    H_r10 F.Z14 hZ14 F.Cs14 F.Ch14 F.Dn14 F.Cg14 F.C18 hCg14 hC18
  have hKok : ∀ ε, 0 < ε → (Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε).Ok := by
    intro ε hε
    obtain ⟨hCW, hCpr, hCU, hεA, hεZ, hCside, hηW, hε₁, hAε⟩ := hRD12 ε hε
    exact ⟨hρu, hν, lt_min hrv hrvFix, zero_le_one.trans hCB, hWmax, hBmax, hradii, hCQs,
      RD12L.rd12_C_nonneg (by omega) (zero_le_one.trans hCpr) hCU hε, h19pos, hc26, hC26, hC10⟩
  refine ⟨CB, ρu, ν, rv, c19, C19, c26, C26, B10, C10, hKok, fun R hR => ?_⟩
  intro rb hrb bexp hbexp ε hε ξ κ c B CH CQ Ccap r₁ hadm hCH hCQ V _ _ P Dp n t s T hs hs2 hn hcard hDp hT ht
  obtain ⟨hCW, hCpr, hCU, hεA, hεZ, hCside, hηW, hε₁, hAε⟩ := hRD12 ε hε
  let p : Par := ⟨R, rb, bexp, ε, ξ, κ, c, B, CH, CQ, Ccap, r₁⟩
  let x : Instc d := ⟨V, P, Dp, n, t, s, T⟩
  have hok : InstOK4 F tS p x :=
    ⟨hR, hrb, hbexp, hε, parAdm4_of_readoutAdm F p hadm hCH hCQ, hs, hs2, hn, hcard, hDp, hT, ht⟩
  obtain ⟨hℓ, hHc, hUL, hIS, ⟨M, hVH⟩, hVB, hVM, hIsp, hIFL, hPC, hRep, hRec, hdeg, hcpoly, hz12,
    hint, hcert, horig, hfore, henv, hbsl, hZ3⟩ := hAI p x hok
  have hBI := hB p x hok
  have hCK := hCI p x hok
  obtain ⟨hdomO, hdomT, hdomB, hreq, hoth, hnormQ, hrealSD, hrealQ, hmeasR,
    ⟨hμ0, hμ1, hRDis, hWD, hBD, hN16, hWC, hBC, hN17, hWm, hBm⟩, hR10⟩ := hDI p x hok
  set I := F.inst p x with hI
  have hmeasV := measVals_model4v P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl
    (SC.KID.extFull P x.Dr rb bexp n T t) I.certEv I.Ci (cutL Ccap n s) I.rq I.R7 hVM
  have hkbd0 := hKBD P Qd x.Dr (fun v => P.sdl_sandwich_bounds hDp v) rb bexp n t T hT I.X hℓ I.Gn
    I.Vl hcard hCK hz12 hint CB le_rfl
  have h1319 := h13 V m P Qd n T t hcard (cutL CH n s) (cutL CQ n s) r₁ κ c B (F.model p x)
    I.Sp13 I.St13 I.ι13 I.μ13 I.sp13 I.env13 I.D13 hμ0 hμ1 hRDis hWD hBD hN16 hWC hBC hN17 hWm hBm
    hmeasV.1 hmeasV.2
  refine ⟨F.model p x, ?_⟩
  refine rdHyps2_of_shapes hd (F.model p x) _ ε ξ Ccap x.Dr rb bexp n s T R ?kid ?kbd ?hol ?deg
    ?phidef ?rd4 ?names ?xsplit ?reqexp ?cert ?aux ?r18 ?r18hom ?length hfore henv hbsl ?locl ?pcent
    h1319.1 h1319.2 ?r10 ?hitsucc hrealSD hrealQ hoth ?qdeg hnormQ hmeasR hmeasV
  case kid =>
    exact H_kid d hd (by omega) m Qd R I.K hK2 H_pv V P x.Dr rb bexp n t I.R7.degU I.R7.degZ T I.Tag
      I.X I.Gn I.Vl (SCB25.piBare P) hℓ
      (fun ht0 => by
        obtain ⟨hZG, hZV, hZz⟩ := hZ3 ht0 (by omega)
        exact ⟨hZG, hZV, piBare_eq_zero P ht0, hZz⟩)
      (fun ht1 w ρ hw => ⟨hdeg (w, ρ) 1 (one_mem_tube hrvFix.le), hcpoly w ρ hw, hBI ht1 w ρ hw⟩)
  case kbd =>
    refine SCB25.kbdBody_congr hd P Qd _ _ ρu ν (min rv F.rvFix) CB n T ?_
      (kbdBody_rv_mono hd P Qd _ (min_le_left rv F.rvFix) hkbd0)
    intro w ρ _ u _ z _ v hv
    exact (N.phiAt_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv
      I.Ci (cutL Ccap n s) I.rq I.R7 x.Dr rb bexp n T _ hdeg w ρ u z v
      (SCB25.tube_mono (min_le_right rv F.rvFix) hv)).symm
  case hol =>
    exact ⟨hdomO, (SCB25.tube_mono (min_le_right rv F.rvFix)).trans hdomT,
      N.hol_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv I.Ci
        (cutL Ccap n s) I.rq I.R7 _ F.rHol M hK2 hd hℓ hVH hVB hVM hdomB⟩
  case deg =>
    exact N.deg_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 _ (fun q => hdeg q 1 (one_mem_tube hrvFix.le))
  case phidef =>
    exact H_phidef P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 x.Dr rb bexp n T F.rHol M hK2 hd hℓ hHc (fun w => rfl) hIS hVH hVB hVM
  case rd4 =>
    exact H_pd P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 ξ hK2 hUL
  case names =>
    exact H_names P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 hK2 hUL
  case xsplit =>
    exact H_xsplit P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 hIsp
  case reqexp =>
    exact H_reqexp P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 ξ Ccap n s hadm.2.2.2.2.1 rfl hreq
  case cert =>
    exact N.cert_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 _ hcert ξ
  case aux =>
    exact N.aux_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7 _
  case r18 =>
    exact RD12L.rd12_r18_v2 hd hCW hCpr hCU hεA hεZ hCside hε hηW hε₁ hAε (F.model p x) hRep
  case r18hom =>
    exact r18hom_model4v P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv
      I.Ci (cutL Ccap n s) I.rq I.R7 hRec
  case length =>
    exact N.length_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv
      I.Ci (cutL Ccap n s) I.rq I.R7 _ hK2 horig
  case locl =>
    exact locl_model4v P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      (cutL Ccap n s) I.rq I.R7
      (H_locl P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
        (cutL Ccap n s) I.rq I.R7 hIFL)
  case pcent =>
    exact N.pcent_model4_proof P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl I.certEv
      I.Ci (cutL Ccap n s) I.rq I.R7 _ hIFL hPC
  case r10 =>
    exact h14 V m P Qd n s T hcard hs hs2 hT t (cutL CH n s) (cutL CQ n s) r₁ κ c B
      (F.model p x).base ξ I.Sp14 I.St14 I.σ14 I.τ14 I.μ14 I.EG I.ES hR10
  case hitsucc =>
    exact hitsucc_model4v P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv
      I.Ci (cutL Ccap n s) I.rq I.R7
  case qdeg =>
    exact qdeg_model4v P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B I.K I.X I.Gn I.Vl _ I.certEv I.Ci
      I.rq I.R7 Ccap n s

/-- **TARGET `h_read4_split`** (general shared-constant split, variant Z1): the long half v4 for `tS ≤ t` and a
short half at the **same** constants (`ShortShared4`) give the export `HReadStmt`.  **Vacuous** (V41-7 root patch,
`reports/V41ROOT-design.md`): the binders are jointly refuted — at `tS = 0` by
`ConcreteD4.N.not_concreteA4_and_D4`, at `tS ≥ 1` by `ShortShared4.N.not_shortShared4_of_side` — and the proof is
that refutation (the V41-7 `LongHalf4` covers only `1 ≤ CH`, `1 ≤ CQ`, so the old split proof no longer closes). -/
theorem h_read4_splitP {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : RD4V4.TgtReqexp) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd) (tS : ℕ)
    (hA : ConcreteA4 F tS) (hB : ConcreteB4 F tS) (hC : ConcreteC4 F tS) (hD : ConcreteD4 F tS)
    (H_short : ShortShared4 d hd Qd F tS) :
    HReadStmt d hd Qd := by
  rcases Nat.eq_zero_or_pos tS with h0 | h1
  · subst h0
    exact absurd ⟨hA, hD⟩ (ConcreteD4.N.not_concreteA4_and_D4 hd F)
  · obtain ⟨-, hW, hBm, hRD, -⟩ := hA
    obtain ⟨-, -, hrv, hr, hCQs, -⟩ := hD
    exact absurd H_short
      (ShortShared4.N.not_shortShared4_of_side hd F ⟨hW, hBm, hRD, hrv, hr, hCQs⟩ tS h1)

/-- **TARGET `h_read4`** (FIX-4 = Z3; `SCV6.lean:446`, `AHM2v2Defs.lean:43`): from the RD4 v4, K-ID v4 and SC-B25
v4 interfaces, the unchanged RD14/SC-COVER/SC-B26/SC-TIES/SC-B25 inputs, the root RD12/RD13 theorems and the
v4 family with its four owner Props at `tS = 0`, `∃ R_rd, ∀ R ≥ R_rd, ReadoutHyp2On d hd Qd R admCard`.  No
short half. -/
theorem h_read4P {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : RD4V4.TgtReqexp) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd)
    (hA : ConcreteA4 F 0) (hB : ConcreteB4 F 0) (hC : ConcreteC4 F 0) (hD : ConcreteD4 F 0) :
    HReadStmt d hd Qd :=
  h_read4_splitP hd Qd H_pd H_names H_xsplit H_phidef H_reqexp H_locl H_kid H_pv H_r10 H_kbd H_B26
    H_H60 H_W9 H_KIDdir F 0 hA hB hC hD (shortShared4_zero d hd Qd F)

end CritFPTAS.Comp2

namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

/-- **`H_read` from the v4 family and its four owner Props**: every interface binder of `h_read4P` is closed
by a root theorem (`proj_vanish_proof` is the sorry-free SC-COVER node proof). -/
theorem hRead_of_concrete4 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 0) (hB : ConcreteB4 F 0) (hC : ConcreteC4 F 0) (hD : ConcreteD4 F 0) :
    ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard :=
  h_read4P hd Qd RD4V4.rd4_pdlaws RD4V4.rd4_names RD4V4.rd4_xsplit RD4V4.rd4_phidef RD4V4.rd4_reqexp
    RD4V4.rd4_coef_locl SC.KID.kid4_rdhyps2 SC.Cover.N.proj_vanish_proof
    (RD14L.rd14_r10 hd (SCB26.N.rd14_entropy_det hd (SCB26.N.muPhi2_disint hd)))
    (fun hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad =>
      SCB25.target_kbd_phi4 hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad)
    (GlueA.b26Iface_of_root d) SCTies.h60_fixed_recv (fun hη c => SC.Words.w9_witness hη c)
    (by
      intro V _ _ d m t Tag _ _ K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode
      exact SC.KID.kid4_phi_z12_direct K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode)
    F hA hB hC hD

set_option linter.unusedVariables false in
/-- **(d), readout-reduced form.** The capstone modulo [SIB-REST] and the READOUT-ASM v4 family with its four
owner Props; conclusion verbatim that of `proposition_accuracy_live`. -/
theorem live_of_concrete4 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 0) (hB : ConcreteB4 F 0) (hC : ConcreteC4 F 0) (hD : ConcreteD4 F 0) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  live_of_sibRest hd Qd H_rest (hRead_of_concrete4 hd Qd F hA hB hC hD)

end CritFPTAS.Comp2
