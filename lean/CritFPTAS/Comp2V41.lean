import CritFPTAS.Comp2VSideRead
import CritFPTAS.ConcreteD4Defs
import CritFPTAS.ConcreteD4N_req_expand0
import CritFPTAS.ConcreteA4ToD
import CritFPTAS.ShortShared4N_refute

/-!
# COMP2-V41: the capstone at READOUT-ASM v4.1 (variant Z1, `tS = 1`; `ReqDatumOK0`)

Design log `reports/COMP2-V41-design.md` (task v41; coordinator decisions U1, U2 of `GAPS.md` 2026-12-25 ~19:55).
Sorry-free; standard axioms.  New module; no existing file is edited.

The proofs are the compiled v4.1 consumer `checks/V41Consumer.lean` of the frozen `concreted4` set (sha256 of
the check file recorded in the report), moved into namespace `CritFPTAS.Comp2` with the suffix `41`:

* `long_half41`, `h_read41_split`, `h_read41`, `hRead_of_concrete41` — `Comp2VSideRead`'s `long_half4P`,
  `h_read4_splitP`, `h_read4P`, `hRead_of_concrete4` with `ConcreteD4 F tS ↦ ConcreteD4.ConcreteD4R F tS`,
  `RD4V4.TgtReqexp ↦ ConcreteD4.TgtReqexp0` (discharged by `ConcreteD4.rd4_reqexp0`), `F 0 ↦ F 1` and the
  binder `ShortShared4 d hd Qd F 1` in place of `shortShared4_zero`;
* `live_of_concrete41` — the capstone; binders exactly `SibRestNodeStmt d`, `F`, `ConcreteA4 F 1`,
  `ConcreteB4 F 1`, `ConcreteC4 F 1`, `ConcreteD4R F 1`, `ShortShared4 F 1`;
* `live_of_concrete41_composed` — the same through `ConcreteA4.concreteAD4R_composed`: ConcreteD's target
  `ReadoutTgt4R` (statement only; its module has sorry nodes) and ConcreteA's raw data replace `hA`, `hD`.

**Status: vacuous.** `ShortShared4 F 1` quantifies over every admissible choice of the long-half constants,
including `C19 = 0`; at `t = 0` the field `r19` then asks a positive integral to be `≤ 0`.  Hence
`ConcreteA4 F 1 ∧ ConcreteD4R F 1 → ¬ ShortShared4 F 1` (`ShortShared4N_refute.lean`).  Beyond that statement,
no `t = 0` readout model exists at large cutoff for any constants (report §3.3, analysis), so the repair is in
the AH consumer, not in a restated short half.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm

/-- **The long half v4.1** (all `t` with `tS ≤ t`), in the shared-constant form `LongHalf4`: one
`K = Klong4 F … ε` for every window `R ≥ F.R₀`.  `Comp2.long_half4P` with `ConcreteD4R` for `ConcreteD4` and
`ConcreteD4.TgtReqexp0` for `RD4V4.TgtReqexp` (proof text unchanged). -/
theorem long_half41 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : ConcreteD4.TgtReqexp0) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd) (tS : ℕ)
    (hA : ConcreteA4 F tS) (hB : ConcreteB4 F tS) (hC : ConcreteC4 F tS) (hD : ConcreteD4.ConcreteD4R F tS) :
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

/-- **`h_read4_split`, v4.1** (general shared-constant split): the long half v4.1 for `tS ≤ t` and a short half
at the **same** constants (`ShortShared4`) give the export `HReadStmt`.  **Vacuous** (V41-7 root patch,
`reports/V41ROOT-design.md`): the binders are jointly refuted — at `tS = 0` through
`ConcreteD4.concreteD4_of_concreteD4R` and `ConcreteD4.N.not_concreteA4_and_D4`, at `tS ≥ 1` by
`ShortShared4.N.not_shortShared4_of_side` — and the proof is that refutation. -/
theorem h_read41_split {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : ConcreteD4.TgtReqexp0) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd) (tS : ℕ)
    (hA : ConcreteA4 F tS) (hB : ConcreteB4 F tS) (hC : ConcreteC4 F tS) (hD : ConcreteD4.ConcreteD4R F tS)
    (H_short : ShortShared4 d hd Qd F tS) :
    HReadStmt d hd Qd := by
  rcases Nat.eq_zero_or_pos tS with h0 | h1
  · subst h0
    exact absurd ⟨hA, ConcreteD4.concreteD4_of_concreteD4R F hD⟩ (ConcreteD4.N.not_concreteA4_and_D4 hd F)
  · exact absurd H_short
      (ShortShared4.N.not_shortShared4_of_side hd F (ShortShared4.N.kSide4_of_concrete F hA hD) tS h1)

/-- **`h_read4`, variant Z1** (`tS = 1`; `SCV6.lean:446`, `AHM2v2Defs.lean:43`): from the RD4 v4, K-ID v4
and SC-B25 v4 interfaces, the unchanged RD14/SC-COVER/SC-B26/SC-TIES/SC-B25 inputs, the root RD12/RD13 theorems,
the v4 family with `ConcreteA4`, `ConcreteB4`, `ConcreteC4`, `ConcreteD4R` at `tS = 1` and the shared short half
`ShortShared4 F 1`: `∃ R_rd, ∀ R ≥ R_rd, ReadoutHyp2On d hd Qd R admCard`. -/
theorem h_read41 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (H_pd : RD4V4.TgtPDLaws) (H_names : RD4V4.TgtNames) (H_xsplit : RD4V4.TgtXsplit)
    (H_phidef : RD4V4.TgtPhidef) (H_reqexp : ConcreteD4.TgtReqexp0) (H_locl : RD4V4.TgtCoefLocl)
    (H_kid : SC.KID.KID4RDHyps2Stmt) (H_pv : SC.Cover.ProjVanishStmt)
    (H_r10 : RD14L.RD14TargetStmt d)
    (H_kbd : KBDPhi4Iface d) (H_B26 : SCB25.B26IfaceStmt d)
    (H_H60 : SCTies.H60Stmt) (H_W9 : SCB25.W9WitnessIface) (H_KIDdir : SCB25.KIDPhiDirectStmt4)
    (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1) (hD : ConcreteD4.ConcreteD4R F 1)
    (H_short : ShortShared4 d hd Qd F 1) :
    HReadStmt d hd Qd :=
  h_read41_split hd Qd H_pd H_names H_xsplit H_phidef H_reqexp H_locl H_kid H_pv H_r10 H_kbd H_B26
    H_H60 H_W9 H_KIDdir F 1 hA hB hC hD H_short

end CritFPTAS.Comp2

namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

/-- **`H_read` from the v4.1 family data**: every interface binder of `h_read41` is closed by a root theorem
(`ConcreteD4.rd4_reqexp0` for the request expansion at `ReqDatumOK0`). -/
theorem hRead_of_concrete41 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1) (hD : ConcreteD4.ConcreteD4R F 1)
    (H_short : ShortShared4 d hd Qd F 1) :
    ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard :=
  h_read41 hd Qd RD4V4.rd4_pdlaws RD4V4.rd4_names RD4V4.rd4_xsplit RD4V4.rd4_phidef ConcreteD4.rd4_reqexp0
    RD4V4.rd4_coef_locl SC.KID.kid4_rdhyps2 SC.Cover.N.proj_vanish_proof
    (RD14L.rd14_r10 hd (SCB26.N.rd14_entropy_det hd (SCB26.N.muPhi2_disint hd)))
    (fun hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad =>
      SCB25.target_kbd_phi4 hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad)
    (GlueA.b26Iface_of_root d) SCTies.h60_fixed_recv (fun hη c => SC.Words.w9_witness hη c)
    (by
      intro V _ _ d m t Tag _ _ K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode
      exact SC.KID.kid4_phi_z12_direct K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode)
    F hA hB hC hD H_short

set_option linter.unusedVariables false in
/-- **COMP2-V41 capstone.** The top-level accuracy statement modulo [SIB-REST] and the READOUT-ASM v4.1 binders
`ConcreteA4 F 1`, `ConcreteB4 F 1`, `ConcreteC4 F 1`, `ConcreteD4R F 1`, `ShortShared4 F 1`; conclusion
Expr-identical to that of `live_of_concrete4` (checked in scratch).  **Vacuous as stated:** the binder set is
jointly refuted by `ShortShared4.N.not_shortShared4_one` (`reports/COMP2-V41-design.md` §3). -/
theorem live_of_concrete41 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1) (hD : ConcreteD4.ConcreteD4R F 1)
    (H_short : ShortShared4 d hd Qd F 1) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  live_of_sibRest hd Qd H_rest (hRead_of_concrete41 hd Qd F hA hB hC hD H_short)

end CritFPTAS.Comp2


namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

set_option linter.unusedVariables false in
/-- **COMP2-V41, composed with ConcreteA v4 and ConcreteD v4** (`ConcreteA4.concreteAD4R_composed`): the binders
`hA`, `hD` are replaced by ConcreteD's target `ReadoutTgt4R d Qd` (hypothesis: `ConcreteD4.concreteD4R_readout`
proves it from 13 nodes, one open) and ConcreteA's raw data `BundleR4`, `RowsIface4`, `ContentA4`.  Since the
family's `CD` is chosen by ConcreteD, `ContentA4`, `ConcreteB4`, `ConcreteC4` and `ShortShared4` are asked at every
`CD` that meets `ConcreteD4R`.  Remaining: `H_rest`, `hDT`, `hbun`, `hrows`, `hcont`, `hB`, `hC`, `hS`. -/
theorem live_of_concrete41_composed {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (hDT : ConcreteD4.ReadoutTgt4R d Qd)
    (C : ConcreteA.RawConst) (D : ConcreteA.RestConst) (raw : ConcreteA.RawFam C d m)
    (hbun : ConcreteA4.BundleR4 Qd hd C D raw 1)
    (hrows : ConcreteD4.RowsIface4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) 1)
    (hcont : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteA4.ContentA4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1)
    (hB : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteB4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1)
    (hC : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteC4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1)
    (hS : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ShortShared4 d hd Qd (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨CD, hA, hD⟩ := ConcreteA4.concreteAD4R_composed hDT hd C D raw 1 le_rfl hbun hrows hcont
  exact live_of_concrete41 hd Qd H_rest _ hA (hB CD hD) (hC CD hD) hD (hS CD hD)

end CritFPTAS.Comp2
