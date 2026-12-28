import CritFPTAS.ConcreteEU4N_stops_struct4
import CritFPTAS.ConcreteEU4N_euOk_of_sys4
import CritFPTAS.ConcreteEU4N_eu_finite_eta
import CritFPTAS.ConcreteEU4N_kl_lift_jointLaw2
import CritFPTAS.ConcreteEU4N_fcount_of_n5
import CritFPTAS.ConcreteEU4N_rhocount_of_n5
import CritFPTAS.ConcreteEU4N_n15_of_muC
import CritFPTAS.ConcreteEU4N_n9p_of_lvn9w
import CritFPTAS.ConcreteEU4N_n17_of_lvn17
import CritFPTAS.ConcreteEU4N_stops_nonvac
import CritFPTAS.ConcreteEU4Watch

/-!
# ConcreteD v4, F8 (`EUOkFam`): sorry-free final assembly (`ConcreteEU4Final`, 10/10 nodes proved)

Line `euok4` (owner decision: unowned input F8 `ConcreteC4.EUOkFam` goes to ConcreteD v4); design report
`reports/EUOK4-design.md`. Restates all 10 frozen node theorems of `ConcreteEU4Nodes.lean` (proved from
`ConcreteEU4N_*.lean`) and all 5 target theorems of `ConcreteEU4.lean` verbatim, with zero `sorry` and
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Never imports `ConcreteEU4Nodes` or
`ConcreteEU4` (they declare the same names). Also imports the review-round watchpoint lemmas
`ConcreteEU4Watch` (`eps_window`, `theta_lt`, `ca1_epsT_bound`, `euFam4_empty`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open CritFPTAS.ConcreteEU4

/-- **Node 1 (`stops_struct4`)** (`ConcreteEU4Nodes.lean:38`). -/
theorem stops_struct4 {d : ℕ} : StopsStruct4Stmt d := stops_struct4_proof

/-- **Node 2 (`euOk_of_sys4`)** (`ConcreteEU4Nodes.lean:42`). -/
theorem euOk_of_sys4 {d : ℕ} (hd : 2 ≤ d) : EUOkOfSys4Stmt d := euOk_of_sys4_proof hd

/-- **Node 3 (`eu_finite_eta`)** (`ConcreteEU4Nodes.lean:46`). -/
theorem eu_finite_eta {d : ℕ} : EUFiniteEtaStmt d := eu_finite_eta_proof

/-- **Node 4 (`kl_lift_jointLaw2`)** (`ConcreteEU4Nodes.lean:50`). -/
theorem kl_lift_jointLaw2 {d : ℕ} (hd : 2 ≤ d) : KLLiftJointLaw2Stmt d := kl_lift_jointLaw2_proof hd

/-- **Node 5 (`fcount_of_n5`)** (`ConcreteEU4Nodes.lean:54`). -/
theorem fcount_of_n5 {d : ℕ} (hd : 2 ≤ d) : FCountOfN5Stmt d := fcount_of_n5_proof hd

/-- **Node 6 (`rhocount_of_n5`)** (`ConcreteEU4Nodes.lean:58`). -/
theorem rhocount_of_n5 {d : ℕ} (hd : 2 ≤ d) : RhoCountOfN5Stmt d := rhocount_of_n5_proof hd

/-- **Node 7 (`n15_of_muC`)** (`ConcreteEU4Nodes.lean:62`). -/
theorem n15_of_muC {d : ℕ} : N15OfMuCStmt d := n15_of_muC_proof

/-- **Node 8 (`n9p_of_lvn9w`)** (`ConcreteEU4Nodes.lean:66`). -/
theorem n9p_of_lvn9w {d : ℕ} (hd : 2 ≤ d) : N9pOfLVN9WStmt d := n9p_of_lvn9w_proof hd

/-- **Node 9 (`n17_of_lvn17`)** (`ConcreteEU4Nodes.lean:71`). -/
theorem n17_of_lvn17 {d : ℕ} (hd : 2 ≤ d) : N17OfLVN17Stmt d := n17_of_lvn17_proof hd

/-- **Node 10 (`stops_nonvac`)** (`ConcreteEU4Nodes.lean:76`). -/
theorem stops_nonvac {d : ℕ} (hd : 2 ≤ d) : StopsNonVacStmt d := stops_nonvac_proof hd

end CritFPTAS.ConcreteEU4.N

namespace CritFPTAS.ConcreteEU4

open Finset Real
open CritFPTAS.SC.Phi
open CritFPTAS.AH
open CritFPTAS.ReadoutAsm (Par Instc)
open CritFPTAS.ReadoutAsm4 (Fam4 InstOK4)
open CritFPTAS.ConcreteD (StopsSrc StopsDat datOf sysOf SyOf StopsCst StopsMeas)
open CritFPTAS.ConcreteC4 (EUOkFam)
open CritFPTAS.ConcreteCA1 (Slot famCA1)

/-- **Target 1 (`euOkFam_of_stops4`, Layer 1 general `Fam4`)** (sorry-free). -/
theorem euOkFam_of_stops4 {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ)
    (hK : F.K2.Ok) (hSrc : F.Src.Ok d)
    (hℓ : ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → ∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a)
    (c : StopsCst) (hSide : c.Side d) (hThr : c.Thr d)
    (κU : ℝ) (hκ0 : 0 < κU) (hκ1 : κU ≤ κ₀Of d c hSide) (Cm Cp : ℕ)
    (hRate : SrcRateOK F.Src (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1))
    (src : StopsSrcF F) (hsrc : StopsSrcFam F tS c Cm Cp src) :
    EUOkFam F tS (euFam4 F c κU Cm Cp src) ∧
    U7M3Fam F tS c κU Cm Cp src
      (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1)
      (CM3Of d c hSide κU hκ0 hκ1) (CU7Of d c hSide κU hκ0 hκ1) ∧
    EUFiniteFam F c κU Cm Cp src := by
  have hd : 2 ≤ d := hSide.2.2.2.2.2.2.2.2.2.2.2.1
  have hZpc : SCTransport.IsPathCost d F.Src.Zfam := hSrc.1
  obtain ⟨_, _, _, hZat⟩ := hZpc
  have hU7 : U7M3Fam F tS c κU Cm Cp src
      (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1)
      (CM3Of d c hSide κU hκ0 hκ1) (CU7Of d c hSide κU hκ0 hκ1) := by
    intro p x hok w hw τ a
    have hst := (N.stops_struct4 c hSide hThr κU Cm Cp x.P x.t F.K2 hK (F.inst p x).X.toV2
      (hℓ p x hok) F.Src.Zfam (src p x) (hsrc p x hok)).1 w hw τ a
    have hprob : SCStops.IsProb (SCB26.jointLaw2 F.K2 x.P (F.inst p x).X.toV2 τ) :=
      (SCB26.N.jointLaw2_facts hd x.V F.K2 x.P (F.inst p x).X.toV2 τ).1
    have hZ0 : 0 ≤ Probe2A5.zWord x.P F.Src.Zfam w :=
      le_trans zero_le_one ((hZat x.V x.P.GS x.P.GS_degree_le).1 _)
    have hY0 : 0 ≤ Probe2A5.biasBare x.P w := Probe2A5.biasBare_nonneg x.P w
    exact u7m3Concl_of_bundle c hSide κU hκ0 hκ1 (SCB26.jointLaw2 F.K2 x.P (F.inst p x).X.toV2 τ)
      (SyF F c Cm Cp src p x w τ a) (Probe2A5.zWord x.P F.Src.Zfam w) (Probe2A5.biasBare x.P w)
      hprob hZ0 hY0 hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2
  have hEU : EUOkFam F tS (euFam4 F c κU Cm Cp src) := by
    intro p x hok τt _hτ
    have hmeas := (N.stops_struct4 c hSide hThr κU Cm Cp x.P x.t F.K2 hK (F.inst p x).X.toV2
      (hℓ p x hok) F.Src.Zfam (src p x) (hsrc p x hok)).2
    exact N.euOk_of_sys4 hd F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.Src hSrc.1
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).ι)
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Λ)
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).ι × SCLevels.Wd d)
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Ex)
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Pv)
      (fun w τ a => (src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a).Kw)
      (fun w τ a => SyF F c Cm Cp src p x w τ a)
      c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ'' c.Kw c.Cb c.δW
      (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1)
      (CM3Of d c hSide κU hκ0 hκ1) (CU7Of d c hSide κU hκ0 hκ1)
      hRate (fun w hw τ a => hU7 p x hok w hw τ a) hmeas
  have hFin : EUFiniteFam F c κU Cm Cp src := fun p x _ w a =>
    N.eu_finite_eta c κU Cm Cp x.P F.K2 (F.inst p x).X.toV2 F.Src.Zfam (src p x) w a
  exact ⟨hEU, hU7, hFin⟩

/-- **Target 2 (`euOkFam_famCA1_of_stops`, Layer 1 at `famCA1 hd S CD`, `tS = 1`)** (sorry-free). -/
theorem euOkFam_famCA1_of_stops {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (S : Slot d m)
    (CD : ConcreteD.CstD)
    (hSrc : S.D.Src.Ok d)
    (c : StopsCst) (hSide : c.Side d) (hThr : c.Thr d)
    (κU : ℝ) (hκ0 : 0 < κU) (hκ1 : κU ≤ κ₀Of d c hSide) (Cm Cp : ℕ)
    (hRate : SrcRateOK S.D.Src (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1))
    (src : StopsSrcSlot hd S) (hslot : StopsSrcSlotOK hd S c Cm Cp src) :
    EUOkFam (famCA1 (Qd := Qd) hd S CD) 1 (euFamCA1 (Qd := Qd) hd S CD c κU Cm Cp src) ∧
    U7M3Fam (famCA1 (Qd := Qd) hd S CD) 1 c κU Cm Cp src
      (cUOf d c hSide κU hκ0 hκ1) (CUOf d c hSide κU hκ0 hκ1)
      (CM3Of d c hSide κU hκ0 hκ1) (CU7Of d c hSide κU hκ0 hκ1) ∧
    EUFiniteFam (famCA1 (Qd := Qd) hd S CD) c κU Cm Cp src :=
  euOkFam_of_stops4 (famCA1 (Qd := Qd) hd S CD) 1 S.C.K2N_ok hSrc
    (fun p x _ => ConcreteA.nfX_ell (S.raw p x).X)
    c hSide hThr κU hκ0 hκ1 Cm Cp hRate src
    (stopsSrcFam_famCA1_of_slot (Qd := Qd) hd S CD c Cm Cp src hslot)

/-- **Target 3 (`euOkFam_of_levels4`, Layer 2 general `Fam4`, constants before family)** (sorry-free). -/
theorem euOkFam_of_levels4 {d : ℕ} (hd : 2 ≤ d)
    (hN5 : SCLevels.LVN5Stmt d) (hN9w : SCLevels.LVN9WStmt d) (hN17 : SCLevels.LVN17Stmt d)
    (c : StopsCst) (hSide : c.Side d) (hThr : c.Thr d) (Cm Cp : ℕ) (rc : StopsRowCst) (ε₉ : ℝ)
    (hCst : StopsLevelsCstOK d c Cm Cp rc ε₉) :
    ∃ (Zlv : SCTransport.PathFam), SCTransport.IsPathCost d Zlv ∧ ZDom d Zlv ∧
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
        ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 < CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
          ∀ {m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (tS : ℕ),
            F.K2.Ok → F.Src.Ok d →
            (∀ (p : Par) (x : Instc d), InstOK4 F tS p x → ∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a) →
            ZLe d Zlv F.Src.Zfam → SrcRateOK F.Src cU CU →
            ∀ (src : StopsSrcF F), StopsLevelsFam F tS c Cm Cp rc src →
              EUOkFam F tS (euFam4 F c κU Cm Cp src) ∧
              U7M3Fam F tS c κU Cm Cp src cU CU CM3 CU7 ∧
              EUFiniteFam F c κU Cm Cp src := by
  obtain ⟨hA0_4, hCB_lt, hCm3, hCp3, hZ3pc, hC3nn, hC15r, hκr, hκ'pos, hκ'lt, hε9pos, hε9le,
    hbp, hbCm, hbCp, hc1le, hc2le⟩ := hCst
  have hC15nn : 0 ≤ c.C15 := hSide.2.2.2.2.2.2.2.2.2.2.1
  have hM1 : 1 ≤ c.M1 := hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCJ : 0 ≤ c.CJ := hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε'pos : 0 < c.ε' := lt_of_lt_of_le
    hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C5, hC5, hFC⟩ := N.fcount_of_n5 hd hN5 rc.m0 Cp (by omega)
  obtain ⟨Crho, hCrho, hRC⟩ := N.rhocount_of_n5 hd hN5 rc.m0 Cm Cp (by omega) (by omega)
  obtain ⟨C9, hC9, hN9p⟩ := N.n9p_of_lvn9w hd hN9w (N.kl_lift_jointLaw2 hd)
    rc.K rc.Cadm c.A0 c.CB rc.m0 Cm c.M1 c.CJ ε₉ hA0_4 hCB_lt (by omega) hM1 hCJ hε9pos hε9le
  obtain ⟨Zlv, hZlv_pc, hZlv_dom, hN17_inst⟩ := N.n17_of_lvn17 hd hN17
    rc.K rc.Cadm c.A0 c.CB c.c0 Cm Cp rc.K₂ rc.C₂ rc.m0 rc.Z₃ rc.C₃ rc.C15r rc.κr
    hA0_4 hCm3 hCp3 hZ3pc hC3nn hC15r hκr
  obtain ⟨c17, C17, hc17, hC17, hN17_at⟩ := hN17_inst c.ε' c.κ' hε'pos hκ'pos hκ'lt
  let c' : StopsCst := withLevelsCst c C5 Crho C9 c17 C17
  have hSide' : c'.Side d := withLevelsCst_side hSide hC5 hCrho hC9 hc17 hC17
  have hThr' : c'.Thr d := withLevelsCst_thr hThr C5 Crho C9 c17 C17
  refine ⟨Zlv, hZlv_pc, hZlv_dom, κ₀Of d c' hSide', κ₀Of_pos d c' hSide', fun κU hκ0 hκ1 => ?_⟩
  refine ⟨cUOf d c' hSide' κU hκ0 hκ1, CUOf d c' hSide' κU hκ0 hκ1,
    CM3Of d c' hSide' κU hκ0 hκ1, CU7Of d c' hSide' κU hκ0 hκ1,
    cUOf_pos d c' hSide' κU hκ0 hκ1, CUOf_pos d c' hSide' κU hκ0 hκ1,
    CM3Of_nonneg d c' hSide' κU hκ0 hκ1, CU7Of_nonneg d c' hSide' κU hκ0 hκ1, ?_⟩
  intro m Qd F tS hK hSrc hℓ hZle hRate src hLev
  have hZdom : ZDom d F.Src.Zfam := zDom_of_le hZlv_dom hZle
  have hsrc' : StopsSrcFam F tS c' Cm Cp src := by
    intro p x hok w hw τ a
    obtain ⟨hProj, hShort, hWin, hGeom, hEllS, hRows17, hN15Mu⟩ := hLev p x hok w hw τ a
    obtain ⟨hRowOK, hYnil, hMult, hJIn, hSpanGe⟩ := hGeom
    set s := src p x w (datOf x.P F.K2 (F.inst p x).X.toV2 τ) a
    have hN15 := N.n15_of_muC (N.kl_lift_jointLaw2 hd) c Cm Cp rc F.Src.Zfam hC15nn hZdom x.P w hw
      F.K2 (F.inst p x).X.toV2 τ s ⟨hRowOK, hYnil, hMult, hJIn, hSpanGe⟩ hEllS hN15Mu
    refine ⟨hProj, hShort, hWin, ?_, hN15.1, ?_, ?_, hN15.2, ?_⟩
    · intro k
      exact hFC x.P w hw Cm c.M c.Nst s (univ.filter fun i => s.win i = k) F.Src.Zfam c.bp
        hZdom hbp (fun i _ => (hRowOK i).pos_le) (fun q => hMult k q)
    · intro k
      exact hRC x.P w hw c.M c.Nst s (univ.filter fun i => s.win i = k) F.Src.Zfam c.b
        hZdom hbCm hbCp (fun i _ => (hRowOK i).pos_le) (fun q => hMult k q)
    · intro k
      exact hN9p x.P w hw F.K2 (F.inst p x).X.toV2 τ c.M c.Nst Cp s
        (univ.filter fun i => s.win i = k) c.c1 c.c2 hc1le hc2le
        (fun i _ => hRowOK i) (fun q => hMult k q) (fun i _ => hJIn i) hProj.2.2
    · exact hN17_at x.P w hw F.K2 (F.inst p x).X.toV2 τ c.M c.Nst s F.Src.Zfam hZle
        hRowOK hYnil hMult hSpanGe hEllS.2 hWin.2.2 hRows17
  exact euOkFam_of_stops4 F tS hK hSrc hℓ c' hSide' hThr' κU hκ0 hκ1 Cm Cp hRate src hsrc'

/-- **Target 4 (`euOkFam_famCA1`, Layer 2 at `famCA1 hd S CD`, `tS = 1`, constants before slot)** (sorry-free). -/
theorem euOkFam_famCA1 {d : ℕ} (hd : 2 ≤ d)
    (hN5 : SCLevels.LVN5Stmt d) (hN9w : SCLevels.LVN9WStmt d) (hN17 : SCLevels.LVN17Stmt d)
    (c : StopsCst) (hSide : c.Side d) (hThr : c.Thr d) (Cm Cp : ℕ) (rc : StopsRowCst) (ε₉ : ℝ)
    (hCst : StopsLevelsCstOK d c Cm Cp rc ε₉) :
    ∃ (Zlv : SCTransport.PathFam), SCTransport.IsPathCost d Zlv ∧ ZDom d Zlv ∧
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
        ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 < CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
          ∀ {m : ℕ} {Qd : Quadrature d m} (S : Slot d m) (CD : ConcreteD.CstD)
            (src : StopsSrcSlot hd S),
            S.D.Src.Ok d → ZLe d Zlv S.D.Src.Zfam → SrcRateOK S.D.Src cU CU →
            StopsLevelsSlotOK hd S c Cm Cp rc src →
              EUOkFam (famCA1 (Qd := Qd) hd S CD) 1 (euFamCA1 (Qd := Qd) hd S CD c κU Cm Cp src) ∧
              U7M3Fam (famCA1 (Qd := Qd) hd S CD) 1 c κU Cm Cp src cU CU CM3 CU7 ∧
              EUFiniteFam (famCA1 (Qd := Qd) hd S CD) c κU Cm Cp src := by
  obtain ⟨Zlv, hZpc, hZdom, κ₀, hκ₀, hmain⟩ :=
    euOkFam_of_levels4 hd hN5 hN9w hN17 c hSide hThr Cm Cp rc ε₉ hCst
  refine ⟨Zlv, hZpc, hZdom, κ₀, hκ₀, fun κU hκ0 hκ1 => ?_⟩
  obtain ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, hfam⟩ := hmain κU hκ0 hκ1
  refine ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, ?_⟩
  intro m Qd S CD src hSrc hZle hRate hslot
  exact hfam (famCA1 (Qd := Qd) hd S CD) 1 S.C.K2N_ok hSrc
    (fun p x _ => ConcreteA.nfX_ell (S.raw p x).X) hZle hRate src
    (stopsLevelsFam_famCA1_of_slot (Qd := Qd) hd S CD c Cm Cp rc src hslot)

/-- **Target 5 (`stops_nonvac_target`)** (sorry-free; constants non-degenerate, slot properties checked on the
EMPTY source only). -/
theorem stops_nonvac_target {d : ℕ} (hd : 2 ≤ d) : StopsNonVacStmt d :=
  N.stops_nonvac hd

end CritFPTAS.ConcreteEU4
