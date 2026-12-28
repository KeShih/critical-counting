import CritFPTAS.ConcreteA4Defs
import CritFPTAS.ConcreteAN_nconst
import CritFPTAS.ConcreteAN_nvalsBdd
import CritFPTAS.ConcreteAN_nvalsMeas4
import CritFPTAS.ConcreteAN_ncpolyDeg
import CritFPTAS.ConcreteA4N_ninitOK4
import CritFPTAS.ConcreteA4N_nunivLocal4
import CritFPTAS.ConcreteA4N_nspatialLoc4
import CritFPTAS.ConcreteA4N_ndegLocW4
import CritFPTAS.ConcreteA4N_nimpStatic4
import CritFPTAS.ConcreteA4N_nvalsHol4
import CritFPTAS.ConcreteA4N_nrecHom4
import CritFPTAS.ConcreteA4N_nphi4Deg
import CritFPTAS.ConcreteA4N_nintAll4
import CritFPTAS.ConcreteA4N_nsplitUniv4
import CritFPTAS.ConcreteA4N_nz3Val
import CritFPTAS.ConcreteA4N_nfieldFore4
import CritFPTAS.ConcreteA4N_nfieldEnvBd4
import CritFPTAS.ConcreteA4N_nfieldBslBd4

/-!
# ConcreteA PHI-INST v4: the targets (`ConcreteA4`; sorry-free)

Design log `reports/CONCRETEA4-design.md`.  The targets are stated for the concrete family
`famOf4 hd C D raw rest : ReadoutAsm4.Fam4 d Qd` (`ConcreteA4Defs.lean` §4), the v4 normal form of **every** raw
A-datum.  Every node of `ConcreteA4Nodes.lean` is proved (`ConcreteA4N_*.lean`); the four v3 nodes `NConst`,
`NValsBdd`, `NValsMeas4`, `NCpolyDeg` carry over unchanged and their v3 proof files are used verbatim.  So this
module imports node **proofs** only and is sorry-free.

## Targets
* `concreteA4_nf` — READOUT-ASM v4's owner Prop `ReadoutAsm4.ConcreteA4 (famOf4 …) tS` for every `tS`, from the
  content rows `BundleA4`, `ContentA4` and the coupling `TubeA4`.  The delivered composition is at `tS = 1`
  (variant Z1, with ConcreteD's `ConcreteD4R`; `ConcreteA4ToD.concreteA4_composed`).  **Not** at `tS = 0`:
  there its premises are inconsistent with ConcreteD (`ConcreteD4.N.not_concreteA4_and_D4`; review round P1).
* `tubeA4_of_concreteD4` — `TubeA4` from `ReadoutAsm4.ConcreteD4` (kept for reference only: that Prop is refuted by
  ConcreteD; the live bridge is `ConcreteA4ToD.tubeA4_of_concreteD4R`).
* `techOK4_nf` — K-ID v4's `TechOK4` (part of `KIDHyps4`, ConcreteB) at the normal form for `t ≥ 1`, from the
  (Z12) row.
* `univLocal4_nf`, `spatialLoc4_nf`, `initOK4_nf`, `degLocW4_nf`, `z3_nf` — the generator rows for other
  consumers (RD4 v4 `TgtPDLaws`/`TgtNames`, SC-B25 v4 `PredXLink4`, `provGen_provOK`, D6 v4's `DegLocW4`, K-ID v4's
  `KID4T0Conv` at `t = 0`; `z3_nf` and the `t = 0` branches are Z3-only, unread under Z1).
* `aFactsNF4_nf` — the node-closed clauses `AFactsNF4` (renamed from `AFactsAt4`; not ConcreteD's A-input, which
  is `ConcreteA4ToD.aFacts4_nf`).

## Remaining named hypotheses
`BundleA4` (from the raw form `BundleR4`, `bundleA4_of_bundleR4`), `ContentA4` (INTERFACE-PENDING, owner CA-1),
`TubeA4` (coupling with ConcreteD), and, for `techOK4_nf`, the (Z12) row (owner CA-1).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteA4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open CritFPTAS.ConcreteA (RawConst nfX nfX_ell nfVl RawObj RawFam RestConst nconst_proof nvalsBdd_proof
  nvalsMeas4_proof ncpolyDeg_proof)

section Targets

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **`TubeA4` from `ReadoutAsm4.ConcreteD4`** (`ReadoutAsm4Defs.lean:369`: `tube rvFix ⊆ R7.dom ⊆ ball 0 rHol`).
Reference only: ConcreteD refutes that Prop (R-T0, R-Q0); use `ConcreteA4ToD.tubeA4_of_concreteD4R`. -/
theorem tubeA4_of_concreteD4 {F : Fam4 d Qd} {tS : ℕ} (h : ReadoutAsm4.ConcreteD4 F tS) : TubeA4 F tS := by
  intro p x hok
  obtain ⟨-, -, -, -, -, hI⟩ := h
  obtain ⟨-, hdomT, hdomB, -⟩ := hI p x hok
  exact hdomT.trans hdomB

/-- **No-stronger check** (LOCAL_WORKFLOW §2): the two content hypotheses of `concreteA4_nf` are implied by its
conclusion, for **every** family (they are verbatim sub-conjunctions of `ConcreteA4`). -/
theorem contentRows_of_concreteA4 {F : Fam4 d Qd} {tS : ℕ} (h : ReadoutAsm4.ConcreteA4 F tS) :
    BundleA4 F tS ∧ ContentA4 F tS := by
  obtain ⟨-, -, -, -, h⟩ := h
  refine ⟨fun p x hok => ?_, fun p x hok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, -, -, -, -, h15, -, h17, -⟩ := h p x hok
    exact ⟨h8, h9, h10, h15, h17⟩
  · exact (h p x hok).2.2.2.2.2.2.2.2.2.2.1

/-- **TARGET `concreteA4_nf`** (`ReadoutAsm4.ConcreteA4`, binder `hA` of `Comp2.live_of_concrete4`): the owner
Prop of PHI-INST v4 holds for the concrete family at the v4 normal form of every raw datum, given the content rows
and the tube coupling with ConcreteD. -/
theorem concreteA4_nf (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m)
    (rest : RestFam4 C hd raw) (tS : ℕ) (htube : TubeA4 (famOf4 (Qd := Qd) hd C D raw rest) tS)
    (hbun : BundleA4 (famOf4 (Qd := Qd) hd C D raw rest) tS) (hcont : ContentA4 (famOf4 (Qd := Qd) hd C D raw rest) tS) :
    ReadoutAsm4.ConcreteA4 (famOf4 (Qd := Qd) hd C D raw rest) tS := by
  obtain ⟨hW, hB, -, hε⟩ := nconst_proof C
  refine ⟨C.K2N_ok, hW, hB, fun ε hε' => hε ε hε', fun p x hok => ?_⟩
  obtain ⟨hSplit, hFac, hPC, hZ12, hCert⟩ := hbun p x hok
  have hRep := hcont p x hok
  have htb := htube p x hok
  have hK : (withHc C.K2N (cutL p.CH x.n x.s)).Ok := (withHc_ok C.K2N _).mpr C.K2N_ok
  obtain ⟨M, hVH⟩ := nvalsHol4_proof C C.K2N.M20 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (raw p x).X
    (RawObj4.Gn4 (hd0Of hd) C (raw p x)) (vlZ3 (raw p x).Vl)
  have hVB := nvalsBdd_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl)
  have hVM := nvalsMeas4_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl)
  refine ⟨nfX_ell (raw p x).X, le_rfl, nunivLocal4_proof C.K2N (hd0Of hd) (raw p x).Gn _ x.t,
    nimpStatic4_proof C C.K2N.M20 _ x.P (raw p x).X _ (vlZ3 (raw p x).Vl), ⟨M, hVH⟩, hVB, hVM, hSplit, hFac,
    hPC, hRep, nrecHom4_proof x.P x.t _ _ _ _, ?_, ?_, hZ12, ?_, hCert,
    ninitOK4_proof C.K2N (hd0Of hd) x.t (raw p x).Gn, ?_, ?_, ?_, ?_⟩
  · intro q v hv
    exact nphi4Deg_proof _ hK hd x.P (nfX (raw p x).X) (nfX_ell (raw p x).X) _ _ C.rHolN M hVH hVB hVM _ _
      (le_max_left _ _) (le_max_right _ _) q v (htb hv)
  · intro w ρ _
    exact ncpolyDeg_proof x.P Qd p.R _ w ρ (le_max_right _ _)
  · intro w ρ' u z v
    exact nintAll4_proof C C.K2N.M20 C.K2N C.K2N_ok hd x.P (raw p x).X _ (vlZ3 (raw p x).Vl)
      (SCB25.piBare x.P) w ρ' u z v
  · exact nfieldFore4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · exact nfieldEnvBd4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · exact nfieldBslBd4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · intro ht hd0
    refine ⟨?_, ?_, le_max_left _ _⟩
    · show univ4 _ (nfGn4 (hd0Of hd) C.K2N x.t (raw p x).Gn) 0 = _
      rw [nfGn4_of_eq_zero _ _ ht]
      exact z3Gen_GnRun (one_le_g_of_ok hK)
    · show Z3Val (mkIn4Pi _ x.P (nfX (raw p x).X) _ (nfVl C C.K2N.M20 (raw p x).X (vlZ3 (raw p x).Vl))
        (SCB25.piBare x.P)) hd0
      rw [vlZ3_of_eq_zero ht]
      exact nz3Val_proof C C.K2N.M20 _ hd0 x.P (raw p x).X _ (SCB25.piBare x.P)

/-- **TARGET `aFactsNF4_nf`** (renamed from `aFactsAt4_nf`, review round P4): at the concrete family the
node-closed clauses `AFactsNF4` hold at **every** parameter and call, with no instance clause and no content row.
ConcreteD v4's A-input is `ConcreteA4ToD.aFacts4_nf`. -/
theorem aFactsNF4_nf (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m)
    (rest : RestFam4 C hd raw) (p : Par) (x : Instc d) :
    AFactsNF4 (famOf4 (Qd := Qd) hd C D raw rest) p x := by
  have hK : (withHc C.K2N (cutL p.CH x.n x.s)).Ok := (withHc_ok C.K2N _).mpr C.K2N_ok
  obtain ⟨M, hVH⟩ := nvalsHol4_proof C C.K2N.M20 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (raw p x).X
    (RawObj4.Gn4 (hd0Of hd) C (raw p x)) (vlZ3 (raw p x).Vl)
  refine ⟨nfX_ell (raw p x).X, le_rfl, nunivLocal4_proof C.K2N (hd0Of hd) (raw p x).Gn _ x.t,
    nimpStatic4_proof C C.K2N.M20 _ x.P (raw p x).X _ (vlZ3 (raw p x).Vl), ⟨M, hVH⟩,
    nvalsBdd_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl),
    nvalsMeas4_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl), nrecHom4_proof x.P x.t _ _ _ _,
    fun w ρ _ => ncpolyDeg_proof x.P Qd p.R _ w ρ (le_max_right _ _),
    fun w ρ' u z v => nintAll4_proof C C.K2N.M20 C.K2N C.K2N_ok hd x.P (raw p x).X _ (vlZ3 (raw p x).Vl)
      (SCB25.piBare x.P) w ρ' u z v,
    ninitOK4_proof C.K2N (hd0Of hd) x.t (raw p x).Gn, ?_, ?_, ?_, fun ht hd0 => ?_⟩
  · exact nfieldFore4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · exact nfieldEnvBd4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · exact nfieldBslBd4_proof C C.K2N.M20 x.P Qd x.t _ _ _ _ _ _ _ (raw p x).X _ (vlZ3 (raw p x).Vl)
      (hprob := RawObj4.probN4 C hd x.P (raw p x)) _ _ _ _ _ _
  · refine ⟨?_, ?_, le_max_left _ _⟩
    · show univ4 _ (nfGn4 (hd0Of hd) C.K2N x.t (raw p x).Gn) 0 = _
      rw [nfGn4_of_eq_zero _ _ ht]
      exact z3Gen_GnRun (one_le_g_of_ok hK)
    · show Z3Val (mkIn4Pi _ x.P (nfX (raw p x).X) _ (nfVl C C.K2N.M20 (raw p x).X (vlZ3 (raw p x).Vl))
        (SCB25.piBare x.P)) hd0
      rw [vlZ3_of_eq_zero ht]
      exact nz3Val_proof C C.K2N.M20 _ hd0 x.P (raw p x).X _ (SCB25.piBare x.P)

end Targets

section Other

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- **TARGET `techOK4_nf`** (`KID4Defs.lean:215`, the `TechOK4` conjunct of `KIDHyps4` in `ConcreteB4`, which
asks it at `t ≥ 1` only): at the normal form, K-ID v4's technical pinning reduces to the (Z12) row. -/
theorem techOK4_nf (hd : 2 ≤ d) (C : RawConst) (H : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (w : Word d t) (ρ : Fin t → Fin m) (ht : t ≠ 0)
    (hZ : SC.KID.Z12CodeAtBare4 (withHc C.K2N H) P (nfX X).toV2
      ((nfVl C C.K2N.M20 X (vlZ3 Vl)).toVals2 P.G) (w, ρ)
      (univ4 (withHc C.K2N H) (nfGn4 (hd0Of hd) C.K2N t Gn) t)) :
    SC.KID.TechOK4 (withHc C.K2N H) P (nfX X) (nfGn4 (hd0Of hd) C.K2N t Gn) (nfVl C C.K2N.M20 X (vlZ3 Vl))
      Pi w ρ := by
  refine ⟨hZ, fun η => ?_, fun u => nintAll4_proof C C.K2N.M20 (withHc C.K2N H)
    ((withHc_ok C.K2N H).mpr C.K2N_ok) hd P X _ (vlZ3 Vl) Pi w ρ u 1 1⟩
  rw [nfGn4_pos (hd0Of hd) C.K2N ht]
  exact nsplitUniv4_proof C.K2N C C.K2N.M20 H P X Gn (vlZ3 Vl) Pi w ρ η

/-- **TARGET `univLocal4_nf`** (row [A3]; binder of RD4 v4's `TgtPDLaws`, `TgtNames`). -/
theorem univLocal4_nf (hd : 2 ≤ d) (C : RawConst) (Gn : UnivGen d) (H t' : ℕ) :
    RD4V4.UnivLocal (withHc C.K2N H) (nfGn4 (hd0Of hd) C.K2N t' Gn) t' :=
  nunivLocal4_proof C.K2N (hd0Of hd) Gn H t'

/-- **TARGET `spatialLoc4_nf`** (clause of SC-B25 v4's `CopyB30.PredXLink4` inside `KBDValsAt4`, ConcreteC). -/
theorem spatialLoc4_nf (hd : 2 ≤ d) (C : RawConst) (Gn : UnivGen d) (t' : ℕ) :
    SCB25.SpatialLoc4 C.K2N (nfGn4 (hd0Of hd) C.K2N t' Gn) t' :=
  nspatialLoc4_proof C.K2N (hd0Of hd) Gn t'

/-- **TARGET `initOK4_nf`** (row [A18]; binder `horig` of `provGen_provOK`, `SCPhi2Place.lean:476`). -/
theorem initOK4_nf (hd : 2 ≤ d) (C : RawConst) (t' : ℕ) (Gn : UnivGen d) :
    ∀ src ∈ (nfGn4 (hd0Of hd) C.K2N t' Gn).orig, InitOK C.K2N.g C.K2N.c1WL src :=
  ninitOK4_proof C.K2N (hd0Of hd) t' Gn

/-- **TARGET `degLocW4_nf`** (D6 v4's generator obligation `DegLocW4`, owner ConcreteA). -/
theorem degLocW4_nf (hd : 2 ≤ d) (C : RawConst) (Gn : UnivGen d) (t' : ℕ) :
    DegLocW4 C.K2N (nfGn4 (hd0Of hd) C.K2N t' Gn) t' :=
  ndegLocW4_proof C.K2N (hd0Of hd) Gn t'

/-- **TARGET `z3_nf`** (D6 v4's FIX-4 obligations `Z3Gen`, `Z3Val`, owner ConcreteA; with `Π ≡ {0}` and
`1 ≤ degZ` this is K-ID v4's `KID4T0Conv`): at `t = 0` the normal form meets both.  Z3-only: unread under the
delivered variant Z1. -/
theorem z3_nf (hd : 2 ≤ d) (C : RawConst) (H : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (ht : t = 0) :
    Z3Gen (withHc C.K2N H) (nfGn4 (hd0Of hd) C.K2N t Gn) (hd0Of hd) ∧
      Z3Val (mkIn4Pi (withHc C.K2N H) P (nfX X) (nfGn4 (hd0Of hd) C.K2N t Gn)
        (nfVl C C.K2N.M20 X (vlZ3 Vl)) Pi) (hd0Of hd) := by
  refine ⟨?_, ?_⟩
  · show univ4 _ (nfGn4 (hd0Of hd) C.K2N t Gn) 0 = _
    rw [nfGn4_of_eq_zero _ _ ht]
    exact z3Gen_GnRun (one_le_g_of_ok ((withHc_ok C.K2N H).mpr C.K2N_ok))
  · rw [vlZ3_of_eq_zero ht]
    exact nz3Val_proof C C.K2N.M20 _ (hd0Of hd) P X _ Pi

end Other

end CritFPTAS.ConcreteA4
