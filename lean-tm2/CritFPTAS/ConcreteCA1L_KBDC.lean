import CritFPTAS.ConcreteCA1L_K
import CritFPTAS.ConcreteC4Defs
import CritFPTAS.ConcreteA4ToD
import CritFPTAS.SCB26Defs
import CritFPTAS.SCLevelsBasic
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal
import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteEU4N_stops_nonvac

/-!
# CA-1 node KBDC: the K-BD source constants, the stage-1 constants, the radii and `DTrueAt`

Node KBDC of `reports/CA1-DEFS-plan.md` (§0.1 "`DTrueAt`", §2 N8). Built on node K (`ConcreteCA1L_K.lean`).

**Isolated piece (spec gap, reported).** `Zfam` takes the spec value `SCB26.zN5Fam d` (`zN5Fam_isPathCost`).
The (U7) pair `(cU, CU)` is the SC-STOPS export `ConcreteEU4.cUOf/CUOf` (`ConcreteEU4Defs.lean:105, 110`, a
`Classical.choose` of root `SCStops.u7m3`) at a stops package `c : ConcreteD.StopsCst`. That package (41 constants,
several of them outputs of SC-LEVELS proofs) is defined by no CA-1 node, and the source gives no closed form ((U7),
`proof/stops.md:94`). So the only open input is `StopsLink d` (package, side conditions, rate `κU ∈ (0, κ₀]`):
`SrcTrueS d εT S`, `DTrueAtS d εT S` are the true objects at `S`, with `SrcRateOK` and `ZDom` by equality
(`srcTrueS_rate`, `srcTrueS_zDom`), fitting `ConcreteEU4.euOkFam_famCA1_of_stops` (Layer 1). `StopsLink d` is
inhabited (`stopsLink_nonempty`). The earlier general forms `SrcTrueOf`, `DTrueAtOf` (any `SrcLink`) are kept.
The Layer-2 route `euOkFam_famCA1` would additionally need `ZLe Zlv (zN5Fam d)` for LV-N17's existential `Zlv`.

**Provisional constants (rule (R-c), all consumers monotone).** `B0, cW, Ddeg, Cmk, Nt, Cext` and the envelope
constants of `kTrue` enter `KBDSrcAt4` only as upper bounds; `κt` only as a decay rate (smaller is weaker) with
`εt < κt`; the radii and `ρmax` only as the size of the ball (smaller is weaker); `R₀, rb₀, bexp₀` only as
thresholds of `InstOKR` (`instOKR_mono_thr`). ConcreteC stage 2 (S2-RAD, S2-ENV) may raise them.
-/

noncomputable section

namespace CritFPTAS.ConcreteCA1.L

open CritFPTAS.ConcreteA (RestConst)
open CritFPTAS.SCB25 (KBDSrc KBDTol)
open CritFPTAS.ConcreteB (SrcConst)

/-! ## The isolated coupling record -/

/-- The SC-STOPS/SC-LEVELS-coupled part of `KBDSrc`: `Zfam ≥` LV-N17's cost and the (U7) export `(cU, CU)` (`ConcreteEU4Defs.lean:162`). -/
structure SrcLink where
  Zfam : SCTransport.PathFam
  cU : ℝ
  CU : ℝ

/-- The part of `KBDSrc.Ok` that reads the link (`SCB25KDefs.lean:404`). -/
def SrcLink.Ok (d : ℕ) (L : SrcLink) : Prop :=
  SCTransport.IsPathCost d L.Zfam ∧ 0 < L.cU ∧ 0 < L.CU

/-- The (N5) path cost `zN5Fam` (`SCB26Defs.lean:78`) is a (Q1) path cost, as `SCLevelsN_n17_glue.lean:483`. -/
theorem zN5Fam_isPathCost {d : ℕ} (hd : 2 ≤ d) : SCTransport.IsPathCost d (SCB26.zN5Fam d) := by
  obtain ⟨Ch, hCh, hP4⟩ := SCCutsPre.p4_charge hd
  have hV := SCTransport.pc_V0 hd Ch (fun V _ _ G _ => SCCutsPre.cutCharge G d)
    (fun V _ _ G _ hdeg => (hP4 V G hdeg).1) (fun V _ _ G _ hdeg => (hP4 V G hdeg).2.1)
  refine SCTransport.isPathCost_mono_live (fun V _ _ G _ hdeg P => ?_) (fun V _ _ G _ hdeg P _ => ?_)
    (SCTransport.isPathCost_add (SCPathCount.n1a hd) hV)
  · exact SCLevels.zN5_ge_one G hd hdeg P
  · have h0 : ∀ x, 0 ≤ SCCutsPre.V0c G d x := fun x => SCLevels.V0c_nonneg G hd hdeg x
    have hsub : ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x ≤
        ∑ x ∈ SCTransport.setA G P, SCCutsPre.V0c G d x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => h0 x)
    change SCPathCount.pcN1a d V G P + ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x ≤
      SCPathCount.pcN1a d V G P + (1 + ∑ x ∈ SCTransport.setA G P, SCCutsPre.V0c G d x)
    linarith

/-! ## The K-BD source constants -/

/-- (B26) length constant `C₀ = c1WL + 2g + 4` (PARAMS-SC row 52; `proof/combination.md:23`). -/
def C0T (d : ℕ) (εT : ℝ) : ℝ := ((K2TrueAt d εT).c1WL : ℝ) + 2 * (gT d εT : ℝ) + 4

/-- (W9) witness radius per degree `c_W = c1WL + 2g + 4` (row 52: one length constant per piece; `proof/words.md:136`). -/
def cWT (d : ℕ) (εT : ℝ) : ℕ := (K2TrueAt d εT).c1WL + 2 * gT d εT + 4

/-- (W9) decoration base: `1 +` the local record prices `2^d, C_U, C_tag, 4d` of `CTrueAt` (`Probe2A6A4R18.lean:363`), provisional. -/
def B0T (d : ℕ) (εT : ℝ) : ℝ :=
  1 + 2 ^ d + SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT) + CtagT d εT + 4 * (d : ℝ)

/-- (B30) per-variable degree bound `D_deg = C_aux` (auxiliary degrees, `proof/packets.md:27`), provisional. -/
def DdegT (d : ℕ) (εT : ℝ) : ℕ := CauxT d εT

/-- (B21) error-marker scale constant `C_mk = C₀` (`proof/combination.md:50`), provisional. -/
def CmkT (d : ℕ) (εT : ℝ) : ℝ := C0T d εT

/-- (H60) receiver decay `κ = γ log d`, the (G1) rate `d^{-γ r}` per incoming tree (`proof/ties.md:58–60`). -/
def kappaTT (d : ℕ) : ℝ := gammaT * Real.log d

/-- (H60) shape-count rate `ε = κ/2 < κ` (`proof/ties.md:60`: "`exp(ηh)` at arbitrarily small `η`"). -/
def epsTT (d : ℕ) : ℝ := kappaTT d / 2

/-- (H60) shape-count base `N = (K_W/ε^5)^2`, the (W3) count at rate `ε` (`SCWordsFinal.lean:515`; `kσ ≥ 1`). -/
def NtT (d : ℕ) (εT : ℝ) : ℝ := (KWT d εT / (min (epsTT d) 1) ^ 5) ^ 2

/-- (H60) external sites per permanent position `C_ext = d + 2` (closed neighborhood, `proof/ties.md:58`). -/
def CextT (d : ℕ) : ℝ := (d : ℝ) + 2

/-- **The isolated-link form of `SrcTrue`**: the K-BD source constants (`SCB25KDefs.lean:389`; plan §2 N8). -/
def SrcTrueOf (d : ℕ) (εT : ℝ) (L : SrcLink) : KBDSrc where
  Zfam := L.Zfam
  cU := L.cU
  CU := L.CU
  C₀ := C0T d εT
  B0 := B0T d εT
  cW := cWT d εT
  Ddeg := DdegT d εT
  Cmk := CmkT d εT
  Nt := NtT d εT
  κt := kappaTT d
  εt := epsTT d
  Cext := CextT d

/-! ## The stage-1 constants and the radii -/

/-- (B27) reference activity `ρ₀ = 1/(2(1+N))`, below the shape-count base (`proof/combination.md:58`), provisional. -/
def rho0T (d : ℕ) (εT : ℝ) : ℝ := 1 / (2 * (1 + NtT d εT))

/-- (M4) rate `ε = min(η/2, 1)` below the (B30) rate (`proof/ties.md:66–70`; PARAMS-SC row 60). -/
def epsM4T (τ : KBDTol) : ℝ := min (τ.η / 2) 1

/-- **The stage-1 constants** at tolerance `τ` (`ConcreteBDefs.lean:86`; PARAMS-SC rows 57, 60; `proof/combination.md:58`). -/
def kTrue (d : ℕ) (εT : ℝ) (τ : KBDTol) : SrcConst where
  ρ₀ := rho0T d εT
  Ccyc := 2
  Cscal := 2
  CUs := SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT)
  ηE := τ.η / 2
  Cenl := 2
  εM4 := epsM4T τ
  CεM4 := KWT d εT / epsM4T τ ^ 5
  CmM4 := (K2TrueAt d εT).c1WL
  ρmax := min τ.ρ (rho0T d εT)

/-- **The radii of the activity ball** `(ρ_u, ν, r_v) = (ρa, ρa, ρa)` ("finally the radius `ρ` small", `proof/combination.md:101`). -/
def rTrue (_d : ℕ) (_εT : ℝ) (_τ : KBDTol) (ρa : ℝ) : ℝ × ℝ × ℝ := (ρa, ρa, ρa)

/-! ## `DTrueAt` (isolated-link form) -/

/-- The window threshold `R₀ = g + B_buf + D_c` (block scale; plan §0.1, P-7), provisional monotone. -/
def RThrT (d : ℕ) (εT : ℝ) : ℕ := gT d εT + BbufT d εT + DcT d εT

/-- **The rest constants of CA-1** (`ConcreteADefs.lean:475`); fields other than `Src, rad, R₀, rb₀, bexp₀` are overwritten by `CD` (`ConcreteA4ToD.lean:93`). -/
def DTrueAtOf (d : ℕ) (εT : ℝ) (L : SrcLink) : RestConst where
  Src := SrcTrueOf d εT L
  rad := ConcreteC4.radC (kTrue d εT) (rTrue d εT)
  Z13 := SCB26.zN5Fam d
  κ13 := 0
  CW13 := 0
  CBs13 := 0
  Bdum13 := 0
  c17 := fun _ => 0
  C17 := fun _ => 0
  Z14 := SCB26.zN5Fam d
  Cs14 := 0
  Ch14 := 0
  Dn14 := 0
  Cg14 := 0
  C18 := 0
  Creq := 0
  Cball := 0
  rvFix := 0
  ru := fun _ => 0
  rz := fun _ => 0
  rvv := fun _ => 0
  re := fun _ => 0
  CQs := fun _ _ => 0
  R₀ := RThrT d εT
  rb₀ := max 1 CmT
  bexp₀ := fun rb => 2 * rb + 2

/-! ## Sanity lemmas -/

theorem C0T_ge_one (d : ℕ) (εT : ℝ) : 1 ≤ C0T d εT := by
  have h1 : (0 : ℝ) ≤ ((K2TrueAt d εT).c1WL : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (gT d εT : ℝ) := Nat.cast_nonneg _
  unfold C0T; linarith

theorem kappaTT_pos {d : ℕ} (hd : 2 ≤ d) : 0 < kappaTT d :=
  mul_pos gammaT_pos (log_pos_of_two_le hd)

theorem NtT_nonneg (d : ℕ) (εT : ℝ) : 0 ≤ NtT d εT := by unfold NtT; positivity

/-- (KB-1) `SrcTrueOf` satisfies `KBDSrc.Ok` whenever the isolated link does (`SCB25KDefs.lean:404`). -/
theorem src_ok {d : ℕ} (hd : 2 ≤ d) (εT : ℝ) {L : SrcLink} (hL : L.Ok d) : (SrcTrueOf d εT L).Ok d := by
  obtain ⟨hZ, hcU, hCU⟩ := hL
  have hκ := kappaTT_pos hd
  have hCK : 0 ≤ SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT) := by unfold SC.Proj.CK5; positivity
  have hCt : 0 ≤ CtagT d εT := by unfold CtagT; positivity
  refine ⟨hZ, hcU, hCU, C0T_ge_one d εT, ?_, le_trans zero_le_one (C0T_ge_one d εT), NtT_nonneg d εT,
    by show 0 ≤ kappaTT d / 2; linarith, by show kappaTT d / 2 < kappaTT d; linarith,
    by show (0 : ℝ) ≤ (d : ℝ) + 2; positivity⟩
  show 1 ≤ 1 + 2 ^ d + SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT) + CtagT d εT + 4 * (d : ℝ)
  have : (0 : ℝ) ≤ 2 ^ d := by positivity
  have : (0 : ℝ) ≤ 4 * (d : ℝ) := by positivity
  linarith

theorem rho0T_pos (d : ℕ) (εT : ℝ) : 0 < rho0T d εT := by
  have := NtT_nonneg d εT
  unfold rho0T; positivity

/-- (KB-2) the stage-1 constants satisfy `SrcConst.Ok` at every positive tolerance (`ConcreteBDefs.lean:103`). -/
theorem k_ok (d : ℕ) (εT : ℝ) : ∀ τ : KBDTol, τ.Pos → (kTrue d εT τ).Ok := by
  intro τ hτ
  obtain ⟨-, -, -, -, hρ, hη, -⟩ := hτ
  have he0 : 0 < epsM4T τ := lt_min (by linarith) one_pos
  have he1 : epsM4T τ ≤ 1 := min_le_right _ _
  have hp0 : 0 < epsM4T τ ^ 5 := pow_pos he0 5
  have hp1 : epsM4T τ ^ 5 ≤ 1 := pow_le_one₀ he0.le he1
  have hK := one_le_KWT d εT
  refine ⟨rho0T_pos d εT, show (0 : ℝ) ≤ 2 by norm_num, show (0 : ℝ) ≤ 2 by norm_num, ?_,
    by show 0 < τ.η / 2; linarith, show (0 : ℝ) ≤ 2 by norm_num, he0,
    ?_, ?_, lt_min hρ (rho0T_pos d εT)⟩
  · show 0 ≤ SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT); unfold SC.Proj.CK5; positivity
  · show 1 ≤ KWT d εT / epsM4T τ ^ 5
    rw [le_div_iff₀ hp0]; nlinarith
  · show 1 ≤ cSpanT d + gT d εT
    have := (gap_facts d εT).1; omega

/-- (KB-3) the three radii are positive (the `TgtKBD` binder, `ConcreteCA1Defs.lean:155`). -/
theorem r_pos (d : ℕ) (εT : ℝ) : ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa →
    0 < (rTrue d εT τ ρa).1 ∧ 0 < (rTrue d εT τ ρa).2.1 ∧ 0 < (rTrue d εT τ ρa).2.2 :=
  fun _ _ _ h => ⟨h, h, h⟩

/-- (KB-4) the family radii are ConcreteC's `radC` (`ConcreteC4Defs.lean:144`). -/
theorem rad_eq (d : ℕ) (εT : ℝ) (L : SrcLink) :
    (DTrueAtOf d εT L).rad = ConcreteC4.radC (kTrue d εT) (rTrue d εT) := rfl

/-- (KB-5) the (B26) route-D rate `min(c_U min(1, c_Q/C_U), a_obs/C₀)/2` is positive (PARAMS-SC row 55; `SCB26Defs.lean:96`). -/
theorem c_star_pos {d : ℕ} (hd : 2 ≤ d) (εT : ℝ) {L : SrcLink} (hL : L.Ok d) {cQ : ℝ} (hcQ : 0 < cQ) :
    0 < SCB26.cTotRouteD d (SrcTrueOf d εT L).cU (SrcTrueOf d εT L).CU cQ (SrcTrueOf d εT L).C₀ := by
  have h1 : 0 < Probe2A5.cstar L.cU L.CU cQ := Probe2A5.cstar_pos hL.2.1 hL.2.2 hcQ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2 : 0 < SCB26.aObs d / C0T d εT := by
    have := C0T_ge_one d εT
    unfold SCB26.aObs SCB26.aObsR; positivity
  unfold SCB26.cTotRouteD
  exact half_pos (lt_min h1 h2)

/-- The radii are evaluated at an admissible activity of `kTrue` (`ConcreteC4Defs.lean:139`). -/
theorem rad_apply (d : ℕ) (εT : ℝ) (L : SrcLink) (τ : KBDTol) :
    (DTrueAtOf d εT L).rad τ =
      (ConcreteC4.ρaOf (kTrue d εT) τ, ConcreteC4.ρaOf (kTrue d εT) τ, ConcreteC4.ρaOf (kTrue d εT) τ) := rfl

/-- Only `Src, rad, R₀, rb₀, bexp₀` of `DTrueAtOf` survive the composition `restConstOfD4` (`ConcreteA4ToD.lean:93`). -/
theorem restConst_reads (d : ℕ) (εT : ℝ) (L : SrcLink) (D' : RestConst) (CD : ConcreteD.CstD)
    (h1 : D'.Src = SrcTrueOf d εT L) (h2 : D'.rad = ConcreteC4.radC (kTrue d εT) (rTrue d εT))
    (h3 : D'.R₀ = RThrT d εT) (h4 : D'.rb₀ = max 1 CmT) (h5 : D'.bexp₀ = fun rb => 2 * rb + 2) :
    ConcreteA4.restConstOfD4 D' CD = ConcreteA4.restConstOfD4 (DTrueAtOf d εT L) CD := by
  unfold ConcreteA4.restConstOfD4
  rw [h1, h2, h3, h4, h5]
  rfl

/-- Raising the thresholds `R₀, rb₀, bexp₀` weakens every `InstOKR`-guarded target (plan P-7; `ConcreteADefs.lean:558`). -/
theorem instOKR_mono_thr {d : ℕ} {D D' : RestConst} (hR : D'.R₀ ≤ D.R₀) (hrb : D'.rb₀ ≤ D.rb₀)
    (hb : ∀ rb, D'.bexp₀ rb ≤ D.bexp₀ rb) (tS : ℕ) (p : ReadoutAsm.Par) (x : ReadoutAsm.Instc d) :
    ConcreteA.InstOKR D tS p x → ConcreteA.InstOKR D' tS p x := by
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨hR.trans h1, hrb.trans h2, (hb p.rb).trans h3, h4⟩

/-! ## The stops-package form (spec value `Zfam := zN5Fam d`) -/

/-- An SC-STOPS package with its side conditions and a (U7) rate `κU ∈ (0, κ₀]` (`ConcreteEU4Defs.lean:98–112`). -/
structure StopsLink (d : ℕ) where
  c : ConcreteD.StopsCst
  hSide : c.Side d
  κU : ℝ
  hκ0 : 0 < κU
  hκ1 : κU ≤ ConcreteEU4.κ₀Of d c hSide

/-- The (U7b) rate `c_U` exported by `SCStops.u7m3` at the package (`ConcreteEU4Defs.lean:105`; `proof/stops.md:94`). -/
def StopsLink.cU {d : ℕ} (S : StopsLink d) : ℝ := ConcreteEU4.cUOf d S.c S.hSide S.κU S.hκ0 S.hκ1

/-- The (U7b) prefactor `C_U` exported by `SCStops.u7m3` at the package (`ConcreteEU4Defs.lean:110`; `proof/stops.md:94`). -/
def StopsLink.CU {d : ℕ} (S : StopsLink d) : ℝ := ConcreteEU4.CUOf d S.c S.hSide S.κU S.hκ0 S.hκ1

/-- The link of a package: `Zfam = zN5Fam d` (plan §2 N8; `SCB26Defs.lean:78`) and the (U7) export (row 55). -/
def StopsLink.toLink {d : ℕ} (S : StopsLink d) : SrcLink := ⟨SCB26.zN5Fam d, S.cU, S.CU⟩

theorem StopsLink.toLink_ok {d : ℕ} (hd : 2 ≤ d) (S : StopsLink d) : S.toLink.Ok d :=
  ⟨zN5Fam_isPathCost hd, ConcreteEU4.cUOf_pos d S.c S.hSide S.κU S.hκ0 S.hκ1,
    ConcreteEU4.CUOf_pos d S.c S.hSide S.κU S.hκ0 S.hκ1⟩

/-- **`SrcTrue` at a stops package**: the K-BD source constants (`SCB25KDefs.lean:389`; plan §2 N8). -/
def SrcTrueS (d : ℕ) (εT : ℝ) (S : StopsLink d) : KBDSrc := SrcTrueOf d εT S.toLink

/-- **`DTrueAt` at a stops package** (`ConcreteADefs.lean:475`; plan §0.1 "`DTrueAt`"). -/
def DTrueAtS (d : ℕ) (εT : ℝ) (S : StopsLink d) : RestConst := DTrueAtOf d εT S.toLink

/-- (KB-1) at a stops package, unconditionally (`SCB25KDefs.lean:404`). -/
theorem srcTrueS_ok {d : ℕ} (hd : 2 ≤ d) (εT : ℝ) (S : StopsLink d) : (SrcTrueS d εT S).Ok d :=
  src_ok hd εT (S.toLink_ok hd)

/-- The path cost is the spec value, the (N5) cost (`RD14LDefs.lean:247`). -/
theorem srcTrueS_Zfam (d : ℕ) (εT : ℝ) (S : StopsLink d) : (SrcTrueS d εT S).Zfam = SCB26.zN5Fam d := rfl

/-- The rate coupling of `euOkFam_famCA1_of_stops` holds by equality (`ConcreteEU4Defs.lean:162`). -/
theorem srcTrueS_rate (d : ℕ) (εT : ℝ) (S : StopsLink d) :
    ConcreteEU4.SrcRateOK (SrcTrueS d εT S) (ConcreteEU4.cUOf d S.c S.hSide S.κU S.hκ0 S.hκ1)
      (ConcreteEU4.CUOf d S.c S.hSide S.κU S.hκ0 S.hκ1) := ⟨le_rfl, le_rfl⟩

/-- The (N5) domination `ZDom` holds by equality (`ConcreteEU4Defs.lean:171`). -/
theorem srcTrueS_zDom (d : ℕ) (εT : ℝ) (S : StopsLink d) : ConcreteEU4.ZDom d (SrcTrueS d εT S).Zfam :=
  fun _ _ _ _ _ _ _ => le_rfl

/-- `DTrueAtS` carries `SrcTrueS` (`ConcreteA4ToD.lean:93` keeps `Src`). -/
theorem dTrueAtS_src (d : ℕ) (εT : ℝ) (S : StopsLink d) : (DTrueAtS d εT S).Src = SrcTrueS d εT S := rfl

/-- (KB-4) at a stops package (`ConcreteC4Defs.lean:144`). -/
theorem rad_eqS (d : ℕ) (εT : ℝ) (S : StopsLink d) :
    (DTrueAtS d εT S).rad = ConcreteC4.radC (kTrue d εT) (rTrue d εT) := rfl

/-- (KB-5) at a stops package: the route-D (B26) rate is positive (PARAMS-SC row 55; `SCB26Defs.lean:96`). -/
theorem c_star_posS {d : ℕ} (hd : 2 ≤ d) (εT : ℝ) (S : StopsLink d) {cQ : ℝ} (hcQ : 0 < cQ) :
    0 < SCB26.cTotRouteD d (SrcTrueS d εT S).cU (SrcTrueS d εT S).CU cQ (SrcTrueS d εT S).C₀ :=
  c_star_pos hd εT (S.toLink_ok hd) hcQ

/-- The isolated input is satisfiable: a package exists for every `d ≥ 2` (`ConcreteEU4N_stops_nonvac.lean:23`). -/
theorem stopsLink_nonempty {d : ℕ} (hd : 2 ≤ d) : Nonempty (StopsLink d) := by
  obtain ⟨c, _, _, _, _, hSide, -⟩ := ConcreteEU4.N.stops_nonvac_proof hd
  exact ⟨⟨c, hSide, _, ConcreteEU4.κ₀Of_pos d c hSide, le_rfl⟩⟩

end CritFPTAS.ConcreteCA1.L
