import CritFPTAS.ConcreteCDefs
import CritFPTAS.ConcreteCN_recPlace_of_univ2
import CritFPTAS.ConcreteCN_path_facts
import CritFPTAS.ConcreteCN_obs_facts
import CritFPTAS.ConcreteCN_span_le_fact
import CritFPTAS.ConcreteCN_leg_facts
import CritFPTAS.ConcreteCN_i2_fact
import CritFPTAS.ConcreteCN_spans_sep
import CritFPTAS.ConcreteCN_d1_wall_fact
import CritFPTAS.ConcreteCN_d2_obs_fact
import CritFPTAS.ConcreteCN_d3_facts
import CritFPTAS.ConcreteCN_d4_facts
import CritFPTAS.ConcreteCN_d5_facts
import CritFPTAS.ConcreteCN_decorX_empty
import CritFPTAS.ConcreteCN_genTerm_empty
import CritFPTAS.ConcreteCN_genTerm_witness
import CritFPTAS.ConcreteCN_const_facts
import CritFPTAS.ConcreteCN_harm_of_ffacts
import CritFPTAS.ConcreteCN_i4At_of_site
import CritFPTAS.ConcreteCN_layout_root_len
import CritFPTAS.ConcreteCN_stopRootsOK_stoppedFn

/-!
# ConcreteC GEOM-INST: final assembly (`ConcreteCFinal`, sorry-free)

Line `concretec` (`reports/CONCRETEC-design.md`). Restates all 20 frozen nodes of
`ConcreteCNodes.lean` verbatim in `CritFPTAS.ConcreteC.N`, proved from `ConcreteCN_*`, and all
10 targets + 2 helpers of `ConcreteC.lean` verbatim in `CritFPTAS.ConcreteC` with their frozen
proofs. Never imports `ConcreteCNodes` or `ConcreteC`.

Named hypotheses: those of `ConcreteCDefs` (`GenTerm`, with `DecorX` owned by ConcreteA), `K.Ok`,
`InitOK` of the originals (row A03), and for `hI4_term` / `filterInd2_term` the site data `hsite`
(row C04, wave 2) and witness premises `hun`/`hsh`/`hg9` (row C05, wave 2).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC.N

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

section term

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- **Node `recPlace_of_univ2`** (risk: D6a lists). `SCPhiPlace.lean:332` (`FromFinal`), `d6phiFinal.lean:136`
(`final_facts`: gap rule, `lohi`, `StPos` at finals), `words.md:15`. -/
theorem recPlace_of_univ2 (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) {I : IRec2 d} (hI : I ∈ univ2 K Gn t) :
    RecPlace K I :=
  recPlace_of_univ2_proof K hK Gn horig hI

/-- **Node `path_facts`** (FFacts `path_adj`, `path_inj`). `SCB25Final.lean:58` (`bare_path_props`). -/
theorem path_facts (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d))
    (hb : (P.bareRun w).isSome = true) :
    let X := fgeom P w R
    (∀ k, k < X.N → X.G.Adj (X.v k) (X.v (k + 1))) ∧
      (∀ k k', k ≤ X.N → k' ≤ X.N → X.v k = X.v k' → k = k') :=
  path_facts_proof P w R hb

/-- **Node `obs_facts`** (FFacts `obs_le`, `obs_end`). `SCPhi3Valid.lean:91` (`PermOf`), `:110`
(`ends_mem_PermOf`), `SCPhi2Place.lean:396` (`WF2`: `supp ⊆ range (t+1)`). -/
theorem obs_facts (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d) (P : DirectedProblem V d)
    (w : Word d t) (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d))
    (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    (∀ k ∈ X.Obs, k ≤ X.N) ∧ (0 ∈ X.Obs ∧ X.N ∈ X.Obs) :=
  obs_facts_proof K hK Gn P w filt R hg

/-- **Node `span_le_fact`** (FFacts `span_le`). `SCPhi2Place.lean:396` (`WF2`), `RecPlace` (gaps). -/
theorem span_le_fact (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W, X.ω W ≤ X.N :=
  span_le_fact_proof K hK Gn horig P w filt R hg

/-- **Node `leg_facts`** (FFacts `leg_head`, `main_sub`, `succ_sub`, `succ_D`, `i1a`, `i1b`, `i1c`,
`i3`). R04 §2.1 (I1)/(I3), §5.1 table; definitions of `fgeom`. -/
theorem leg_facts (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d))
    (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    (∀ r A, A ∈ X.legs r → A.head? = some (X.v (X.pos r))) ∧
      (∀ r, X.main r ⊆ X.legs r) ∧
      (∀ r, X.succSlot r ⊆ X.legs r) ∧
      (∀ r A, A ∈ X.succSlot r → X.isD r) ∧
      (∀ r A, A ∈ X.legs r → 1 ≤ X.pos r → A[1]? ≠ some (X.v (X.pos r - 1))) ∧
      (∀ r A, A ∈ X.main r → A.getLast? ≠ some (X.v (X.pos r))) ∧
      (∀ r A, A ∈ X.legs r → A.Nodup ∧ IsWalk X.G A) ∧
      (∀ r A, A ∈ X.legs r → A ∉ X.succSlot r → A[1]? ≠ some (X.v (X.pos r + 1))) :=
  leg_facts_proof K P w R hD

/-- **Node `i2_fact`** (FFacts `i2`). R04 §5.2 ("`n(A) ≤ λ + B + 1 ≤ g − (4B_buf + 3 − B)`"),
`d6phiDefs.lean:499` (`i2_buffer`), `ProbeG9Core.lean:96` (`ParamOK`: `0 ≤ ω`). -/
theorem i2_fact (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (w : Word d t)
    (R : Finset (IRec2 d)) (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    ∀ r A, A ∈ X.succSlot r → X.nrun r A ≤ X.stop r - X.pos r - βc K :=
  i2_fact_proof K hK P w R hD

/-- **Node `spans_sep`** (gives FFacts `d1`, `d2`). `SCPhi2Place.lean:581` (`ValidR2` clause 1: padded
spans disjoint), `SCPhiPlace.lean:105` (`padIv_disjoint_iff`), `RecPlace` (within a record). -/
theorem spans_sep (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W W', W ≠ W' → X.ω W + K.g < X.α W' ∨ X.ω W' + K.g < X.α W :=
  spans_sep_proof K hK Gn horig P w filt R hg

/-- **Node `d1_wall_fact`** (FFacts `d1_wall`). R04 (D1) "Every wall span lies in Obs"; definition of
`fgeom0.Obs`. -/
theorem d1_wall_fact (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) :
    let X := fgeom P w R
    ∀ W k, X.kind W = OKind.wall → X.α W ≤ k → k ≤ X.ω W → k ∈ X.Obs :=
  d1_wall_fact_proof P w R

/-- **Node `d2_obs_fact`** (FFacts `d2_obs`). `SCPhi3Valid.lean:177` (`ObsTests`: (V0) and `WallCore`
clause 4), `SCPhi3Valid.lean:130` (`obsOf`), `RecPlace` (stretch-to-core gap). -/
theorem d2_obs_fact (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    ∀ W k, X.isFree W → k ∈ X.Obs → X.ω W + G0c K + 1 ≤ k ∨ k + G0c K + 1 ≤ X.α W :=
  d2_obs_fact_proof K hK Gn horig P w filt R hg

/-- **Node `d3_facts`** (FFacts `d3`, `d3_free`, `d3_D`, `d3_str`). R04 (D3); `DecorX` row clauses. -/
theorem d3_facts (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d))
    (hD : DecorX K (fgeom P w R)) :
    let X := fgeom P w R
    (∀ r, X.α (X.owner r) ≤ X.pos r ∧ X.pos r ≤ X.ω (X.owner r)) ∧
      (∀ r, X.isFree (X.owner r)) ∧
      (∀ r, X.isD r → X.kind (X.owner r) = OKind.D ∧ X.pos r = X.μ (X.owner r)) ∧
      (∀ Ω W r, W ∈ X.strMem Ω → X.owner r = W → X.legs r = ∅) :=
  d3_facts_proof K P w R hD

/-- **Node `d4_facts`** (FFacts `d4_issue`, `d4_star`, `d4_str`, `d4_obs`). R04 F1 (D4*); definitions
`stopCand`, `nextStop`, `stopOf = nextStop` (`Nat.sInf_le`). -/
theorem d4_facts (P : DirectedProblem V d) (w : Word d t) (R : Finset (IRec2 d)) :
    let X := fgeom P w R
    (∀ r r', X.isD r → X.owner r' ≠ X.owner r → X.pos r < X.pos r' → X.stop r ≤ X.pos r') ∧
      (∀ r Ω, X.isD r → X.kind Ω ≠ OKind.D → X.pos r < X.α Ω → X.stop r + 1 ≤ X.α Ω) ∧
      (∀ r Ω, X.isD r → X.pos r < X.i₁ Ω → X.i₁ Ω ≤ X.μ Ω → X.stop r ≤ X.i₁ Ω) ∧
      (∀ r k, X.isD r → k ∈ X.Obs → X.pos r < k → X.stop r ≤ k) :=
  d4_facts_proof P w R

/-- **Node `d5_facts`** (FFacts `d5_mark`, `d5_issue`, `d5_run`). R04 (D5); `RecPlace` (marks),
`ValidR2` clause 1 (runs of consecutive owners). -/
theorem d5_facts (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    let X := fgeom P w R
    (∀ W, X.α W ≤ X.μ W + 1 ∧ X.μ W ≤ X.ω W) ∧
      (∀ r, X.μ (X.owner r) ≤ X.pos r) ∧
      (∀ Ω W, X.i₁ Ω ≤ X.μ Ω → W ≠ Ω → W ∉ X.strMem Ω → X.ω W < X.i₁ Ω ∨ X.ω Ω < X.α W) :=
  d5_facts_proof K hK Gn horig P w filt R hg

/-- **Node `decorX_empty`** (non-vacuity, trivial side). The empty term satisfies the decoration spec. -/
theorem decorX_empty (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) :
    DecorX K (fgeom P w (∅ : Finset (IRec2 d))) :=
  decorX_empty_proof K P w

/-- **Node `genTerm_empty`** (non-vacuity, trivial side; statement review v1 P4). `SCPhi3Valid.lean:187`
(`ValidR3`), `SCPhi2Place.lean:234` (`ConvRows`), `:559` (`rowsOf`). -/
theorem genTerm_empty (K : PhiConst2) (Gn : UnivGen d) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (hb : (P.bareRun w).isSome = true) :
    GenTerm K Gn P w filt (∅ : Finset (IRec2 d)) :=
  genTerm_empty_proof K Gn P w filt hb

end term

/-- **Node `genTerm_witness`** (non-vacuity, nontrivial side; LOCAL_WORKFLOW §2.5; statement review v1
P4). Design log §6: `d6phi4Defs.lean:212` (`pathP`), `SCWordsNV.lean:55` (`f1_final`),
`d6phi2Final.lean:146` (`ok_satisfiable`). -/
theorem genTerm_witness :
    ∃ (K : PhiConst2) (d t n : ℕ) (Gn : UnivGen d) (P : DirectedProblem (Fin n) d)
      (w : Word d t) (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)),
      K.Ok ∧ (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧ GenTerm K Gn P w filt R ∧
        (∃ I ∈ R, I.base.str ≠ []) ∧
        (∃ (r : RowT R) (A : List (Fin n)), A ∈ (fgeom P w R).succSlot r) ∧
        (∃ (r : RowT R) (A : List (Fin n)), A ∈ (fgeom P w R).main r ∧
          (rowOf r).ch = RowCh.phys) :=
  genTerm_witness_proof

/-- **Node `const_facts`** (FFacts `c_Dc`, `c_G0`, `c_β`). `SCPhiPlace.lean:87` (`PhiConst.Ok`), R04 §2.3. -/
theorem const_facts (K : PhiConst2) (hK : K.Ok) :
    1 ≤ K.Dc ∧ K.Dc + 1 ≤ G0c K ∧ K.Dc + 2 ≤ βc K :=
  const_facts_proof K hK

section generic

variable {V : Type} [DecidableEq V]

/-- **Node `harm_of_ffacts`** (the `harm` input of `g1_label_col`, `SCGeomFinal.lean:89`, on named
prefixes). `SCHrelDefs.lean:131` (`IsArm`), `:189` (`NamedPrefix.onLeg`, `len`); FFacts `leg_head`,
`i1a`, `i1c`. -/
theorem harm_of_ffacts {X : FGeom V} {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ : Type}
    (Nf : SC.Hrel.NamedPrefix X Λ) :
    ∀ ℓ, SC.Hrel.IsArm X (Nf.ipos ℓ) (Nf.pref ℓ) ∧ (Nf.pref ℓ).length = Nf.t + 1 :=
  harm_of_ffacts_proof hX Nf

/-- **Node `i4At_of_site`** (row C03 bridge). `SCShortFinal.lean:243` (`i4_dist`), `SCShortDefs.lean:892`
(`I4Stmt`), `SCPhi2Filter.lean:111` (`I4At`); `shortening.md:30–34`. -/
theorem i4At_of_site {n : ℕ} (hn : 2 ≤ n + 1) (K : PhiConst2) (hK : K.Ok) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (X : FGeom V) (geo : V → V → List V) (hgeo : SCShort.IsGeoMap X.G geo)
    (i o : ℕ) (T0 : Probe2Layout.PTree n) (Rl : SC.Proj.Realize X.G (X.v i) T0) (Ostar : Finset ℕ)
    (mult : ℕ → ℕ) (θ : SC.Proj.Pos n → ℝ) (hθ : SCShort.ThOK θ) (hm : SCShort.MultOK Ostar mult)
    (s : SC.Proj.Pos n) (ws : V) (g : ℕ) (off : Prop)
    (hG : SCShort.GenuineSiteGeom X.G X.v geo K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 i o T0
      Rl Ostar mult θ lam s ws g off)
    (L : List V) (hL : SCShort.armOf (X.v i) Rl.lab s = some L) :
    ∀ w', L.getLast? = some w' → X.I4At K.deltaZ1 K.CZ o w' (L.length - 1) :=
  i4At_of_site_proof hn K hK hlam0 hlam1 X geo hgeo i o T0 Rl Ostar mult θ hθ hm s ws g off hG L hL

end generic

section layout

variable {n : ℕ}

/-- **Node `layout_root_len`** (row C17). `SCPhi2Filter.lean:197` (`layoutAux`, `pathsLen`): every
layout piece root other than the slot root lies at depth at least `L`. -/
theorem layout_root_len {L b : ℕ} (hL : 1 ≤ L) (T0 : Probe2Layout.PTree n)
    (p : List (Fin (n + 1))) (k : Probe2Layout.PieceKind)
    (hp : (p, k) ∈ Layout2.layoutT0 L b T0) (hne : p ≠ []) : L ≤ p.length :=
  layout_root_len_proof hL T0 p k hp hne

/-- **Node `stopRootsOK_stoppedFn`** (row C18). `SCShortDefs.lean:156` (`stopSet ⊆ regRootsT0`),
`:825` (`StopRootsOK`); `shortening.md:13`. -/
theorem stopRootsOK_stoppedFn (L b : ℕ) (T0 : Probe2Layout.PTree n) (W θ : SC.Proj.Pos n → ℝ) :
    SCShort.StopRootsOK L b T0 (SCShort.stoppedFn L b T0 W θ) :=
  stopRootsOK_stoppedFn_proof L b T0 W θ

end layout

end CritFPTAS.ConcreteC.N

namespace CritFPTAS.ConcreteC

open Finset
open CritFPTAS.SC.Phi
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk)

section generic

variable {V : Type} [DecidableEq V]

/-- (I4) at depth `0` holds under `K.Ok` (`C_Z ≥ 0`, root `PhiConst2.Ok.CZ_nonneg`): the receiving
prefix `[v_l]` of a (G9) record (statement review v1 P2). -/
theorem i4At_zero (K : PhiConst2) (hK : K.Ok) (X : FGeom V) (o : ℕ) (w : V) :
    X.I4At K.deltaZ1 K.CZ o w 0 := by
  intro κ _ _ _
  have hCZ := hK.CZ_nonneg
  have h0 : (0 : ℝ) ≤ ((κ.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Nat.cast_zero, mul_zero, zero_sub]
  linarith

/-- **`iposC_val` (row C12)**: under `FFacts` the clamped issuing position is the issuing position
(FFacts `d3`, `span_le`). -/
theorem iposC_val {X : FGeom V} {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) {Λ : Type}
    (Nf : SC.Hrel.NamedPrefix X Λ) (ℓ : Λ) : (iposC Nf ℓ : ℕ) = Nf.ipos ℓ :=
  min_eq_left (le_trans (hX.d3 (Nf.row ℓ)).2 (hX.span_le _))

end generic

section term

variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

/-- **TARGET `ffacts` (row C02)**: the concrete filter record of a genuine term satisfies the hypotheses
of Lemma F (`SCPhiFilter.lean:189`; R04 §2) at `D_c = K.Dc`, `G₀ = g − 1`, `β = 4B_buf + 3 − B`. -/
theorem ffacts (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R) :
    (fgeom P w R).FFacts K.Dc (G0c K) (βc K) := by
  obtain ⟨hpa, hpi⟩ := N.path_facts P w R hg.bare
  obtain ⟨hol, hoe⟩ := N.obs_facts K hK Gn P w filt R hg
  have hsl := N.span_le_fact K hK Gn horig P w filt R hg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := N.leg_facts K P w R hg.decor
  have hi2 := N.i2_fact K hK P w R hg.decor
  have hsep := N.spans_sep K hK Gn horig P w filt R hg
  have hdw := N.d1_wall_fact P w R
  have hdo := N.d2_obs_fact K hK Gn horig P w filt R hg
  obtain ⟨hd3, hd3f, hd3D, hd3s⟩ := N.d3_facts K P w R hg.decor
  obtain ⟨hd4i, hd4s, hd4t, hd4o⟩ := N.d4_facts P w R
  obtain ⟨hd5m, hd5i, hd5r⟩ := N.d5_facts K hK Gn horig P w filt R hg
  obtain ⟨hc1, hc2, hc3⟩ := N.const_facts K hK
  have hg1 : 1 ≤ K.g := by
    have h6 : 6 ≤ K.g := hK.v1.1
    omega
  exact
    { path_adj := hpa
      path_inj := hpi
      obs_le := hol
      obs_end := hoe
      span_le := hsl
      leg_head := h1
      main_sub := h2
      succ_sub := h3
      succ_D := h4
      i1a := h5
      i1b := h6
      i1c := h7
      i2 := hi2
      i3 := h8
      d1 := fun W W' hne => (hsep W W' hne).imp (fun h => by omega) (fun h => by omega)
      d1_wall := hdw
      d2 := fun W W' hne _ => (hsep W W' hne).imp (fun h => by unfold G0c; omega)
        (fun h => by unfold G0c; omega)
      d2_obs := hdo
      d3 := hd3
      d3_free := hd3f
      d3_D := hd3D
      d3_str := hd3s
      d4_issue := hd4i
      d4_star := hd4s
      d4_str := hd4t
      d4_obs := hd4o
      d5_mark := hd5m
      d5_issue := hd5i
      d5_run := hd5r
      c_Dc := hc1
      c_G0 := hc2
      c_β := hc3 }

/-- **TARGET `named_harm` (row C06, `harm`)**: on the concrete record of a genuine term, every family
of named prefixes consists of eligible arms of `t` edges (`SCGeomFinal.lean:91`, `r := N.t`,
`ipos := N.ipos`, `arm := N.pref`). -/
theorem named_harm (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R)
    {Λ : Type} (Nf : SC.Hrel.NamedPrefix (fgeom P w R) Λ) :
    ∀ ℓ, SC.Hrel.IsArm (fgeom P w R) (Nf.ipos ℓ) (Nf.pref ℓ) ∧ (Nf.pref ℓ).length = Nf.t + 1 :=
  N.harm_of_ffacts (ffacts K hK Gn horig P w filt R hg) Nf

/-- **TARGET `named_hpiv` (row C12, `hpiv`)**: the pivot read off a named prefix of the concrete record
is its issuing position (NP1; `SCGeomFinal.lean:210`), over the finite carriers of `g5_near`:
`pref := prefC Nf`, `piv := pivC X`, `pivR := iposC Nf` (statement review v1 P1). -/
theorem named_hpiv (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R)
    {Λ : Type} [Fintype Λ] (Nf : SC.Hrel.NamedPrefix (fgeom P w R) Λ) :
    ∀ ℓ, pivC (fgeom P w R) (prefC Nf ℓ) = iposC Nf ℓ := by
  intro ℓ
  have hX := ffacts K hK Gn horig P w filt R hg
  apply Fin.ext
  show SC.Hrel.pivOf (fgeom P w R) (Nf.pref ℓ) = min (Nf.ipos ℓ) (fgeom P w R).N
  rw [SC.Hrel.NamedPrefix.pivOf_pref hX Nf ℓ]
  exact (min_eq_left (le_trans (hX.d3 (Nf.row ℓ)).2 (hX.span_le _))).symm

/-- **TARGET `i4At_site` (row C03, one site)**: (I4) at the receiving end of a prefix that is the tree
arm to a genuine site (C04 data `GenuineSiteGeom`), on the concrete record. -/
theorem i4At_site {n : ℕ} (hn : 2 ≤ n + 1) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (w : Word d t) (R : Finset (IRec2 d)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (geo : V → V → List V) (hgeo : SCShort.IsGeoMap P.GS geo) (i o : ℕ)
    (T0 : Probe2Layout.PTree n) (Rl : SC.Proj.Realize P.GS (SCB25.bareVtx P w i) T0)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : SC.Proj.Pos n → ℝ) (hθ : SCShort.ThOK θ)
    (hm : SCShort.MultOK Ostar mult) (s : SC.Proj.Pos n) (ws : V) (g : ℕ) (off : Prop)
    (hG : SCShort.GenuineSiteGeom P.GS (SCB25.bareVtx P w) geo K.Lblk K.bblk K.Blast K.Bbuf
      K.deltaZ1 K.omegaK4 i o T0 Rl Ostar mult θ lam s ws g off)
    (L : List V) (hL : SCShort.armOf (SCB25.bareVtx P w i) Rl.lab s = some L) :
    ∀ w', L.getLast? = some w' → (fgeom P w R).I4At K.deltaZ1 K.CZ o w' (L.length - 1) :=
  N.i4At_of_site hn K hK hlam0 hlam1 (fgeom P w R) geo hgeo i o T0 Rl Ostar mult θ hθ hm s ws g off
    hG L hL

/-- **TARGET `hI4_term` (row C03, list form)**: the `hI4` hypothesis of `filter_exact2`
(`d6phi2Defs.lean:122`) at the concrete record, for a (G9) record list each of whose receiving
prefixes is the issuer itself (length `≤ 1`; `IsLegPrefix` allows `[v_l]`, statement review v1 P2) or
the tree arm to a genuine site of the receiving row's tree (`hsite`, row C04). -/
theorem hI4_term {n : ℕ} (hn : 2 ≤ n + 1) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (w : Word d t) (R : Finset (IRec2 d)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (geo : V → V → List V) (hgeo : SCShort.IsGeoMap P.GS geo)
    (g9 : List ((fgeom P w R).Row × List V × (fgeom P w R).Row × List V))
    (hsite : ∀ z ∈ g9, z.2.2.2.length ≤ 1 ∨ ∃ (T0 : Probe2Layout.PTree n)
        (Rl : SC.Proj.Realize P.GS (SCB25.bareVtx P w ((fgeom P w R).pos z.2.2.1)) T0)
        (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : SC.Proj.Pos n → ℝ) (s : SC.Proj.Pos n) (ws : V)
        (g : ℕ) (off : Prop),
      SCShort.ThOK θ ∧ SCShort.MultOK Ostar mult ∧
        SCShort.GenuineSiteGeom P.GS (SCB25.bareVtx P w) geo K.Lblk K.bblk K.Blast K.Bbuf
          K.deltaZ1 K.omegaK4 ((fgeom P w R).pos z.2.2.1) ((fgeom P w R).pos z.1) T0 Rl Ostar mult
          θ lam s ws g off ∧
        SCShort.armOf (SCB25.bareVtx P w ((fgeom P w R).pos z.2.2.1)) Rl.lab s = some z.2.2.2) :
    ∀ z ∈ g9, ∀ w', z.2.2.2.getLast? = some w' →
      (fgeom P w R).I4At K.deltaZ1 K.CZ ((fgeom P w R).pos z.1) w' (z.2.2.2.length - 1) := by
  intro z hz w' hw'
  rcases hsite z hz with hshort | ⟨T0, Rl, Ostar, mult, θ, s, ws, g, off, hθ, hm, hG, hL⟩
  · rw [show z.2.2.2.length - 1 = 0 by omega]
    exact i4At_zero K hK _ _ _
  · exact i4At_site hn K hK P w R hlam0 hlam1 geo hgeo _ _ T0 Rl Ostar mult θ hθ hm s ws g off hG
      z.2.2.2 hL w' hw'

/-- **Consumer check (rows C02 + C03)**: the root `filter_exact2` applies at the concrete record of a
genuine term, with `ffacts` and `hI4_term` as its `hX` and `hI4` (the witness premises `hun`, `hsh`,
`hg9` are row C05, wave 2). -/
theorem filterInd2_term {n : ℕ} (hn : 2 ≤ n + 1) (K : PhiConst2) (hK : K.Ok) (Gn : UnivGen d)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) (P : DirectedProblem V d) (w : Word d t)
    (filt : IRec2 d → IRec2 d → Prop) (R : Finset (IRec2 d)) (hg : GenTerm K Gn P w filt R)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (geo : V → V → List V)
    (hgeo : SCShort.IsGeoMap P.GS geo)
    (un : List ((fgeom P w R).Row × (fgeom P w R).Row × List V × List V))
    (sh : List ((fgeom P w R).Row × List V × ℕ))
    (g9 : List ((fgeom P w R).Row × List V × (fgeom P w R).Row × List V))
    (hun : ∀ x ∈ un, (fgeom P w R).IsUnW K.Dc x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      (fgeom P w R).pos x.1 < (fgeom P w R).pos x.2.1)
    (hsh : ∀ y ∈ sh, ∃ Ω, (fgeom P w R).IsStarW y.1 y.2.1 y.2.2 Ω ∨
      ((fgeom P w R).IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω ≠ (fgeom P w R).owner y.1) ∨
      ((fgeom P w R).IsStrW y.1 y.2.1 y.2.2 Ω ∧ Ω = (fgeom P w R).owner y.1))
    (hg9 : ∀ z ∈ g9, (fgeom P w R).IsG9W K.Dc z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hsite : ∀ z ∈ g9, z.2.2.2.length ≤ 1 ∨ ∃ (T0 : Probe2Layout.PTree n)
        (Rl : SC.Proj.Realize P.GS (SCB25.bareVtx P w ((fgeom P w R).pos z.2.2.1)) T0)
        (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : SC.Proj.Pos n → ℝ) (s : SC.Proj.Pos n) (ws : V)
        (g : ℕ) (off : Prop),
      SCShort.ThOK θ ∧ SCShort.MultOK Ostar mult ∧
        SCShort.GenuineSiteGeom P.GS (SCB25.bareVtx P w) geo K.Lblk K.bblk K.Blast K.Bbuf
          K.deltaZ1 K.omegaK4 ((fgeom P w R).pos z.2.2.1) ((fgeom P w R).pos z.1) T0 Rl Ostar mult
          θ lam s ws g off ∧
        SCShort.armOf (SCB25.bareVtx P w ((fgeom P w R).pos z.2.2.1)) Rl.lab s = some z.2.2.2) :
    (fgeom P w R).filterInd2 K.Dc K.S9 K.K9 un sh g9 = 1 :=
  (fgeom P w R).filter_exact2 K hK (ffacts K hK Gn horig P w filt R hg) un sh g9 hun hsh hg9
    (hI4_term hn K hK P w R hlam0 hlam1 geo hgeo g9 hsite)

end term

section layout

variable {n : ℕ}

/-- **TARGET `stopRootsOK_concrete` (row C18)**: the SC-SHORTENING stops `stoppedFn` (`shortening.md:13`)
stop only regular roots of the layout of `T⁰`. -/
theorem stopRootsOK_concrete (L b : ℕ) (T0 : Probe2Layout.PTree n) (W θ : SC.Proj.Pos n → ℝ) :
    SCShort.StopRootsOK L b T0 (SCShort.stoppedFn L b T0 W θ) :=
  N.stopRootsOK_stoppedFn L b T0 W θ

/-- **TARGET `ovOK_none` (row C18)**: the absent (K4) override is valid. -/
theorem ovOK_none (L b : ℕ) (T0 : Probe2Layout.PTree n) (stopped : SC.Proj.Pos n → Bool) :
    SCShort.OvOK L b T0 stopped none := by
  intro a pa h
  cases h

/-- **TARGET `stopOK_concrete` (row C17)**: the SC-SHORTENING stops are admissible (K3)–(K5) stops
(`SCProjDefs.lean:342`) whenever the slot root itself is not stopped. -/
theorem stopOK_concrete {L b : ℕ} (hL : 1 ≤ L) (T0 : Probe2Layout.PTree n)
    (W θ : SC.Proj.Pos n → ℝ) (hroot : SCShort.stoppedFn L b T0 W θ [] = false) :
    SC.Proj.StopOK L b T0 (SCShort.stoppedFn L b T0 W θ) := by
  intro r hr
  have h := N.stopRootsOK_stoppedFn L b T0 W θ r hr
  refine ⟨N.layout_root_len hL T0 r _ h ?_, h⟩
  rintro rfl
  rw [hroot] at hr
  exact Bool.false_ne_true hr

/-- **Boundary (row C17)**: if the slot root is stopped, no stop function is admissible in the sense of
`StopOK` (its clause `L ≤ r.length` fails at `r = []`). -/
theorem not_stopOK_root {L b : ℕ} (hL : 1 ≤ L) (T0 : Probe2Layout.PTree n)
    (stopped : SC.Proj.Pos n → Bool) (h : stopped [] = true) :
    ¬ SC.Proj.StopOK L b T0 stopped := by
  intro hs
  have := (hs [] h).1
  simp at this
  omega

end layout

end CritFPTAS.ConcreteC
