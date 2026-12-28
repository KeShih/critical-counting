import CritFPTAS.AHPivotIds
import CritFPTAS.SCInterpBasic

/-!
# SC-CHAIN (obligation `scchain`): definitions and statement propositions (all sorry-free)

Design report: `formalization/reports/SCCHAIN-design.md`. Source: `proof/chain.md` §§1–4, labels
(R1)–(R9) and the (S15) enlargement at `chain.md:167–168`, feeding `SC-V6` (`proof/pivots.md` §2).
Node row: `reports/simplify/phase0/CORRECTED-DAG.md` §2.4 row SC-CHAIN.

This module contains **only definitions** (fixed Lean definitions) and the `Prop`-valued statement
abbreviations `…Stmt` / `…Hyp` of the targets, nodes, frozen interfaces, and pending interfaces of
SC-CHAIN (LOCAL_WORKFLOW §4c). It imports only sorry-free modules: the root (`AHPivotIds`, …) and
the sorry-free frozen interface modules `SCInterpBasic` → `SCInterpDefs`, `SCSparseDefs`,
`SCClkHardDefs`, `SCScoresDefs`, `SCClkSibDefs`.

## §1. Objects

* Path geometry & retained roots: `depSet`, `ownerIdxNat`, `ownerAsg`, `FullFwdTree`, `retainRoots`,
  `bStar`, `pathBias`.
* Chain & window laws: `ellR`, `ChainLabels`, `chainY`, `winC`, `statExp`, `bernBitLaw`, `activeY`,
  `Jval`, `winChainExp`.
* Active & auxiliary graph objects: `nuLaw`, `nuExp`, `auxN`, `nuActExp`, `activeLawI`,
  `activeExpI`, `activeCondI`, `condOccOn`, `Mact`, `Mbar`, `auxG`, `auxDegPath`, `auxDegY`,
  `auxAct`, `Za`, `Ze`, `activeBiasSum`.

## §2. Interfaces (LOCAL_WORKFLOW §4c)

Frozen upstream hypotheses (referenced directly by name from `SCSparseDefs` / `SCInterpDefs`, or
copied verbatim from frozen upstream `*Defs` and definitionally equal by `rfl`):
* `SCSparse.SparseCoreStmt d`, `SCSparse.ShortStmt d`, `SCSparse.FwCondStmt d` (`frozen/scsparse`)
* `SCInterp.I8Stmt d Qd`, `SCInterp.I4Stmt d Qd`, `SCInterp.I6RStmt d Qd`, `SCInterp.ExcCountStmt d`
  (`frozen/scinterp`)
* `SCInterp.P3Stmt d` — definitionally equal (`rfl`) to `SCCutsUL.P3WordStmt d` (`frozen/cutsul`)
* `StatAzumaHyp d` — copied verbatim from, and definitionally equal (`rfl`) to,
  `SCSparseEmit.StatAzumaStmt d` (`frozen/sparseemit`)
* `P22Stmt d` — definitionally equal (`rfl`) to `SCCutsPivot.P22WordStmt d` (`frozen/cutspivot`)

INTERFACE-PENDING hypothesis (no producer yet; review 2026-12-25):
* `I4NeutralStmt d` — SC-INTERP J11 (`proof/interpolation.md:89`, `proof/chain.md:109`).

## §3. Targets and nodes

Targets: `ChainR4Stmt d`, `ChainR5Stmt d Qd`, `ChainBundleStmt d Qd` (unified bundle for `SC-V6`).
21 fine-grained node statements (`RetainBasicStmt`, …, `S15EnlargeStmt`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain

open Finset SimpleGraph AH

/-! ## §1. Path geometry, retained roots, and labels -/

section geom

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The `t` departed pivots `{v_0, …, v_{t-1}}` of a word `w : Word d t` (`chain.md:99`). -/
def depSet {t : ℕ} (w : Word d t) : Finset V :=
  (univ : Finset (Fin t)).image (pivAt P w)

open Classical in
/-- Chronological departure index `k(i) : ℕ` of a root `i` addressed by a side slot (`0` otherwise)
(`chain.md:49`). -/
def ownerIdxNat {t : ℕ} (w : Word d t) (i : V) : ℕ :=
  if h : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty then (Classical.choose h).val else 0

open Classical in
/-- Assignment of exterior roots `X` to incident pivots in `barePath P w`: uses the unique side-slot
owner for every ordinary root (`chain.md:99`). -/
def ownerAsg {t : ℕ} (w : Word d t) (i : V) : V :=
  if h : ∃ k : Fin t, (SCInterp.slotsTo P w k i).Nonempty then
    pivAt P w (Classical.choose h)
  else if h2 : ∃ v ∈ (SCGreen.barePath P w).toFinset, P.GS.Adj v i then
    Classical.choose h2
  else P.root

/-- Root `i` has full degree `d + 1` in `P.GS` at every exterior vertex within `H`-distance `m`
(`chain.md:5`). -/
def FullFwdTree (l : List V) (m : ℕ) (i : V) : Prop :=
  ∀ v : V, (∃ p : (SCForest.exH P l).Walk i v, p.length ≤ m) → P.GS.degree v = d + 1

open Classical in
/-- Retained ordinary roots `Y`: ordinary roots at distance `≥ m + 2` from every chord endpoint and
having a full forward tree to depth `m` (`chain.md:5`). -/
def retainRoots {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) : Finset V :=
  (SCInterp.ordRoots P w).filter (fun i =>
    SCSparse.ChordFar (SCForest.exH P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) par {i} (m + 2) ∧
    FullFwdTree P (SCGreen.barePath P w) m i)

open Classical in
/-- Omission count `b_* = 2 + nExc + #(ordRoots \ retainRoots)` (`chain.md:5`, `chain.md:101`). -/
def bStar {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) : ℝ :=
  2 + (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ)

/-- Total vertex bias along the bare path `∑_{a ∈ P} vertexCost P a` (`cuts.md:284`). -/
def pathBias (l : List V) : ℝ :=
  ∑ a ∈ l.toFinset, vertexCost P a

end geom

/-! ## §2. Real root factors, chain expectations, and window expectations -/

section chain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real root factor `ℓ_y(σ) = 1 + y X(σ)` (`chain.md:5`, `sparse.md:9`). -/
def ellR (d : ℕ) (y : ℝ) (occ : Bool) : ℝ := 1 + y * SCSparse.xSpin d occ

/-- Admissible chain-chapter labelling: `u_i = p₀` on `Y` and `u_i ∈ [0, 1 - a]` on `X \ Y`
(`chain.md:5`, `chain.md:83`). -/
def ChainLabels (d : ℕ) (a : ℝ) (X Y : Finset V) (u : V → ℝ) : Prop :=
  (∀ i ∈ Y, u i = p0 d) ∧ (∀ i ∈ X \ Y, 0 ≤ u i ∧ u i ≤ 1 - a)

/-- Chain-modulated real labels `p₀ + c_{k(i)} (I_{k(i)} - p₀)` on `Y`, `u` off `Y` (`chain.md:51`). -/
def chainY (d : ℕ) (u : V → ℝ) (Y : Finset V) (kFun : V → ℕ) (cFun : ℕ → ℝ) {t : ℕ}
    (I : Fin t → Bool) (i : V) : ℝ :=
  if i ∈ Y then p0 d + cFun (kFun i) * (boolSeq I (kFun i) - p0 d) else u i

/-- Window coefficient `c_k = 1 - B_k` for raw bit string `b` (`chain.md:72`, `AHPivotData.winB`). -/
def winC (R : ℕ) {N : ℕ} (b : Fin N → Bool) (k : ℕ) : ℝ :=
  1 - winB R (boolSeq b) k

/-- Expectation under the stationary 2-state chain `AH.statLaw d t` (`chain.md:49`). -/
def statExp (d t : ℕ) (F : (Fin t → Bool) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, statLaw d t I * F I

/-- Independent Bernoulli(`s`) product law on `Fin N → Bool` (`chain.md:71`). -/
def bernBitLaw (s : ℝ) {N : ℕ} (b : Fin N → Bool) : ℝ :=
  ∏ q : Fin N, if b q then s else 1 - s

/-- Active retained roots `Y_I = {i ∈ Y | I_{k(i)} = 0}` (`chain.md:107`). -/
def activeY (Y : Finset V) (kFun : V → ℕ) {t : ℕ} (I : Fin t → Bool) : Finset V :=
  Y.filter (fun i => boolSeq I (kFun i) = 0)

/-- `J(ω) = E_I[F_ω((I_{k(i)})_i)]` (`chain.md:72`). -/
def Jval (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (ω : Finset V) : ℝ :=
  statExp d t (fun I =>
    (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re)

/-- Window-averaged expectation `E_{B,I}[F_ω(Y)]` (`chain.md:73`). -/
def winChainExp (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t R : ℕ) (s : ℝ) (ω : Finset V) : ℝ :=
  ∑ b : Fin (t + R) → Bool, bernBitLaw s b *
    statExp d t (fun I =>
      (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (winC R b) I))).re)

end chain

/-! ## §3. Neutral law, active law, auxiliary graph, and `(R7)`–`(R8)` quantities -/

section active

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neutral law `ν(ω) = P_{H, extAct u}(σ ∩ D = ω)` on `ω ⊆ D` (`chain.md:12`). -/
def nuLaw (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (D ω : Finset V) : ℝ :=
  SCClock.hcE H (SCArms.extAct d X u) univ (fun J => if J ∩ D = ω then 1 else 0)

/-- Expectation under the neutral observation law `ν` (`chain.md:12`). -/
def nuExp (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (D : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ ω ∈ D.powerset, nuLaw H X d u D ω * f ω

/-- Active normalization `N = E_ν[J]` (`chain.md:86`). -/
def auxN (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) : ℝ :=
  nuExp H X d u D (Jval H X d u Y D kFun t)

/-- Expectation under the active observation law `dν_a = J dν / N` (`chain.md:86`). -/
def nuActExp (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (f : Finset V → ℝ) : ℝ :=
  nuExp H X d u D (fun ω => Jval H X d u Y D kFun t ω * f ω) / auxN H X d u Y D kFun t

/-- Active marginal law of the pivot chain `I`: `statLaw(I) · E_ν[F_ω(y^I)] / N` (`chain.md:107`). -/
def activeLawI (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (I : Fin t → Bool) : ℝ :=
  statLaw d t I *
    nuExp H X d u D (fun ω =>
      (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re) /
    auxN H X d u Y D kFun t

/-- Expectation under the active pivot-chain marginal `activeLawI` (`chain.md:121`). -/
def activeExpI (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (f : (Fin t → Bool) → ℝ) : ℝ :=
  ∑ I : Fin t → Bool, activeLawI H X d u Y D kFun t I * f I

/-- Conditional active law of `I` given `ω`: `statLaw(I) · F_ω(y^I) / J(ω)` (`chain.md:130`). -/
def activeCondI (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (ω : Finset V) (I : Fin t → Bool) : ℝ :=
  statLaw d t I *
    (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re /
    Jval H X d u Y D kFun t ω

/-- Conditional occupancy `E_{G[T], b}[σ_i | σ_S = ω]` on an explicit vertex set `T` (`cuts.md:285`). -/
def condOccOn (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (T S ω : Finset V) (i : V) : ℝ :=
  SCClock.hcE G b T (fun J => if J ∩ S = ω then SCClock.occ i J else 0) /
    SCClock.hcE G b T (fun J => if J ∩ S = ω then 1 else 0)

/-- Symmetric difference distance `|a - b|` on `ℕ` (matching `SCSparse.lagD`). -/
def idxDist (a b : ℕ) : ℕ := a - b + (b - a)

/-- `M(I, ω) = ∑_{i ∈ Y_I} |g_i(y^I)|² + ∑_{i ≠ j ∈ Y_I} p^{|k(i)-k(j)|} |H_{ij}(y^I)|`
(`chain.md:130`). -/
def Mact (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) {t : ℕ} (I : Fin t → Bool) (ω : Finset V) : ℝ :=
  let F := SCSparse.Fw H X d u Y D ω
  let yI := SCSparse.cl (chainY d u Y kFun (fun _ => 1) I)
  let YI := activeY Y kFun I
  (∑ i ∈ YI, ‖SCSparse.gradLog F i yI‖ ^ 2) +
    ∑ i ∈ YI, ∑ j ∈ YI.erase i, (pd d) ^ idxDist (kFun i) (kFun j) * ‖SCSparse.hessLog F i j yI‖

/-- `Mbar(ω) = E_a[M(I, ω) | ω]` (`chain.md:130`). -/
def Mbar (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (ω : Finset V) : ℝ :=
  ∑ I : Fin t → Bool, activeCondI H X d u Y D kFun t ω I * Mact H X d u Y D kFun I ω

section auxgraph

variable {d : ℕ} (P : DirectedProblem V d)

/-- Auxiliary graph `G_a`: exterior `H`, the bare path edges among departed pivots, and the unique
retained attachments `v_{k(i)} — i` for `i ∈ Y`, intersected with `P.GS` (`chain.md:99`). -/
def auxG {t : ℕ} (w : Word d t) (Y : Finset V) : SimpleGraph V where
  Adj x y := P.GS.Adj x y ∧
    ((SCForest.exH P (SCGreen.barePath P w)).Adj x y ∨
      (∃ k : Fin (t - 1),
        (x = pivAt P w ⟨k.val, by omega⟩ ∧ y = pivAt P w ⟨k.val + 1, by omega⟩) ∨
        (y = pivAt P w ⟨k.val, by omega⟩ ∧ x = pivAt P w ⟨k.val + 1, by omega⟩)) ∨
      (x ∈ Y ∧ y = ownerAsg P w x) ∨
      (y ∈ Y ∧ x = ownerAsg P w y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h2 | ⟨k, h2 | h2⟩ | h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr (Or.inl ⟨k, Or.inr h2⟩)
    · exact Or.inr (Or.inl ⟨k, Or.inl h2⟩)
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inr (Or.inr (Or.inl h2))⟩⟩
  loopless := ⟨fun x h => P.GS.loopless.irrefl x h.1⟩

/-- Path degree of chronological pivot `k : Fin t` in the path `0 — … — (t - 1)` (`chain.md:100`). -/
def auxDegPath (t : ℕ) (k : Fin t) : ℕ :=
  (if 0 < k.val then 1 else 0) + (if k.val + 1 < t then 1 else 0)

open Classical in
/-- Number of retained roots in `Y` owned by chronological pivot `k : Fin t` (`chain.md:100`). -/
def auxDegY {t : ℕ} (w : Word d t) (Y : Finset V) (k : Fin t) : ℕ :=
  (Y.filter (fun i => ownerIdxNat P w i = k.val)).card

open Classical in
/-- Vertex activities of the auxiliary graph `G_a`: `λ_c q^{m_k}` on departed pivots, `rootAct(u_i)`
on omitted roots `X \ Y`, and `λ_c` elsewhere (`chain.md:100`). -/
def auxAct {t : ℕ} (w : Word d t) (u : V → ℝ) (Y : Finset V) (v : V) : ℝ :=
  if h : ∃ k : Fin t, pivAt P w k = v then
    let k := Classical.choose h
    lamc d * (qd d) ^ (d + 1 - auxDegPath t k - auxDegY P w Y k)
  else if v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y then
    SCArms.rootAct d (u v)
  else lamc d

open Classical in
/-- Auxiliary partition function `Z_a` including the omitted-root normalization factors
`∏_{i ∈ X \ Y} ℓ_{u_i}(0)` (`chain.md:101`). -/
def Za {t : ℕ} (w : Word d t) (u : V → ℝ) (Y : Finset V) : ℝ :=
  (∏ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, ellR d (u i) false) *
    SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))

/-- Exterior partition function `Z_e` with `ℓ_u` root factors on `X` (`chain.md:106`). -/
def Ze (l : List V) (u : V → ℝ) : ℝ :=
  SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) * SCScores.labF P l u

/-- Active bias sum `D_I = ∑_{i ∈ Y_I} |π_I σ_i - p|²` (`chain.md:119`). -/
def activeBiasSum {t : ℕ} (w : Word d t) (u : V → ℝ) (Y : Finset V) (I : Fin t → Bool) : ℝ :=
  let l := SCGreen.barePath P w
  let X := SCForest.exX P l
  let yI := chainY d u Y (ownerIdxNat P w) (fun _ => 1) I
  ∑ i ∈ activeY Y (ownerIdxNat P w) I,
    (SCClock.hcOcc P.GS (SCArms.extAct d X yI) (SCClkRows.extV P l) i - pd d) ^ 2

end auxgraph
end active

/-! ## §4. Frozen verbatim & INTERFACE-PENDING hypotheses -/

section pending

variable (d : ℕ)

/-- **FROZEN INTERFACE (`SPARSE-EMIT` `statChain_azuma`)** (`proof/sparse.md:259–260`,
`proof/chain.md:66`): copied verbatim from `frozen/sparseemit/SCSparseEmitDefs.lean` (sha256
`819ffa86804e948441ad51f4c3ff289a6a08bc05af9ac1bda4f09faa5bb39f17`, `SCSparseEmit.StatAzumaStmt d`,
definitionally equal by `rfl`). Already proved sorry-free in `SCSparseEmitN_stat_azuma.lean`. -/
def StatAzumaHyp : Prop :=
  ∀ (t : ℕ) (h : (Fin t → Bool) → ℝ) (C : Fin t → ℝ),
    (∀ l, 0 ≤ C l) →
    (∀ (I : Fin t → Bool) (l : Fin t) (b : Bool), |h (Function.update I l b) - h I| ≤ C l) →
    ∀ s : ℝ,
      statExp d t (fun I => Real.exp (s * (h I - statExp d t h))) ≤
        Real.exp (s ^ 2 * ((qd d)⁻¹ ^ 2 * ∑ l : Fin t, C l ^ 2) / 2)

/-- **FROZEN INTERFACE (CUTS-PIVOT (P22))** (`proof/cuts.md:283–288`): pivot-spin conditioning bound,
definitionally equal (`rfl`) to `SCCutsPivot.P22WordStmt d` (`frozen/cutspivot/SCCutsPivotDefs.lean`,
sha256 `82a54452…`), produced by `SCCutsPivot.p22_word`. -/
def P22Stmt : Prop :=
  ∃ c C c₁ C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < c₁ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c₁ C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          let l := SCGreen.barePath P (SCGreen.wpre w t ht)
          SCClock.hcE P.GS (fun _ => lamc d) P.S
              (fun I => Real.exp (c *
                ∑ a ∈ l.toFinset, if a ∈ I then 0 else
                  ∑ x ∈ (SCForest.exX P l).filter (fun x => P.GS.Adj a x),
                    (condOccOn P.GS (fun _ => lamc d) P.S l.toFinset (I ∩ l.toFinset) x -
                      pd d) ^ 2)) ≤
            Real.exp (C * (Z w + pathBias P l))

open Classical in
/-- **INTERFACE-PENDING (I4 neutral high power)** (`proof/interpolation.md:89`, `proof/chain.md:109`,
`reports/SCINTERP-design.md` §8 J11): at `x = w = 0` (all labels `p₀`), `H` has bounded `h`-th live
moment for any fixed `h > 0` (used at `h = 16`). Reconciled at SC-INTERP J11 extension. -/
def I4NeutralStmt : Prop :=
  ∀ h : ℝ, 0 < h → ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (n : ℕ), P.S.card ≤ n → P.DampSandwich Dp n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then
          mass d t * ‖SCInterp.Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h else 0) ≤
          (2 * (n : ℝ) + 2) ^ C

end pending

/-! ## §5. Target statement propositions -/

section targets

variable (d : ℕ) {mQ : ℕ} (Qd : Quadrature d mQ)

/-- **TARGET (R4)** (`proof/chain.md:71–81`): window average vs `(1 - s^R) log J(ω)` with `C/(R+1)`
independent of `R, m, s` and `o_{m,R}(1)` uniform in `s ∈ [0, 1]`. -/
def ChainR4Stmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (τ cZ CZ c' C₃ Ccore κ CR4 : ℝ) (m₀ : ℕ → ℝ → ℕ),
      0 < τ ∧ 0 < cZ ∧ 0 < c' ∧ 0 ≤ C₃ ∧ 0 ≤ Ccore ∧ 0 < κ ∧ 0 ≤ CR4 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
        ∀ N : ℕ, ∃ Zc : Word d N → ℝ, SCForest.IsCharge d N n cZ CZ Zc ∧
          ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
            let wt := SCGreen.wpre w t ht
            let l := SCGreen.barePath P wt
            let H := SCForest.exH P l
            let X := SCForest.exX P l
            ∀ par : V → Option V, SCForest.IsBFSForest H X par →
            ∀ (m : ℕ),
              let D := SCArms.crowdSet H X par L
              let Y := retainRoots P wt par m
              ∀ u : V → ℝ, ChainLabels d a X Y u →
                ∃ B : Finset V → ℝ,
                  (∀ ω, Zc w + ((X \ Y).card : ℝ) ≤ B ω) ∧
                  SCClock.hcE H (SCArms.extAct d X u) univ
                      (fun I => Real.exp (c' * B (I ∩ D))) ≤
                    Real.exp (C₃ * (Zc w + ((X \ Y).card : ℝ))) ∧
                  (∀ ω, SCSparse.CoreAt H X d par u Y D ω τ Ccore κ (B ω)) ∧
                  ∀ (R : ℕ) (η : ℝ), 1 ≤ R → 0 < η → m₀ R η ≤ m →
                    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ ω : Finset V,
                      |Real.log (winChainExp H X d u Y D (ownerIdxNat P wt) t R s ω) -
                        (1 - s ^ R) * Real.log (Jval H X d u Y D (ownerIdxNat P wt) t ω)| ≤
                        (CR4 / ((R : ℝ) + 1) + η) *
                          (B ω + ∑ i ∈ Y,
                            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2)

/-- **TARGET (R5) + (S15) enlargement** (`proof/chain.md:83–95, 167–168`): normalization, neutral
and active exponential moments of the `(S15)`-enlarged `Aext`, reciprocal bound with `Φ`, auxiliary
scalar ratio bound, and omission count bound. -/
def ChainR5Stmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (τ Ccore κ cZ CZ CΦ cA CA CS15 Cb CR0 : ℝ) (rb₀ m₀ : ℕ)
      (rf₀ : ℕ → ℕ) (Cbm : ℕ → ℝ),
      0 < τ ∧ 0 ≤ Ccore ∧ 0 < κ ∧ 0 < cZ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 ≤ CS15 ∧ 0 ≤ Cb ∧ 0 ≤ CR0 ∧
      (∀ m, 0 ≤ Cbm m) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich Dp n →
        ∀ t : ℕ,
          ∃ (Φ : Word d t → ℝ) (Zc : Word d t → (Fin t → Fin mQ) → ℝ),
            (∀ w, 1 ≤ Φ w) ∧
            (∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
            SCInterp.AugCharge Qd t n cZ CZ Zc ∧
            ∀ (w : Word d t), P.live w →
            ∀ par : V → Option V,
              SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) par →
            ∀ (m : ℕ), m₀ ≤ m →
              let l := SCGreen.barePath P w
              let H := SCForest.exH P l
              let X := SCForest.exX P l
              let D := SCArms.crowdSet H X par L
              let Y := retainRoots P w par m
              let bS := bStar P w par m
              let Z0 := fun ρ => Zc w ρ + bS + biasCharge P t w
              (∀ rf : ℕ, rf₀ m ≤ rf → bS ≤ Cbm m * (1 + P.dampCharge Dp rf t w)) ∧
              ∀ u : V → ℝ, ChainLabels d a X Y u →
                ∃ (B : Finset V → ℝ) (Aext : (Fin t → Fin mQ) → Finset V → ℝ),
                  let N := auxN H X d u Y D (ownerIdxNat P w) t
                  (∀ ω, 1 ≤ B ω) ∧
                  (∀ ρ ω,
                    B ω + ∑ i ∈ Y,
                      ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 ≤
                      Aext ρ ω) ∧
                  (∀ ω, SCSparse.CoreAt H X d par u Y D ω τ Ccore κ (B ω)) ∧
                  0 < N ∧
                  (∀ ω, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω) ∧
                  (∀ ρ, |Real.log N| ≤ CA * Z0 ρ) ∧
                  (∀ ρ, Real.log (nuExp H X d u D (fun ω => Real.exp (cA * Aext ρ ω))) +
                    Real.log (nuActExp H X d u Y D (ownerIdxNat P w) t
                      (fun ω => Real.exp (cA * Aext ρ ω))) ≤ CA * Z0 ρ) ∧
                  N⁻¹ ≤ Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) ∧
                  (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ≤
                    Real.exp (Cb * bS) / N ∧
                  (∀ ρ ω,
                    ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirD P Qd w ρ i : ℂ)‖ +
                      ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ CS15 * Aext ρ ω) ∧
                  (∀ ρ ω, ∀ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ,
                    |α₁| ≤ 1 → |β₁| ≤ 1 → |γ₁| ≤ 1 → |α₂| ≤ 1 → |β₂| ≤ 1 → |γ₂| ≤ 1 →
                    |∑ i ∈ Y, ∑ j ∈ Y,
                      (α₁ + β₁ * SCInterp.dirD P Qd w ρ i + γ₁ * SCInterp.dirE P Qd w ρ i) *
                      SCForest.NMat H X d par i j *
                      (α₂ + β₂ * SCInterp.dirD P Qd w ρ j + γ₂ * SCInterp.dirE P Qd w ρ j)| ≤
                      CS15 * Aext ρ ω)

/-- **TARGET BUNDLE for SC-V6** (`proof/chain.md` (R4)–(R5)+(S15); `proof/pivots.md` §2.2):
pairs `(R4)`, `(R5)`, `(S15)`, `CoreAt`, `(S6)`, and `omit_count` on the **exact same**
`Y = retainRoots P w par m`, `B`, `Aext`, `Φ`, and `Zc`. -/
def ChainBundleStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (τ Ccore C4 κ cZ CZ CΦ cA CA CR4 CS15 Cb CR0 : ℝ) (rb₀ m₀R5 : ℕ)
      (m₀R4 : ℕ → ℝ → ℕ) (rf₀ : ℕ → ℕ) (Cbm : ℕ → ℝ),
      0 < τ ∧ 0 ≤ Ccore ∧ 0 ≤ C4 ∧ 0 < κ ∧ 0 < cZ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 ≤ CR4 ∧ 0 ≤ CS15 ∧
      0 ≤ Cb ∧ 0 ≤ CR0 ∧ (∀ m, 0 ≤ Cbm m) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich Dp n →
        ∀ t : ℕ,
          ∃ (Φ : Word d t → ℝ) (Zc : Word d t → (Fin t → Fin mQ) → ℝ),
            (∀ w, 1 ≤ Φ w) ∧
            (∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
            SCInterp.AugCharge Qd t n cZ CZ Zc ∧
            ∀ (w : Word d t), P.live w →
            ∀ par : V → Option V,
              SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) par →
            ∀ (m : ℕ), m₀R5 ≤ m →
              let l := SCGreen.barePath P w
              let H := SCForest.exH P l
              let X := SCForest.exX P l
              let D := SCArms.crowdSet H X par L
              let Y := retainRoots P w par m
              let bS := bStar P w par m
              let Z0 := fun ρ => Zc w ρ + bS + biasCharge P t w
              (∀ rf : ℕ, rf₀ m ≤ rf → bS ≤ Cbm m * (1 + P.dampCharge Dp rf t w)) ∧
              ∀ u : V → ℝ, ChainLabels d a X Y u →
                ∃ (B : Finset V → ℝ) (Aext : (Fin t → Fin mQ) → Finset V → ℝ),
                  let N := auxN H X d u Y D (ownerIdxNat P w) t
                  (∀ ω, 1 ≤ B ω) ∧
                  (∀ ρ ω,
                    B ω + ∑ i ∈ Y,
                      ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 ≤
                      Aext ρ ω) ∧
                  (∀ ω, SCSparse.CoreAt H X d par u Y D ω τ Ccore κ (B ω)) ∧
                  (∀ ω, ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 ≤ C4 * B ω) ∧
                  (∀ ω, ∀ q : ℝ, 0 ≤ q → q < 1 →
                    ∑ i ∈ X, ∑ j ∈ X,
                      q ^ SCSparse.lagD l (ownerAsg P w) i j *
                        SCSparse.KMat H X d par 0 i j ≤ C4 / (1 - q) * B ω) ∧
                  (∀ (R : ℕ) (η : ℝ), 1 ≤ R → 0 < η → m₀R4 R η ≤ m →
                    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ ω : Finset V,
                      |Real.log (winChainExp H X d u Y D (ownerIdxNat P w) t R s ω) -
                        (1 - s ^ R) * Real.log (Jval H X d u Y D (ownerIdxNat P w) t ω)| ≤
                        (CR4 / ((R : ℝ) + 1) + η) *
                          (B ω + ∑ i ∈ Y,
                            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2)) ∧
                  0 < N ∧
                  (∀ ω, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω) ∧
                  (∀ ρ, |Real.log N| ≤ CA * Z0 ρ) ∧
                  (∀ ρ, Real.log (nuExp H X d u D (fun ω => Real.exp (cA * Aext ρ ω))) +
                    Real.log (nuActExp H X d u Y D (ownerIdxNat P w) t
                      (fun ω => Real.exp (cA * Aext ρ ω))) ≤ CA * Z0 ρ) ∧
                  N⁻¹ ≤ Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) ∧
                  (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ≤
                    Real.exp (Cb * bS) / N ∧
                  (∀ ρ ω,
                    ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirD P Qd w ρ i : ℂ)‖ +
                      ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ CS15 * Aext ρ ω) ∧
                  (∀ ρ ω, ∀ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ,
                    |α₁| ≤ 1 → |β₁| ≤ 1 → |γ₁| ≤ 1 → |α₂| ≤ 1 → |β₂| ≤ 1 → |γ₂| ≤ 1 →
                    |∑ i ∈ Y, ∑ j ∈ Y,
                      (α₁ + β₁ * SCInterp.dirD P Qd w ρ i + γ₁ * SCInterp.dirE P Qd w ρ i) *
                      SCForest.NMat H X d par i j *
                      (α₂ + β₂ * SCInterp.dirD P Qd w ρ j + γ₂ * SCInterp.dirE P Qd w ρ j)| ≤
                      CS15 * Aext ρ ω)

end targets

/-! ## §6. Node statement propositions (21 fine-grained nodes) -/

section nodes

variable (d : ℕ) {mQ : ℕ} (Qd : Quadrature d mQ)

/-- Node 1 (`retain_basic`, `chain.md:5–9`): basic subset, `ChordFar`, `FarFromD`, `LabelsAdm`,
and nonnegative exterior activity properties of `retainRoots`. -/
def RetainBasicStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (par : V → Option V) (m L : ℕ) (a : ℝ) (u : V → ℝ),
    let l := SCGreen.barePath P w
    let H := SCForest.exH P l
    let X := SCForest.exX P l
    let D := SCArms.crowdSet H X par L
    let Y := retainRoots P w par m
    Y ⊆ SCInterp.ordRoots P w ∧
    Y ⊆ X ∧
    SCSparse.ChordFar H X par Y (m + 2) ∧
    SCSparse.FarFromD H D Y ∧
    (0 < a → ChainLabels d a X Y u →
      SCArms.LabelsAdm (min a (1 - p0 d)) X Y Y u ∧
      (∀ v, 0 ≤ SCArms.extAct d X u v))

/-- Node 2 (`owner_props`, `chain.md:5, 99`): bare-path nodup/length/depSet, `ownerAsg` assignment,
unique path attachment of ordinary roots, multiplicity `≤ d - 1`, `lagD = Nat.dist`, and `pathBias`
vs `biasCharge`. -/
def OwnerPropsStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    P.bareLiveP t w →
      let l := SCGreen.barePath P w
      let X := SCForest.exX P l
      l.length = t + 1 ∧
      l.Nodup ∧
      l.toFinset = insert (SCInterp.termV P w) (depSet P w) ∧
      SCInterp.termV P w ∉ depSet P w ∧
      SCForest.IsAssignment P.GS l.toFinset X (ownerAsg P w) ∧
      (∀ i ∈ SCInterp.ordRoots P w, ∃ hk : ownerIdxNat P w i < t,
        ownerAsg P w i = pivAt P w ⟨ownerIdxNat P w i, hk⟩ ∧
        P.GS.Adj (ownerAsg P w i) i ∧
        ∀ v ∈ l.toFinset, P.GS.Adj v i ↔ v = ownerAsg P w i) ∧
      (∀ k : ℕ, ((SCInterp.ordRoots P w).filter (fun i => ownerIdxNat P w i = k)).card ≤ d - 1) ∧
      (∀ i ∈ SCInterp.ordRoots P w, ∀ j ∈ SCInterp.ordRoots P w,
        SCSparse.lagD l (ownerAsg P w) i j = idxDist (ownerIdxNat P w i) (ownerIdxNat P w j)) ∧
      (∀ {mQ : ℕ} (Qd : Quadrature d mQ) (ρ : Fin t → Fin mQ) (i : V),
        i ∈ SCInterp.ordRoots P w →
          |SCInterp.dirD P Qd w ρ i| ≤ 1 ∧ |SCInterp.dirE P Qd w ρ i| ≤ 1) ∧
      (P.live w → pathBias P l = biasCharge P t w + vertexCost P (SCInterp.termV P w) ∧
        vertexCost P (SCInterp.termV P w) ≤ (d : ℝ) + 2)

/-- Node 3 (`omit_count`, `chain.md:5–7`): omission count `b_* ≤ C_m (1 + R_t^{(rf)})`. -/
def OmitCountStmt : Prop :=
  ∀ m : ℕ, ∃ (rf₀ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ),
      (∀ v, 0 ≤ Dp v) → ∀ rf : ℕ, rf₀ ≤ rf → ∀ (t : ℕ) (w : Word d t), P.live w →
        ∀ par : V → Option V,
          SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par →
          bStar P w par m ≤ C * (1 + P.dampCharge Dp rf t w)

/-- Node 4 (`mu_small`, `chain.md:22`): `‖gradLog F_ω i (cl u)‖ ≤ C / √(m + 1)` on retained roots. -/
def MuSmallStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
      P.bareLiveP t w →
      let l := SCGreen.barePath P w
      let H := SCForest.exH P l
      let X := SCForest.exX P l
      ∀ (par : V → Option V) (L m : ℕ), SCForest.IsBFSForest H X par →
        let D := SCArms.crowdSet H X par L
        let Y := retainRoots P w par m
        ∀ (u : V → ℝ), (∀ i ∈ Y, u i = p0 d) → (∀ i ∈ X \ Y, 0 ≤ u i ∧ u i ≤ 1) →
          ∀ ω : Finset V, ∀ i ∈ Y,
            ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
              C / Real.sqrt ((m : ℝ) + 1)

/-- Node 5 (`r1_cube`, `chain.md:15–41`): `(R1)` uniform cube smallness and Hessian/gradient
variation from `CoreAt`, `ChordFar (m + 2)`, and `mu_small`. -/
def R1CubeStmt : Prop :=
  ∀ (Ccore κ Cμ : ℝ), 0 ≤ Ccore → 0 < κ → 0 ≤ Cμ →
    ∃ η₁ : ℕ → ℝ, (∀ m, 0 ≤ η₁ m) ∧ (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, η₁ m ≤ ε) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V) (u : V → ℝ) (Y D ω : Finset V)
        (τ Bω : ℝ) (m : ℕ),
        Y ⊆ X →
        SCSparse.ChordFar H X par Y (m + 2) →
        SCSparse.FarFromD H D Y →
        (∀ i ∈ Y, u i = p0 d) →
        (∀ v, 0 ≤ SCArms.extAct d X u v) →
        0 < τ →
        0 ≤ Bω →
        SCSparse.CoreAt H X d par u Y D ω τ Ccore κ Bω →
        (∀ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
          Cμ / Real.sqrt ((m : ℝ) + 1)) →
          let F := SCSparse.Fw H X d u Y D ω
          let A := Bω + ∑ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2
          SCSparse.IsMultiAffine Y F ∧
          F (SCSparse.cl u) = 1 ∧
          (∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
            (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re) ∧
          (∀ i ∈ Y, ∀ j ∈ Y, SCSparse.hessLog F i j (SCSparse.cl u) =
            SCSparse.hessLog F j i (SCSparse.cl u)) ∧
          (∀ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ≤ η₁ m) ∧
          (∀ i ∈ Y, ∑ j ∈ Y.erase i, ‖SCSparse.hessLog F i j (SCSparse.cl u)‖ ≤ η₁ m) ∧
          (∑ i ∈ Y, (∑ j ∈ Y, ‖SCSparse.hessLog F i j (SCSparse.cl u)‖) ^ 2 ≤ η₁ m * A) ∧
          (∃ M : V → V → ℝ, (∀ i j, 0 ≤ M i j) ∧
            (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y, ∀ j ∈ Y,
              ‖SCSparse.hessLog F i j (SCSparse.cl y) -
                SCSparse.hessLog F i j (SCSparse.cl u)‖ ≤ M i j) ∧
            ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ η₁ m * A) ∧
          (∃ gM : V → ℝ, (∀ i, 0 ≤ gM i) ∧
            (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
              ‖SCSparse.gradLog F i (SCSparse.cl y) -
                SCSparse.gradLog F i (SCSparse.cl u)‖ ≤ gM i) ∧
            ∑ i ∈ Y, gM i ^ 2 ≤ η₁ m * A)

/-- Node 6 (`r2_quad`, `chain.md:41–44`): graph-free uniform quadratic expansion of `log F` on
the real cube `[0, 1]^Y`. -/
def R2QuadStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Y : Finset V) (F : (V → ℂ) → ℂ)
    (u : V → ℝ) (M : V → V → ℝ) (E_tot : ℝ),
    SCSparse.IsMultiAffine Y F →
    (∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) →
    F (SCSparse.cl u) = 1 →
    (∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
      (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re) →
    (∀ i j, 0 ≤ M i j) →
    (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y, ∀ j ∈ Y,
      ‖SCSparse.hessLog F i j (SCSparse.cl y) -
        SCSparse.hessLog F i j (SCSparse.cl u)‖ ≤ M i j) →
    ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ E_tot →
    ∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
      |Real.log (F (SCSparse.cl y)).re -
        (∑ i ∈ Y, (SCSparse.gradLog F i (SCSparse.cl u)).re * (y i - u i) +
          (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y,
            (SCSparse.hessLog F i j (SCSparse.cl u)).re * (y i - u i) * (y j - u j))| ≤
        (1 / 2 : ℝ) * E_tot

/-- Node 7 (`stat_chain_cov`, `chain.md:49–50`): mean `p₀` and covariance
`p₀(1 - p₀)(-p)^{|j-k|}` of `AH.statLaw`. -/
def StatChainCovStmt : Prop :=
  ∀ (t : ℕ) (j k : Fin t),
    statExp d t (fun I => boolSeq I j.val) = p0 d ∧
    statExp d t (fun I => (boolSeq I j.val - p0 d) * (boolSeq I k.val - p0 d)) =
      p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist j.val k.val

/-- Node 8 (`stat_chain_bd`, `chain.md:64`): bounded-difference exponential moment under
`AH.statLaw` via 1-step coalescence coupling and `SCProb.azuma_doob`. -/
def StatChainBdStmt : Prop :=
  ∀ (t : ℕ) (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ),
    (∀ k, 0 ≤ c k) →
    (∀ I k a, |f (Function.update I k a) - f I| ≤ c k) →
    ∀ s : ℝ,
      Real.log (statExp d t (fun I => Real.exp (s * (f I - statExp d t f)))) ≤
        s ^ 2 / (2 * (qd d) ^ 2) * ∑ k : Fin t, c k ^ 2

/-- Node 9 (`tilted_chain_mix`, `chain.md:55–61`): Dobrushin contraction and centered third-moment
bound for the exponentially tilted 2-state Markov chain. -/
def TiltedChainMixStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ℕ) (h : Fin t → ℝ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ 1 → (∀ k, |h k| ≤ ξ) →
      let L : (Fin t → Bool) → ℝ := fun I => ∑ k : Fin t, h k * (boolSeq I k.val - p0 d)
      |Real.log (statExp d t (fun I => Real.exp (L I))) -
        (1 / 2 : ℝ) * statExp d t (fun I => L I ^ 2)| ≤ C * ξ * ∑ k : Fin t, h k ^ 2

/-- Node 10 (`r3_chain`, `chain.md:49–69`): graph-free `(R3)` stationary-chain log expectation with
deterministic weights `c_k ∈ [0, 1]`. -/
def R3ChainStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (Y : Finset V) (t : ℕ) (kFun : V → ℕ)
      (F : (V → ℂ) → ℂ) (u : V → ℝ) (M : V → V → ℝ) (A δ ξ : ℝ),
      (∀ i ∈ Y, kFun i < t) →
      (∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d) →
      (∀ i ∈ Y, u i = p0 d) →
      SCSparse.IsMultiAffine Y F →
      F (SCSparse.cl u) = 1 →
      (∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
        (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re) →
      0 ≤ A → 0 ≤ δ → 0 ≤ ξ → ξ ≤ 1 →
      (∀ i j, 0 ≤ M i j) →
      (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y, ∀ j ∈ Y,
        ‖SCSparse.hessLog F i j (SCSparse.cl y) -
          SCSparse.hessLog F i j (SCSparse.cl u)‖ ≤ M i j) →
      ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ δ * A →
      (∀ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ≤ ξ) →
      ∑ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ A →
      ∑ i ∈ Y, (∑ j ∈ Y, ‖SCSparse.hessLog F i j (SCSparse.cl u)‖) ^ 2 ≤ ξ * A →
      (∀ i ∈ Y, ∀ j ∈ Y, SCSparse.hessLog F i j (SCSparse.cl u) =
        SCSparse.hessLog F j i (SCSparse.cl u)) →
      ∀ cFun : ℕ → ℝ, (∀ k, 0 ≤ cFun k ∧ cFun k ≤ 1) →
        |Real.log (statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun cFun I))).re)) -
          (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i,
            ((SCSparse.hessLog F i j (SCSparse.cl u)).re +
              (SCSparse.gradLog F i (SCSparse.cl u)).re *
                (SCSparse.gradLog F j (SCSparse.cl u)).re) *
            cFun (kFun i) * cFun (kFun j) *
            (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤
          (δ + C * (ξ + Real.sqrt ξ)) * A

/-- Node 11 (`win_cov_bound`, `chain.md:75`): window covariance error
`|E[(1 - B_j)(1 - B_k)] - (1 - s^R)| ≤ |j - k| / (R + 1)`. -/
def WinCovBoundStmt : Prop :=
  ∀ (t R : ℕ), 1 ≤ R → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ j k : ℕ, j < t → k < t →
    |∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b j * winC R b k) - (1 - s ^ R)| ≤
      (idxDist j k : ℝ) / ((R : ℝ) + 1)

/-- Node 12 (`r4_window`, `chain.md:71–81`): pointwise `(R4)` from `CoreAt`, `(S6)` lag sum at
`q = (1 + p)/2`, and `mu_small`, with `CR4` independent of `R, m, s`. -/
def R4WindowStmt : Prop :=
  ∀ (Ccore κ Cμ Clag : ℝ), 0 ≤ Ccore → 0 < κ → 0 ≤ Cμ → 0 ≤ Clag →
    ∃ (CR4 : ℝ) (m₀ : ℕ → ℝ → ℕ), 0 ≤ CR4 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V) (u : V → ℝ) (Y D ω : Finset V)
        (kFun : V → ℕ) (t : ℕ) (τ Bω : ℝ) (m : ℕ),
        Y ⊆ X →
        (∀ i ∈ Y, kFun i < t) →
        (∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d) →
        SCSparse.ChordFar H X par Y (m + 2) →
        SCSparse.FarFromD H D Y →
        (∀ i ∈ Y, u i = p0 d) →
        (∀ v, 0 ≤ SCArms.extAct d X u v) →
        0 < τ →
        0 ≤ Bω →
        SCSparse.CoreAt H X d par u Y D ω τ Ccore κ Bω →
        (∀ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
          Cμ / Real.sqrt ((m : ℝ) + 1)) →
        (∑ i ∈ Y, ∑ j ∈ Y.erase i,
          ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) * SCSparse.KMat H X d par 0 i j ≤
            Clag * Bω) →
        ∀ (R : ℕ) (η : ℝ), 1 ≤ R → 0 < η → m₀ R η ≤ m →
          ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            |Real.log (winChainExp H X d u Y D kFun t R s ω) -
              (1 - s ^ R) * Real.log (Jval H X d u Y D kFun t ω)| ≤
              (CR4 / ((R : ℝ) + 1) + η) *
                (Bω + ∑ i ∈ Y,
                  ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2)

open Classical in
/-- Node 13 (`aux_graph_id`, `chain.md:99–110`): exact auxiliary-graph identity `Z_a = q^{-t} Z_e N / c_*`
(`1 ≤ t`), comparison with `Z(G)` and `Hlab`, and pivot marginal / conditional identification. -/
def AuxGraphIdStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ Cb : ℝ, 0 ≤ Cb ∧ (∀ a₁ : ℝ, 0 < a₁ → a₁ ≤ a → ∃ CH : ℝ, 0 ≤ CH ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
      P.bareLiveP t w →
      let l := SCGreen.barePath P w
      let H := SCForest.exH P l
      let X := SCForest.exX P l
      ∀ (par : V → Option V) (L m : ℕ), SCForest.IsBFSForest H X par →
        let D := SCArms.crowdSet H X par L
        let Y := retainRoots P w par m
        let bS := bStar P w par m
        ∀ u : V → ℝ, ChainLabels d a X Y u →
          let N := auxN H X d u Y D (ownerIdxNat P w) t
          0 < N ∧
          (∀ ω, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω) ∧
          (1 ≤ t →
            Za P w u Y = (qd d)⁻¹ ^ t * Ze P l u * N / cstar d ∧
            Real.exp (-(Cb * bS)) ≤ Za P w u Y / CritFPTAS.Z P.G (lamc d) P.S ∧
            Za P w u Y / CritFPTAS.Z P.G (lamc d) P.S ≤ Real.exp (Cb * bS) ∧
            ∀ I : Fin t → Bool,
              activeLawI H X d u Y D (ownerIdxNat P w) t I =
                SCClock.hcE (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
                  (fun K => if ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k then 1 else 0)) ∧
          Real.exp (-(Cb * bS)) / N ≤
            (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ∧
          (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ≤
            Real.exp (Cb * bS) / N ∧
          ∀ (Dp : V → ℝ) (rb bexp : ℕ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
            ∀ (lab : Fin t → Fin d → ℝ) (v : V → ℝ),
              (∀ k s, 0 ≤ lab k s ∧ lab k s ≤ 1 - a₁) →
              (∀ i ∈ Y, 0 ≤ v i ∧ v i ≤ 1 - a₁) →
              (∀ i ∈ X \ Y, v i = u i) →
              (∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y,
                slotAt P w k s = some i → lab k s = v i) →
              Real.exp (-(CH * bS)) * (SCInterp.Kext P Dp rb bexp w * SCScores.labF P l v) ≤
                ‖SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖ ∧
              ‖SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖ ≤
                Real.exp (CH * bS) * (SCInterp.Kext P Dp rb bexp w * SCScores.labF P l v))

/-- Node 14 (`occ_lip_covsum`, `chain.md:113–114`): changing root activities in `X` within `[0, λ_c]`
changes the `ℓ¹` occupancy vector on `X` by at most `C` times the number of altered roots. -/
def OccLipCovsumStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
      P.bareLiveP t w →
      let l := SCGreen.barePath P w
      let X := SCForest.exX P l
      ∀ (T : Finset V) (b₀ b₁ : V → ℝ),
        T ⊆ SCClkRows.extV P l →
        (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
        (∀ v, 0 ≤ b₁ v ∧ b₁ v ≤ lamc d) →
        (∀ v, v ∉ X → b₀ v = b₁ v) →
        ∑ i ∈ X, |SCClock.hcOcc P.GS b₁ T i - SCClock.hcOcc P.GS b₀ T i| ≤
          C * ((X.filter (fun v => b₀ v ≠ b₁ v)).card : ℝ)

/-- Node 15 (`r6_mean_score`, `chain.md:110–115`): `(R6)` neutral mean score bound
`‖E_ν μ‖² ≤ C (Z' + log⁺ N)`. -/
def R6MeanScoreStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ cZ6 CZ6 C6 : ℝ, 0 < cZ6 ∧ 0 ≤ C6 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
      P.S.card ≤ n → P.DampSandwich Dp n →
      ∀ t : ℕ, ∃ Z6 : Word d t → ℝ, SCForest.IsCharge d t n cZ6 CZ6 Z6 ∧
        ∀ (w : Word d t), P.live w →
        ∀ (par : V → Option V) (L m : ℕ),
          SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par →
          let l := SCGreen.barePath P w
          let H := SCForest.exH P l
          let X := SCForest.exX P l
          let D := SCArms.crowdSet H X par L
          let Y := retainRoots P w par m
          ∀ u : V → ℝ, ChainLabels d a X Y u →
            ∑ i ∈ Y, (nuExp H X d u D (fun ω =>
                (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)).re)) ^ 2 ≤
              C6 * (Z6 w + bStar P w par m +
                max 0 (Real.log (auxN H X d u Y D (ownerIdxNat P w) t)))

/-- Node 16 (`r7_active_bias`, `chain.md:119–128`): `(R7)` active exponential moment of `D_I`. -/
def R7ActiveBiasStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c7 C7 cZ7 CZ7 : ℝ, 0 < c7 ∧ 0 ≤ C7 ∧ 0 < cZ7 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n →
      ∀ t : ℕ, ∃ Z7 : Word d t → ℝ, SCForest.IsCharge d t n cZ7 CZ7 Z7 ∧
        ∀ (w : Word d t), P.live w →
        ∀ (par : V → Option V) (L m : ℕ),
          SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par →
          let l := SCGreen.barePath P w
          let H := SCForest.exH P l
          let X := SCForest.exX P l
          let D := SCArms.crowdSet H X par L
          let Y := retainRoots P w par m
          ∀ u : V → ℝ, ChainLabels d a X Y u →
            Real.log (activeExpI H X d u Y D (ownerIdxNat P w) t
                (fun I => Real.exp (c7 * activeBiasSum P w u Y I))) ≤
              C7 * (Z7 w + bStar P w par m + biasCharge P t w)

/-- Node 17 (`fw_active_id`, `chain.md:133–139`): active-set identities for `gradLog` and `hessLog`
of `Fw` at `y^I` on `Y_I`. -/
def FwActiveIdStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y D ω : Finset V) (a : ℝ) (u : V → ℝ) (kFun : V → ℕ) {t : ℕ} (I : Fin t → Bool),
    0 < a → Y ⊆ X → SCSparse.FarFromD H D Y → ChainLabels d a X Y u →
      let yI := chainY d u Y kFun (fun _ => 1) I
      let YI := activeY Y kFun I
      SCArms.LabelsAdm (min a (1 - p0 d)) X YI Y yI ∧
      (∀ i ∈ YI,
        SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl yI) =
          (((pd d - SCClock.hcOcc H (SCArms.extAct d X yI)
            (SCArms.jSet H (SCArms.extAct d X yI) D ω) i) / qd d : ℝ) : ℂ)) ∧
      (ω ⊆ D → IsIndep H ω → ∀ i ∈ YI,
        SCClock.hcOcc H (SCArms.extAct d X yI) (SCArms.jSet H (SCArms.extAct d X yI) D ω) i =
          SCInterp.condOcc H (SCArms.extAct d X yI) D ω i) ∧
      (∀ i ∈ YI, ∀ j ∈ YI,
        SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl yI) =
          SCSparse.hessLog (SCSparse.Fw H X d yI YI D ω) i j (SCSparse.cl yI))

/-- Node 18 (`r8_active_M`, `chain.md:130–142`): `(R8)` active exponential moment of `Mbar`. -/
def R8ActiveMStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ c8 C8 cZ8 CZ8 : ℝ, 0 < c8 ∧ 0 ≤ C8 ∧ 0 < cZ8 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n →
        ∀ t : ℕ, ∃ Z8 : Word d t → ℝ, SCForest.IsCharge d t n cZ8 CZ8 Z8 ∧
          ∀ (w : Word d t), P.live w →
          ∀ (par : V → Option V) (m : ℕ),
            SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) par →
            let l := SCGreen.barePath P w
            let H := SCForest.exH P l
            let X := SCForest.exX P l
            let D := SCArms.crowdSet H X par L
            let Y := retainRoots P w par m
            ∀ u : V → ℝ, ChainLabels d a X Y u →
              Real.log (nuActExp H X d u Y D (ownerIdxNat P w) t
                  (fun ω => Real.exp (c8 * Mbar H X d u Y D (ownerIdxNat P w) t ω))) ≤
                C8 * (Z8 w + bStar P w par m + biasCharge P t w)

/-- Node 19 (`r9_pointwise`, `chain.md:144–152`): pointwise `(R9)` bound
`‖μ‖² + |log J(ω)| ≤ C Mbar(ω) + η₉(m) B_ω`. -/
def R9PointwiseStmt : Prop :=
  ∀ (Ccore κ Cμ : ℝ), 0 ≤ Ccore → 0 < κ → 0 ≤ Cμ →
    ∃ (C9 : ℝ) (m₀ : ℕ) (η₉ : ℕ → ℝ),
      0 ≤ C9 ∧ (∀ m, 0 ≤ η₉ m) ∧ (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ, ∀ m ≥ m₁, η₉ m ≤ ε) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (X : Finset V) (par : V → Option V) (u : V → ℝ) (Y D ω : Finset V)
        (kFun : V → ℕ) (t : ℕ) (τ Bω : ℝ) (m : ℕ),
        m₀ ≤ m →
        Y ⊆ X →
        (∀ i ∈ Y, kFun i < t) →
        (∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d) →
        SCSparse.ChordFar H X par Y (m + 2) →
        SCSparse.FarFromD H D Y →
        (∀ i ∈ Y, u i = p0 d) →
        (∀ v, 0 ≤ SCArms.extAct d X u v) →
        0 < τ →
        0 ≤ Bω →
        SCSparse.CoreAt H X d par u Y D ω τ Ccore κ Bω →
        (∀ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
          Cμ / Real.sqrt ((m : ℝ) + 1)) →
        (∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2) +
          |Real.log (Jval H X d u Y D kFun t ω)| ≤
          C9 * Mbar H X d u Y D kFun t ω + η₉ m * Bω

/-- Node 20 (`r5_close`, `chain.md:154–166`): §4.3 KL closure giving `(R5)` before the `(S15)`
enlargement plus the `(1 + τ₀)` density moment and the shared `B` with `CoreAt` and `(S6)`. -/
def R5CloseStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (τ Ccore C4 κ cZ CZ CΦ cA CA Cb CR0 τ₀ Cmom : ℝ) (rb₀ m₀ : ℕ),
      0 < τ ∧ 0 ≤ Ccore ∧ 0 ≤ C4 ∧ 0 < κ ∧ 0 < cZ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 ≤ Cb ∧ 0 ≤ CR0 ∧
      0 < τ₀ ∧ 0 ≤ Cmom ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich Dp n →
        ∀ t : ℕ,
          ∃ (Φ Zc : Word d t → ℝ),
            (∀ w, 1 ≤ Φ w) ∧
            (∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
            SCForest.IsCharge d t n cZ CZ Zc ∧
            ∀ (w : Word d t), P.live w →
            ∀ par : V → Option V,
              SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) par →
            ∀ (m : ℕ), m₀ ≤ m →
              let l := SCGreen.barePath P w
              let H := SCForest.exH P l
              let X := SCForest.exX P l
              let D := SCArms.crowdSet H X par L
              let Y := retainRoots P w par m
              let bS := bStar P w par m
              let Z0 := Zc w + bS + biasCharge P t w
              ∀ u : V → ℝ, ChainLabels d a X Y u →
                ∃ B : Finset V → ℝ,
                  let N := auxN H X d u Y D (ownerIdxNat P w) t
                  let A := fun ω => B ω + ∑ i ∈ Y,
                    ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2
                  (∀ ω, 1 ≤ B ω) ∧
                  (∀ ω, SCSparse.CoreAt H X d par u Y D ω τ Ccore κ (B ω)) ∧
                  (∀ ω, ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 ≤ C4 * B ω) ∧
                  (∀ ω, ∀ q : ℝ, 0 ≤ q → q < 1 →
                    ∑ i ∈ X, ∑ j ∈ X,
                      q ^ SCSparse.lagD l (ownerAsg P w) i j *
                        SCSparse.KMat H X d par 0 i j ≤ C4 / (1 - q) * B ω) ∧
                  0 < N ∧
                  (∀ ω, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω) ∧
                  |Real.log N| ≤ CA * Z0 ∧
                  Real.log (nuExp H X d u D (fun ω => Real.exp (cA * A ω))) +
                    Real.log (nuActExp H X d u Y D (ownerIdxNat P w) t
                      (fun ω => Real.exp (cA * A ω))) ≤ CA * Z0 ∧
                  nuExp H X d u D (fun ω =>
                    (Jval H X d u Y D (ownerIdxNat P w) t ω / N) ^ (1 + τ₀)) ≤
                    Real.exp (Cmom * Z0) ∧
                  N⁻¹ ≤ Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) ∧
                  (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ≤
                    Real.exp (Cb * bS) / N

/-- Node 21 (`s15_enlarge`, `chain.md:167–168`): `(S15)` enlargement of `A` to `Aext` preserving
`(R5)`, `CoreAt`, and `(S6)`. -/
def S15EnlargeStmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ (τ Ccore C4 κ cZ CZ CΦ cA CA CS15 Cb CR0 : ℝ) (rb₀ m₀ : ℕ),
      0 < τ ∧ 0 ≤ Ccore ∧ 0 ≤ C4 ∧ 0 < κ ∧ 0 < cZ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 ≤ CS15 ∧
      0 ≤ Cb ∧ 0 ≤ CR0 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (n : ℕ),
        P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich Dp n →
        ∀ t : ℕ,
          ∃ (Φ : Word d t → ℝ) (Zc : Word d t → (Fin t → Fin mQ) → ℝ),
            (∀ w, 1 ≤ Φ w) ∧
            (∑ w : Word d t, mass d t * Φ w ^ 16 ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
            SCInterp.AugCharge Qd t n cZ CZ Zc ∧
            ∀ (w : Word d t), P.live w →
            ∀ par : V → Option V,
              SCForest.IsBFSForest (SCForest.exH P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w)) par →
            ∀ (m : ℕ), m₀ ≤ m →
              let l := SCGreen.barePath P w
              let H := SCForest.exH P l
              let X := SCForest.exX P l
              let D := SCArms.crowdSet H X par L
              let Y := retainRoots P w par m
              let bS := bStar P w par m
              let Z0 := fun ρ => Zc w ρ + bS + biasCharge P t w
              ∀ u : V → ℝ, ChainLabels d a X Y u →
                ∃ (B : Finset V → ℝ) (Aext : (Fin t → Fin mQ) → Finset V → ℝ),
                  let N := auxN H X d u Y D (ownerIdxNat P w) t
                  (∀ ω, 1 ≤ B ω) ∧
                  (∀ ρ ω,
                    B ω + ∑ i ∈ Y,
                      ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 ≤
                      Aext ρ ω) ∧
                  (∀ ω, SCSparse.CoreAt H X d par u Y D ω τ Ccore κ (B ω)) ∧
                  (∀ ω, ∑ i ∈ X, SCSparse.kStar H X d par 0 i ^ 2 ≤ C4 * B ω) ∧
                  (∀ ω, ∀ q : ℝ, 0 ≤ q → q < 1 →
                    ∑ i ∈ X, ∑ j ∈ X,
                      q ^ SCSparse.lagD l (ownerAsg P w) i j *
                        SCSparse.KMat H X d par 0 i j ≤ C4 / (1 - q) * B ω) ∧
                  0 < N ∧
                  (∀ ω, 0 < Jval H X d u Y D (ownerIdxNat P w) t ω) ∧
                  (∀ ρ, |Real.log N| ≤ CA * Z0 ρ) ∧
                  (∀ ρ, Real.log (nuExp H X d u D (fun ω => Real.exp (cA * Aext ρ ω))) +
                    Real.log (nuActExp H X d u Y D (ownerIdxNat P w) t
                      (fun ω => Real.exp (cA * Aext ρ ω))) ≤ CA * Z0 ρ) ∧
                  N⁻¹ ≤ Φ w * Real.exp (Cb * bS + CR0 * (1 + P.dampCharge Dp rb₀ t w)) ∧
                  (qd d)⁻¹ ^ t * Ze P l u / (cstar d * CritFPTAS.Z P.G (lamc d) P.S) ≤
                    Real.exp (Cb * bS) / N ∧
                  (∀ ρ ω,
                    ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirD P Qd w ρ i : ℂ)‖ +
                      ‖∑ i ∈ Y, SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u) *
                        (SCInterp.dirE P Qd w ρ i : ℂ)‖ ≤ CS15 * Aext ρ ω) ∧
                  (∀ ρ ω, ∀ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ,
                    |α₁| ≤ 1 → |β₁| ≤ 1 → |γ₁| ≤ 1 → |α₂| ≤ 1 → |β₂| ≤ 1 → |γ₂| ≤ 1 →
                    |∑ i ∈ Y, ∑ j ∈ Y,
                      (α₁ + β₁ * SCInterp.dirD P Qd w ρ i + γ₁ * SCInterp.dirE P Qd w ρ i) *
                      SCForest.NMat H X d par i j *
                      (α₂ + β₂ * SCInterp.dirD P Qd w ρ j + γ₂ * SCInterp.dirE P Qd w ρ j)| ≤
                      CS15 * Aext ρ ω)

end nodes

end SCChain
end CritFPTAS
