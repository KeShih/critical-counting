import CritFPTAS.sncubeFinal
import CritFPTAS.snprobFinal
import CritFPTAS.d6phi3Final
import CritFPTAS.AHRDv2Model
import CritFPTAS.SCGeomClass
import CritFPTAS.SCGeomDefs
import CritFPTAS.SCGeomH95
import CritFPTAS.SCGeomG11
import CritFPTAS.SCGeomCount
import CritFPTAS.SCStopsDefs
import CritFPTAS.SCWordsLocal
import CritFPTAS.SCWordsDefs

/-!
# SC-B25: definitions, statement abbreviations, and upstream interfaces (`SCB25Defs`, sorry-free)

Obligation `scb25` (DAG node `SC-B25`, `K-BD` + `LEMMA-S` + `PI-COUNT` + `PREDX` + `PRED-C` +
`(B27)`–`(B30)` + `P-4'`). Design log: `formalization/reports/SCB25-design.md`.

Sources: `proof/combination.md` §§1–3 (lines 1–118), `proof/placement.md` §§1–4,
`proof/ties.md` §§1–3, `proof/words.md` §§1, 5, `proof/shortening.md` §§1–4; probes 1–3
(`PRED-VERDICT.md`, `A2-VERDICT.md`, `A5-VERDICT.md`, `A6A4-VERDICT.md`, `W3X-VERDICT.md`).

This module is **sorry-free**. Every open proof obligation lives in `SCB25Nodes.lean` (frozen
skeleton) and every target theorem is assembled in `SCB25.lean`.

## Upstream interfaces (LOCAL_WORKFLOW §4c)
* **Root (imported directly):** `SCCube.{b20, b21, b24, m2, m4_two}`, `SCProb.{azumaW,
  hoeffding_step, ex_sq_mul_le}`, `SC.Z12.{z12_law, z12_mean, z12_bound}`,
  `SC.Phi.{PermOf, identP, obsOf, Xobs, optFormI, ItemValid, Del3, mem_Del3, card_Xobs_le,
  z12Avg_eq_zDirect}`, `DirectedProblem.{GS, GS_degree_le, live_bare, dampU_bounds}`,
  `AH.{liveMass, postW, postW_nonneg, postW_sum, cstar, maskV, maskBare, bareE}`,
  `Probe2A2.{ArrowData, CompSys}`.
* **Frozen upstream (sorry-free Defs/proved modules imported; open theorems copied verbatim):**
  `SCGeomNodes.lean` (sha256 `d65833f6…`: `g5_root`, `g5_chain`, `g5_second_chain`; proved
  `SCGeomClass.m2_geom`, `SCGeomShape.h101_shape`, `SCGeomH95.h95_shape`, `SCGeomG11`,
  `SCGeomCount.count_graded` imported directly); `SCWordsNodes.lean` (sha256 `07b03cca…`:
  `w3_forall`, `w9_witness`; proved `SCWordsLocal.w9_forall` imported directly);
  `SCStopsDefs.lean` (sha256 `ef8ab0ed…`, `SCStopsV1.lean` sha256 `e1ee272a…`: `U7M3Stmt`).
* **INTERFACE-PENDING (not yet frozen):** `SC-B26` (`B26IntIface`), `SC-PLACEMENT`
  (`B22CancelIface`, `B23DecayIface`), `SC-SHORTENING` (`Z9Iface`, `Z10Iface`, `Z11Iface`,
  `I4G9Iface`), `SC-TIES` (`M4CountIface`).
* **v2 (statement review 2026-12-25, `SCB25-design.md` §9):** `TiesPerTypeIface` is SC-TIES's frozen
  `H60Stmt` part-2 shape with the additive budget `b60`. `B23DecayIface`, `ShorteningRemIface`,
  `I4G9Iface`, `G5RootIface`, `G5SecondChainIface`, `W3ForallIface`, `U7M3Iface` are not used by any
  target (kept only so the v0 statements still elaborate).

## Ported probe definitions (no non-root `Probe*` imports)
* From `ProbePRED.lean` (sha256 `a905e2b6…`): `slotMul`, `SlotUniform`, `linIncB`, `rawLaw`,
  `rawSlot`, `frozen`, `ReL`, `Bj`.
* From `Probe2A6A4B28.lean` (sha256 `08c8f05d…`): `load`, `lcoef`, `Bjs`, `termEnv`, `aC`.
* From `Probe2A2Copies.lean` (sha256 `2f3b5349…`): `CopyLocal`, `JCopy`, `Kcopy`, `selNames`,
  `AdmCopy`, `plist`, `Xf`, `Xt`, `total_two_copy`, `CompSys.ccp`, `CompSys.copyLocal`,
  `CompSys.jCopy`.

## Note on `bareVtx` vs `Vals2.pathVtx`
`SCPhi2Vals.Vals2.pathVtx` has an off-by-one bug (`pathVtx 0 = pathVtx 1 = P.root`, dropping the
terminal vertex `v_t`). Here `bareVtx P w` uses `wordPref w s` directly so `v_0 = P.root`,
`v_1, …, v_t` are the exact vertices of the `t`-step bare path in `P.GS`, and `permBare P w`
instantiates root `SCPhi3Valid.PermOf P.GS (bareVtx P w) (missBare P w) t`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum pathSum_nil pathSum_concat)
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

/-! ## 1. Bare path, permanent set, Lemma S, PI-COUNT, and PRED-X definitions -/

section BarePath

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Chronological prefix of length `s ≤ t` of a history `w : Word d t` (most recent first). -/
def wordPref {t : ℕ} (w : Word d t) (s : ℕ) (hs : s ≤ t) : Word d s :=
  fun i => w ⟨i.1 + (t - s), by omega⟩

theorem wordPref_zero {t : ℕ} (w : Word d t) : wordPref w 0 (Nat.zero_le t) = hroot d := by
  funext i; exact Fin.elim0 i

theorem wordPref_self {t : ℕ} (w : Word d t) : wordPref w t le_rfl = w := by
  funext i; simp [wordPref]

theorem wordPref_succ {t : ℕ} (w : Word d t) (s : ℕ) (hs : s + 1 ≤ t) :
    wordPref w (s + 1) hs = ext (wordPref w s (by omega)) (AH.letterAt w ⟨s, by omega⟩) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [wordPref, ext, Fin.cons_zero, AH.letterAt, Fin.rev]
    congr 1; ext; dsimp; omega
  · simp only [wordPref, ext, Fin.cons_succ]
    congr 1; ext; dsimp; omega

/-- The `s`-th vertex `v_s` (`0 ≤ s ≤ t`) of the bare path of `w` (`v_0 = P.root`, `v_t` the
terminal vertex reached after `t` moves). Defaults to `P.root` off `[0, t]` or on bare failure. -/
def bareVtx (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s : ℕ) : V :=
  if h : s ≤ t then
    match P.bareRun (wordPref w s h) with
    | some bs => bs.cur
    | none => P.root
  else P.root

theorem bareVtx_zero (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    bareVtx P w 0 = P.root := by
  unfold bareVtx
  rw [dif_pos (Nat.zero_le t), wordPref_zero]
  simp [DirectedProblem.bareRun]

open Classical in
/-- Interior pivots `1 ≤ i ≤ t - 1` with a missing or out-of-`S` forward slot (`words.md:15`). -/
def missBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : Finset ℕ :=
  (Icc 1 (t - 1)).filter fun i =>
    ∃ j : Fin d, match P.slots (bareVtx P w i) (some (bareVtx P w (i - 1))) j with
      | none => True
      | some u => u ∉ P.S

/-- The permanent set `Π` of the bare path of `w` in `P.GS` (`words.md:15`; W3X §5.2 item 1),
instantiating root `SCPhi3Valid.PermOf`. -/
def permBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : Finset ℕ :=
  PermOf P.GS (bareVtx P w) (missBare P w) t

/-- Later ends of identifications along the bare path (`interpolation.md:91`; W3X §3.1). -/
def laterEndsBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : Finset ℕ :=
  (range (t + 1)).filter fun j => ∃ i ∈ range j, identP P.GS (bareVtx P w) i j

/-- Earlier and later partners of `j` in an identification. -/
def partnersBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (j : ℕ) : Finset ℕ :=
  (range (t + 1)).filter fun i => identP P.GS (bareVtx P w) i j

/-- Side leaves of the interior pivot `v_i` in `P.GS` (`words.md:15`). -/
def sidesBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) : Finset V :=
  (P.GS.neighborFinset (bareVtx P w i)).filter fun x =>
    x ≠ bareVtx P w (i - 1) ∧ x ≠ bareVtx P w (i + 1)

/-- Clean span `[s, e]` on the bare path in `P.GS` (`words.md:15`; W3X `PG.clean`): complete stars,
induced pivot path, disjoint side leaves, no side leaf equal to a span pivot or outward path
neighbour, and distinct outward neighbours. -/
def cleanBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s e : ℕ) : Prop :=
  (∀ i ∈ Icc s e, P.GS.degree (bareVtx P w i) = d + 1) ∧
  (∀ i ∈ Icc s e, ∀ j ∈ Icc s e, i + 2 ≤ j → ¬ P.GS.Adj (bareVtx P w i) (bareVtx P w j)) ∧
  (∀ i ∈ Icc s e, ∀ j ∈ Icc s e, i ≠ j → Disjoint (sidesBare P w i) (sidesBare P w j)) ∧
  (∀ i ∈ Icc s e, ∀ j ∈ Icc s e, bareVtx P w j ∉ sidesBare P w i) ∧
  (∀ i ∈ Icc s e,
    bareVtx P w (s - 1) ∉ sidesBare P w i ∧ bareVtx P w (e + 1) ∉ sidesBare P w i) ∧
  bareVtx P w (s - 1) ≠ bareVtx P w (e + 1)

/-- The fixed-radius two-move bare-failure count `R^obs` along the bare path (`PARAMS-SC` row 51a;
`ScaleLocal.bareClose 2`), summing over `s ∈ [0, t]` so the terminal vertex `v_t` is included. -/
def Robs (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : ℕ := by
  classical
  exact ∑ s ∈ (range (t + 1)).attach,
    if P.bareClose 2 (wordPref w s.1 (Nat.lt_succ_iff.mp (mem_range.mp s.2))) then 1 else 0

/-- Basic bare-path properties bundled for Lemma S and PI-COUNT. -/
def BarePathOK (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : Prop :=
  (∀ s, s ≤ t → bareVtx P w s ∈ P.S) ∧
  (∀ s, s < t → P.GS.Adj (bareVtx P w s) (bareVtx P w (s + 1))) ∧
  (∀ i j, i ≤ t → j ≤ t → bareVtx P w i = bareVtx P w j → i = j) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ t →
    (i ∈ missBare P w ↔ P.GS.degree (bareVtx P w i) ≠ d + 1))

theorem mem_permBare_ends (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    0 ∈ permBare P w ∧ t ∈ permBare P w :=
  ends_mem_PermOf P.GS (bareVtx P w) (missBare P w) t

theorem mem_permBare_of_miss (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {i : ℕ}
    (h : i ∈ missBare P w) : i ∈ permBare P w := by
  unfold permBare PermOf
  exact mem_union_left _ (mem_union_right _ h)

theorem mem_permBare_of_ident (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {i j : ℕ}
    (hi : i ≤ t) (hj : j ≤ t) (h : identP P.GS (bareVtx P w) i j) : i ∈ permBare P w :=
  mem_PermOf_of_ident P.GS (bareVtx P w) (missBare P w) hi hj h

/-- Chronological list of letters of `w : Word d t` (oldest first, length `t`). -/
def wordToList {t : ℕ} (w : Word d t) : List (Letter d) :=
  (List.finRange t).map (AH.letterAt w)

theorem wordToList_length {t : ℕ} (w : Word d t) : (wordToList w).length = t := by
  simp [wordToList]

/-- Inverse map from a chronological list of length `t` to `Word d t`. -/
def listToWord {t : ℕ} (u : List (Letter d)) (hu : u.length = t) : Word d t :=
  fun i => u.get ⟨t - 1 - i.1, by omega⟩

end BarePath

/-! ## 1b. PRED-X on D6 v3 objects (handling both recorded optional items and implicit D names) -/

section PredXDefs

variable {d : ℕ}

/-- Spatial locality of row ids, word codes, and marks on the universe (`SCPhi2Place.univ2`):
marks lie in the padded span (true from `FromFinal` for `g ≥ 1`), and records with disjoint padded
spans carry disjoint row ids and word codes. -/
def SpatialLoc (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Prop :=
  (∀ I ∈ univ2 K Gn t, I.base.marks ⊆ I.base.pad K.toV1) ∧
  (∀ I ∈ univ2 K Gn t, ∀ J ∈ univ2 K Gn t,
    Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
      Disjoint I.rids.toFinset J.rids.toFinset ∧ Disjoint I.words J.words) ∧
  (∀ I ∈ univ2 K Gn t, ∀ q ∈ I.base.rows.zip I.rx, ∀ r' : ℕ, q.2.rcv = some r' →
    q.1.tgt.isSome)

/-- Whether an optional item `C` is a static unhit directional forecast (an implicit class-D name,
which sits in `D` of `PValidR3` rather than in `R`, so (L3) does not apply to it). -/
def IsImplicitOpt (C : Finset (IRec2 d)) : Prop :=
  ∃ I, C = {I} ∧ I.base.implicitShape = true ∧ ¬ arr2 I I

open Classical in
/-- **Unified optional-item validity** on D6 v3 objects (`SCPhi3Valid`): equals `ItemValid` (i.e.
`ValidR3 (Ostar ∪ C)` + `Disjoint` + `Thit`) for all non-implicit optional items (every cyclic
component and every non-static/decorated unhit forecast), and equals the `PValidR3` implicit-name
validity (`¬ PermForbR` and `∀ R ∈ Ostar, ¬ ForbidsR R I`) for static unhit directional forecasts.
No separate exceptional-star clause (W3X §3.2, Lemma S). -/
def ItemValidOpt (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ)
    (Ostar C : Finset (IRec2 d)) : Prop :=
  if IsImplicitOpt C then
    Disjoint C Ostar ∧
    ∀ I ∈ C, ¬ PermForbR K.toV1 (obsOf K.g Pi) I.base ∧
      ∀ R ∈ Ostar, ¬ ForbidsR K.toV1 R.base I.base
  else
    ItemValid K filt Pi Ostar C

open Classical in
/-- Deletion set for `ItemValidOpt` on `optFormI`. -/
noncomputable def DelOpt (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) :
    Finset (Finset (IRec2 d)) :=
  DelOf (optFormI K Gn t filt) (ItemValidOpt K filt Pi Ostar)

/-- **PRED-X on D6 v3 objects** (`combination.md:94`, W3X §5.1): every invalid item of `optFormI`
meets `Xobs K Pi Ostar`. -/
def PredXOpt (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Prop :=
  ∀ C ∈ optFormI K Gn t filt, ¬ ItemValidOpt K filt Pi Ostar C →
    (suppItem K C ∩ Xobs K Pi Ostar).Nonempty

end PredXDefs

/-! ## 2. PRED-C and (B28) definitions (ported from `ProbePRED` and `Probe2A6A4B28`) -/

section PredB28Defs

/-- The directional slot multiplier `1 − d·1{J = x}` (`combination.md:72`; `ProbePRED` sha256
`a905e2b6…`). -/
def slotMul (d : ℕ) (J x : Fin d) : ℂ := 1 - (d : ℂ) * (if J = x then 1 else 0)

/-- Slot uniformity on all `d` slots including failing ones (`combination.md:76`). -/
def SlotUniform {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {d : ℕ}
    (q : α → ℝ) (slot : α → Fin d) (side : α → β) : Prop :=
  ∀ r x, (d : ℝ) * ∑ a, (if side a = r ∧ slot a = x then q a else 0) =
    ∑ a, if side a = r then q a else 0

/-- The B-side linear increment `L_j = Σ_x (1 − d·1{J_j = x}) l_{jx}` (`combination.md:72`). -/
def linIncB {α : Type*} {d : ℕ} (slot : α → Fin d) (l : Fin d → ℂ) (a : α) : ℂ :=
  ∑ x, slotMul d (slot a) x * l x

/-- Uniform law of one bare departure `(π, i)` (`algorithm.md:7`). -/
def rawLaw (d : ℕ) : Letter d → ℝ := fun _ => 1 / (Fintype.card (Letter d) : ℝ)

/-- The bare slot `π i` of a raw letter. -/
def rawSlot {d : ℕ} (ℓ : Letter d) : Fin d := ℓ.1 ℓ.2

/-- Coefficients frozen to `0` after a failure (`combination.md:76`). -/
def frozen {α γ : Type*} [Zero γ] (live : List α → Prop) [DecidablePred live]
    (l : List α → γ) (v : List α) : γ :=
  if live v then l v else 0

/-- `Re L_j` at step `(v, a)`, frozen after failure. -/
def ReL {α : Type*} {d : ℕ} (slot : α → Fin d) (live : List α → Prop) [DecidablePred live]
    (l : List α → Fin d → ℂ) (v : List α) (a : α) : ℝ :=
  (linIncB slot (frozen live l v) a).re

/-- `B_j = d Σ_x |l_{jx}|`, frozen after failure (`combination.md:76`). -/
def Bj {α : Type*} {d : ℕ} (live : List α → Prop) [DecidablePred live]
    (l : List α → Fin d → ℂ) (v : List α) : ℝ :=
  (d : ℝ) * ∑ x, ‖frozen live l v x‖

theorem slotMul_norm_le {d : ℕ} (J x : Fin d) : ‖slotMul d J x‖ ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast x.pos
  unfold slotMul
  split_ifs
  · rw [mul_one, show (1 : ℂ) - (d : ℂ) = (((1 : ℝ) - d : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [mul_zero, sub_zero, norm_one]
    exact hd1

theorem linIncB_norm_le {α : Type*} {d : ℕ} (slot : α → Fin d) (l : Fin d → ℂ) (a : α) :
    ‖linIncB slot l a‖ ≤ (d : ℝ) * ∑ x, ‖l x‖ := by
  unfold linIncB
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (slotMul_norm_le _ x) (norm_nonneg _)

theorem Bj_nonneg {α : Type*} {d : ℕ} (live : List α → Prop) [DecidablePred live]
    (l : List α → Fin d → ℂ) (v : List α) : 0 ≤ Bj live l v :=
  mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The site load `q_i = Σ_{C ∈ Its : i ∈ S C} v C` (`placement.md:12`; `Probe2A6A4B28` sha256
`08c8f05d…`). -/
def load {𝒞 : Type*} [DecidableEq 𝒞] (Its : Finset 𝒞) (S : 𝒞 → Finset ℕ) (v : 𝒞 → ℝ) (i : ℕ) :
    ℝ :=
  ∑ C ∈ Its.filter (fun C => i ∈ S C), v C

/-- Remaining slot coefficient `l_{jx} = Σ_{C ∈ Rem, last C = j} lrem C x` (`combination.md:72`). -/
def lcoef {𝒞 : Type*} [DecidableEq 𝒞] {d : ℕ} (Rem : Finset 𝒞) (last : 𝒞 → ℕ)
    (lrem : 𝒞 → Fin d → ℂ) (j : ℕ) (x : Fin d) : ℂ :=
  ∑ C ∈ Rem.filter (fun C => last C = j), lrem C x

/-- `B_j = d Σ_x |l_{jx}|` from remaining items (`combination.md:76`). -/
def Bjs {𝒞 : Type*} [DecidableEq 𝒞] (d : ℕ) (Rem : Finset 𝒞) (last : 𝒞 → ℕ)
    (lrem : 𝒞 → Fin d → ℂ) (j : ℕ) : ℝ :=
  (d : ℝ) * ∑ x : Fin d, ‖lcoef Rem last lrem j x‖

theorem Bjs_nonneg {𝒞 : Type*} [DecidableEq 𝒞] (d : ℕ) (Rem : Finset 𝒞) (last : 𝒞 → ℕ)
    (lrem : 𝒞 → Fin d → ℂ) (j : ℕ) : 0 ≤ Bjs d Rem last lrem j :=
  mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun _ _ => norm_nonneg _)

/-- The termwise all-slot envelope `w_C = d Σ_x Σ_{τ ∈ T C} ‖τv τ x‖` (FIX-6′). -/
def termEnv {𝒞 𝒯 : Type*} (d : ℕ) (T : 𝒞 → Finset 𝒯) (τv : 𝒯 → Fin d → ℂ) (C : 𝒞) : ℝ :=
  (d : ℝ) * ∑ x : Fin d, ∑ τ ∈ T C, ‖τv τ x‖

/-- Optional item weight at slot `J`: `a_C(J) = Σ_x (1 − d·1{J = x}) Σ_{τ ∈ T C} τv τ x`. -/
def aC {𝒞 𝒯 : Type*} (d : ℕ) (T : 𝒞 → Finset 𝒯) (τv : 𝒯 → Fin d → ℂ) (C : 𝒞) (J : Fin d) : ℂ :=
  ∑ x, slotMul d J x * ∑ τ ∈ T C, τv τ x

theorem aC_le_termEnv {𝒞 𝒯 : Type*} (d : ℕ) (T : 𝒞 → Finset 𝒯) (τv : 𝒯 → Fin d → ℂ) (C : 𝒞)
    (J : Fin d) : ‖aC d T τv C J‖ ≤ termEnv d T τv C := by
  unfold aC termEnv
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (slotMul_norm_le J x) (norm_sum_le _ _) (norm_nonneg _) (Nat.cast_nonneg d)

theorem rem_le_termEnv {𝒞 𝒯 : Type*} {d : ℕ} (hd : 1 ≤ d) (T Trem : 𝒞 → Finset 𝒯)
    (hsub : ∀ C, Trem C ⊆ T C) (τv : 𝒯 → Fin d → ℂ) (C : 𝒞) :
    ∑ x : Fin d, ‖∑ τ ∈ Trem C, τv τ x‖ ≤ termEnv d T τv C := by
  unfold termEnv
  have h1 : ∑ x : Fin d, ‖∑ τ ∈ Trem C, τv τ x‖ ≤ ∑ x : Fin d, ∑ τ ∈ T C, ‖τv τ x‖ :=
    sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (hsub C) fun _ _ _ => norm_nonneg _)
  have h2 : (0 : ℝ) ≤ ∑ x : Fin d, ∑ τ ∈ T C, ‖τv τ x‖ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem load_eq_zero_of_not_mem {𝒞 : Type*} [DecidableEq 𝒞] (Its : Finset 𝒞) (S : 𝒞 → Finset ℕ)
    (v : 𝒞 → ℝ) (Sites : Finset ℕ) (hS : ∀ C ∈ Its, S C ⊆ Sites) {i : ℕ} (hi : i ∉ Sites) :
    load Its S v i = 0 := by
  unfold load
  rw [filter_false_of_mem fun C hC hiC => hi (hS C hC hiC), sum_empty]

theorem pathSum_eq_sum_take {α : Type*} [Fintype α] (f : List α → ℝ) (w : List α) :
    pathSum (fun u _ => f u) w = ∑ j ∈ range w.length, f (w.take j) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [pathSum_concat, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun j hj =>
        by rw [List.take_append_of_le_length (le_of_lt (mem_range.1 hj))]
    · rw [List.take_append_of_le_length le_rfl, List.take_length]

end PredB28Defs

/-! ## 3. Two-copy factorization (ported from `Probe2A2Copies`, sha256 `2f3b5349…`) -/

section TwoCopy

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp) (cp : Name → Bool) (ccp : Comp → Bool) (isP : Name → Prop)

/-- Every name of a component lies in the component's copy (`combination.md:103`). -/
def CopyLocal : Prop := ∀ c, ∀ i ∈ D.names c, cp i = ccp c

/-- `O` ties stay within a copy; `P` ties cross to a `P` name in the other copy (`ties.md:7, 73`). -/
def JCopy : Prop :=
  ∀ i, (¬ isP i → cp (D.J i) = cp i) ∧ (isP i → cp (D.J i) ≠ cp i ∧ isP (D.J i))

/-- Names carried by a selection of components. -/
def selNames (Sel : Finset Comp) : Finset Name := Sel.biUnion D.names

/-- Copy-`b` admissibility: components of copy `b`, pairwise disjoint names, `O`-tie closed. -/
def AdmCopy (b : Bool) (Sel : Finset Comp) : Prop :=
  (∀ c ∈ Sel, ccp c = b) ∧
  (∀ c ∈ Sel, ∀ c' ∈ Sel, c ≠ c' → Disjoint (D.names c) (D.names c')) ∧
  (∀ i ∈ selNames D Sel, ¬ isP i → D.J i ∈ selNames D Sel)

open Classical in
/-- Marked `P` list of a selection. -/
noncomputable def plist (Sel : Finset Comp) : Finset Name := (selNames D Sel).filter isP

open Classical in
/-- Copy-`false` positive total at marked `P` list `L`. -/
noncomputable def Xf (L : Finset Name) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset Comp).powerset.filter
    (fun S => AdmCopy D ccp isP false S ∧ plist D isP S = L), ∏ c ∈ S, D.w c

open Classical in
/-- Copy-`true` positive total at marked `P` list `L` (mapped to copy `false` via `J`). -/
noncomputable def Xt (L : Finset Name) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset Comp).powerset.filter
    (fun S => AdmCopy D ccp isP true S ∧ (plist D isP S).image D.J = L), ∏ c ∈ S, D.w c

variable {D cp ccp isP}

private theorem cp_of_mem_selNames (hloc : CopyLocal D cp ccp) {b : Bool} {Sel : Finset Comp}
    (hS : ∀ c ∈ Sel, ccp c = b) {i : Name} (hi : i ∈ selNames D Sel) : cp i = b := by
  obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.1 hi
  exact (hloc c i hic).trans (hS c hc)

private theorem selNames_split (Sel : Finset Comp) :
    selNames D Sel = selNames D (Sel.filter (fun c => ccp c = false)) ∪
      selNames D (Sel.filter (fun c => ccp c = true)) := by
  ext i
  simp only [selNames, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨c, hc, hi⟩
    cases h : ccp c
    · exact Or.inl ⟨c, ⟨hc, h⟩, hi⟩
    · exact Or.inr ⟨c, ⟨hc, h⟩, hi⟩
  · rintro (⟨c, ⟨hc, _⟩, hi⟩ | ⟨c, ⟨hc, _⟩, hi⟩)
    · exact ⟨c, hc, hi⟩
    · exact ⟨c, hc, hi⟩

private theorem filter_union_of_copies {A B : Finset Comp} (hA : ∀ c ∈ A, ccp c = false)
    (hB : ∀ c ∈ B, ccp c = true) :
    (A ∪ B).filter (fun c => ccp c = false) = A ∧ (A ∪ B).filter (fun c => ccp c = true) = B := by
  constructor
  · ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hc | hc, h⟩
      · exact hc
      · rw [hB c hc] at h; cases h
    · intro hc; exact ⟨Or.inl hc, hA c hc⟩
  · ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hc | hc, h⟩
      · rw [hA c hc] at h; cases h
      · exact hc
    · intro hc; exact ⟨Or.inr hc, hB c hc⟩

/-- Admissibility splits across copies (`Probe2A2Copies.adm_iff`, sha256 `2f3b5349…`). -/
theorem adm_iff (hloc : CopyLocal D cp ccp) (hJ : JCopy D cp isP) (Sel : Finset Comp) :
    D.Admissible ∅ Sel ↔ AdmCopy D ccp isP false (Sel.filter (fun c => ccp c = false)) ∧
      AdmCopy D ccp isP true (Sel.filter (fun c => ccp c = true)) ∧
      plist D isP (Sel.filter (fun c => ccp c = false)) =
        (plist D isP (Sel.filter (fun c => ccp c = true))).image D.J := by
  classical
  set Sf := Sel.filter (fun c => ccp c = false)
  set St := Sel.filter (fun c => ccp c = true)
  have hSf : ∀ c ∈ Sf, ccp c = false := fun c hc => (Finset.mem_filter.1 hc).2
  have hSt : ∀ c ∈ St, ccp c = true := fun c hc => (Finset.mem_filter.1 hc).2
  have hcpf : ∀ i ∈ selNames D Sf, cp i = false := fun i hi => cp_of_mem_selNames hloc hSf hi
  have hcpt : ∀ i ∈ selNames D St, cp i = true := fun i hi => cp_of_mem_selNames hloc hSt hi
  have hsplit : selNames D Sel = selNames D Sf ∪ selNames D St := selNames_split Sel
  have hU : ∀ i, i ∈ ∅ ∪ Sel.biUnion D.names ↔ i ∈ selNames D Sel := fun i => by
    rw [Finset.empty_union]; rfl
  constructor
  · rintro ⟨hpd, -, hcl⟩
    have hcl' : ∀ i ∈ selNames D Sel, D.J i ∈ selNames D Sel := fun i hi =>
      (hU _).1 (hcl i ((hU i).2 hi))
    refine ⟨⟨hSf, fun c hc c' hc' hne => hpd c (Finset.mem_filter.1 hc).1 c'
      (Finset.mem_filter.1 hc').1 hne, ?_⟩, ⟨hSt, fun c hc c' hc' hne => hpd c
      (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 hne, ?_⟩, ?_⟩
    · intro i hi hP
      have hJi := hcl' i (hsplit ▸ Finset.mem_union_left _ hi)
      rw [hsplit] at hJi
      rcases Finset.mem_union.1 hJi with h | h
      · exact h
      · exfalso
        have h1 := hcpt _ h
        rw [(hJ i).1 hP, hcpf i hi] at h1
        exact Bool.false_ne_true h1
    · intro i hi hP
      have hJi := hcl' i (hsplit ▸ Finset.mem_union_right _ hi)
      rw [hsplit] at hJi
      rcases Finset.mem_union.1 hJi with h | h
      · exfalso
        have h1 := hcpf _ h
        rw [(hJ i).1 hP, hcpt i hi] at h1
        exact Bool.false_ne_true h1.symm
      · exact h
    · ext x
      constructor
      · intro hx
        obtain ⟨hxU, hxP⟩ := Finset.mem_filter.1 hx
        have hJx := hcl' x (hsplit ▸ Finset.mem_union_left _ hxU)
        rw [hsplit] at hJx
        have hJxt : D.J x ∈ selNames D St := by
          rcases Finset.mem_union.1 hJx with h | h
          · exfalso; exact ((hJ x).2 hxP).1 ((hcpf _ h).trans (hcpf x hxU).symm)
          · exact h
        exact Finset.mem_image.2 ⟨D.J x, Finset.mem_filter.2 ⟨hJxt, ((hJ x).2 hxP).2⟩, D.J_invol x⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hyU, hyP⟩ := Finset.mem_filter.1 hy
        have hJy := hcl' y (hsplit ▸ Finset.mem_union_right _ hyU)
        rw [hsplit] at hJy
        have hJyf : D.J y ∈ selNames D Sf := by
          rcases Finset.mem_union.1 hJy with h | h
          · exact h
          · exfalso; exact ((hJ y).2 hyP).1 ((hcpt _ h).trans (hcpt y hyU).symm)
        exact Finset.mem_filter.2 ⟨hJyf, ((hJ y).2 hyP).2⟩
  · rintro ⟨⟨_, hpdf, hclf⟩, ⟨_, hpdt, hclt⟩, hPL⟩
    refine ⟨?_, fun c _ => Finset.disjoint_empty_right _, ?_⟩
    · intro c hc c' hc' hne
      by_cases hcc : ccp c = ccp c'
      · cases hb : ccp c
        · exact hpdf c (Finset.mem_filter.2 ⟨hc, hb⟩) c'
            (Finset.mem_filter.2 ⟨hc', hcc ▸ hb⟩) hne
        · exact hpdt c (Finset.mem_filter.2 ⟨hc, hb⟩) c'
            (Finset.mem_filter.2 ⟨hc', hcc ▸ hb⟩) hne
      · exact Finset.disjoint_left.2 fun i hi hi' =>
          hcc ((hloc c i hi).symm.trans (hloc c' i hi'))
    · intro i hi
      have hi' := (hU i).1 hi
      refine (hU _).2 ?_
      rw [hsplit] at hi' ⊢
      by_cases hP : isP i
      · rcases Finset.mem_union.1 hi' with h | h
        · have : i ∈ (plist D isP St).image D.J := hPL ▸ Finset.mem_filter.2 ⟨h, hP⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
          rw [D.J_invol]
          exact Finset.mem_union_right _ (Finset.mem_filter.1 hy).1
        · have : D.J i ∈ plist D isP Sf :=
            hPL ▸ Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨h, hP⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_filter.1 this).1
      · rcases Finset.mem_union.1 hi' with h | h
        · exact Finset.mem_union_left _ (hclf i h hP)
        · exact Finset.mem_union_right _ (hclt i h hP)

/-- Two-copy factorization (`combination.md:103`, `ties.md:73`; ported from `Probe2A2Copies`
sha256 `2f3b5349…`): `D.total ∅ = Σ_L Xf L * Xt L`. -/
theorem total_two_copy (hloc : CopyLocal D cp ccp) (hJ : JCopy D cp isP) :
    D.total ∅ = ∑ L : Finset Name, Xf D ccp isP L * Xt D ccp isP L := by
  classical
  set W : Finset Comp → ℝ := fun S => ∏ c ∈ S, D.w c
  set PS := (Finset.univ : Finset Comp).powerset
  set cond : Finset Comp × Finset Comp → Prop := fun p =>
    AdmCopy D ccp isP false p.1 ∧ AdmCopy D ccp isP true p.2 ∧
      plist D isP p.1 = (plist D isP p.2).image D.J
  set T := (PS ×ˢ PS).filter cond
  have hL : D.total ∅ = ∑ p ∈ T, W p.1 * W p.2 := by
    unfold TieData.total
    refine Finset.sum_nbij' (fun S => (S.filter (fun c => ccp c = false),
        S.filter (fun c => ccp c = true))) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hadm := (adm_iff hloc hJ S).1 (by convert (Finset.mem_filter.1 hS).2)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_powerset.2
        (Finset.subset_univ _), Finset.mem_powerset.2 (Finset.subset_univ _)⟩, hadm⟩
    · intro p hp
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
      obtain ⟨e1, e2⟩ := filter_union_of_copies h1.1 h2.1
      have hadm : D.Admissible ∅ (p.1 ∪ p.2) := (adm_iff hloc hJ _).2 (by
        rw [e1, e2]; exact ⟨h1, h2, h3⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), by convert hadm⟩
    · intro S _
      ext c
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc
        cases h : ccp c
        · exact Or.inl ⟨hc, rfl⟩
        · exact Or.inr ⟨hc, rfl⟩
    · intro p hp
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨e1, e2⟩ := filter_union_of_copies h1.1 h2.1
      simp only [e1, e2]
    · intro S _
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun c => ccp c = false)]
      congr 2
      refine Finset.filter_congr fun c _ => ?_
      cases ccp c <;> simp
  have hR : ∑ L : Finset Name, Xf D ccp isP L * Xt D ccp isP L =
      ∑ A ∈ PS, ∑ B ∈ PS, if cond (A, B) then W A * W B else 0 := by
    unfold Xf Xt
    simp only [Finset.sum_filter]
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hA : AdmCopy D ccp isP false A
    · by_cases hB : AdmCopy D ccp isP true B
      · simp only [hA, hB, true_and, cond]
        rw [Finset.sum_eq_single (plist D isP A)]
        · by_cases hc : plist D isP A = (plist D isP B).image D.J
          · rw [if_pos rfl, if_pos hc.symm, if_pos hc]
          · rw [if_pos rfl, if_neg (Ne.symm hc), if_neg hc, mul_zero]
        · intro L _ hL; rw [if_neg (Ne.symm hL), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hB, cond]
    · simp [hA, cond]
  rw [hL, hR, Finset.sum_filter, Finset.sum_product]

/-- Copy of a `CompSys` component (`Probe2A2Copies.CompSys.ccp`, sha256 `2f3b5349…`). -/
def compCcp {Name Row Word SetId Comp : Type*} [DecidableEq Name] [DecidableEq Row]
    (S : Probe2A2.CompSys Name Row Word SetId Comp) (c : Comp) : Bool :=
  open Classical in if h : (S.rows c).Nonempty then S.A.copy h.choose else false

theorem comp_copyLocal {Name Row Word SetId Comp : Type*} [Fintype Name] [DecidableEq Name]
    [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : Probe2A2.CompSys Name Row Word SetId Comp) (hcopy : S.A.CopyEdge) :
    CopyLocal S.tieData S.N.nCopy (compCcp S) := by
  classical
  intro c i hi
  obtain ⟨r, hr, hri⟩ := (S.mem_names).1 hi
  have hne : (S.rows c).Nonempty := ⟨r, hr⟩
  unfold compCcp
  rw [dif_pos hne, ← S.nm_copy r i hri]
  exact S.A.conn_same_copy hcopy (S.rows_conn c r hr _ hne.choose_spec)

theorem comp_jCopy {Name Row Word SetId Comp : Type*} [Fintype Name] [DecidableEq Name]
    [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : Probe2A2.CompSys Name Row Word SetId Comp) :
    JCopy S.tieData S.N.nCopy S.N.isP :=
  fun i => ⟨fun h => (S.N.J_O i h).2, fun h => S.N.J_P i h⟩

end TwoCopy

/-! ## 4. Frozen upstream interfaces (copied verbatim, LOCAL_WORKFLOW §4c) -/

section FrozenUpstream

/-- **SC-GEOMETRY `g5_root`** (verbatim from `frozen/scgeom/SCGeomNodes.lean`,
sha256 `d65833f6b80f1773eaa81f65736c8257d4c78e639d83e12d808ad0eb4ef368cd`). -/
def G5RootIface : Prop :=
  ∀ {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    {γ L Cf Csf Cpc : ℝ}, 0 ≤ γ → 0 ≤ L → 1 ≤ Cf → 0 ≤ Csf → 0 ≤ Cpc →
    ∀ (D : SCGen.Diagram ι Λ), D.Pos → ∀ (ℓ₀ : Λ) {T C : Finset ι} {R : ι},
    D.Closed T → D.Closed C → C ⊆ T → (∀ x ∈ T, D.Periodic x → x ∈ C) → R ∈ C →
    ∀ (m : ι → ℝ), (∀ x, 0 ≤ m x) → ∀ (B Z : ℝ), B = ∑ x ∈ C.erase R, m x → 0 ≤ Z →
    ∀ (aoff : ι → ℝ), (∀ x ∈ T \ C, D.FwdBd x (aoff x)) →
    (∀ x ∈ T \ C, aoff x ≤ Cf * SCGeom.dneg L (γ * m x)) →
    D.massOn ℓ₀ C ≤ Cpc * Z →
    (∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * SCGeom.dneg L (γ / 2 * B)) →
    ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ T) ^ 2 ≤
      Cf ^ (2 * T.card) * Csf * Cpc * Z * SCGeom.dneg L (γ / 2 * (∑ x ∈ T, m x - m R))

/-- **SC-GEOMETRY `g5_second_chain`** (verbatim from `frozen/scgeom/SCGeomNodes.lean`, sha256
`d65833f6b80f1773eaa81f65736c8257d4c78e639d83e12d808ad0eb4ef368cd`). -/
def G5SecondChainIface : Prop :=
  ∀ {ι Λ P I J : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {γ c₁ L Cf Cb Cpc Csf Cq7 Cpiv : ℝ},
    0 < γ → γ ≤ 1 → 0 < c₁ → c₁ ≤ γ / 2 → 0 ≤ L →
    1 ≤ Cf → 1 ≤ Cb → 0 ≤ Cpc → 0 ≤ Csf → 0 ≤ Cq7 → 0 ≤ Cpiv →
    ∀ (D : SCGen.Diagram ι Λ), D.Pos → ∀ (ℓ₀ : Λ) {T C : Finset ι} {R : ι},
    D.Closed T → D.Closed C → C ⊆ T → (∀ x ∈ T, D.Periodic x → x ∈ C) → R ∈ C →
    ∀ (m : ι → ℝ), (∀ x, 0 ≤ m x) → ∀ (B Z : ℝ), B = ∑ x ∈ C.erase R, m x → 0 ≤ Z →
    ∀ (n : ℕ) (u : Fin (n + 1) → ι), Function.Injective u → (∀ j, u j ∈ T) →
    (∀ j, u j ∉ C) → (∀ j : Fin n, D.π (u j.castSucc) = u j.succ) → D.π (u (Fin.last n)) = R →
    ∀ (t : Fin (n + 1) → ℝ), (∀ j, 0 ≤ t j) →
    ∀ (aoff : ι → ℝ), (∀ x ∈ T \ C, D.FwdBd x (aoff x)) →
    (∀ x ∈ T \ C, aoff x ≤ Cf * SCGeom.dneg L (γ * m x)) →
    (∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * SCGeom.dneg L (γ * t j)) →
    D.massOn ℓ₀ C ≤ Cpc * Z →
    (∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * SCGeom.dneg L (γ / 2 * B)) →
    ∀ (pivR : Λ → I),
    (∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * SCGeom.dneg L (c₁ * (m R + B)) * Z) →
    ∀ (pref : Λ → P) (piv : P → I), (∀ ℓ, piv (pref ℓ) = pivR ℓ) →
    ∀ (Ã : Λ → P → ℝ), (∀ x p, 0 ≤ Ã x p) →
    (∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ)) →
    (∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * SCGeom.dneg L (γ * m (u (Fin.last n)))) →
    (∀ x, ∑ p, Ã x p * SCGeom.dneg L (t (Fin.last n)) ≤ Cb) →
    ∀ (pivv : Λ → J), (∀ i, ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x ≤ Cpiv) →
    ∑ i, (∑ x ∈ univ.filter (fun x => pivv x = i),
        D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Cpiv * ((Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        SCGeom.dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x))

/-- **SC-WORDS `w3_forall`** (verbatim from `frozen/scwords/SCWordsNodes.lean`,
sha256 `07b03cca72e9d2699f9aa25f9d168cc14ef3213661a5bd63bbc92896353c1ffa`). -/
def W3ForallIface (d g c₁ : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k l : ℕ,
      ((SC.Words.descSet (d := d) g c₁ k l).Finite ∧
        ((SC.Words.descSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l)) ∧
      ((SC.Words.attSet (d := d) g c₁ k l).Finite ∧
        ((SC.Words.attSet (d := d) g c₁ k l).ncard : ℝ) ≤ (K / η ^ 5) ^ (1 + k) * exp (η * l))) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (Ko Kst Krun : ℝ), 0 ≤ Ko → 1 ≤ Kst → 1 ≤ Krun →
      ∀ k l : ℕ,
      (∀ (cf : WWord d → ℝ),
        (∀ D ∈ SC.Words.descSet (d := d) g c₁ k l,
          |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (WWord d), (↑F : Set (WWord d)) ⊆ SC.Words.descSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)) ∧
      (∀ (cf : Rec d → ℝ),
        (∀ D ∈ SC.Words.attSet (d := d) g c₁ k l,
          |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
        ∀ F : Finset (Rec d), (↑F : Set (Rec d)) ⊆ SC.Words.attSet (d := d) g c₁ k l →
          ∑ D ∈ F, |cf D| ≤
            (K / η ^ 5) ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l)))

/-- **SC-WORDS `w9_witness`** (verbatim from `frozen/scwords/SCWordsNodes.lean`, sha256
`07b03cca72e9d2699f9aa25f9d168cc14ef3213661a5bd63bbc92896353c1ffa`). -/
def W9WitnessIface : Prop :=
  ∀ {η : ℝ}, 0 < η → ∀ c : ℕ,
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : ℕ) (P : Finset ℕ) (k r : ℕ), r ≤ c * (1 + k) →
      (SC.Words.witnessLists g P r).Finite ∧
      ((SC.Words.witnessLists g P r).ncard : ℝ) ≤ C ^ (1 + k) * exp (η * P.card)

/-- **SC-STOPS `U7M3Stmt`** (verbatim from `frozen/scstops/SCStopsDefs.lean`,
sha256 `ef8ab0edb1e5899842ea3e4781863d9bbb8c94853ac264eb78dcd1baf448a907`). -/
abbrev U7M3Iface (d : ℕ) : Prop := SCStops.U7M3Stmt d

end FrozenUpstream

/-! ## 5. INTERFACE-PENDING upstream hypotheses (LOCAL_WORKFLOW §4c) -/

section PendingUpstream

/-- **INTERFACE-PENDING (SC-B26)**: integrated exponential moment of the frozen score `ℰ` on the
bare simple path and mask (`combination.md:23–26`; A5 R-M2 integrated form, `AHRDv2Model.B26Int`). -/
def B26IntIface {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] [Fintype A20]
    (μ0 : Measure Hid0) (a20Law : A20 → ℝ)
    (score : Word d t → Hid0 → A20 → ℝ) (cStar C26 : ℝ) : Prop :=
  Integrable (fun η₀ => ∑ a, a20Law a *
    AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) μ0 ∧
  ∫ η₀, (∑ a, a20Law a *
    AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) ∂μ0 ≤
    C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)

/-- **INTERFACE-PENDING (SC-PLACEMENT `(B22)`)**: exact alternating sign cancellation on paired
`(B22)` alternatives at fixed remaining data (`placement.md:59–61`, `combination.md:62–64`). -/
def B22CancelIface {𝒞 : Type*} [DecidableEq 𝒞] (Its Iso : Finset 𝒞) (a0 : 𝒞 → ℂ) : Prop :=
  Iso ⊆ Its ∧ ∑ C ∈ Its, a0 C = ∑ C ∈ Iso, a0 C

/-- **INTERFACE-PENDING (SC-PLACEMENT `(B23)`)**: finite-stop exponential decay
`d^{-m} e^{εm} ≤ C d^{-m₀} e^{ε' m₀ - c h}` (`placement.md:65–72`). -/
def B23DecayIface (d : ℕ) (eps eps' c C : ℝ) : Prop :=
  ∀ m m0 h : ℕ, m0 + h ≤ m →
    ((d : ℝ)⁻¹) ^ m * Real.exp (eps * m) ≤
      C * ((d : ℝ)⁻¹) ^ m0 * Real.exp (eps' * m0 - c * h)

/-- **INTERFACE-PENDING (SC-SHORTENING `(Z9)`–`(Z11)`)**: bounds on changed terminal rows,
changed preceding links, changed cyclic components, and marked change loads
(`shortening.md` §§1–3; `combination.md:52, 65–70`). -/
def ShorteningRemIface (ξL E Z : ℝ) (nReq : ℕ) (remCyc remTerm remLink : ℂ) : Prop :=
  ‖remCyc‖ ≤ ξL * (Z + nReq) ∧
  ‖remTerm‖ ≤ ξL * (E + nReq) ∧
  ‖remLink‖ ≤ ξL * (E + nReq)

/-- **INTERFACE-PENDING (SC-SHORTENING `I4` → slope-form `HYP-G9`)**: the receiving-end bound
discharging `SCGeom.h101_shape` (`shortening.md` §3, `geometry.md:101`). -/
def I4G9Iface (S9 K9 : ℝ) (m t : ℕ) (recMass : ℝ) : Prop :=
  recMass ≤ K9 * Real.exp (-(S9 * (m : ℝ))) + K9 * Real.exp (-(S9 * (t : ℝ)))

/-- **INTERFACE-PENDING (SC-TIES `M4-COUNT`)**: class-sum bound `sup_T Σ_{L : T(L) = T} w_L⁻¹ ≤ 2`
for the priority-word list weights (`ties.md:66–70`; `SCCube.m4_two`). -/
def M4CountIface {Tm Lst : Type*} [Fintype Lst] [DecidableEq Tm]
    (T : Lst → Finset Tm) (wL : Lst → ℝ) : Prop :=
  (∀ L, 0 < wL L) ∧
  ∀ T₀ : Finset Tm, ∑ L ∈ Finset.univ.filter (fun L => T L = T₀), (wL L)⁻¹ ≤ 2

/-- **SC-TIES v2 (frozen `H60Stmt` part 2 hypotheses verbatim at `D := S.tieData`, with the budget `b60`)**
(`SCTiesDefs.lean:448`, sha256 `e1fb6cab…`; `ties.md:60`; v1 had no `b60`, SCB25-design §9). -/
def TiesPerTypeIface {Name Row Word SetId Comp : Type*} [Fintype Name] [DecidableEq Name]
    [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : Probe2A2.CompSys Name Row Word SetId Comp) (a E b60 : ℝ) : Prop :=
  0 < a ∧ a ≤ 1 / 2 ∧ 1 ≤ E ∧ 0 ≤ b60 ∧
  S.tieData.class1Mass ≤ a * E + b60 ∧
  ∑ i, S.tieData.gVec i ^ 2 ≤ a ^ 2 * E ∧
  (∀ x y : Name → ℝ, ∑ i, ∑ j, x i * S.tieData.Kmat i j * y j ≤
    a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) ∧
  ∑ i, ∑ j, S.tieData.Kmat i j ^ 2 ≤ a ^ 2 * E ∧
  (∀ i, S.tieData.Kmat i (S.tieData.J i) = 0)

end PendingUpstream

/-! ## 6. Instance-level algebraic carrier for `SC-B25` (`combination.md` §§1–3) -/

section Carrier

/-- **Optional-item placement model** at one fixed `(bare word w, hidden data η₀, A20 atom a,
complex point (u, z, v))` (`combination.md` §§1–2; `placement.md` §§1–3): carries the finite
placement system `sys`, the marker polynomial weights `aPol` with degree cap `Ddeg`, the FIX-6′
termwise envelopes `wEnv`, the numerical error marker scale `Kmark * dprime` (distinct from `(N4)`
cap `H_i`, PRED D-11), and the sub-load decomposition into cyclic, scalar, and `(B22)`/`(Z10)`
pieces. -/
structure OptModel (d : ℕ) where
  Site : Type
  Item : Type
  [fSite : Fintype Site]
  [dSite : DecidableEq Site]
  [fItem : Fintype Item]
  [dItem : DecidableEq Item]
  sys : PlacementSys Site Item
  Ddeg : ℕ
  aPol : Item → MvPolynomial Site ℂ
  wEnv : Item → ℝ
  /-- `K_mark · d'_i` of (B21) marker scaling (named apart from `(N4)` cap `H_i`, PRED D-11). -/
  markScale : Site → ℝ
  markScale_nonneg : ∀ i, 0 ≤ markScale i
  /-- Site-indexed load decomposition into the 3 (B27) sub-families: cyclic, scalar, modified. -/
  qCyc : Site → ℝ
  qScal : Site → ℝ
  qMod : Site → ℝ

attribute [instance] OptModel.fSite OptModel.dSite OptModel.fItem OptModel.dItem

/-- `(B21)` marker hypotheses for an `OptModel` at parameters `(η, α)`. -/
def OptModel.B21Hyps {d : ℕ} (M : OptModel d) (η α : ℝ) : Prop :=
  0 < η ∧ 0 < α ∧
  (∀ C, ∀ z : M.Site → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z (M.aPol C)‖ ≤ M.wEnv C) ∧
  (∀ C, ∀ z : M.Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ‖MvPolynomial.eval z (M.aPol C) - MvPolynomial.eval 0 (M.aPol C)‖ ≤
      M.wEnv C * ∑ i ∈ M.sys.supp C, min 1 (α * M.markScale i)) ∧
  (∀ A : Finset M.Item, M.sys.Allowed A → ∀ i, MvPolynomial.degreeOf i (∏ C ∈ A, M.aPol C) ≤ M.Ddeg)

/-- The evaluated optional placement sum `Z_opt(Del)` at the `(B21)` marker point
`z_i = max(1, α · markScale i)`. -/
noncomputable def OptModel.Zopt {d : ℕ} (M : OptModel d) (α : ℝ) (Del : Finset M.Item) : ℂ :=
  MvPolynomial.eval (fun i => ((max 1 (α * M.markScale i) : ℝ) : ℂ))
    (M.sys.partSumPoly M.aPol (Finset.univ \ Del))

/-- **Fixed-decoration priority-square model** (`combination.md:102–109`, `A2-VERDICT` §6 `P-4'`):
for one fixed obstacle decoration, carries the priority-list grouping `Σ_L c_L χ_L`, the `(M4)`
weights `wL`, the two-copy required `CompSys` (whose copy-`false`/`true` totals `Xf`, `Xt` absorb
`√wL`, `e^{χ|O_*|}`, and `e^{η Σ |enl R|}`), and the common linear exponent `Re Σ L_j`. -/
structure DecModel (d m t : ℕ) where
  Lst : Type
  [fLst : Fintype Lst]
  [dLst : DecidableEq Lst]
  T : Lst → Finset (Fin t)
  f : Lst → ∀ j : Fin t, Fin m → ℂ
  cL : Lst → ℂ
  wL : Lst → ℝ
  Name : Type
  Row : Type
  Wrd : Type
  SetId : Type
  Comp : Type
  [fName : Fintype Name]
  [dName : DecidableEq Name]
  [dRow : DecidableEq Row]
  [fComp : Fintype Comp]
  [dComp : DecidableEq Comp]
  reqSys : Probe2A2.CompSys Name Row Wrd SetId Comp
  /-- Embedding of priority lists into the copy-`false` `P`-name lists of `reqSys`. -/
  listToP : Lst → Finset Name
  listToP_inj : Function.Injective listToP

attribute [instance] DecModel.fLst DecModel.dLst DecModel.fName DecModel.dName DecModel.dRow
  DecModel.fComp DecModel.dComp

/-- Compatibility of a `DecModel` with the `(M4)` centering/modulus rules and the two-copy `(B30)`
domination (`P-4'`: after factoring out `exp(2 Re Σ L_j + 2 χ ℰ)`, each list's weighted square
`w_L ‖c_L‖²` is bounded by `Xf(listToP L) · Xt(listToP L)`). -/
def DecModel.P4Hyps {d m t : ℕ} (M : DecModel d m t) (Qd : AH.Quadrature d m)
    (w : CritFPTAS.Word d t) (linRe χ E : ℝ) : Prop :=
  M4CountIface M.T M.wL ∧
  (∀ L, ∀ j ∈ M.T L, ∑ r : Fin m, (Qd.post ((w j).2 : ℕ) r : ℂ) * M.f L j r = 0) ∧
  (∀ L j r, ‖M.f L j r‖ ≤ 1) ∧
  (∀ L, M.wL L * ‖M.cL L‖ ^ 2 ≤
    Real.exp (2 * linRe + 2 * χ * E) *
      Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
      Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L))

/-- The fixed-decoration priority sum `Σ_L c_L χ_L(ρ)`. -/
def DecModel.Zdec {d m t : ℕ} (M : DecModel d m t) (ρ : Fin t → Fin m) : ℂ :=
  ∑ L : M.Lst, M.cL L * SCCube.chi (M.T L) (M.f L) ρ

/-- **The `(Z12)`-integrated `Φ` data for one graph instance `(P, Qd, Dp, rb, bexp, n, t, T)`**
(`combination.md:9–17, 113`; `AHRDv2Model.RDHyps2.kbd`). -/
structure PhiB25Data {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (T : ℝ) where
  Hid0 : Type
  [msH0 : MeasurableSpace Hid0]
  μ0 : Measure Hid0
  [probH0 : IsProbabilityMeasure μ0]
  A20 : Type
  [fA20 : Fintype A20]
  a20Law : A20 → ℝ
  a20_nonneg : ∀ a, 0 ≤ a20Law a
  a20_sum : ∑ a, a20Law a = 1
  /-- The `(Z12)`-integrated value `Φ w ρ u z v` (including exterior factor `M_T c_* U`). -/
  Phi : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ
  /-- The interior `(Z12)`-integrated placement sum before the exterior factor and `(μ0, a20)` avg. -/
  Zdirect : Word d t → (Fin t → Fin m) → Hid0 → A20 → (Fin 3 → ℂ) → ℂ → ℂ → ℂ
  /-- `(Z12)`-integrated `O_*`-direct representation; on Φ v3 this is `SC.KID.phiD3` (route K-ID `valid3_z12_disjoint`, `KIDNodes.lean:68`; not `d6phi2Final`, whose `hsimp : Vals2.PathSimple` is false for `t ≥ 1`). -/
  phi_eq : ∀ w ρ u z v,
    Phi w ρ u z v =
      ((AH.maskV P n T t w * AH.cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
        ∫ η₀, ∑ a, (a20Law a : ℂ) * Zdirect w ρ η₀ a u z v ∂μ0
  /-- Integrability of `Zdirect` and its squared norm in `η₀`. -/
  Zdirect_int : ∀ w ρ u z v,
    Integrable (fun η₀ => ∑ a, (a20Law a : ℂ) * Zdirect w ρ η₀ a u z v) μ0 ∧
    Integrable (fun η₀ => ∑ a, a20Law a * ‖Zdirect w ρ η₀ a u z v‖ ^ 2) μ0
  /-- The frozen score `ℰ(w, η₀, a) ≥ 1`, dominating `Z` and `R^obs`. -/
  score : Word d t → Hid0 → A20 → ℝ
  score_ge_one : ∀ w η₀ a, 1 ≤ score w η₀ a
  /-- The predictable B-side linear coefficient `l_{jx}` (function of prefix `u : List (Letter d)`). -/
  lpred : Hid0 → A20 → (Fin 3 → ℂ) → ℂ → ℂ → List (Letter d) → Fin d → ℂ
  /-- Integrability of the `(B29)` exponential integrand in `η₀`. -/
  b29_int : ∀ u z v (χ'' : ℝ),
    Integrable (fun η₀ => ∑ a, a20Law a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η₀ a u z v)) (wordToList w) +
          2 * χ'' * score w η₀ a))) μ0

attribute [instance] PhiB25Data.msH0 PhiB25Data.probH0 PhiB25Data.fA20

end Carrier

/-! ## 7. Small proved helpers for `SCB25` assembly -/

section SmallHelpers

/-- On a live history, `AH.maskV` agrees with `AH.maskBare` (`AHRDModel.lean:122`). -/
theorem maskV_eq_maskBare_of_live {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (n : ℕ) (T : ℝ) :
    ∀ {t : ℕ} (w : Word d t), P.live w → AH.maskV P n T t w = AH.maskBare P n T w := by
  intro t w hw
  have hsum : ∀ {k : ℕ} (u : Word d k), P.live u →
      AH.maskSum P (AH.vertexCost P) n k u =
        ∑ j : Fin k, ⌈((n : ℝ) + 1) * AH.vertexCost P (AH.pivAt P u j)⌉₊ := by
    intro k
    induction k with
    | zero => intro u _; simp [AH.maskSum, DirectedProblem.liveSumN]
    | succ k ih =>
      intro u hu
      have hu' : P.live (Fin.tail u) := by
        have hext : ext (Fin.tail u) (u 0) = u := Fin.cons_self_tail u
        exact P.live_of_ext (Fin.tail u) (u 0) (by rw [hext]; exact hu)
      have e1 : AH.maskSum P (AH.vertexCost P) n (k + 1) u =
          AH.maskSum P (AH.vertexCost P) n k (Fin.tail u) +
          (if (P.run (Fin.tail u)).isSome then AH.maskInc P (AH.vertexCost P) n k (Fin.tail u) (u 0)
            else 0) := rfl
      rw [e1, ih (Fin.tail u) hu', Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        unfold AH.pivAt AH.bareAt
        have hrev : Fin.rev j.castSucc = (Fin.rev j).succ := by
          ext; simp [Fin.rev]; omega
        rw [hrev, stepHist_succ]
      · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hu'
        obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail u) st hst
        have hlast : AH.bareAt P u (Fin.last k) = some bs := by
          unfold AH.bareAt
          have hrev : Fin.rev (Fin.last k) = 0 := by ext; simp [Fin.rev]
          rw [hrev, stepHist_zero]
          exact hbs
        simp only [hst, Option.isSome_some, if_true, AH.maskInc, AH.pivAt, hlast, hcur]
  unfold AH.maskV AH.maskT AH.maskBare
  rw [hsum w hw]

/-- `cstar d ≤ 4 / 3` for `d ≥ 2` (`AHBias.cstar`). -/
theorem cstar_le_four_thirds {d : ℕ} (hd : 2 ≤ d) : AH.cstar d ≤ 4 / 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hinv : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd4
  have hsub : (3 : ℝ) / 4 ≤ 1 - ((d : ℝ) ^ 2)⁻¹ := by linarith
  unfold AH.cstar
  rw [inv_eq_one_div]
  calc 1 / (1 - ((d : ℝ) ^ 2)⁻¹) ≤ 1 / (3 / 4) :=
        one_div_le_one_div_of_le (by norm_num) hsub
    _ = 4 / 3 := by norm_num

theorem cstar_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ AH.cstar d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hinv : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd4
  unfold AH.cstar
  have : (0 : ℝ) < 1 - ((d : ℝ) ^ 2)⁻¹ := by linarith
  exact inv_nonneg.mpr this.le

/-- `AH.maskBare` vanishes when `T < 0`. -/
theorem maskBare_eq_zero_of_neg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (n : ℕ) {T : ℝ} (hT : T < 0) {t : ℕ} (w : Word d t) :
    AH.maskBare P n T w = 0 := by
  unfold AH.maskBare
  have hnn : (0 : ℝ) ≤ ((∑ k : Fin t, ⌈((n : ℝ) + 1) * AH.vertexCost P (AH.pivAt P w k)⌉₊ : ℕ) : ℝ) /
      ((n : ℝ) + 1) := by positivity
  rw [if_neg (by linarith)]

/-- On a live history with `0 ≤ Dp ≤ 1`, `0 ≤ dampU ≤ 1` (`ScaleLocal.dampU_bounds`). -/
theorem dampU_nonneg_le_one {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1)
    (rb bexp : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    0 ≤ P.dampU Dp rb bexp t w ∧ P.dampU Dp rb bexp t w ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  have hch : 0 ≤ P.dampCharge Dp rb t w := by
    classical
    clear hlo hhi hw
    induction t with
    | zero => simp [DirectedProblem.dampCharge, CritFPTAS.cumSum]
    | succ k ih =>
      have h1 := ih (Fin.tail w)
      have heq : P.dampCharge Dp rb (k + 1) w = P.dampCharge Dp rb k (Fin.tail w) +
          if P.liveP k (Fin.tail w) then
            P.chargeD Dp k (Fin.tail w) + P.bareCloseInd (rb + 1) k (Fin.tail w)
          else 0 := rfl
      rw [heq]
      refine add_nonneg h1 ?_
      split_ifs
      · refine add_nonneg ?_ ?_
        · unfold DirectedProblem.chargeD
          cases P.run (Fin.tail w) with
          | none => exact le_rfl
          | some st => exact (hDp st.cur).1
        · unfold DirectedProblem.bareCloseInd
          split_ifs <;> norm_num
      · exact le_rfl
  constructor
  · exact le_trans (Real.rpow_nonneg (by norm_num) _) hlo
  · exact hhi.trans (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) bexp]))

end SmallHelpers

end CritFPTAS.SCB25
