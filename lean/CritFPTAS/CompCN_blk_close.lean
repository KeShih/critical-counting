import CritFPTAS.CompCSem
import CritFPTAS.klakitN_shrinkRound_isContrQ
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.CharZero
import CritFPTAS.IntegT4KFac

/-!
# COMP-C node `blk_close`: blocks, normalization, shrink-and-round (compress.md §4.6–4.7)

Obligation `compc`; node `blk_close` of `CompCNodes.lean:212` (design log
`formalization/reports/COMPC-design.md`).  `blk_close_proof` (end of file) has the frozen statement
verbatim (skeleton sha256 `15dedbe94179ba7930b149dbfebfe2e115ce2ffa587a9b8a593e1b59114d3f41`).

## Status: PROVED (round 3), no hypotheses beyond the frozen ones

Route (report §11, hints i–v):

1. **Coverage** (hint i): `eval_outRep` — `outRep`'s evaluation is the `readFn` of its block data,
   via `key_mem_outKeys` (from `KEnum.key_mem_effKeysAtList`, `klakitDefsEnum.lean:305`) and
   `readFn_congr_out` (copies of `LOT.readFn_congr`, `LinOracleTKeys.lean:246`, over `outKeys`).
2. **`PrR` from `CutOK`** (hint ii): `projAtQ_cast_eq_blkU` (`Π_s = U_sU_sᵀ` for the exact
   orthonormal basis `blkU`), `blkU_transpose_mul_self`.
3. **Exact block reading**: `exactM` (the exact cores `U_{j+1}ᵀ A_κ U_j`, reindexed) reads the
   projected chain exactly on live words (`graded_chain`, `exact_chain_read`) and is a contraction
   (`exactM_norm_le`).
4. **Normalization and shrink-round** (hints iii–iv): `realLin_blkB_sub_blkU_norm_le`
   (`‖B_s − U_s‖ ≤ κ₀/8`, from `sqrt_bracket`), `realLin_coreA_sub_coreU_norm_le` (core error
   `≤ 3κ₀/8`), `outEnt_eq_roundG`/`roundG_isContrQ` (`KLA.N.shrinkRound_isContrQ`,
   `contrCertOfLDL_complete`), `outEnt_sub_exactM_norm_le` (per-key error `≤ 2κ₀`, using
   `shrinkRound_err` and `LOT.norm_mulVec_le` for the rounding part `D/N_out ≤ κ₀/2`).
5. **Assembly** (hint v): `blk_close_assembly_proof` (`I5.abs_readFn_sub_le`), instantiated at
   `M' = exactM` in `blk_close_proof`: `t · 2κ₀ = t/(8(t+1)c₀) ≤ 1/(8c₀)`.

Reuse: `LOT.repOfKeys`/`LOT.mat_repOfKeys` (`IntegT5Nodes.lean`), `I5.abs_readFn_sub_le`,
`I5.blockRes`, `I5.norm_sq_sigma`, `I5.norm_pullE`, `LOT.pullE`, `LOT.inner_euclid`,
`LOT.norm_mulVec_le` (`LinOracleTDil.lean:501`), `KLA.shrinkRound_err` (`klakitDefsLA.lean:554`),
`KLA.contrCertOfLDL_complete` (`klakitDefsLA.lean:706`), `KLA.N.shrinkRound_isContrQ`
(`klakitN_shrinkRound_isContrQ.lean:52`), `matA_eq`, `one_le_c0`, `c0_pos` (`CompCSem.lean`),
`norm_ratVec_le_one` (`AlgTRep.lean:421`).  Negative searches: no existing lemma gives
`projAtQ cs j = (bs.map rk1).sum` as a reusable fact (only a private step of
`CompCN_prR_contr.lean`), `ratOp_add` (only an ad hoc copy in the sibling `compcN_selCut_gamma.lean`),
an entrywise-to-operator bound for a general real matrix (only `LOT.norm_mulVec_le` on vectors,
wrapped here as `realLin_norm_le_of_entry`), or the `κ₀`/`N_out` arithmetic (`widthD_div_nOut_le`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC

open Finset Matrix
open scoped RealInnerProductSpace
open CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

/-! ## Gap 1: coverage of `outKeys`, and the run-based congruence it gives `outRep` (new) -/

/-- **Coverage**: the key queried by a live step of a history of length `j < t` lies in
`outKeys P sE t` (`CompCDefs.lean:333`).  Reuse: `KEnum.key_mem_effKeysAtList`
(`klakitDefsEnum.lean:305`, already proved) with `n := Fintype.card V`,
`hn : P.S.card ≤ Fintype.card V` from `Finset.card_le_univ`. -/
theorem key_mem_outKeys {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t j : ℕ} (hj : j < t) (w : Word d j)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) {T : Fin 𝔗.k → List V}
    (hT : ∀ i, T i ∈ 𝔗.supp i j st.pred st.cur ℓ) :
    ((j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) : TKey V d) ∈ outKeys P sE t := by
  have hn : P.S.card ≤ Fintype.card V := Finset.card_le_univ _
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_dedup.2 ?_⟩
  exact key_mem_effKeysAtList P hn sE w hst ℓ hT

/-- **(A3) for one step, over `outKeys` instead of `LOT.effKeys`**: a copy of
`LOT.tableStep_congr` (`LinOracleTKeys.lean:216`) with the coverage hypothesis restricted to
`outKeys P sE t` and `LOT.key_mem_effKeys` replaced by `key_mem_outKeys`. -/
theorem tableStep_congr_out {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) {t : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ outKeys P sE t, M κ = M' κ) {j : ℕ} (hj : j < t) (w : Word d j) (ℓ : Letter d) :
    tableStep P 𝔗 (toTM M 𝔗.k) w ℓ = tableStep P 𝔗 (toTM M' 𝔗.k) w ℓ := by
  unfold tableStep
  split
  · rename_i st hr
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' : ∀ i, T i ∈ 𝔗.supp i j st.pred st.cur ℓ := fun i => (Fintype.mem_piFinset.1 hT) i
    have hk := key_mem_outKeys P sE hj w hr ℓ hT'
    show (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) =
      (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M' (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T))
    rw [h _ hk]
  · rfl

/-- **(A3) for aggregates, over `outKeys`**: a copy of `LOT.tableAgg_congr`
(`LinOracleTKeys.lean:242`). -/
theorem tableAgg_congr_out {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) {t : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ outKeys P sE t, M κ = M' κ) :
    ∀ (t' : ℕ), t' ≤ t → ∀ w : Word d t',
      tableAgg P 𝔗 u (toTM M 𝔗.k) t' w = tableAgg P 𝔗 u (toTM M' 𝔗.k) t' w
  | 0, _, _ => rfl
  | t' + 1, ht, w => by
    simp only [tableAgg]
    rw [tableAgg_congr_out P 𝔗 sE u h t' (by omega) (Fin.tail w),
      tableStep_congr_out P 𝔗 sE h (by omega) (Fin.tail w) (w 0)]

/-- **(A3) for readings, over `outKeys`**: a copy of `LOT.readFn_congr`
(`LinOracleTKeys.lean:246`). -/
theorem readFn_congr_out {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) {t : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ outKeys P sE t, M κ = M' κ) {t' : ℕ} (ht : t' ≤ t) (w : Word d t') :
    readFn P 𝔗 u v M t' w = readFn P 𝔗 u v M' t' w := by
  unfold readFn
  rw [tableAgg_congr_out P 𝔗 sE u h t' ht w]

/-- **`keyObj`'s entries cover its key list**: for `o = keyObj ks`, every `κ ∈ ks` is the key of
some entry of `o.ent`.  Trivial (`o.ent = ks.map fun κ => (κ, 0)`); needs no coverage lemma. -/
theorem key_mem_keyObj_ent {V : Type*} [DecidableEq V] {ks : List (TKey V d)} {κ : TKey V d}
    (hκ : κ ∈ ks) : ∃ i : Fin (keyObj ks).ent.length, ((keyObj ks).ent.get i).1 = κ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hκ
  have hlen : (keyObj ks).ent.length = ks.length := by simp [keyObj]
  refine ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩, ?_⟩
  simp only [keyObj, List.get_eq_getElem, List.getElem_map]
  rw [← List.get_eq_getElem, hi]

/-- **The evaluation of a `repOfKeys` product built on `keyObj (outKeys P sE t)`**: no coverage
hypothesis needed (unlike `eval_repOfKeys_eq`, `IntegT5Nodes.lean:443`, whose `hk` over the full
`LOT.effKeys` is discharged internally here by `key_mem_keyObj_ent` and `key_mem_outKeys`/
`readFn_congr_out`).  This is the former Gap 1, now closed as a standalone reusable fact. -/
theorem eval_outRep_eq {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t : ℕ) {r : ℕ}
    (FA FL : TKey V d → Matrix (Fin r) (Fin r) ℚ) (FD : TKey V d → Fin r → ℚ) (uq vq : Fin r → ℚ)
    (w : Word d t) :
    (LOT.repOfKeys (keyObj (outKeys P sE t)) r FA FL FD uq vq).eval P 𝔗 t w =
      readFn P 𝔗 (ratVec uq) (ratVec vq) (fun κ => ratOp (FA κ)) t w := by
  refine readFn_congr_out P 𝔗 sE _ _ (fun κ hκ => ?_) le_rfl w
  obtain ⟨i, hi⟩ := key_mem_keyObj_ent (ks := outKeys P sE t) hκ
  have h1 := LOT.mat_repOfKeys (keyObj (outKeys P sE t)) r FA FL FD uq vq i
  rw [hi] at h1
  show ratOp ((LOT.repOfKeys (keyObj (outKeys P sE t)) r FA FL FD uq vq).mat κ) = ratOp (FA κ)
  exact congrArg ratOp h1

/-- **Corollary**: `outRep`'s evaluation, specialized to its own block data
(`CompCDefs.lean:343-347`).  This is hint (i)'s target. -/
theorem eval_outRep {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) (w : Word d t) :
    (outRep P sE f cs t η).eval P 𝔗 t w = readFn P 𝔗 (ratVec (blkUnit cs t 0))
      (ratVec (blkUnit cs t t)) (fun κ => ratOp (outEnt f cs t η κ).1) t w :=
  eval_outRep_eq P 𝔗 sE t _ _ _ _ _ w

/-! ## Gap 2 (sub-node `blk_close_shrink_round`): the shrink-round certificate bridge

New sub-statement (frozen inside this file's Gap 2, round following the statement review; `may_assume`
: none).  Scope: bridges K-LA's `shrinkRound_isContrQ`/`contrCertOfLDL_complete`/`shrinkRound_err`
(`klakitN_shrinkRound_isContrQ.lean:52`, `klakitDefsLA.lean:554,706`) directly to `outEnt`/`roundG`
(`CompCDefs.lean:304-316`) for a single key `κ`, under the natural operator-norm slack hypothesis on
the reindexed block core `LOT.reM finSigmaFinEquiv (coreG f cs t η κ)` that `shrinkRound_isContrQ`
itself needs (`‖ratOp A‖ ≤ 1 + β`); no certificate arithmetic from K-LA is reproved here, only the
instantiation of its hypotheses at COMP-C's own `kap0`/`nOut`/`widthD` and the resulting identity
`(outEnt …).1 = roundG …` plus the per-entry error bound from `shrinkRound_err`.  This is exactly
Gap 2 of the module docstring above ("block-norm / shrink-round certificate"); its operator-norm
form is `outEnt_sub_exactM_norm_le` near the end of the file.

### Reuse (exact names)

* `CritFPTAS.KLA.N.shrinkRound_isContrQ` (`klakitN_shrinkRound_isContrQ.lean:52`, proved,
  reused verbatim): `‖ratOp A‖ ≤ 1 + β` and `(1 − γ)(1 + β) + r/N ≤ 1` give `IsContrQ (shrinkRound γ
  N A)`.
* `CritFPTAS.KLA.contrCertOfLDL_complete` (`klakitDefsLA.lean:706`, proved): every rational
  contraction is certified by `contrCertOfLDL`, i.e. `outEnt`'s `match` lands on `some`.
* `CritFPTAS.KLA.shrinkRound_err` (`klakitDefsLA.lean:554`, proved): the per-entry rounding bound
  `|shrinkRound γ N A i j − (1 − γ)A i j| ≤ 1/N`.
* `matA_eq` (`CompCSem.lean:115`, proved): `matA A = A`, so `outEnt`'s `F = matA (roundG
  …)` is literally `roundG …`.
* **Negative search:** no existing lemma states the `(1 − γ)(1 + β) + r/N ≤ 1` arithmetic
  specialized to COMP-C's own `kap0`/`nOut`; `nOut`'s docstring (`CompCDefs.lean:95`) records the
  *intended* bound `nOut ≥ 8D/κ₀` but no Lean proof of it existed before `widthD_div_nOut_le` below.

### New helper facts (standard arithmetic on `c0`/`kap0`/`nOut`, no new assumptions)

`kap0_le_one`, `kap0_pos`, `nOut_pos`, `widthD_div_nOut_le`: elementary facts about the concrete
rational/natural formulas `CompCDefs.lean:62,89,95`, needed only to discharge
`shrinkRound_isContrQ`'s `hN`/`hγ`/`hsum` hypotheses once a norm slack `β ≤ κ₀/2` is assumed.
-/

/-- `c₀ η ≥ 1` as a rational, from the already-proved `CompC.one_le_c0 : 1 ≤ c0 η`
(`CompCSem.lean:227`). -/
theorem one_le_c0_rat (η : ℚ) : (1 : ℚ) ≤ (c0 η : ℚ) := by
  exact_mod_cast one_le_c0 η

/-- `c₀ η > 0` as a rational, from the already-proved `CompC.c0_pos` (`CompCSem.lean:229`). -/
theorem c0_pos_rat (η : ℚ) : (0 : ℚ) < (c0 η : ℚ) := by
  exact_mod_cast c0_pos η

/-- `κ₀ = κ₀(t, η) ≤ 1` (`CompCDefs.lean:89`): matches `shrinkRound_isContrQ`'s `hγ`. -/
theorem kap0_le_one (t : ℕ) (η : ℚ) : kap0 t η ≤ 1 := by
  have hc : (1 : ℚ) ≤ (c0 η : ℚ) := one_le_c0_rat η
  have ht : (1 : ℚ) ≤ (t : ℚ) + 1 := by have := (Nat.cast_nonneg t : (0:ℚ) ≤ (t:ℚ)); linarith
  have hden : (0 : ℚ) < 16 * ((t : ℚ) + 1) * (c0 η : ℚ) :=
    mul_pos (mul_pos (by norm_num) (by positivity)) (c0_pos_rat η)
  unfold kap0
  rw [div_le_one hden]
  nlinarith

/-- `κ₀ = κ₀(t, η) > 0`. -/
theorem kap0_pos (t : ℕ) (η : ℚ) : 0 < kap0 t η := by
  have hden : (0 : ℚ) < 16 * ((t : ℚ) + 1) * (c0 η : ℚ) :=
    mul_pos (mul_pos (by norm_num) (by positivity)) (c0_pos_rat η)
  unfold kap0
  exact div_pos one_pos hden

/-- `N_out = nOut t η D ≥ 1` (`CompCDefs.lean:95`): matches `shrinkRound_isContrQ`'s `hN`. -/
theorem one_le_nOut (t : ℕ) (η : ℚ) (D : ℕ) : 1 ≤ nOut t η D := by
  unfold nOut
  have h1 : 1 ≤ c0 η := le_max_left 1 _
  have h2 : 1 ≤ t + 1 := by omega
  have h3 : 1 ≤ D + 1 := by omega
  calc (1 : ℕ) = 1 * 1 * 1 * 1 := by ring
    _ ≤ 128 * (t + 1) * c0 η * (D + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h1) h3

/-- **The output grid beats the intended bound** (`CompCDefs.lean:95`'s docstring `N ≥ 8D/κ₀`, in
the slightly stronger form `D/N ≤ κ₀/2` that `shrinkRound_isContrQ`'s `hsum` needs with slack `β ≤
κ₀/2`): for every `D`, `(D : ℚ) / nOut t η D ≤ kap0 t η / 2`. New (no prior Lean statement of this
arithmetic; see the negative search above). -/
theorem widthD_div_nOut_le (t D : ℕ) (η : ℚ) : (D : ℚ) / (nOut t η D : ℚ) ≤ kap0 t η / 2 := by
  have hc : (1 : ℚ) ≤ (c0 η : ℚ) := one_le_c0_rat η
  have hcpos : (0 : ℚ) < (c0 η : ℚ) := c0_pos_rat η
  have ht : (1 : ℚ) ≤ (t : ℚ) + 1 := by have := (Nat.cast_nonneg t : (0:ℚ) ≤ (t:ℚ)); linarith
  have htpos : (0 : ℚ) < (t : ℚ) + 1 := by positivity
  have hD : (0 : ℚ) ≤ (D : ℚ) := by positivity
  have hNcast : (nOut t η D : ℚ) = 128 * ((t : ℚ) + 1) * (c0 η : ℚ) * ((D : ℚ) + 1) := by
    unfold nOut; push_cast; ring
  have hNpos : (0 : ℚ) < (nOut t η D : ℚ) := by
    rw [hNcast]
    have := mul_pos (mul_pos (by norm_num : (0:ℚ) < 128) htpos) hcpos
    nlinarith
  have hkapHalf : kap0 t η / 2 = 1 / (32 * ((t : ℚ) + 1) * (c0 η : ℚ)) := by
    unfold kap0
    rw [div_div]
    congr 1
    ring
  have hdenHalf : (0 : ℚ) < 32 * ((t : ℚ) + 1) * (c0 η : ℚ) :=
    mul_pos (mul_pos (by norm_num) htpos) hcpos
  rw [hkapHalf, div_le_div_iff₀ hNpos hdenHalf, hNcast]
  nlinarith [mul_nonneg (mul_nonneg htpos.le hcpos.le) hD]

/-- With norm slack `β ≤ κ₀/2` on the reindexed core, `roundG` is a contraction
(`KLA.N.shrinkRound_isContrQ`, `klakitN_shrinkRound_isContrQ.lean:52`). -/
theorem roundG_isContrQ {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) (β : ℚ) (hβ : β ≤ kap0 t η / 2)
    (hA : ‖ratOp (LOT.reM finSigmaFinEquiv (coreG f cs t η κ))‖ ≤ 1 + β) :
    IsContrQ (roundG f cs t η κ) := by
  set D := widthD cs t with hD
  set A := LOT.reM finSigmaFinEquiv (coreG f cs t η κ) with hA'
  have hsum : (1 - kap0 t η) * (1 + β) + (D : ℚ) / (nOut t η D) ≤ 1 := by
    have hk1 : kap0 t η ≤ 1 := kap0_le_one t η
    have hk0 : 0 < kap0 t η := kap0_pos t η
    have hN2 : (D : ℚ) / (nOut t η D) ≤ kap0 t η / 2 := widthD_div_nOut_le t D η
    nlinarith [mul_le_mul_of_nonneg_left hβ (by linarith : (0:ℚ) ≤ 1 - kap0 t η)]
  show IsContrQ (shrinkRound (kap0 t η) (nOut t η D) A)
  exact CritFPTAS.KLA.N.shrinkRound_isContrQ (kap0 t η) β (one_le_nOut t η D) (kap0_le_one t η)
    A hA hsum

/-- **Gap 2, the shrink-round certificate bridge**: with a norm slack `β` on the reindexed block
core satisfying `β ≤ κ₀/2` and `‖ratOp (LOT.reM finSigmaFinEquiv (coreG f cs t η κ))‖ ≤ 1 + β`, the
`contrCertOfLDL` branch of `outEnt` succeeds and its certified matrix is exactly `roundG`; the
per-entry quantitative error bound is `outEnt_err` below. -/
theorem outEnt_eq_roundG {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) (hκ : κ.1 < t) (β : ℚ) (hβ : β ≤ kap0 t η / 2)
    (hA : ‖ratOp (LOT.reM finSigmaFinEquiv (coreG f cs t η κ))‖ ≤ 1 + β) :
    (outEnt f cs t η κ).1 = roundG f cs t η κ := by
  have hcontr : IsContrQ (roundG f cs t η κ) := roundG_isContrQ f cs t η κ β hβ hA
  have hcontr' : IsContrQ (matA (roundG f cs t η κ)) := by
    rw [matA_eq]; exact hcontr
  obtain ⟨L, Dm, h⟩ := contrCertOfLDL_complete (matA (roundG f cs t η κ)) hcontr'
  have hF : (outEnt f cs t η κ).1 = matA (roundG f cs t η κ) := by
    unfold outEnt
    rw [if_pos hκ]
    simp only [h]
  rw [hF, matA_eq]

/-- **Gap 2, the per-entry rounding error**: a direct corollary of the already-proved
`shrinkRound_err` (`klakitDefsLA.lean:554`), specialized to `roundG`.  Together with `outEnt_eq_roundG`
this is the quantitative half of Gap 2 ("per-key error `≤ 2κ₀`" once `3ε_B ≤ κ₀/2`, i.e. `β ≤ κ₀/2`,
combined with `1/N_out ≤ κ₀/(8(D+1)) ≤ κ₀`): every entry of the certified output matrix is within
`1/nOut t η (widthD cs t)` of `(1 − κ₀) ·` the reindexed exact block core. -/
theorem outEnt_err {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) (hκ : κ.1 < t) (β : ℚ) (hβ : β ≤ kap0 t η / 2)
    (hA : ‖ratOp (LOT.reM finSigmaFinEquiv (coreG f cs t η κ))‖ ≤ 1 + β)
    (x y : Fin (widthD cs t)) :
    |(outEnt f cs t η κ).1 x y -
        (1 - kap0 t η) * (LOT.reM finSigmaFinEquiv (coreG f cs t η κ)) x y| ≤
      1 / (nOut t η (widthD cs t) : ℚ) := by
  rw [outEnt_eq_roundG f cs t η κ hκ β hβ hA]
  show |shrinkRound (kap0 t η) (nOut t η (widthD cs t))
      (LOT.reM finSigmaFinEquiv (coreG f cs t η κ)) x y -
      (1 - kap0 t η) * (LOT.reM finSigmaFinEquiv (coreG f cs t η κ)) x y| ≤ _
  exact shrinkRound_err (kap0 t η) (one_le_nOut t η (widthD cs t))
    (LOT.reM finSigmaFinEquiv (coreG f cs t η κ)) x y

/-! ## Gap 3 (new sub-statement, this round): `PrR` from `CutOK`

Frozen this round (new sub-obligation, no prior snapshot): for a cut list `cs` with `CutsOK cs`
(supplied by the sibling node `cutsQ_ok`, `CompCNodes.lean:167-170`, proved in parallel; taken
here as a hypothesis, matching `may_assume`) and `1 ≤ s`, the real projection `PrR cs s` applied
to any `x` is the sum, over the kept vectors `b` of the cut at index `s − 1` (`CutQ.none` beyond
the list), of the rank-one real projector `⟨b, x⟩/‖b‖² • b` — i.e. `PrR cs s = U_sU_sᵀ` for
`U_s = [b_i/‖b_i‖]` (hint (ii)), expanded as a sum of individual rank-one terms rather than
assembled into one normalized-column matrix (the two are the same operator: `(b/‖b‖)⟨b/‖b‖, x⟩ =
⟨b, x⟩/‖b‖² · b`).  Pairwise orthogonality of the `bs` (also part of `CutOK`) is not needed for
this identity: it is used elsewhere (idempotency/contraction of `PrR`, e.g. the sibling node
`CompCN_prR_contr.lean`'s `sum_rk1_symm_idem`) but not here, since the formula
`Q = 1 − Σ_b bbᵀ/(bᵀb)` already *defines* `1 − Q` as that very sum, for every `CutOK` cut
(including the empty `CutQ.none` beyond the list, where the sum is vacuously `0` and `Q = 1`,
matching `projAtQ`'s own "`0` beyond the list" clause).

Reuse search: `CritFPTAS.I4.ratOp_apply'` (`IntegT4KFac.lean:110`, pointwise value of `ratOp`);
`CritFPTAS.inner_ratVec`, `ratOp_zero`, `ratOp_one` (`AlgRep.lean:222,231`); `Matrix.smul_apply`,
`vecMulVec_apply`, `List.getD_eq_getElem`/`List.getD_eq_default` (Mathlib, `Mathlib.Data.List.
GetD`).  Negative search: no existing `ratOp_add` reusable by name (a copy is proved locally here,
independent of the ad hoc copy in the sibling node file `compcN_selCut_gamma.lean`, under
single-writer discipline: that file is not mine to edit); no existing lemma relating `PrR`/
`projAtQ` to the `bs` list as a standalone fact — the sibling node `CompCN_prR_contr.lean` derives
the same `projAtQ cs j = (bs.map rk1).sum` fact internally (its `hP'`) but only as a private step
inside `prR_contr`'s proof, not as a reusable lemma, so it is reproved here independently (same
content, `projAtQ_eq_sum_rk1` below) rather than imported. -/

/-- The empty cut `CutQ.none r` (`Q = 1`, no kept vectors) satisfies `CutOK` trivially: the empty
sum of rank-one projectors is `0`, and `Q = 1 = 1 - 0`. -/
theorem cutOK_none (r : ℕ) : CutOK (CutQ.none r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb; simp [CutQ.none] at hb
  · simp [CutQ.none]
  · simp [CutQ.none]

/-- `cs.getD i (CutQ.none r)` always satisfies `CutOK`: at a listed index, from `hcs`
(`CutsOK cs`); beyond the list, from `cutOK_none`. -/
theorem cutOK_getD {r : ℕ} (cs : List (CutQ r)) (hcs : CutsOK cs) (i : ℕ) :
    CutOK (cs.getD i (CutQ.none r)) := by
  rcases lt_or_ge i cs.length with h | h
  · rw [List.getD_eq_getElem cs (CutQ.none r) h]
    exact hcs _ (List.getElem_mem h)
  · rw [List.getD_eq_default cs (CutQ.none r) h]
    exact cutOK_none r

/-- **The structure of `projAtQ` at a listed cut** (direct unfolding of `CutOK`'s `Q`-formula):
for `s ≥ 1`, `projAtQ cs s = 1 − Q = Σ_{b ∈ bs} rk1 b` where `bs` are the kept vectors of the cut
at index `s − 1` (`CutQ.none` beyond the list). -/
theorem projAtQ_eq_sum_rk1 {r : ℕ} (cs : List (CutQ r)) (hcs : CutsOK cs) {s : ℕ} (hs : 1 ≤ s) :
    projAtQ cs s = ((cs.getD (s - 1) (CutQ.none r)).bs.map rk1).sum := by
  obtain ⟨_, _, hQ⟩ := cutOK_getD cs hcs (s - 1)
  unfold projAtQ
  rw [if_neg (by omega), hQ]
  abel

/-- `ratOp` is additive (no named lemma in `AlgRep.lean`; proved here independently of the ad hoc
copy in the sibling node file `compcN_selCut_gamma.lean`, under single-writer discipline). -/
theorem ratOp_add {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ) :
    ratOp (A + B) = ratOp A + ratOp B := by
  unfold ratOp
  rw [show (A + B).map (fun q : ℚ => (q : ℝ)) =
      A.map (fun q => (q : ℝ)) + B.map (fun q => (q : ℝ)) by
    ext i j; simp [Matrix.map_apply], map_add, map_add]

/-- `ratOp` of a list sum, applied at `x`, is the list sum of the pointwise applications. -/
theorem ratOp_list_sum_apply {r : ℕ} (l : List (Matrix (Fin r) (Fin r) ℚ))
    (x : EuclideanSpace ℝ (Fin r)) :
    ratOp l.sum x = (l.map (fun A => ratOp A x)).sum := by
  induction l with
  | nil => simp [ratOp_zero]
  | cons a l ih =>
    rw [List.sum_cons, ratOp_add, _root_.add_apply, ih, List.map_cons, List.sum_cons]

/-- **The real rank-one projector of a rational vector** (hint (ii)'s `U_sU_sᵀ` for a single kept
vector `b`, before summing over the cut's basis): `ratOp (rk1 b) x = ⟨b, x⟩/‖b‖² • b` for every
`b` (no nonzero hypothesis needed: if `b ⬝ᵥ b = 0` then `rk1 b = 0` and `ratVec b = 0`, so both
sides vanish). -/
theorem ratOp_rk1_apply {r : ℕ} (b : Fin r → ℚ) (x : EuclideanSpace ℝ (Fin r)) :
    ratOp (rk1 b) x = (⟪ratVec b, x⟫ / ‖ratVec b‖ ^ 2) • ratVec b := by
  have hnorm : ‖ratVec b‖ ^ 2 = ((b ⬝ᵥ b : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_ratVec]
    congr 1
  have hin : ⟪ratVec b, x⟫ = ∑ q, (b q : ℝ) * x q := by
    rw [PiLp.inner_apply]
    simp [ratVec, RCLike.inner_apply, mul_comm]
  rw [hin, hnorm]
  ext p
  rw [CritFPTAS.I4.ratOp_apply']
  show (∑ q, ((rk1 b p q : ℚ) : ℝ) * x q) =
    (((∑ q, (b q : ℝ) * x q) / ((b ⬝ᵥ b : ℚ) : ℝ)) • ratVec b) p
  have hrk : ∀ q, ((rk1 b p q : ℚ) : ℝ) = (((b ⬝ᵥ b : ℚ) : ℝ))⁻¹ * (b p : ℝ) * (b q : ℝ) := by
    intro q
    rw [rk1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    push_cast
    ring
  have hstep : ∀ q, ((rk1 b p q : ℚ) : ℝ) * x q =
      ((((b ⬝ᵥ b : ℚ) : ℝ))⁻¹ * (b p : ℝ)) * ((b q : ℝ) * x q) := by
    intro q; rw [hrk q]; ring
  simp_rw [hstep, ← Finset.mul_sum]
  show (((b ⬝ᵥ b : ℚ) : ℝ))⁻¹ * (b p : ℝ) * (∑ q, (b q : ℝ) * x q) =
    (∑ q, (b q : ℝ) * x q) / ((b ⬝ᵥ b : ℚ) : ℝ) * ratVec b p
  have hrv : ratVec b p = (b p : ℝ) := rfl
  rw [hrv, div_eq_mul_inv]
  ring

/-- **`blk_close_PrR_from_CutOK`** (new sub-statement, this round's Gap 3, frozen above): for
`1 ≤ s`, `PrR cs s` at any `x` is the sum of the rank-one real projectors of the kept vectors of
the cut at `s − 1` — i.e. `PrR cs s = U_sU_sᵀ` (hint (ii)), given `CutsOK cs` (from the sibling
node `cutsQ_ok`). -/
theorem blk_close_PrR_from_CutOK_proof {r : ℕ} (cs : List (CutQ r)) (hcs : CutsOK cs) {s : ℕ}
    (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin r)) :
    PrR cs s x =
      ((cs.getD (s - 1) (CutQ.none r)).bs.map
        (fun b => (⟪ratVec b, x⟫ / ‖ratVec b‖ ^ 2) • ratVec b)).sum := by
  unfold PrR
  rw [projAtQ_eq_sum_rk1 cs hcs hs, ratOp_list_sum_apply, List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun b _ => ratOp_rk1_apply b x))

/-! ## Gap 4 (node `blk_close_assembly`): the final Lipschitz assembly

`blk_close_assembly_proof` takes an abstract key-space family `M'` on the block space
`EuclideanSpace ℝ (Fin (widthD cs t))` that reads the projected chain exactly (`hPrR`) and lies
within `2κ₀` of the certified matrices (`hContr`, `hShrink`); `I5.abs_readFn_sub_le` at `δ = 2κ₀`
with equal endpoints gives `|Δ| ≤ t · 2κ₀ = t/(8(t+1)c₀) ≤ 1/(8c₀)`.  The premises are discharged
for the concrete `M' = exactM` in `blk_close_proof` (`exact_chain_read`, `outEnt_sub_exactM_norm_le`).
-/

/-- The sum of squares of `blkUnit` is `≤ 1` (it is a single basis vector, or zero): needed for
`norm_ratVec_le_one` (`AlgTRep.lean:421`) to bound the block endpoints `outRep` reads at. -/
theorem sum_sq_blkUnit_le_one {r : ℕ} (cs : List (CutQ r)) (t s : ℕ) :
    ∑ x : Fin (widthD cs t), (blkUnit cs t s x) ^ 2 ≤ 1 := by
  classical
  unfold blkUnit
  split
  · rename_i h
    split
    · rename_i h'
      set idx : Fin (widthD cs t) := finSigmaFinEquiv (⟨⟨s, h⟩, ⟨0, h'⟩⟩ : BIdx cs t) with hidx
      have heq : ∀ x : Fin (widthD cs t),
          (if x.val = idx.val then (1 : ℚ) else 0) ^ 2 = if x = idx then (1 : ℚ) else 0 := by
        intro x
        by_cases hx : x = idx
        · subst hx; rw [if_pos rfl, if_pos rfl]; norm_num
        · have hne : x.val ≠ idx.val := fun hv => hx (Fin.ext hv)
          rw [if_neg hne, if_neg hx]; norm_num
      calc ∑ x : Fin (widthD cs t), (if x.val = idx.val then (1 : ℚ) else 0) ^ 2
          = ∑ x : Fin (widthD cs t), (if x = idx then (1 : ℚ) else 0) := by
            exact Finset.sum_congr rfl fun x _ => heq x
        _ = 1 := by rw [Finset.sum_ite_eq' Finset.univ idx (fun _ => (1 : ℚ))]; simp
        _ ≤ 1 := le_refl _
    · simp
  · simp

/-- **Node `blk_close_assembly`** (Gap 4): from `hPrR`, `hContr`, `hShrink` for a family `M'` to
the `blk_close` conclusion (`CompCNodes.lean:212`), via `eval_outRep` and `I5.abs_readFn_sub_le`
(`IntegT5Nodes.lean:360`). -/
theorem blk_close_assembly_proof (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (f : RProd V d)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (cs : List (CutQ f.r)) (hcs : CutsOK cs) (t : ℕ) (ht : 1 ≤ t) (η : ℚ) (hη : 0 < η)
    (w : Word d t) (hw : P.live w)
    (M' : TKey V d → EuclideanSpace ℝ (Fin (widthD cs t)) →L[ℝ]
      EuclideanSpace ℝ (Fin (widthD cs t)))
    (hM'0 : ∀ κ : TKey V d, ¬ κ.1 < t → M' κ = 0)
    (hM'unit : ∀ κ : TKey V d, ‖M' κ‖ ≤ 1)
    (hPrR : ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫ =
        readFn P 𝔗 (ratVec (blkUnit cs t 0)) (ratVec (blkUnit cs t t)) M' t w)
    (hContr : ∀ κ : TKey V d, κ.1 < t → IsContrQ (outEnt f cs t η κ).1)
    (hShrink : ∀ κ : TKey V d, κ.1 < t → ‖ratOp (outEnt f cs t η κ).1 - M' κ‖ ≤ 2 * kap0 t η) :
    |(outRep P sE f cs t η).eval P 𝔗 t w - ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫| ≤
      1 / (8 * (c0 η : ℝ)) := by
  rw [eval_outRep P 𝔗 sE f cs t η w, hPrR]
  set u0 := ratVec (blkUnit cs t 0) with hu0def
  set vT := ratVec (blkUnit cs t t) with hvTdef
  have hu0 : ‖u0‖ ≤ 1 := norm_ratVec_le_one (sum_sq_blkUnit_le_one cs t 0)
  have hvT : ‖vT‖ ≤ 1 := norm_ratVec_le_one (sum_sq_blkUnit_le_one cs t t)
  have hzero : ∀ κ : TKey V d, ¬ κ.1 < t → (outEnt f cs t η κ).1 = 0 := by
    intro κ hκ; unfold outEnt; rw [if_neg hκ]
  have hM : ∀ κ : TKey V d, ‖ratOp (outEnt f cs t η κ).1‖ ≤ 1 := by
    intro κ
    by_cases hκ : κ.1 < t
    · exact (hContr κ hκ).norm_le
    · rw [hzero κ hκ, ratOp_zero]; simpa using zero_le_one
  have hδ0 : (0 : ℝ) ≤ 2 * (kap0 t η : ℝ) := by
    have := (kap0_pos t η).le; positivity
  have hδ : ∀ κ : TKey V d, ‖ratOp (outEnt f cs t η κ).1 - M' κ‖ ≤ 2 * (kap0 t η : ℝ) := by
    intro κ
    by_cases hκ : κ.1 < t
    · exact_mod_cast hShrink κ hκ
    · rw [hzero κ hκ, ratOp_zero, hM'0 κ hκ, sub_zero, norm_zero]; exact hδ0
  have hUM : UnitData u0 vT (fun κ => ratOp (outEnt f cs t η κ).1) := ⟨hu0, hvT, hM⟩
  have hUM' : UnitData u0 vT M' := ⟨hu0, hvT, hM'unit⟩
  have hbound := I5.abs_readFn_sub_le P 𝔗 hUM hUM' hδ0 hδ t w
  simp only [sub_self, norm_zero, zero_add] at hbound
  refine hbound.trans ?_
  have hcpos : (0 : ℝ) < (c0 η : ℝ) := by
    have h1 : (1 : ℚ) ≤ (c0 η : ℚ) := one_le_c0_rat η
    have : (1 : ℝ) ≤ (c0 η : ℝ) := by exact_mod_cast h1
    linarith
  have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hkeq : (kap0 t η : ℝ) = 1 / (16 * ((t : ℝ) + 1) * (c0 η : ℝ)) := by
    unfold kap0; push_cast; ring
  have heq2 : (t : ℝ) * (2 * (kap0 t η : ℝ)) = (t : ℝ) / (8 * ((t : ℝ) + 1) * (c0 η : ℝ)) := by
    rw [hkeq, mul_one_div, ← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [heq2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) t]

/-! ## Concrete exact block data and the graded chain -/

section ExactBlocks

variable {ι μ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν]

/-- A real matrix as an operator between Euclidean spaces. -/
noncomputable def realLin (A : Matrix μ ν ℝ) : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ μ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

@[simp] theorem realLin_apply (A : Matrix μ ν ℝ) (x : EuclideanSpace ℝ ν) (i : μ) :
    (realLin A x).ofLp i = ∑ j, A i j * x.ofLp j := by
  simp [realLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Matrix multiplication is composition of the associated operators. -/
theorem realLin_mul (A : Matrix ι μ ℝ) (B : Matrix μ ν ℝ) :
    realLin (A * B) = realLin A ∘L realLin B := by
  ext x i
  simp only [realLin_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem realLin_add (A B : Matrix μ ν ℝ) :
    realLin (A + B) = realLin A + realLin B := by
  ext x i
  simp only [realLin_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    _root_.add_apply, WithLp.ofLp_add, Pi.add_apply]

@[simp] theorem realLin_sub (A B : Matrix μ ν ℝ) :
    realLin (A - B) = realLin A - realLin B := by
  ext x i
  simp only [realLin_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    _root_.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]

@[simp] theorem realLin_smul (c : ℝ) (A : Matrix μ ν ℝ) :
    realLin (c • A) = c • realLin A := by
  ext x i
  simp only [realLin_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    ContinuousLinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Operator norms of matrix products are submultiplicative. -/
theorem realLin_norm_mul_le (A : Matrix ι μ ℝ) (B : Matrix μ ν ℝ) :
    ‖realLin (A * B)‖ ≤ ‖realLin A‖ * ‖realLin B‖ := by
  rw [realLin_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- The Euclidean operator norm is bounded by the Frobenius norm, in squared form. -/
theorem realLin_norm_sq_le_frobenius (A : Matrix μ ν ℝ) :
    ‖realLin A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have hpoint : ∀ x : EuclideanSpace ℝ ν,
      ‖realLin A x‖ ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (realLin A x).ofLp i ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x.ofLp j ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          simp only [realLin_apply]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, x.ofLp j ^ 2 := by
          rw [Finset.sum_mul]
  have hF0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖realLin A‖ ≤ √(∑ i, ∑ j, A i j ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    apply (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1
    rw [mul_pow, Real.sq_sqrt hF0]
    exact hpoint x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rwa [Real.sq_sqrt hF0] at hsq

/-- Matrix transpose exchanges the two arguments of the real inner product. -/
theorem realLin_inner_transpose (A : Matrix μ ν ℝ) (x : EuclideanSpace ℝ ν)
    (y : EuclideanSpace ℝ μ) : ⟪realLin A x, y⟫ = ⟪x, realLin Aᵀ y⟫ := by
  rw [LOT.inner_euclid, LOT.inner_euclid]
  simp only [realLin_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A matrix with orthonormal columns gives an isometric embedding. -/
theorem realLin_norm_of_transpose_mul_self (A : Matrix μ ν ℝ) (hA : Aᵀ * A = 1)
    (x : EuclideanSpace ℝ ν) : ‖realLin A x‖ = ‖x‖ := by
  have hx : realLin (Aᵀ * A) x = x := by rw [hA]; ext i; simp [realLin_apply, Matrix.one_apply]
  rw [realLin_mul, ContinuousLinearMap.comp_apply] at hx
  have hinner : ‖realLin A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      realLin_inner_transpose, hx]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hinner

/-- The squared norm of a normalized nonzero rational vector is one. -/
theorem sum_normalized_mul_self {r : ℕ} (b : Fin r → ℚ) (hb : 0 < b ⬝ᵥ b) :
    ∑ a, ((b a : ℝ) / ‖ratVec b‖) * ((b a : ℝ) / ‖ratVec b‖) = 1 := by
  have hn : ‖ratVec b‖ ^ 2 = ((b ⬝ᵥ b : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_ratVec]
    simp [dotProduct]
  have hn0 : ‖ratVec b‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    rw [h, norm_zero] at hn
    have hz : ((b ⬝ᵥ b : ℚ) : ℝ) = 0 := by rw [← hn]; ring
    have hzq : b ⬝ᵥ b = 0 := by exact_mod_cast hz
    exact (ne_of_gt hb) hzq
  calc ∑ a, ((b a : ℝ) / ‖ratVec b‖) * ((b a : ℝ) / ‖ratVec b‖)
      = (∑ a, (b a : ℝ) ^ 2) / ‖ratVec b‖ ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = (((b ⬝ᵥ b : ℚ) : ℝ)) / ‖ratVec b‖ ^ 2 := by
        congr 1
        simp [dotProduct, pow_two]
    _ = 1 := by rw [← hn]; exact div_self (pow_ne_zero 2 hn0)

/-- Distinct columns of a pairwise orthogonal rational list remain orthogonal after normalization. -/
theorem sum_normalized_mul_of_dot_eq_zero {r : ℕ} {b b' : Fin r → ℚ}
    (h : b ⬝ᵥ b' = 0) :
    ∑ a, ((b a : ℝ) / ‖ratVec b‖) * ((b' a : ℝ) / ‖ratVec b'‖) = 0 := by
  have h' : ∑ a, (b a : ℝ) * (b' a : ℝ) = 0 := by
    exact_mod_cast h
  calc ∑ a, ((b a : ℝ) / ‖ratVec b‖) * ((b' a : ℝ) / ‖ratVec b'‖)
      = (∑ a, (b a : ℝ) * (b' a : ℝ)) / (‖ratVec b‖ * ‖ratVec b'‖) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = 0 := by rw [h', zero_div]

/-- A rank-one projector entry is the product of the corresponding normalized entries. -/
theorem cast_rk1_apply {r : ℕ} (b : Fin r → ℚ) (hb : 0 < b ⬝ᵥ b) (a c : Fin r) :
    ((rk1 b a c : ℚ) : ℝ) = ((b a : ℝ) / ‖ratVec b‖) * ((b c : ℝ) / ‖ratVec b‖) := by
  have hn : ‖ratVec b‖ ^ 2 = ((b ⬝ᵥ b : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_ratVec]
    simp [dotProduct]
  have hn0 : ‖ratVec b‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    rw [h, norm_zero] at hn
    have hz : ((b ⬝ᵥ b : ℚ) : ℝ) = 0 := by rw [← hn]; ring
    have hzq : b ⬝ᵥ b = 0 := by exact_mod_cast hz
    exact (ne_of_gt hb) hzq
  simp only [rk1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  push_cast
  rw [← hn]
  field_simp <;> ring

/-- `ratOp` is `realLin` of the real cast (definitional). -/
theorem ratOp_eq_realLin {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) :
    ratOp B = realLin (B.map (fun q : ℚ => (q : ℝ))) := rfl

/-- Entrywise bound `δ` gives operator norm `≤ card · δ` (reuses `LOT.norm_mulVec_le`,
`LinOracleTDil.lean:501`). -/
theorem realLin_norm_le_of_entry (E : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i j, |E i j| ≤ δ) : ‖realLin E‖ ≤ Fintype.card ι * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h : realLin E x = (WithLp.toLp 2 (E *ᵥ x.ofLp) : EuclideanSpace ℝ ι) := by
    ext i
    simp [realLin_apply, Matrix.mulVec, dotProduct]
  rw [h]
  exact LOT.norm_mulVec_le E hδ hE x

end ExactBlocks

section ExactBlockBasis

variable {V : Type*}

/-- The exact real block basis: the two end columns are `u` and `v`; internal columns are the
kept cut vectors divided by their norms. -/
noncomputable def blkU (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (s : Fin (t + 1)) :
    Matrix (Fin f.r) (Fin (blkDim cs t s)) ℝ :=
  fun a i =>
    if s.val = 0 then (f.u a : ℝ) else if s.val = t then (f.v a : ℝ) else
      let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
      let b := bs.getD i.val 0
      (b a : ℝ) / ‖ratVec b‖

/-- Internal columns of `blkU` are normalized members of the corresponding cut list. -/
theorem blkU_apply_internal (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t) (a : Fin f.r)
    (i : Fin (blkDim cs t s)) :
    blkU f cs t s a i =
      (((cs.getD (s.val - 1) (CutQ.none f.r)).bs.getD i.val 0) a : ℝ) /
        ‖ratVec ((cs.getD (s.val - 1) (CutQ.none f.r)).bs.getD i.val 0)‖ := by
  simp [blkU, hs0, hst]

/-- Internal columns can also be written with `getElem` at a proved list index. -/
theorem blkU_apply_getElem (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t) (a : Fin f.r)
    (i : Fin (blkDim cs t s)) {bs : List (Fin f.r → ℚ)}
    (hbs : bs = (cs.getD (s.val - 1) (CutQ.none f.r)).bs) (hi : i.val < bs.length) :
    blkU f cs t s a i = (bs[i.val] a : ℝ) / ‖ratVec bs[i.val]‖ := by
  rw [blkU_apply_internal f cs t hs0 hst]
  subst bs
  change (((cs.getD (s.val - 1) (CutQ.none f.r)).bs.getD i.val 0) a : ℝ) /
    ‖ratVec ((cs.getD (s.val - 1) (CutQ.none f.r)).bs.getD i.val 0)‖ = _
  rw [List.getD_eq_getElem _ _ hi]

/-- The internal exact basis is square-orthonormal. -/
theorem blkU_transpose_mul_self (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t) :
    (blkU f cs t s)ᵀ * blkU f cs t s = 1 := by
  let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
  obtain ⟨hpos, hpw, -⟩ := cutOK_getD cs hcs (s.val - 1)
  have hlen : blkDim cs t s = bs.length := by simp [blkDim, hs0, hst, bs]
  ext i j
  have hi : i.val < bs.length := by rw [← hlen]; exact i.isLt
  have hj : j.val < bs.length := by rw [← hlen]; exact j.isLt
  have hUi : ∀ a, blkU f cs t s a i = (bs[i.val] a : ℝ) / ‖ratVec bs[i.val]‖ := by
    intro a
    exact blkU_apply_getElem f cs t hs0 hst a i rfl hi
  have hUj : ∀ a, blkU f cs t s a j = (bs[j.val] a : ℝ) / ‖ratVec bs[j.val]‖ := by
    intro a
    exact blkU_apply_getElem f cs t hs0 hst a j rfl hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  simp_rw [hUi, hUj]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact sum_normalized_mul_self _ (hpos _ (List.getElem_mem hi)).1
  · rw [if_neg hij]
    apply sum_normalized_mul_of_dot_eq_zero
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hpw.rel_get_of_lt (show (⟨i.val, hi⟩ : Fin bs.length) < ⟨j.val, hj⟩ from hlt)
    · rw [dotProduct_comm]
      exact hpw.rel_get_of_lt (show (⟨j.val, hj⟩ : Fin bs.length) < ⟨i.val, hi⟩ from hlt)

/-- At an internal cut, the real projection is exactly `UUᵀ`. -/
theorem projAtQ_cast_eq_blkU (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t) :
    (projAtQ cs s.val).map (fun q : ℚ => (q : ℝ)) = blkU f cs t s * (blkU f cs t s)ᵀ := by
  let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
  obtain ⟨hpos, -, -⟩ := cutOK_getD cs hcs (s.val - 1)
  have hs : 1 ≤ s.val := Nat.one_le_iff_ne_zero.2 hs0
  have hlen : blkDim cs t s = bs.length := by simp [blkDim, hs0, hst, bs]
  rw [projAtQ_eq_sum_rk1 cs hcs hs]
  ext a c
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
  change ((((bs.map rk1).sum a c : ℚ) : ℝ)) = _
  have hUfin : (∑ j : Fin (blkDim cs t s), blkU f cs t s a j * blkU f cs t s c j) =
      ∑ i : Fin bs.length, ((bs[i.val] a : ℝ) / ‖ratVec bs[i.val]‖) *
        ((bs[i.val] c : ℝ) / ‖ratVec bs[i.val]‖) := by
    let e := finCongr hlen.symm
    rw [← Equiv.sum_comp e (fun j => blkU f cs t s a j * blkU f cs t s c j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [blkU_apply_getElem f cs t hs0 hst a (e i) rfl (by exact i.isLt),
      blkU_apply_getElem f cs t hs0 hst c (e i) rfl (by exact i.isLt)]
    rfl
  have hsum : ((((bs.map rk1).sum a c : ℚ) : ℝ)) =
      ∑ i : Fin bs.length, ((rk1 bs[i.val] a c : ℚ) : ℝ) := by
    have hcast : ((((bs.map rk1).sum a c : ℚ) : ℝ)) =
        (bs.map fun b => ((rk1 b a c : ℚ) : ℝ)).sum := by
      induction bs with
      | nil => simp
      | cons b bs ih => simp [ih]
    rw [hcast]
    exact (Fin.sum_univ_fun_getElem bs (fun b => ((rk1 b a c : ℚ) : ℝ))).symm
  rw [hUfin, hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cast_rk1_apply _ (hpos _ (List.getElem_mem i.isLt)).1]

/-- The exact internal basis is an isometry. -/
theorem realLin_blkU_norm_internal (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t)
    (x : EuclideanSpace ℝ (Fin (blkDim cs t s))) : ‖realLin (blkU f cs t s) x‖ = ‖x‖ :=
  realLin_norm_of_transpose_mul_self _ (blkU_transpose_mul_self f cs hcs t hs0 hst) x

/-- Every exact block basis is a contraction: internal blocks are isometric and the two end
columns inherit the unit bounds of `u` and `v`. -/
theorem realLin_blkU_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1) (t : ℕ) (s : Fin (t + 1)) :
    ‖realLin (blkU f cs t s)‖ ≤ 1 := by
  by_cases hs0 : s.val = 0
  · have hF := realLin_norm_sq_le_frobenius (blkU f cs t s)
    have hsum : ∑ a, ∑ i, blkU f cs t s a i ^ 2 = ‖ratVec f.u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro a _
      have hd : blkDim cs t s = 1 := by simp [blkDim, hs0]
      let e : Fin 1 ≃ Fin (blkDim cs t s) := finCongr hd.symm
      rw [← Equiv.sum_comp e (fun i => blkU f cs t s a i ^ 2)]
      simp [blkU, hs0, e, ratVec]
    have hsq : ‖realLin (blkU f cs t s)‖ ^ 2 ≤ 1 := by
      rw [hsum] at hF
      exact hF.trans (by nlinarith [norm_nonneg (ratVec f.u)])
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · by_cases hst : s.val = t
    · have hF := realLin_norm_sq_le_frobenius (blkU f cs t s)
      have ht : t ≠ 0 := by omega
      have hsum : ∑ a, ∑ i, blkU f cs t s a i ^ 2 = ‖ratVec f.v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_congr rfl
        intro a _
        have hd : blkDim cs t s = 1 := by simp [blkDim, hs0, hst]
        let e : Fin 1 ≃ Fin (blkDim cs t s) := finCongr hd.symm
        rw [← Equiv.sum_comp e (fun i => blkU f cs t s a i ^ 2)]
        simp [blkU, hs0, hst, ht, e, ratVec]
      have hsq : ‖realLin (blkU f cs t s)‖ ^ 2 ≤ 1 := by
        rw [hsum] at hF
        exact hF.trans (by nlinarith [norm_nonneg (ratVec f.v)])
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [realLin_blkU_norm_internal f cs hcs t hs0 hst, one_mul]

/-- A diagonal matrix with entries in `[-1,1]` is a contraction. -/
theorem realLin_diagonal_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, |q i| ≤ 1) : ‖realLin (Matrix.diagonal q)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have hsq : ‖realLin (Matrix.diagonal q) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    simp only [realLin_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, mul_pow]
      have hqi : q i ^ 2 ≤ 1 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hq i) 2
      nlinarith [sq_nonneg (x.ofLp i)]
    · intro j _ hj
      rw [if_neg (Ne.symm hj), zero_mul]
    · simp
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- The scale relating `blkB` to the exact basis `blkU`. -/
noncomputable def blkScale (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (s : Fin (t + 1)) (i : Fin (blkDim cs t s)) : ℝ :=
  if s.val = 0 ∨ s.val = t then 1 else
    let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
    let b := bs.getD i.val 0
    (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖

/-- The approximate rational basis is the exact basis times its diagonal scale. -/
theorem blkB_cast_eq_blkU_mul_diagonal (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) (s : Fin (t + 1)) :
    (blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) =
      blkU f cs t s * Matrix.diagonal (blkScale f cs t η s) := by
  ext a i
  rw [Matrix.mul_diagonal]
  by_cases hs0 : s.val = 0
  · simp [blkB, blkU, blkScale, hs0]
  · by_cases hst : s.val = t
    · have ht : t ≠ 0 := by omega
      simp [blkB, blkU, blkScale, hs0, hst, ht]
    · let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
      let b := bs.getD i.val 0
      unfold blkB blkU blkScale
      simp only [hs0, hst, or_self, if_false]
      dsimp [Matrix.map]
      change ((sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) * b a : ℚ) : ℝ) =
        ((b a : ℝ) / ‖ratVec b‖) *
          ((sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖)
      push_cast
      by_cases hn : ‖ratVec b‖ = 0
      · have hb0 : (b a : ℝ) = 0 := by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin f.r) => x.ofLp a) (norm_eq_zero.1 hn)
          simpa [ratVec] using h
        rw [hb0, hn]
        simp
      · field_simp [hn]

/-- The scale of every internal column lies in `[0,1]` and differs from one by at most
`‖b‖·tol`. -/
theorem blkScale_bounds_internal (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) (η : ℚ) {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t)
    (i : Fin (blkDim cs t s)) :
    0 ≤ blkScale f cs t η s i ∧ blkScale f cs t η s i ≤ 1 ∧
      |blkScale f cs t η s i - 1| ≤
        ‖ratVec ((cs.getD (s.val - 1) (CutQ.none f.r)).bs.getD i.val 0)‖ *
          (tolB t η (cs.getD (s.val - 1) (CutQ.none f.r)).bs.length f.r : ℝ) := by
  let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
  let b := bs.getD i.val 0
  obtain ⟨hpos, -, -⟩ := cutOK_getD cs hcs (s.val - 1)
  have hlen : blkDim cs t s = bs.length := by simp [blkDim, hs0, hst, bs]
  have hi : i.val < bs.length := by rw [← hlen]; exact i.isLt
  have hbmem : b ∈ bs := by
    change bs.getD i.val 0 ∈ bs
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hb := hpos b hbmem
  have hn : ‖ratVec b‖ ^ 2 = ((b ⬝ᵥ b : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_ratVec]
    simp [dotProduct]
  have hn0 : 0 < ‖ratVec b‖ := by
    have hs : 0 < ‖ratVec b‖ ^ 2 := by
      rw [hn]
      exact_mod_cast hb.1
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.1 hs))
  have hsqrt : √(((1 / (b ⬝ᵥ b) : ℚ) : ℝ)) = ‖ratVec b‖⁻¹ := by
    push_cast
    rw [← hn, one_div, Real.sqrt_inv, Real.sqrt_sq hn0.le]
  have htol : 0 < tolB t η bs.length f.r := by
    unfold tolB
    exact div_pos (kap0_pos _ _) (by positivity)
  obtain ⟨hl0, hl1, hl2, hhi⟩ := sqrt_bracket (x := 1 / (b ⬝ᵥ b))
    (div_pos zero_lt_one hb.1).le htol
  have hlo0 : (0 : ℝ) ≤ (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) := by
    exact_mod_cast hl0
  have hlow : 0 ≤ ‖ratVec b‖⁻¹ -
      (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) := by
    rw [← hsqrt]
    linarith
  have hupp : ‖ratVec b‖⁻¹ -
      (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) ≤
        (tolB t η bs.length f.r : ℝ) := by
    rw [← hsqrt]
    have heq : (sqrtHi (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) -
        (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) =
          (tolB t η bs.length f.r : ℝ) := by exact_mod_cast hhi
    linarith
  have hq0 : 0 ≤ blkScale f cs t η s i := by
    unfold blkScale
    simp only [hs0, hst, or_self, if_false]
    change 0 ≤ (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖
    exact mul_nonneg hlo0 hn0.le
  have hq1 : blkScale f cs t η s i ≤ 1 := by
    unfold blkScale
    simp only [hs0, hst, or_self, if_false]
    change (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖ ≤ 1
    have hle : (sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) ≤ ‖ratVec b‖⁻¹ := by
      rw [← hsqrt]; exact hl1
    calc _ ≤ ‖ratVec b‖⁻¹ * ‖ratVec b‖ :=
        mul_le_mul_of_nonneg_right hle hn0.le
      _ = 1 := inv_mul_cancel₀ hn0.ne'
  refine ⟨hq0, hq1, ?_⟩
  have habs : |(sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) - ‖ratVec b‖⁻¹| ≤
      (tolB t η bs.length f.r : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  unfold blkScale
  simp only [hs0, hst, or_self, if_false]
  change |(sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖ - 1| ≤
    ‖ratVec b‖ * (tolB t η bs.length f.r : ℝ)
  calc |(sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) * ‖ratVec b‖ - 1|
      = |((sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) - ‖ratVec b‖⁻¹) *
          ‖ratVec b‖| := by congr 1 <;> field_simp [hn0.ne'] <;> ring
    _ = |(sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) : ℝ) - ‖ratVec b‖⁻¹| *
          ‖ratVec b‖ := by rw [abs_mul, abs_of_pos hn0]
    _ ≤ (tolB t η bs.length f.r : ℝ) * ‖ratVec b‖ := by gcongr
    _ = ‖ratVec b‖ * (tolB t η bs.length f.r : ℝ) := by ring

/-- All approximate block bases are contractions. -/
theorem realLin_blkB_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1) (t : ℕ) (η : ℚ)
    (s : Fin (t + 1)) : ‖realLin ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)))‖ ≤ 1 := by
  rw [blkB_cast_eq_blkU_mul_diagonal, realLin_mul]
  have hd : ‖realLin (Matrix.diagonal (blkScale f cs t η s))‖ ≤ 1 := by
    apply realLin_diagonal_norm_le
    intro i
    by_cases hs0 : s.val = 0
    · simp [blkScale, hs0]
    · by_cases hst : s.val = t
      · simp [blkScale, hs0, hst]
      · obtain ⟨h0, h1, -⟩ := blkScale_bounds_internal f cs hcs t η hs0 hst i
        exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU := realLin_blkU_norm_le f cs hcs hu hv t s
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖realLin (blkU f cs t s)‖ * ‖realLin (Matrix.diagonal (blkScale f cs t η s))‖ ≤ 1 * 1 :=
      mul_le_mul hU hd (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

/-- Frobenius bound for the approximate-normalization error of one block. -/
theorem blkB_sub_blkU_frobenius_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) (η : ℚ) (s : Fin (t + 1)) :
    ∑ a, ∑ i, ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i - blkU f cs t s a i) ^ 2 ≤
      (blkDim cs t s : ℝ) * (f.r : ℝ) *
        (tolB t η (cs.getD (s.val - 1) (CutQ.none f.r)).bs.length f.r : ℝ) ^ 2 := by
  let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
  have ht0 : 0 ≤ (tolB t η bs.length f.r : ℝ) := by
    have ht : 0 < tolB t η bs.length f.r := div_pos (kap0_pos _ _) (by positivity)
    exact_mod_cast ht.le
  by_cases hs0 : s.val = 0
  · simp [blkB, blkU, hs0]
    positivity
  · by_cases hst : s.val = t
    · have ht : t ≠ 0 := by omega
      simp [blkB, blkU, hs0, hst, ht]
      positivity
    · obtain ⟨hpos, -, -⟩ := cutOK_getD cs hcs (s.val - 1)
      have hlen : blkDim cs t s = bs.length := by simp [blkDim, hs0, hst, bs]
      have hU := blkU_transpose_mul_self f cs hcs t hs0 hst
      have hcol : ∀ i : Fin (blkDim cs t s),
          ∑ a, ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i - blkU f cs t s a i) ^ 2 ≤
            (f.r : ℝ) * (tolB t η bs.length f.r : ℝ) ^ 2 := by
        intro i
        have hi : i.val < bs.length := by rw [← hlen]; exact i.isLt
        let b := bs.getD i.val 0
        have hbmem : b ∈ bs := by
          change bs.getD i.val 0 ∈ bs
          rw [List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi
        have hb := hpos b hbmem
        have hn : ‖ratVec b‖ ^ 2 = ((b ⬝ᵥ b : ℚ) : ℝ) := by
          rw [← real_inner_self_eq_norm_sq, inner_ratVec]
          simp [dotProduct]
        have hdiff : ∀ a, (blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i - blkU f cs t s a i =
            (blkScale f cs t η s i - 1) * blkU f cs t s a i := by
          intro a
          have h := congrFun (congrFun (blkB_cast_eq_blkU_mul_diagonal f cs t η s) a) i
          rw [Matrix.mul_diagonal] at h
          rw [h]
          ring
        have hunit : ∑ a, blkU f cs t s a i ^ 2 = 1 := by
          have h := congrFun (congrFun hU i) i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
          simpa [pow_two] using h
        have hsum : ∑ a, ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i -
            blkU f cs t s a i) ^ 2 = (blkScale f cs t η s i - 1) ^ 2 := by
          simp_rw [hdiff]
          calc _ = (blkScale f cs t η s i - 1) ^ 2 * ∑ a, blkU f cs t s a i ^ 2 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro a _
                ring
            _ = _ := by rw [hunit, mul_one]
        rw [hsum]
        obtain ⟨-, -, hq⟩ := blkScale_bounds_internal f cs hcs t η hs0 hst i
        have ht0 : 0 ≤ (tolB t η bs.length f.r : ℝ) := by
          have ht : 0 < tolB t η bs.length f.r := by
            unfold tolB
            have := kap0_pos t η
            positivity
          exact_mod_cast ht.le
        calc (blkScale f cs t η s i - 1) ^ 2
            ≤ (‖ratVec b‖ * (tolB t η bs.length f.r : ℝ)) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hq 2
          _ = ‖ratVec b‖ ^ 2 * (tolB t η bs.length f.r : ℝ) ^ 2 := by ring
          _ ≤ (f.r : ℝ) * (tolB t η bs.length f.r : ℝ) ^ 2 := by
              gcongr
              rw [hn]
              exact_mod_cast hb.2
      calc ∑ a, ∑ i, ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i -
            blkU f cs t s a i) ^ 2
          = ∑ i, ∑ a, ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) a i -
            blkU f cs t s a i) ^ 2 := Finset.sum_comm
        _ ≤ ∑ _i : Fin (blkDim cs t s), (f.r : ℝ) * (tolB t η bs.length f.r : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcol i
        _ = (blkDim cs t s : ℝ) * (f.r : ℝ) * (tolB t η bs.length f.r : ℝ) ^ 2 := by
            simp [nsmul_eq_mul]
            ring

/-- The approximate basis is within `κ₀/8` of the exact basis in operator norm. -/
theorem realLin_blkB_sub_blkU_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) (η : ℚ) (s : Fin (t + 1)) :
    ‖realLin ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) - blkU f cs t s)‖ ≤
      (kap0 t η : ℝ) / 8 := by
  have hk0 : (0 : ℝ) ≤ (kap0 t η : ℝ) := by exact_mod_cast (kap0_pos t η).le
  by_cases hs0 : s.val = 0
  · have hBU : (blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) = blkU f cs t s := by
      ext a i
      simp [blkB, blkU, hs0]
    rw [hBU]
    simp [realLin]
    positivity
  by_cases hst : s.val = t
  · have ht : t ≠ 0 := by omega
    have hBU : (blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) = blkU f cs t s := by
      ext a i
      simp [blkB, blkU, hs0, hst, ht]
    rw [hBU]
    simp [realLin]
    positivity
  have hlen : blkDim cs t s = (cs.getD (s.val - 1) (CutQ.none f.r)).bs.length := by
    simp [blkDim, hs0, hst]
  have hF := (realLin_norm_sq_le_frobenius
    ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) - blkU f cs t s)).trans
      (blkB_sub_blkU_frobenius_le f cs hcs t η s)
  let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
  let Ds : ℝ := blkDim cs t s
  let rr : ℝ := f.r
  let k : ℝ := kap0 t η
  have hD0 : 0 ≤ Ds := by positivity
  have hr0 : 0 ≤ rr := by positivity
  have hk0 : 0 ≤ k := by dsimp [k]; exact_mod_cast (kap0_pos t η).le
  have hfactor : Ds * rr ≤ (Ds + 1) ^ 2 * (rr + 1) ^ 2 := by
    nlinarith [mul_nonneg hD0 hr0]
  have htEq : (tolB t η bs.length f.r : ℝ) = k / (8 * (Ds + 1) * (rr + 1)) := by
    simp [tolB, Ds, rr, k, bs, hlen]
  have harith : Ds * rr * (tolB t η bs.length f.r : ℝ) ^ 2 ≤ (k / 8) ^ 2 := by
    rw [htEq]
    have hprod := mul_le_mul_of_nonneg_right hfactor (sq_nonneg k)
    field_simp
    nlinarith
  have hsq : ‖realLin ((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)) - blkU f cs t s)‖ ^ 2 ≤
      ((kap0 t η : ℝ) / 8) ^ 2 := by
    exact hF.trans (by simpa [Ds, rr, k, bs] using harith)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The canonical equivalence between sigma block indices and flat output coordinates. -/
def blockEquiv {r : ℕ} (cs : List (CutQ r)) (t : ℕ) : BIdx cs t ≃ Fin (widthD cs t) :=
  finSigmaFinEquiv

/-- The real cast of the computable approximate block core. -/
noncomputable def coreA (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) : Matrix (BIdx cs t) (BIdx cs t) ℝ :=
  (coreG f cs t η κ).map (fun q : ℚ => (q : ℝ))

/-- Reindexing a real matrix intertwines with `pullE`. -/
theorem pullE_realLin_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (e : ι ≃ Fin r) (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    LOT.pullE e (realLin (A.submatrix e.symm e.symm) y) = realLin A (LOT.pullE e y) := by
  ext x
  simp only [realLin_apply, LOT.pullE_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  simp

/-- Reindexing does not increase the operator norm. -/
theorem realLin_submatrix_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (e : ι ≃ Fin r) (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ‖realLin A‖ ≤ C) :
    ‖realLin (A.submatrix e.symm e.symm)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun y => ?_)
  calc ‖realLin (A.submatrix e.symm e.symm) y‖ =
        ‖LOT.pullE e (realLin (A.submatrix e.symm e.symm) y)‖ := (I5.norm_pullE e _).symm
    _ = ‖realLin A (LOT.pullE e y)‖ := by rw [pullE_realLin_submatrix]
    _ ≤ ‖realLin A‖ * ‖LOT.pullE e y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖y‖ := by rw [I5.norm_pullE]; gcongr

/-- The exact real core, with the same single block-shift support as `coreG`. -/
noncomputable def coreU (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (κ : TKey V d) :
    Matrix (BIdx cs t) (BIdx cs t) ℝ :=
  fun x y =>
    if y.1.val = κ.1 ∧ x.1.val = κ.1 + 1 then
      ∑ a, ∑ b, blkU f cs t x.1 a x.2 * (f.A κ a b : ℝ) * blkU f cs t y.1 b y.2
    else 0

/-- A vector supported in one block of the graded space. -/
noncomputable def blkVec (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (s : Fin (t + 1))
    (z : EuclideanSpace ℝ (Fin (blkDim cs t s))) : EuclideanSpace ℝ (BIdx cs t) :=
  WithLp.toLp 2 (fun x => if h : x.1 = s then z.ofLp (Fin.cast (congrArg (blkDim cs t) h) x.2) else 0)

/-- On the nonzero block, `coreU` is `Uₛ₊₁ᵀ A Uₛ`. -/
theorem coreU_apply_of_shift (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (x2 : Fin (blkDim cs t s)) (y2 : Fin (blkDim cs t j)) :
    coreU f cs t κ ⟨s, x2⟩ ⟨j, y2⟩ =
      ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) * blkU f cs t j) x2 y2 := by
  simp only [coreU, hκ, hs, Sigma.mk.inj_iff, true_and, if_pos]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The exact core advances a supported vector by its block matrix and leaves all other blocks zero. -/
theorem realLin_coreU_blkVec (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (z : EuclideanSpace ℝ (Fin (blkDim cs t j))) :
    realLin (coreU f cs t κ) (blkVec f cs t j z) =
      blkVec f cs t s
        (realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) * blkU f cs t j) z) := by
  ext x
  rcases x with ⟨xi, x2⟩
  by_cases hx : xi = s
  · subst xi
    simp only [blkVec, dif_pos, Fin.cast_refl, realLin_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro y2 _
      rw [coreU_apply_of_shift f cs t κ hκ hs]
      simp [blkVec]
    · intro b _ hbj
      simp [blkVec, hbj]
    · simp
  · simp only [blkVec, dif_neg hx]
    rw [realLin_apply, Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y = j
    · subst y
      by_cases hcond : xi.val = κ.1 + 1
      · have hsx : xi.val = s.val := by omega
        exact (hx (Fin.ext hsx)).elim
      · have hcond' : xi.val ≠ j.val + 1 := by
          intro h
          apply hcond
          rw [h, hκ]
        simp [coreU, hκ, hs, hcond']
    · simp [blkVec, hy]

/-- Reindexing preserves real inner products. -/
theorem inner_pullE {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (e : ι ≃ Fin r)
    (x y : EuclideanSpace ℝ (Fin r)) : ⟪x, y⟫ = ⟪LOT.pullE e x, LOT.pullE e y⟫ := by
  rw [LOT.inner_euclid, LOT.inner_euclid]
  simp only [LOT.pullE_apply]
  exact (Equiv.sum_comp e (fun i => x.ofLp i * y.ofLp i)).symm

/-- Transposition preserves the Euclidean operator norm. -/
theorem realLin_transpose_norm_le {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (A : Matrix μ ν ℝ) : ‖realLin Aᵀ‖ ≤ ‖realLin A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
  have hsq : ‖realLin Aᵀ y‖ ^ 2 = ⟪realLin A (realLin Aᵀ y), y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (realLin_inner_transpose A (realLin Aᵀ y) y).symm
  have h1 : ⟪realLin A (realLin Aᵀ y), y⟫ ≤ ‖realLin A (realLin Aᵀ y)‖ * ‖y‖ :=
    real_inner_le_norm _ _
  have h2 : ‖realLin A (realLin Aᵀ y)‖ ≤ ‖realLin A‖ * ‖realLin Aᵀ y‖ :=
    (realLin A).le_opNorm _
  have hz : ‖realLin Aᵀ y‖ ^ 2 ≤ (‖realLin A‖ * ‖realLin Aᵀ y‖) * ‖y‖ := by
    rw [hsq]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  by_cases hz0 : ‖realLin Aᵀ y‖ = 0
  · rw [hz0]
    positivity
  · have hzpos : 0 < ‖realLin Aᵀ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    refine le_of_mul_le_mul_right ?_ hzpos
    nlinarith

@[simp] theorem blkVec_sub (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (x y : EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    blkVec f cs t s (x - y) = blkVec f cs t s x - blkVec f cs t s y := by
  ext z
  by_cases h : z.1 = s <;> simp [blkVec, h]

/-- Two vectors supported in the same block have the inner product of their coordinates. -/
theorem inner_blkVec (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (x y : EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    ⟪blkVec f cs t s x, blkVec f cs t s y⟫ = ⟪x, y⟫ := by
  rw [LOT.inner_euclid, LOT.inner_euclid, Fintype.sum_sigma, Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro i _
    simp [blkVec]
  · intro b _ hb
    simp [blkVec, hb]
  · simp

/-- Same-block embedding preserves the norm. -/
theorem norm_blkVec (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (x : EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    ‖blkVec f cs t s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_blkVec]

/-- `coreU` reads only the source block of an arbitrary vector. -/
theorem realLin_coreU_eq_block (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (y : EuclideanSpace ℝ (BIdx cs t)) :
    realLin (coreU f cs t κ) y =
      blkVec f cs t s
        (realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) * blkU f cs t j)
          (I5.blockRes (blkDim cs t) j y)) := by
  have hy : realLin (coreU f cs t κ) y =
      realLin (coreU f cs t κ) (blkVec f cs t j (I5.blockRes (blkDim cs t) j y)) := by
    ext x
    simp only [realLin_apply]
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro z _
      simp [blkVec, I5.blockRes_apply]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      have hc : ¬(b.val = κ.1 ∧ x.1.val = κ.1 + 1) := by
        intro h
        apply hb
        apply Fin.ext
        exact h.1.trans hκ
      have hz0 : coreU f cs t κ x ⟨b, z⟩ = 0 := if_neg hc
      rw [hz0, zero_mul]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      have hc : ¬(b.val = κ.1 ∧ x.1.val = κ.1 + 1) := fun h => hb (Fin.ext (h.1.trans hκ))
      have hz0 : coreU f cs t κ x ⟨b, z⟩ = 0 := if_neg hc
      rw [hz0, zero_mul]
    · simp
  rw [hy, realLin_coreU_blkVec f cs t κ hκ hs]

/-- Each exact core is a contraction. -/
theorem realLin_coreU_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1) :
    ‖realLin (coreU f cs t κ)‖ ≤ 1 := by
  have hUs : ‖realLin (blkU f cs t s)‖ ≤ 1 := realLin_blkU_norm_le f cs hcs hu hv t s
  have hUj : ‖realLin (blkU f cs t j)‖ ≤ 1 := realLin_blkU_norm_le f cs hcs hu hv t j
  have hUst : ‖realLin (blkU f cs t s)ᵀ‖ ≤ 1 :=
    (realLin_transpose_norm_le _).trans hUs
  have hAr : ‖realLin ((f.A κ).map (fun q : ℚ => (q : ℝ)))‖ ≤ 1 := (hA κ).norm_le
  have hcore : ‖realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) *
      blkU f cs t j)‖ ≤ 1 := by
    calc _ ≤ ‖realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)))‖ *
          ‖realLin (blkU f cs t j)‖ := realLin_norm_mul_le _ _
      _ ≤ (‖realLin (blkU f cs t s)ᵀ‖ * ‖realLin ((f.A κ).map (fun q : ℚ => (q : ℝ)))‖) *
          ‖realLin (blkU f cs t j)‖ := by gcongr; exact realLin_norm_mul_le _ _
      _ ≤ 1 := by
        have h1 := mul_le_mul hUst hAr (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        have h2 := mul_le_mul h1 hUj (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
        simpa using h2
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  rw [realLin_coreU_eq_block f cs t κ hκ hs, norm_blkVec, one_mul]
  have hstep : ‖realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) *
      blkU f cs t j) (I5.blockRes (blkDim cs t) j y)‖ ≤
        ‖I5.blockRes (blkDim cs t) j y‖ := by
    calc _ ≤ ‖realLin ((blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) *
          blkU f cs t j)‖ * ‖I5.blockRes (blkDim cs t) j y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖I5.blockRes (blkDim cs t) j y‖ := by gcongr
      _ = _ := one_mul _
  refine hstep.trans ?_
  have hsq := I5.norm_sq_sigma (blkDim cs t) y
  have hterm : ‖I5.blockRes (blkDim cs t) j y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖I5.blockRes (blkDim cs t) i y‖)
      (Finset.mem_univ j)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hterm

/-- On its nonzero block, `coreA` is the analogous product of approximate bases. -/
theorem coreA_apply_of_shift (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (x2 : Fin (blkDim cs t s)) (y2 : Fin (blkDim cs t j)) :
    coreA f cs t η κ ⟨s, x2⟩ ⟨j, y2⟩ =
      (((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)))ᵀ *
        (f.A κ).map (fun q : ℚ => (q : ℝ)) *
          (blkB f cs t η j).map (fun q : ℚ => (q : ℝ))) x2 y2 := by
  simp only [coreA, coreG, hκ, hs, Matrix.map_apply, and_self, if_true]
  push_cast
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `coreA` also reads only the source block. -/
theorem realLin_coreA_eq_block (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (y : EuclideanSpace ℝ (BIdx cs t)) :
    realLin (coreA f cs t η κ) y =
      blkVec f cs t s
        (realLin (((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)))ᵀ *
          (f.A κ).map (fun q : ℚ => (q : ℝ)) *
            (blkB f cs t η j).map (fun q : ℚ => (q : ℝ)))
          (I5.blockRes (blkDim cs t) j y)) := by
  have hy : realLin (coreA f cs t η κ) y =
      realLin (coreA f cs t η κ) (blkVec f cs t j (I5.blockRes (blkDim cs t) j y)) := by
    ext x
    simp only [realLin_apply]
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro z _
      simp [blkVec, I5.blockRes_apply]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      have hc : ¬(b.val = κ.1 ∧ x.1.val = κ.1 + 1) := by
        intro h
        apply hb
        apply Fin.ext
        exact h.1.trans hκ
      have hz0 : coreA f cs t η κ x ⟨b, z⟩ = 0 := by simp [coreA, coreG, hc]
      rw [hz0, zero_mul]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      have hc : ¬(b.val = κ.1 ∧ x.1.val = κ.1 + 1) := fun h => hb (Fin.ext (h.1.trans hκ))
      have hz0 : coreA f cs t η κ x ⟨b, z⟩ = 0 := by simp [coreA, coreG, hc]
      rw [hz0, zero_mul]
    · simp
  rw [hy]
  ext x
  rcases x with ⟨xi, x2⟩
  by_cases hx : xi = s
  · subst xi
    simp only [blkVec, dif_pos, Fin.cast_refl, realLin_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro y2 _
      rw [coreA_apply_of_shift f cs t η κ hκ hs]
      simp [blkVec, I5.blockRes_apply]
    · intro b _ hbj
      simp [blkVec, hbj]
    · simp
  · simp only [blkVec, dif_neg hx]
    rw [realLin_apply, Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y = j
    · subst y
      by_cases hcond : xi.val = κ.1 + 1
      · have hsx : xi.val = s.val := by omega
        exact (hx (Fin.ext hsx)).elim
      · have hcond' : xi.val ≠ j.val + 1 := by
          intro h
          apply hcond
          rw [h, hκ]
        simp [coreA, coreG, hκ, hs, hcond']
    · simp [blkVec, hy]

/-- The core difference is supported in the same single block. -/
theorem realLin_coreA_sub_coreU_eq_block (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val) (hs : s.val = j.val + 1)
    (y : EuclideanSpace ℝ (BIdx cs t)) :
    realLin (coreA f cs t η κ - coreU f cs t κ) y =
      blkVec f cs t s
        (realLin (((blkB f cs t η s).map (fun q : ℚ => (q : ℝ)))ᵀ *
            (f.A κ).map (fun q : ℚ => (q : ℝ)) * (blkB f cs t η j).map (fun q : ℚ => (q : ℝ)) -
          (blkU f cs t s)ᵀ * (f.A κ).map (fun q : ℚ => (q : ℝ)) * blkU f cs t j)
          (I5.blockRes (blkDim cs t) j y)) := by
  rw [realLin_sub, _root_.sub_apply, realLin_coreA_eq_block f cs t η κ hκ hs,
    realLin_coreU_eq_block f cs t κ hκ hs, realLin_sub, _root_.sub_apply, blkVec_sub]

/-- The approximate core differs from the exact core by at most `3κ₀/8`. -/
theorem realLin_coreA_sub_coreU_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (η : ℚ) (κ : TKey V d) {j s : Fin (t + 1)} (hκ : κ.1 = j.val)
    (hs : s.val = j.val + 1) : ‖realLin (coreA f cs t η κ - coreU f cs t κ)‖ ≤
      3 * (kap0 t η : ℝ) / 8 := by
  let Bs := (blkB f cs t η s).map (fun q : ℚ => (q : ℝ))
  let Bj := (blkB f cs t η j).map (fun q : ℚ => (q : ℝ))
  let Us := blkU f cs t s
  let Uj := blkU f cs t j
  let A := (f.A κ).map (fun q : ℚ => (q : ℝ))
  have hBs : ‖realLin Bs‖ ≤ 1 := realLin_blkB_norm_le f cs hcs hu hv t η s
  have hBj : ‖realLin Bj‖ ≤ 1 := realLin_blkB_norm_le f cs hcs hu hv t η j
  have hUs : ‖realLin Us‖ ≤ 1 := realLin_blkU_norm_le f cs hcs hu hv t s
  have hUj : ‖realLin Uj‖ ≤ 1 := realLin_blkU_norm_le f cs hcs hu hv t j
  have hAr : ‖realLin A‖ ≤ 1 := (hA κ).norm_le
  have hEs : ‖realLin (Bs - Us)‖ ≤ (kap0 t η : ℝ) / 8 :=
    realLin_blkB_sub_blkU_norm_le f cs hcs t η s
  have hEj : ‖realLin (Bj - Uj)‖ ≤ (kap0 t η : ℝ) / 8 :=
    realLin_blkB_sub_blkU_norm_le f cs hcs t η j
  have hEst : ‖realLin (Bs - Us)ᵀ‖ ≤ (kap0 t η : ℝ) / 8 :=
    (realLin_transpose_norm_le _).trans hEs
  have hk : (0 : ℝ) ≤ (kap0 t η : ℝ) := by exact_mod_cast (kap0_pos t η).le
  have hdecomp : Bsᵀ * A * Bj - Usᵀ * A * Uj =
      (Bs - Us)ᵀ * A * Bj + Usᵀ * A * (Bj - Uj) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hX : ‖realLin ((Bs - Us)ᵀ * A * Bj)‖ ≤ (kap0 t η : ℝ) / 8 := by
    calc _ ≤ ‖realLin ((Bs - Us)ᵀ * A)‖ * ‖realLin Bj‖ := realLin_norm_mul_le _ _
      _ ≤ (‖realLin (Bs - Us)ᵀ‖ * ‖realLin A‖) * ‖realLin Bj‖ := by
        gcongr
        exact realLin_norm_mul_le _ _
      _ ≤ (kap0 t η : ℝ) / 8 := by
        have h1 := mul_le_mul hEst hAr (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hBj (norm_nonneg _) (by positivity)
        simpa using h2
  have hY : ‖realLin (Usᵀ * A * (Bj - Uj))‖ ≤ (kap0 t η : ℝ) / 8 := by
    have hUst : ‖realLin Usᵀ‖ ≤ 1 := (realLin_transpose_norm_le _).trans hUs
    calc _ ≤ ‖realLin (Usᵀ * A)‖ * ‖realLin (Bj - Uj)‖ := realLin_norm_mul_le _ _
      _ ≤ (‖realLin Usᵀ‖ * ‖realLin A‖) * ‖realLin (Bj - Uj)‖ := by
        gcongr
        exact realLin_norm_mul_le _ _
      _ ≤ (kap0 t η : ℝ) / 8 := by
        have h1 := mul_le_mul hUst hAr (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        have h2 := mul_le_mul h1 hEj (norm_nonneg _) (by positivity)
        simpa using h2
  have hblock : ‖realLin (Bsᵀ * A * Bj - Usᵀ * A * Uj)‖ ≤ 3 * (kap0 t η : ℝ) / 8 := by
    rw [hdecomp, realLin_add]
    have hk : (0 : ℝ) ≤ (kap0 t η : ℝ) := by exact_mod_cast (kap0_pos t η).le
    exact (norm_add_le _ _).trans (by linarith)
  have hk0 : (0 : ℝ) ≤ (kap0 t η : ℝ) := by exact_mod_cast (kap0_pos t η).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [realLin_coreA_sub_coreU_eq_block f cs t η κ hκ hs, norm_blkVec]
  have hstep := ContinuousLinearMap.le_opNorm
    (realLin (Bsᵀ * A * Bj - Usᵀ * A * Uj)) (I5.blockRes (blkDim cs t) j y)
  have hres : ‖I5.blockRes (blkDim cs t) j y‖ ≤ ‖y‖ := by
    have hsq := I5.norm_sq_sigma (blkDim cs t) y
    have hterm : ‖I5.blockRes (blkDim cs t) j y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hsq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg ‖I5.blockRes (blkDim cs t) i y‖)
        (Finset.mem_univ j)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hterm
  change ‖realLin (Bsᵀ * A * Bj - Usᵀ * A * Uj) (I5.blockRes (blkDim cs t) j y)‖ ≤
    3 * (kap0 t η : ℝ) / 8 * ‖y‖
  exact hstep.trans (mul_le_mul hblock hres (norm_nonneg _) (by positivity))

/-- The exact key operators on the `Fin (widthD cs t)` coordinates. -/
noncomputable def exactM (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (κ : TKey V d) :
    EuclideanSpace ℝ (Fin (widthD cs t)) →L[ℝ] EuclideanSpace ℝ (Fin (widthD cs t)) :=
  realLin ((coreU f cs t κ).submatrix (blockEquiv cs t).symm (blockEquiv cs t).symm)

/-- Exact cores vanish at keys outside the block horizon. -/
theorem exactM_eq_zero_of_not_lt (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (κ : TKey V d) (hκ : ¬κ.1 < t) : exactM f cs t κ = 0 := by
  ext y x
  simp only [exactM, realLin_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : ((blockEquiv cs t).symm z).1.val = κ.1 ∧
      ((blockEquiv cs t).symm x).1.val = κ.1 + 1
  · have hx := ((blockEquiv cs t).symm x).1.isLt
    omega
  · simp only [Matrix.submatrix_apply, coreU, hz, if_false, zero_mul]

/-- All exact key operators are contractions. -/
theorem exactM_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (κ : TKey V d) : ‖exactM f cs t κ‖ ≤ 1 := by
  by_cases hκ : κ.1 < t
  · let j : Fin (t + 1) := ⟨κ.1, by omega⟩
    let s : Fin (t + 1) := ⟨κ.1 + 1, by omega⟩
    have hcore := realLin_coreU_norm_le f cs hcs hA hu hv t κ (j := j) (s := s) rfl rfl
    exact realLin_submatrix_norm_le (blockEquiv cs t) (coreU f cs t κ) zero_le_one hcore
  · rw [exactM_eq_zero_of_not_lt f cs t κ hκ]
    simp

/-- Reindexing commutes with the exact core. -/
theorem pullE_exactM (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (κ : TKey V d)
    (y : EuclideanSpace ℝ (Fin (widthD cs t))) :
    LOT.pullE (blockEquiv cs t) (exactM f cs t κ y) = realLin (coreU f cs t κ)
      (LOT.pullE (blockEquiv cs t) y) := by
  exact pullE_realLin_submatrix (r := widthD cs t) (ι := BIdx cs t)
    (blockEquiv cs t) (coreU f cs t κ) y

@[simp] theorem blkVec_zero (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) : blkVec f cs t s 0 = 0 := by
  ext x
  simp [blkVec]

@[simp] theorem blkVec_add (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (x y : EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    blkVec f cs t s (x + y) = blkVec f cs t s x + blkVec f cs t s y := by
  ext z
  by_cases h : z.1 = s <;> simp [blkVec, h]

@[simp] theorem blkVec_smul (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (c : ℝ) (x : EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    blkVec f cs t s (c • x) = c • blkVec f cs t s x := by
  ext z
  by_cases h : z.1 = s <;> simp [blkVec, h]

/-- `blkVec` commutes with finite sums. -/
theorem blkVec_sum (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (s : Fin (t + 1))
    {α : Type*} (S : Finset α) (g : α → EuclideanSpace ℝ (Fin (blkDim cs t s))) :
    blkVec f cs t s (∑ a ∈ S, g a) = ∑ a ∈ S, blkVec f cs t s (g a) := by
  let L : EuclideanSpace ℝ (Fin (blkDim cs t s)) →+ EuclideanSpace ℝ (BIdx cs t) :=
    { toFun := blkVec f cs t s, map_zero' := blkVec_zero f cs t s,
      map_add' := blkVec_add f cs t s }
  exact map_sum L g S

/-- Coordinates of the projected chain: the root is the distinguished coordinate `1`; every
other block uses `Uᵀ`. -/
noncomputable def chainCoord (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (x : EuclideanSpace ℝ (Fin f.r)) :
    EuclideanSpace ℝ (Fin (blkDim cs t s)) :=
  if s.val = 0 then WithLp.toLp 2 (fun _ => 1) else realLin (blkU f cs t s)ᵀ x

/-- `Uᵀ` is unchanged by the exact projection at an internal cut. -/
theorem realLin_blkU_transpose_prR (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) {s : Fin (t + 1)} (hs0 : s.val ≠ 0) (hst : s.val ≠ t)
    (x : EuclideanSpace ℝ (Fin f.r)) :
    realLin (blkU f cs t s)ᵀ (PrR cs s.val x) = realLin (blkU f cs t s)ᵀ x := by
  have hU := blkU_transpose_mul_self f cs hcs t hs0 hst
  have hm : (blkU f cs t s)ᵀ * (blkU f cs t s * (blkU f cs t s)ᵀ) =
      (blkU f cs t s)ᵀ := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  unfold PrR
  change realLin (blkU f cs t s)ᵀ
    (realLin ((projAtQ cs s.val).map (fun q : ℚ => (q : ℝ))) x) = _
  rw [projAtQ_cast_eq_blkU f cs hcs t hs0 hst]
  calc _ = (realLin (blkU f cs t s)ᵀ ∘L realLin (blkU f cs t s * (blkU f cs t s)ᵀ)) x := rfl
    _ = realLin ((blkU f cs t s)ᵀ * (blkU f cs t s * (blkU f cs t s)ᵀ)) x := by
      exact congrArg
        (fun L : EuclideanSpace ℝ (Fin f.r) →L[ℝ] EuclideanSpace ℝ (Fin (blkDim cs t s)) => L x)
        (realLin_mul (blkU f cs t s)ᵀ (blkU f cs t s * (blkU f cs t s)ᵀ)).symm
    _ = realLin (blkU f cs t s)ᵀ x := by rw [hm]

/-- One live table step intertwines the projected chain with the exact block core. -/
theorem tableStep_exactM {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    {j s : Fin (t + 1)} (hs : s.val = j.val + 1) (w : Word d j.val) (ℓ : Letter d)
    (hw : (P.run w).isSome) (z : EuclideanSpace ℝ (Fin (blkDim cs t j)))
    (y : EuclideanSpace ℝ (Fin (widthD cs t))) (hy : LOT.pullE (blockEquiv cs t) y = blkVec f cs t j z) :
    LOT.pullE (blockEquiv cs t)
        (tableStep P 𝔗 (toTM (exactM f cs t) 𝔗.k) w ℓ y) =
      blkVec f cs t s (realLin (blkU f cs t s)ᵀ
        (tableStep P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) w ℓ (realLin (blkU f cs t j) z))) := by
  unfold tableStep
  split
  · rename_i st hr
    rw [_root_.sum_apply, _root_.sum_apply, map_sum, map_sum, blkVec_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [_root_.smul_apply, _root_.smul_apply, map_smul, map_smul, blkVec_smul]
    congr 1
    change LOT.pullE (blockEquiv cs t) (exactM f cs t (j.val, st.pred, st.cur, ℓ,
        List.ofFn (P.report w T)) y) = blkVec f cs t s (realLin (blkU f cs t s)ᵀ
          (ratOp (f.A (j.val, st.pred, st.cur, ℓ, List.ofFn (P.report w T)))
            (realLin (blkU f cs t j) z)))
    rw [pullE_exactM, hy, realLin_coreU_blkVec f cs t _ rfl hs, realLin_mul, realLin_mul]
    rfl
  · rename_i hr
    rw [hr] at hw
    simp at hw

/-- The distinguished output endpoint pulls back to the constant vector in a one-dimensional block. -/
theorem pullE_blkUnit_eq_blkVec (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (s : Fin (t + 1)) (hs : blkDim cs t s = 1) :
    LOT.pullE (blockEquiv cs t) (ratVec (blkUnit cs t s.val)) =
      blkVec f cs t s (WithLp.toLp 2 (fun _ => 1)) := by
  have hpos : 0 < blkDim cs t s := by omega
  ext x
  rcases x with ⟨xi, x2⟩
  by_cases h : xi = s
  · subst xi
    have hx2 : x2 = ⟨0, hpos⟩ := by
      apply Fin.ext
      have := x2.isLt
      omega
    rw [hx2]
    have hR : (blkVec f cs t s (WithLp.toLp 2 (fun _ => 1))).ofLp ⟨s, ⟨0, hpos⟩⟩ = 1 := by
      simp [blkVec]
    rw [hR, LOT.pullE_apply]
    change ((blkUnit cs t s.val (finSigmaFinEquiv (⟨s, ⟨0, hpos⟩⟩ : BIdx cs t)) : ℚ) : ℝ) = 1
    unfold blkUnit
    rw [dif_pos s.isLt, dif_pos hpos]
    simp [finSigmaFinEquiv_apply]
  · have hne : (⟨xi, x2⟩ : BIdx cs t) ≠ ⟨s, ⟨0, hpos⟩⟩ := by
      intro heq
      exact h (congrArg Sigma.fst heq)
    have hne' : (finSigmaFinEquiv (⟨xi, x2⟩ : BIdx cs t)).val ≠
        (finSigmaFinEquiv (⟨s, ⟨0, hpos⟩⟩ : BIdx cs t)).val := by
      intro heq
      apply hne
      apply finSigmaFinEquiv.injective
      exact Fin.ext heq
    simp only [LOT.pullE_apply, blkVec, h, dif_neg]
    change ((blkUnit cs t s.val (finSigmaFinEquiv (⟨xi, x2⟩ : BIdx cs t)) : ℚ) : ℝ) = 0
    unfold blkUnit
    rw [dif_pos s.isLt, dif_pos hpos, if_neg hne']
    norm_num

/-- The root exact basis sends the distinguished coordinate to `u`. -/
theorem realLin_blkU_root (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) :
    realLin (blkU f cs t ⟨0, Nat.succ_pos t⟩) (WithLp.toLp 2 (fun _ => 1)) = ratVec f.u := by
  ext a
  change (∑ i, blkU f cs t ⟨0, Nat.succ_pos t⟩ a i * (1 : ℝ)) = (f.u a : ℝ)
  have hd : blkDim cs t ⟨0, Nat.succ_pos t⟩ = 1 := by simp [blkDim]
  let e : Fin 1 ≃ Fin (blkDim cs t ⟨0, Nat.succ_pos t⟩) := finCongr hd.symm
  rw [← Equiv.sum_comp e (fun i => blkU f cs t ⟨0, Nat.succ_pos t⟩ a i * (1 : ℝ))]
  simp [blkU, e]

/-- The final exact basis sends the distinguished coordinate to `v`. -/
theorem realLin_blkU_last (f : RProd V d) (cs : List (CutQ f.r)) {t : ℕ} (ht : 1 ≤ t) :
    realLin (blkU f cs t ⟨t, Nat.lt_succ_self t⟩) (WithLp.toLp 2 (fun _ => 1)) = ratVec f.v := by
  ext a
  change (∑ i, blkU f cs t ⟨t, Nat.lt_succ_self t⟩ a i * (1 : ℝ)) = (f.v a : ℝ)
  have hd : blkDim cs t ⟨t, Nat.lt_succ_self t⟩ = 1 := by simp [blkDim, Nat.ne_of_gt ht]
  let e : Fin 1 ≃ Fin (blkDim cs t ⟨t, Nat.lt_succ_self t⟩) := finCongr hd.symm
  rw [← Equiv.sum_comp e (fun i => blkU f cs t ⟨t, Nat.lt_succ_self t⟩ a i * (1 : ℝ))]
  simp [blkU, Nat.ne_of_gt ht, e]

/-- Coordinate recurrence for one live step of the projected chain. -/
theorem chainCoord_succ {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) {j : ℕ} (hj : j + 1 ≤ t) (w : Word d (j + 1)) :
    chainCoord f cs t ⟨j + 1, by omega⟩ (chainR P 𝔗 f cs t (j + 1) w) =
      realLin (blkU f cs t ⟨j + 1, by omega⟩)ᵀ
        (tableStep P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (Fin.tail w) (w 0)
          (chainR P 𝔗 f cs t j (Fin.tail w))) := by
  simp only [chainCoord, Nat.succ_ne_zero, if_false, chainR, I5.echain]
  by_cases h : j + 1 < t
  · rw [if_pos h]
    exact realLin_blkU_transpose_prR f cs hcs t (Nat.succ_ne_zero j) (Nat.ne_of_lt h) _
  · rw [if_neg h]
    rfl

/-- The graded exact block aggregate is the coordinate vector of the projected chain on live words. -/
theorem graded_chain {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    {t : ℕ} (ht : 1 ≤ t) : ∀ (j : ℕ) (hj : j ≤ t) (w : Word d j), P.live w →
      (j < t → chainR P 𝔗 f cs t j w =
        realLin (blkU f cs t ⟨j, by omega⟩)
          (chainCoord f cs t ⟨j, by omega⟩ (chainR P 𝔗 f cs t j w))) ∧
      LOT.pullE (blockEquiv cs t)
        (tableAgg P 𝔗 (ratVec (blkUnit cs t 0)) (toTM (exactM f cs t) 𝔗.k) j w) =
        blkVec f cs t ⟨j, by omega⟩
          (chainCoord f cs t ⟨j, by omega⟩ (chainR P 𝔗 f cs t j w)) := by
  simp only [widthD] at *
  intro j
  induction j with
  | zero =>
      intro hj w hw
      have hchain : chainR P 𝔗 f cs t 0 w = ratVec f.u := by
        simp [chainR, I5.echain, ht, PrR, projAtQ, ratOp_one]
      have hdim : blkDim cs t ⟨0, Nat.succ_pos t⟩ = 1 := by simp [blkDim]
      have hcoord : chainCoord f cs t ⟨0, Nat.succ_pos t⟩ (chainR P 𝔗 f cs t 0 w) =
          WithLp.toLp 2 (fun _ => 1) := by simp [chainCoord]
      constructor
      · intro hjt
        rw [hchain]
        simp only [chainCoord, if_pos rfl, if_true, realLin_blkU_root]
      · simp only [tableAgg]
        change LOT.pullE (blockEquiv cs t)
          (ratVec (blkUnit cs t (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)).val)) = _
        rw [pullE_blkUnit_eq_blkVec f cs t ⟨0, Nat.succ_pos t⟩ hdim, hcoord]
  | succ j ih =>
      intro hj w hw
      have hjt : j < t := by omega
      have htail : P.live (Fin.tail w) := by
        apply P.live_of_ext (Fin.tail w) (w 0)
        change P.live (Fin.cons (w 0) (Fin.tail w))
        rwa [Fin.cons_self_tail]
      have hi := ih (by omega) (Fin.tail w) htail
      let jf : Fin (t + 1) := ⟨j, by omega⟩
      let sf : Fin (t + 1) := ⟨j + 1, by omega⟩
      have hs : sf.val = jf.val + 1 := rfl
      have hstep := tableStep_exactM P 𝔗 f cs t hs (Fin.tail w) (w 0) (by
        exact htail) (chainCoord f cs t jf (chainR P 𝔗 f cs t j (Fin.tail w)))
        (tableAgg P 𝔗 (ratVec (blkUnit cs t 0)) (toTM (exactM f cs t) 𝔗.k) j (Fin.tail w)) hi.2
      rw [← hi.1 hjt] at hstep
      have hcoord := chainCoord_succ P 𝔗 f cs hcs t hj w
      have hsecond : LOT.pullE (blockEquiv cs t)
          (tableAgg P 𝔗 (ratVec (blkUnit cs t 0)) (toTM (exactM f cs t) 𝔗.k) (j + 1) w) =
          blkVec f cs t sf (chainCoord f cs t sf (chainR P 𝔗 f cs t (j + 1) w)) := by
        simp only [tableAgg]
        rw [hstep, hcoord]
      constructor
      · intro hsucc
        have hs0 : sf.val ≠ 0 := by simp [sf]
        have hst : sf.val ≠ t := by simp [sf]; omega
        have hU := projAtQ_cast_eq_blkU f cs hcs t hs0 hst
        have hchain : chainR P 𝔗 f cs t (j + 1) w =
            PrR cs sf.val (tableStep P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k)
              (Fin.tail w) (w 0) (chainR P 𝔗 f cs t j (Fin.tail w))) := by
          simp [chainR, I5.echain, hsucc]
          rfl
        conv_lhs => rw [hchain]
        dsimp [sf] at hU ⊢
        change realLin ((projAtQ cs sf.val).map (fun q : ℚ => (q : ℝ))) _ = _
        rw [hU, realLin_mul]
        rw [hcoord]
        rfl
      · exact hsecond

/-- The exact block data reads the projected chain at every live word. -/
theorem exact_chain_read {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    {t : ℕ} (ht : 1 ≤ t) (w : Word d t) (hw : P.live w) :
    readFn P 𝔗 (ratVec (blkUnit cs t 0)) (ratVec (blkUnit cs t t)) (exactM f cs t) t w =
      ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫ := by
  simp only [widthD] at *
  let sf : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  have hdim : blkDim cs t sf = 1 := by simp [blkDim, sf]
  have hagg := (graded_chain P 𝔗 f cs hcs ht t le_rfl w hw).2
  change LOT.pullE (blockEquiv cs t)
    (tableAgg P 𝔗 (ratVec (blkUnit cs t 0)) (toTM (exactM f cs t) 𝔗.k) t w) =
    blkVec f cs t sf (chainCoord f cs t sf (chainR P 𝔗 f cs t t w)) at hagg
  unfold readFn
  calc
    ⟪ratVec (blkUnit cs t t), tableAgg P 𝔗 (ratVec (blkUnit cs t 0))
        (toTM (exactM f cs t) 𝔗.k) t w⟫ =
      ⟪LOT.pullE (blockEquiv cs t) (ratVec (blkUnit cs t t)),
        LOT.pullE (blockEquiv cs t) (tableAgg P 𝔗 (ratVec (blkUnit cs t 0))
          (toTM (exactM f cs t) 𝔗.k) t w)⟫ :=
      inner_pullE (r := widthD cs t) (ι := BIdx cs t) (blockEquiv cs t) _ _
    _ = ⟪blkVec f cs t sf (WithLp.toLp 2 (fun _ => 1)),
        blkVec f cs t sf (chainCoord f cs t sf (chainR P 𝔗 f cs t t w))⟫ := by
      rw [pullE_blkUnit_eq_blkVec f cs t sf hdim, hagg]
    _ = ⟪WithLp.toLp 2 (fun _ => 1), chainCoord f cs t sf (chainR P 𝔗 f cs t t w)⟫ :=
      inner_blkVec f cs t sf _ _
    _ = ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫ := by
      have hcoord : chainCoord f cs t sf (chainR P 𝔗 f cs t t w) =
          realLin (blkU f cs t sf)ᵀ (chainR P 𝔗 f cs t t w) := by
        simp [chainCoord, sf, Nat.ne_of_gt ht]
      rw [hcoord, ← realLin_inner_transpose]
      have hlast : realLin (blkU f cs t sf) (WithLp.toLp 2 (fun _ => 1)) = ratVec f.v :=
        realLin_blkU_last f cs ht
      rw [hlast]

/-- The reindexed computed core on `Fin (widthD cs t)`, the matrix `roundG` shrinks and rounds
(`CompCDefs.lean:304`). -/
def coreR (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    Matrix (Fin (widthD cs t)) (Fin (widthD cs t)) ℚ :=
  LOT.reM finSigmaFinEquiv (coreG f cs t η κ)

/-- The computed reindexed core is the reindexed real `coreA` (definitional). -/
theorem ratOp_coreR (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    ratOp (coreR f cs t η κ) =
      realLin ((coreA f cs t η κ).submatrix (blockEquiv cs t).symm (blockEquiv cs t).symm) :=
  rfl

/-- The computed core is within `3κ₀/8` of the exact core (`realLin_coreA_sub_coreU_norm_le`). -/
theorem ratOp_coreR_sub_exactM_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (η : ℚ) (κ : TKey V d) (hκ : κ.1 < t) :
    ‖ratOp (coreR f cs t η κ) - exactM f cs t κ‖ ≤ 3 * (kap0 t η : ℝ) / 8 := by
  let j : Fin (t + 1) := ⟨κ.1, by omega⟩
  let s : Fin (t + 1) := ⟨κ.1 + 1, by omega⟩
  have hcore := realLin_coreA_sub_coreU_norm_le f cs hcs hA hu hv t η κ (j := j) (s := s) rfl rfl
  have hk : (0 : ℝ) ≤ 3 * (kap0 t η : ℝ) / 8 := by
    have := (kap0_pos t η).le
    positivity
  have h := realLin_submatrix_norm_le (blockEquiv cs t) (coreA f cs t η κ - coreU f cs t κ) hk
    hcore
  rw [ratOp_coreR, exactM, ← realLin_sub]
  exact h

/-- The computed core has norm `≤ 1 + 3κ₀/8`. -/
theorem ratOp_coreR_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (η : ℚ) (κ : TKey V d) (hκ : κ.1 < t) :
    ‖ratOp (coreR f cs t η κ)‖ ≤ 1 + ((3 * kap0 t η / 8 : ℚ) : ℝ) := by
  have h1 := ratOp_coreR_sub_exactM_norm_le f cs hcs hA hu hv t η κ hκ
  have h2 := exactM_norm_le f cs hcs hA hu hv t κ
  calc ‖ratOp (coreR f cs t η κ)‖ =
        ‖(ratOp (coreR f cs t η κ) - exactM f cs t κ) + exactM f cs t κ‖ := by
          rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 3 * (kap0 t η : ℝ) / 8 + 1 := add_le_add h1 h2
    _ = _ := by push_cast; ring

/-- **Per-key output error** (hint iii–iv): the certified output matrix is within `2κ₀` of the
exact core, via `outEnt_eq_roundG`, `shrinkRound_err` and `ratOp_coreR_sub_exactM_norm_le`. -/
theorem outEnt_sub_exactM_norm_le (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1)
    (t : ℕ) (η : ℚ) (κ : TKey V d) (hκ : κ.1 < t) :
    ‖ratOp (outEnt f cs t η κ).1 - exactM f cs t κ‖ ≤ 2 * (kap0 t η : ℝ) := by
  have hβ : (3 * kap0 t η / 8 : ℚ) ≤ kap0 t η / 2 := by linarith [kap0_pos t η]
  rw [outEnt_eq_roundG f cs t η κ hκ _ hβ (ratOp_coreR_norm_le f cs hcs hA hu hv t η κ hκ)]
  have hk0 : (0 : ℝ) ≤ (kap0 t η : ℝ) := by exact_mod_cast (kap0_pos t η).le
  have hk1 : (kap0 t η : ℝ) ≤ 1 := by exact_mod_cast kap0_le_one t η
  have hcore := ratOp_coreR_sub_exactM_norm_le f cs hcs hA hu hv t η κ hκ
  have hE1 := exactM_norm_le f cs hcs hA hu hv t κ
  have hR : ‖ratOp (roundG f cs t η κ) - (1 - (kap0 t η : ℝ)) • ratOp (coreR f cs t η κ)‖ ≤
      (kap0 t η : ℝ) / 2 := by
    have heq : ratOp (roundG f cs t η κ) - (1 - (kap0 t η : ℝ)) • ratOp (coreR f cs t η κ) =
        realLin ((roundG f cs t η κ).map (fun q : ℚ => (q : ℝ)) -
          (1 - (kap0 t η : ℝ)) • (coreR f cs t η κ).map (fun q : ℚ => (q : ℝ))) := by
      rw [realLin_sub, realLin_smul]
      rfl
    rw [heq]
    have hN : (0 : ℝ) ≤ 1 / (nOut t η (widthD cs t) : ℝ) := by positivity
    have hE : ∀ x y, |((roundG f cs t η κ).map (fun q : ℚ => (q : ℝ)) -
        (1 - (kap0 t η : ℝ)) • (coreR f cs t η κ).map (fun q : ℚ => (q : ℝ))) x y| ≤
          1 / (nOut t η (widthD cs t) : ℝ) := by
      intro x y
      have h : |roundG f cs t η κ x y - (1 - kap0 t η) * coreR f cs t η κ x y| ≤
          1 / (nOut t η (widthD cs t) : ℚ) :=
        shrinkRound_err (kap0 t η) (one_le_nOut t η (widthD cs t)) (coreR f cs t η κ) x y
      have h' : ((|roundG f cs t η κ x y - (1 - kap0 t η) * coreR f cs t η κ x y| : ℚ) : ℝ) ≤
          ((1 / (nOut t η (widthD cs t) : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using h'
    refine (realLin_norm_le_of_entry _ hN hE).trans ?_
    rw [Fintype.card_fin, mul_one_div]
    have h2 := widthD_div_nOut_le t (widthD cs t) η
    have h2' : (((widthD cs t : ℚ) / (nOut t η (widthD cs t) : ℚ) : ℚ) : ℝ) ≤
        ((kap0 t η / 2 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'
    exact h2'
  have hA1 : ‖(1 - (kap0 t η : ℝ)) • (ratOp (coreR f cs t η κ) - exactM f cs t κ)‖ ≤
      (1 - (kap0 t η : ℝ)) * (3 * (kap0 t η : ℝ) / 8) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hcore (by linarith)
  have hA2 : ‖(kap0 t η : ℝ) • exactM f cs t κ‖ ≤ (kap0 t η : ℝ) * 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left hE1 hk0
  have hdec : ratOp (roundG f cs t η κ) - exactM f cs t κ =
      (ratOp (roundG f cs t η κ) - (1 - (kap0 t η : ℝ)) • ratOp (coreR f cs t η κ)) +
        ((1 - (kap0 t η : ℝ)) • (ratOp (coreR f cs t η κ) - exactM f cs t κ) -
          (kap0 t η : ℝ) • exactM f cs t κ) := by
    module
  rw [hdec]
  calc _ ≤ _ + (_ + _) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ (kap0 t η : ℝ) / 2 + ((1 - (kap0 t η : ℝ)) * (3 * (kap0 t η : ℝ) / 8) +
          (kap0 t η : ℝ) * 1) := add_le_add hR (add_le_add hA1 hA2)
    _ ≤ 2 * (kap0 t η : ℝ) := by nlinarith [sq_nonneg (kap0 t η : ℝ)]

end ExactBlockBasis

/-- **Blocks, normalization, shrink-and-round** (compress.md:500, §4.6–§4.7): frozen verbatim
from `CompCNodes.lean:212`; `blk_close_assembly_proof` with `M' = exactM` (`exact_chain_read`,
`outEnt_sub_exactM_norm_le`). -/
theorem blk_close_proof (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) (ht : 1 ≤ t) (η : ℚ) (hη : 0 < η) (w : Word d t) (hw : P.live w) :
    |(outRep P sE f cs t η).eval P 𝔗 t w - ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫| ≤
      1 / (8 * (c0 η : ℝ)) := by
  have hβ : (3 * kap0 t η / 8 : ℚ) ≤ kap0 t η / 2 := by linarith [kap0_pos t η]
  refine blk_close_assembly_proof hd P 𝔗 sE f hA hu hv cs hcs t ht η hη w hw (exactM f cs t)
    (exactM_eq_zero_of_not_lt f cs t) (exactM_norm_le f cs hcs hA hu hv t)
    (exact_chain_read P 𝔗 f cs hcs ht w hw).symm (fun κ hκ => ?_) (fun κ hκ => ?_)
  · have hAq := ratOp_coreR_norm_le f cs hcs hA hu hv t η κ hκ
    rw [outEnt_eq_roundG f cs t η κ hκ _ hβ hAq]
    exact roundG_isContrQ f cs t η κ _ hβ hAq
  · exact outEnt_sub_exactM_norm_le f cs hcs hA hu hv t η κ hκ

end CritFPTAS.CompC
