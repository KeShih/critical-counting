import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.CompCSem

/-! RUN-M V10, the output product of `CompCDefs.lean:343`. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (dedupL_val flatMapL_val foldlL_val sumF_val tabF_val)
open CriticalCounting.Walks.Solve (readM_val tabM_val)
open CritFPTAS.KEnum

variable {d : ℕ} {V : Type}

private theorem widthDM_val {r : ℕ} (cs : List (CompC.CutQ r)) (t : ℕ) :
    (widthDM cs t).val = CompC.widthD cs t := by
  rw [widthDM, foldlL_val _ (fun a s => a + CompC.blkDim cs t s)]
  · rw [CompC.widthD, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  · intro a s
    simp only [val_bind, blkDimM, eqN, val_charge, Bool.or_eq_true, decide_eq_true_eq,
      apply_ite TimeM.val, val_pure, subN, getL, lengthL, addN, CompC.blkDim]

private theorem blkUnitM_val {r : ℕ} (cs : List (CompC.CutQ r)) (t s : ℕ) :
    (blkUnitM cs t s).val = CompC.blkUnit cs t s := by
  simp only [blkUnitM, Costfix.checkedM_eq, val_bind, apply_dite TimeM.val, tabF_val, eqN, val_charge,
    decide_eq_true_eq, apply_ite TimeM.val, val_pure, CompC.blkUnit]

private theorem c0M_val (η : ℚ) : (c0M η).val = CompC.c0 η := by
  by_cases h : 1 ≤ ⌈η⁻¹⌉₊ <;> simp [c0M, divQ, ceilQ, leN, one_div, CompC.c0, max_def, h]

private theorem blkBEntM_val {r : ℕ} (u v : Fin r → ℚ) (cs : List (CompC.CutQ r))
    (t : ℕ) (η : ℚ) (s : Fin (t + 1)) (a : Fin r) (i : Fin (CompC.blkDim cs t s)) :
    (blkBEntM u v cs t η s a i).val =
      if s.val = 0 then u a else if s.val = t then v a else
        let bs := (cs.getD (s.val - 1) (CompC.CutQ.none r)).bs
        let b := bs.getD i.val 0
        KLA.sqrtLo (1 / dotProduct b b) (CompC.tolB t η bs.length r) * b a := by
  simp only [blkBEntM, val_bind, eqN, val_charge, decide_eq_true_eq, apply_ite TimeM.val,
    readF, subN, getL, sumF_val, mulQ, divQ, lengthL, tolBM, kap0M, c0M_val, castQ, addQ,
    KLA.sqrtLoM_val, CompC.blkB, dotProduct, CompC.tolB, CompC.kap0]

variable [Fintype V] [DecidableEq V]

private theorem coreGM_val (ce : ℕ) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    (coreGM ce m (CompC.mixQ m τ).u (CompC.mixQ m τ).v cs t η κ).val =
      LOT.reM finSigmaFinEquiv (CompC.coreG (CompC.mixQ m τ) cs t η κ) := by
  funext X Y
  change Fin (∑ s, CompC.blkDim cs t s) at X
  change Fin (∑ s, CompC.blkDim cs t s) at Y
  simp only [coreGM, val_bind, tabM_val]
  generalize hk : (addN κ.1 1).val = k
  simp only [CompC.mixQ, addN, eqN]
  erw [apply_ite TimeM.val]
  simp only [sumF_val, val_bind, blkBEntM_val, mulQ, val_charge, val_pure,
    fAM_val_proof ce m τ κ, CriticalCounting.Walks.Solve.readM]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  subst k
  rfl

private theorem outEntM_val (ce : ℕ) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    (outEntM ce m (CompC.mixQ m τ).u (CompC.mixQ m τ).v cs t η κ).val =
      CompC.outEnt (CompC.mixQ m τ) cs t η κ := by
  simp only [outEntM, ltN, val_bind, val_charge, decide_eq_true_eq, CompC.outEnt, CompC.matA_eq]
  split
  · simp only [val_bind, KLA.shrinkRoundM_val, KLA.contrCertOfLDLM_val]
    simp only [coreGM_val, kap0M, nOutM, val_bind, c0M_val, widthDM_val, castQ, addQ, mulQ,
      divQ, addN, mulN, val_charge, CompC.roundG, CompC.kap0, CompC.nOut]
    split <;> simp only [val_bind, KLA.zeroMatM_val, oneMatM_val, tabF_val, val_pure] <;>
      rename_i hcc <;> simp only [CompC.mixQ, CompC.widthD] at hcc ⊢ <;> rw [hcc] <;> rfl
  · simp only [val_bind, KLA.zeroMatM_val, oneMatM_val, tabF_val, val_pure]
    rfl

/-- RUN-M V10, `MSARunNodes.lean:198`. -/
theorem outRepM_val_proof (n ceK : ℕ) (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (hn : n = Fintype.card V) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ) :
    (outRepM n ceK P sE m (CompC.mixQ m τ).u (CompC.mixQ m τ).v cs t η).val =
      CompC.outRep P sE (CompC.mixQ m τ) cs t η := by
  simp only [outRepM, hn, val_bind, val_pure, mapL_val, List.map_id_fun', id_eq, flatMapL_val,
    KEnum2.effKeysAtListM_val, dedupL_val, outEntM_val, blkUnitM_val, CompC.outRep,
    LOT.repOfKeys, CompC.keyObj, CompC.outKeys, List.map_map, Function.comp_def]
  rfl

end CritFPTAS.MSARun
