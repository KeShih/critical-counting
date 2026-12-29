import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_rootValCM_val
import CritFPTAS.lopercN_outRepAtM_val

/-! RUN-M V14 uses CN-M1, V9 and V10 from MSARunNodes.lean:31,189,198. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (val_bind' pure_v castQ_v addQ_v mulQ_v divQ_v addN_v mulN_v)
open CritFPTAS.KEnum
open CritFPTAS.LOPerc.N.M1h (val_bind_of)

set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedVariables false in
/-- RUN-M V14 computes the compression procedure of CompCDefs.lean:365. -/
theorem compressQSM_val_proof
    (H9 : ∀ (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
      (hn : n = Fintype.card V) (X : ℕ) (m : MixRepT V d) (τ : ℚ) (j : ℕ),
      (cutsQM p n ceK P 𝔗 sE lawT X m (CompC.mixQ m τ).u j).val =
        CompC.cutsQ (CITN.citN p) p.kc P 𝔗 sE X (CompC.mixQ m τ) j)
    (H10 : ∀ (n ceK : ℕ) (P : DirectedProblem V d) {𝔗 : PublicTable V d}
      (sE : SuppEnum 𝔗) (hn : n = Fintype.card V) (m : MixRepT V d) (τ : ℚ)
      (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (t : ℕ) (η : ℚ),
      (outRepM n ceK P sE m (CompC.mixQ m τ).u (CompC.mixQ m τ).v cs t η).val =
        CompC.outRep P sE (CompC.mixQ m τ) cs t η)
    (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
    (hn : n = Fintype.card V) (t : ℕ) (m : MixRepT V d) (η : ℚ) :
    (compressQSM p n ceK P 𝔗 sE lawT t m η).val = CompC.compressQS p V P 𝔗 sE t m η := by
  have hc : (c0M η).val = CompC.c0 η := by
    simp only [c0M, val_bind', divQ_v, ceilQ, val_charge, one_div, leN_val, decide_eq_true_eq,
      apply_ite TimeM.val, pure_v, CompC.c0, max_def]
  have hτ : (tauMixM η m.len).val = CompC.tauMix η m.len := by
    simp only [tauMixM, val_bind', hc, castQ_v, mulQ_v, addQ_v, divQ_v, CompC.tauMix]
  have hX : (bigXM n t η).val = CompC.bigX (Fintype.card V) t η := by
    simp only [bigXM, val_bind', hc, hn, addN_v, mulN_v, CompC.bigX]
  -- Substitute each known value before the next bind to keep the kernel check small.
  unfold compressQSM CompC.compressQS CompC.compressWith
  rw [val_bind_of hτ, val_bind_of (mixUVM_val_proof m _), val_bind_of (eqN_val t 0)]
  simp only [decide_eq_true_eq]
  split
  · erw [val_bind_of (rootValCM_val_proof m (CompC.tauMix η m.len) η), pure_v]
  · rw [val_bind_of hX, val_bind_of (show (subN t 1).val = t - 1 from rfl)]
    erw [val_bind_of (H9 Hcv p n ceK P 𝔗 sE lawT hT hn _ m (CompC.tauMix η m.len) _),
      val_bind_of (H10 n ceK P sE hn m (CompC.tauMix η m.len) _ t η), pure_v]

end CritFPTAS.MSARun
