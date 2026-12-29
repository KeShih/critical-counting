import CritFPTAS.engaN_herdPoolM_time_le
import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.CompCSem
import CritFPTAS.lopercN_outRepAtM_val

/-! RUN-M V9 (MSARunNodes.lean:189) assumes CN-M1 and V8. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (foldlL_val sumF_val tabF_val val_bind' pure_v
  addN_v mulN_v castQ_v addQ_v mulQ_v subQ_v divQ_v)
open CriticalCounting.Walks.Solve (tabM_val readM_val)
open CritFPTAS.KEnum
open CritFPTAS.LOPerc.N.M1h (val_bind_of)

-- MSARunNodes.lean:31
set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

private theorem powNM_val (x k : ℕ) : (powNM x k).val = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powNM, val_bind, mulN, val_charge, ih, pow_succ]

omit [Fintype V] [DecidableEq V] in
private theorem mixWM_val (m : MixRepT V d) : (mixWM m).val = ∑ i, (m.comp i).r := by
  rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  exact foldlL_val _ _ (fun _ _ => rfl) _ _

private theorem projAtQM_val {r : ℕ} (cs : List (CompC.CutQ r)) (j : ℕ) :
    (projAtQM cs j).val = CompC.projAtQ cs j := by
  simp only [projAtQM, CompC.projAtQ, val_bind', eqN_val, decide_eq_true_eq]
  split
  · exact oneMatM_val _
  · simp only [val_bind', subN, getL, val_charge, oneMatM_val]
    funext a b
    simp only [subMatM, tabM_val, val_bind', readM_val, subQ_v, Matrix.sub_apply]

private theorem projMatM_val (ce : ℕ) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (κ : TKey V d) :
    (projMatM ce m cs κ).val = CompC.projMat (CompC.mixQ m τ) cs κ := by
  rw [projMatM, val_bind_of (fAM_val_proof ce m τ κ), val_bind_of (projAtQM_val cs κ.1)]
  funext a b
  simp only [matMulM, val_bind', tabM_val, sumF_val, readM_val, mulQ_v]
  rfl

private theorem dblMatM_val (ce : ℕ) (m : MixRepT V d) (τ : ℚ)
    (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (k s : ℕ) (κ : TKey V d) :
    (dblMatM ce m cs k s κ).val = CompC.dblMat (CompC.mixQ m τ) cs k s κ := by
  simp only [dblMatM, val_bind', dropM_val, ltN_val, decide_eq_true_eq, CompC.dblMat]
  split <;> simp only [val_bind', takeM_val, projMatM_val ce m τ, oneMatM_val]
  all_goals
    simp only [kronQM, val_bind', tabM_val, readM_val, mulQ_v]
    rfl

private theorem kronUnitM_val {r : ℕ} (a b : Fin r) :
    (kronUnitM a b).val = CompC.kronUnit a b := by
  funext x
  simp only [kronUnitM, tabM_val, val_bind, eqN_val, decide_eq_true_eq, Fin.val_inj,
    CompC.kronUnit]
  split <;> rfl

private theorem shiftQM_val {r : ℕ} (N : ℕ) (η₁ : ℚ) (C : Matrix (Fin r) (Fin r) ℚ) :
    (shiftQM N η₁ C).val = CompC.shiftQ N η₁ C := by
  funext a b
  simp only [shiftQM, val_bind, tabM_val, readM_val, eqN_val, decide_eq_true_eq, Fin.val_inj,
    CompC.shiftQ, CompC.matA_eq]
  split <;> rfl

private theorem covQM_val (Hcv : U_citNM_val) (p : Prec) (ceK : ℕ) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
    (m : MixRepT V d) (τ : ℚ) (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (s : ℕ) (ηc : ℚ) :
    (covQM p (Fintype.card V) ceK P 𝔗 sE lawT m (CompC.mixQ m τ).u cs s ηc).val =
      CompC.covQ (CITN.citN p) P 𝔗 sE (CompC.mixQ m τ) cs s ηc := by
  have hL : ∀ (i : Fin (𝔗.append 𝔗).k) j q c ℓ T,
      (law2M lawT 𝔗.k i.val q c ℓ T).val = (𝔗.append 𝔗).law i j q c ℓ T := by
    intro i j q c ℓ T
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [PublicTable.append_law_castAdd]
      simp only [law2M, val_bind, ltN_val, decide_eq_true_eq, Fin.val_castAdd, a.isLt,
        ↓reduceIte]
      exact hT a j q c ℓ T
    · rw [PublicTable.append_law_natAdd]
      simp only [law2M, val_bind, ltN_val, decide_eq_true_eq, Fin.val_natAdd,
        Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, subN, val_charge,
        Nat.add_sub_cancel_left]
      exact hT b j q c ℓ T
  have hc := Hcv p ceK P (𝔗.append 𝔗) (CompC.suppAppend sE sE)
    (fun i _ q c ℓ T => law2M lawT 𝔗.k i.val q c ℓ T) hL s ηc
  unfold covQM
  erw [val_bind_of hc, val_bind_of (tabF_val _), val_bind']
  simp only [val_bind', readF, val_charge, dblMatM_val ceK m τ, kronVM, tabM_val,
    mulQ_v, kronUnitM_val]
  funext a b
  exact KLA.valQM_val _ _ _ _ _

/-- RUN-M V9, CompCDefs.lean:259. -/
theorem cutsQM_val_proof
    (Hsel : ∀ {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N f : ℕ)
      (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)),
      (selHSM C θ N f Q bs).val = CompC.selHS C θ N f Q bs)
    (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
    (hn : n = Fintype.card V) (X : ℕ) (m : MixRepT V d) (τ : ℚ) (j : ℕ) :
    (cutsQM p n ceK P 𝔗 sE lawT X m (CompC.mixQ m τ).u j).val =
      CompC.cutsQ (CITN.citN p) p.kc P 𝔗 sE X (CompC.mixQ m τ) j := by
  subst n
  have step (cs : List (CompC.CutQ (∑ i, (m.comp i).r))) (s : ℕ) :
      (cutStepM p (Fintype.card V) ceK P 𝔗 sE lawT X m (CompC.mixQ m τ).u cs s).val =
        CompC.cutStep (CITN.citN p) p.kc P 𝔗 sE X (CompC.mixQ m τ) cs s := by
    unfold cutStepM CompC.cutStep
    rw [val_bind_of (mixWM_val m)]
    simp only [val_bind', pure_v, eta1M, gamM, thetaM, nCovM, nSelM, fuelM, powQ_val,
      powNM_val, castQ_v, addQ_v, mulQ_v, divQ_v, mulN_v, addN_v,
      covQM_val Hcv p ceK P 𝔗 sE lawT hT m τ, oneMatM_val, Hsel,
      CompC.etaC, CompC.eta1, CompC.gam, CompC.theta, CompC.nCov, CompC.nSel, CompC.fuel]
    erw [shiftQM_val]
    rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    erw [cutsQM, CompC.cutsQ, val_bind_of ih, val_bind_of (addN_v j 1), val_bind_of (step _ _)]
    exact EngA.N.herdPoolM_time_le_appendM_val _ _

end CritFPTAS.MSARun
