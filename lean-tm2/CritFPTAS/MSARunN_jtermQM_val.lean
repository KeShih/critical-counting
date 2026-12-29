import CritFPTAS.MSARunN_decKeyM_val
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.MSARunN_jLawM_val

/-! RUN-M V4 assumes CN-M1 (`MSARunNodes.lean:31`). -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF_val sumF_val val_bind' mulQ_v addN_v pure_v)
open CriticalCounting.Walks.Solve (tabM_val readM_val readV_val)
open CritFPTAS.KEnum

set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Value of one joint term (`ContactAsmDefs.lean:198`). -/
theorem jtermQM_val_proof (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (t tK h : ℕ)
    (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool) (cmp : Bool) (sel : SpecSel d)
    (σ η : ℚ) :
    (jtermQM p n ceK P rt tabs sEs lawT t tK h cp s₀ ℓs useStep ((locC tab).spec cmp sel) σ η).val =
      ContactAsm.jtermQ p P (ContactAsm.kTermE tab P tabs sEs t (tabs tK) (sEs tK) h cp s₀ ℓs
        useStep (specOf tab cmp sel) σ) η := by
  let τE := ContactAsm.kTermE tab P tabs sEs t (tabs tK) (sEs tK) h cp s₀ ℓs
    useStep (specOf tab cmp sel) σ
  have hcit := Hcv p ceK P τE.τ.tab τE.sE
    (fun i j q c ℓ T => jLawM P lawT (tabs t).k (rt + 2) s₀ ℓs i.val j q c ℓ T)
    (jLawM_val_proof P tabs lawT hT hk t tK (rt + 2) s₀ ℓs) h η
  dsimp only [τE, ContactAsm.kTermE, ContactAsm.specTermQ, I4.mkJ] at hcit
  have hmat {R r : ℕ} (C : Matrix (Fin R) (Fin R) ℚ) (B : Matrix (Fin r) (Fin r) ℚ) :
      (kronQM C B).val = I4.kronQ C B := by
    funext i j
    simp only [kronQM, tabM_val, val_bind', readM_val, mulQ_v, I4.kronQ]
  have hkron (o : ObjRepT V d) :
      (kronObjM (fun κ => do
        let rest ← dropM (tabs t).k κ.2.2.2.2
        schedM ceK P rt (tabs tK).k cp s₀ ℓs useStep ((locC tab).spec cmp sel)
          κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 rest) (tabs t).k cp.u cp.v o).val =
        I4.kronObj τE.τ o := by
    simp only [kronObjM, val_bind', mapL_val, pure_v, takeM_val, dropM_val, locC,
      schedM_val_proof (decKeyM_val_proof (V := V) (d := d)), hmat, kronVM, tabM_val,
      readV_val, mulQ_v]
    rfl
  have hfold (o : ObjRepT V d) : (foldLastM o t).val = o.foldLast t := by
    simp only [foldLastM, foldEM, val_bind', pure_v, tabF_val, sumF_val, sumL_val, eqN_val,
      decide_eq_true_eq, apply_ite TimeM.val, readM_val, readF, mulQ_v, val_charge]
    rfl
  have hscale (o : ObjRepT V d) : (smulQM σ o).val = o.smulQ σ := by
    simp only [smulQM, val_bind', tabF_val, pure_v, readF, mulQ_v, val_charge, ObjRepT.smulQ]
  simp only [jtermQM, hn, val_bind', hcit, hkron, addN_v, eqN_val, decide_eq_true_eq,
    apply_ite TimeM.val, hfold, pure_v, hscale, ← apply_ite (ObjRepT.smulQ σ)]
  rfl

end CritFPTAS.MSARun
