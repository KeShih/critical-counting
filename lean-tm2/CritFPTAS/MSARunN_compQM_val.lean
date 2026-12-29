import CritFPTAS.MSARunN_mixUVM_val

/-! RUN-M V5 uses CN-M1 and V4 from MSARunNodes.lean:31,149. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL_val tabF_val val_bind' pure_v addN_v castQ_v
  mulQ_v addQ_v divQ_v)
open CriticalCounting.Walks.Solve (tabM_val readM_val)
open CritFPTAS.KEnum

set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

variable {d : ℕ} {V : Type}

private theorem val_addCases {m n : ℕ} (a : Fin m → TimeM ℚ) (b : Fin n → TimeM ℚ)
    (i : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => TimeM ℚ) a b i).val =
      Fin.addCases (motive := fun _ => ℚ) (fun j => (a j).val) (fun j => (b j).val) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The finite block sum from IntegT4Sum.lean:56. -/
private theorem bsumM_val (a b : ObjRepT V d) : (bsumM a b).val = ObjRepT.bsum a b := by
  have h₁ (C : Matrix (Fin a.r) (Fin a.r) ℚ) :
      (blk₁M (rb := b.r) C).val = ObjRepT.blk₁ C := by
    funext i j
    simp only [blk₁M, tabM_val, val_addCases, readM_val, pure_v, ObjRepT.blk₁]
  have h₂ (C : Matrix (Fin b.r) (Fin b.r) ℚ) :
      (blk₂M (ra := a.r) C).val = ObjRepT.blk₂ C := by
    funext i j
    simp only [blk₂M, tabM_val, val_addCases, readM_val, pure_v, ObjRepT.blk₂]
  simp only [bsumM, val_bind', mapL_val, pure_v, h₁, h₂, catM, flatMapL_val, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, appendVM, tabF_val, val_addCases, readF, val_charge,
    ObjRepT.bsum, Fin.append]

/-- The right fold from ContactAsmDefs.lean:204. -/
private theorem objSumLM_val (os : List (ObjRepT V d)) :
    (objSumLM os).val = ContactAsm.objSumL os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [objSumLM, val_bind', ih, bsumM_val, ContactAsm.objSumL]

private theorem kMixM_val {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) :
    (kMixM x c s).val = I4.KMix x c s := by
  cases c <;> by_cases hs : s < Lv <;> simp [kMixM, Costfix.checkedM_eq, eqN, I4.KMix, hs, readF, apply_ite TimeM.val]

/-- A block follows the dependent index order of ContactAsmDefs.lean:169. -/
private theorem blockM_val {Lv : ℕ} (x : LPair V d Lv) (s : ℕ)
    (mk : Bool → CPRepT V d → ℚ → TimeM (TSpec V d)) :
    (blockM x s mk).val = (ContactAsm.sigL fun c => (I4.KMix x c s).len).map fun q =>
      (mk q.1 ((I4.KMix x q.1 s).comp q.2) ((I4.KMix x q.1 s).coef q.2)).val := by
  rw [blockM, flatMapL_val, ContactAsm.sigL, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [val_bind', kMixM_val]
  simp only [val_bind', mapL_val, pure_v, readF, val_charge, List.map_map, Function.comp_def]

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The five blocks give the joint terms of ContactAsmDefs.lean:220 in order. -/
private theorem termSpecsM_val {rt : ℕ} (tab : LocalTable d rt) (hd : 2 ≤ d)
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) :
    ((termSpecsM (locC tab) hd P.S.card x t cmp).val.map fun s =>
      ContactAsm.kTermE tab P tabs sEs t (tabs s.tK) (sEs s.tK) s.h s.cp s.s₀ s.ℓs
        s.useStep (specOf tab cmp s.sel) s.σ) = ContactAsm.termsE tab hd P tabs sEs x t cmp := by
  have ha : (gamAM d P.S.card cmp t).val = I4.gamA P cmp t := by
    simp [gamAM, castQ_v, divQ_v, I4.gamA, apply_ite TimeM.val]
  have hb : (gamBM d P.S.card t).val = I4.gamB P t := by
    simp [gamBM, subN, castQ_v, divQ_v, I4.gamB, apply_ite TimeM.val]
  -- Keep the time fields out of the comparison of the five blocks (HCArith.lean:50).
  simp only [termSpecsM, val_bind', ha, hb, addN_v, subN, mulQ_v, val_charge, blockM_val, lettersQM_val,
    catM, flatMapL_val, pure_v, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ContactAsm.termsE, ContactAsm.tidxL, List.map_append, List.map_flatMap, List.map_map,
    List.append_assoc, Function.comp_def]
  rfl

set_option linter.unusedVariables false in
/-- Value of one component of the contact procedure from ContactAsmDefs.lean:231. -/
theorem compQM_val_proof
    (H4 : ∀ (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
      (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t))
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
      (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (t tK h : ℕ)
      (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool) (cmp : Bool) (sel : SpecSel d)
      (σ η : ℚ),
      (jtermQM p n ceK P rt tabs sEs lawT t tK h cp s₀ ℓs useStep ((locC tab).spec cmp sel) σ η).val =
        ContactAsm.jtermQ p P (ContactAsm.kTermE tab P tabs sEs t (tabs tK) (sEs tK) h cp s₀ ℓs
          useStep (specOf tab cmp sel) σ) η)
    (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (cmp : Bool) :
    (compQM p n ceK (locC tab) hd sCard P tabs sEs lawT x t η cmp).val =
      ContactAsm.compQ tab hd p P tabs sEs x t η cmp := by
  rw [hS, ContactAsm.compQ, ← termSpecsM_val tab hd P tabs sEs x t cmp]
  simp only [compQM, val_bind', objSumLM_val, mapL_val, sumL_val, absQM_val', addQ_v, divQ_v,
    ContactAsm.sigTot, List.map_map, Function.comp_def]
  apply congrArg ContactAsm.objSumL
  refine List.map_congr_left fun s _ => ?_
  exact H4 Hcv p n ceK tab P tabs sEs lawT hT hk hn t s.tK s.h s.cp s.s₀ s.ℓs s.useStep
    cmp s.sel s.σ _

end CritFPTAS.MSARun
