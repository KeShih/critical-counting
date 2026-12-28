import CritFPTAS.MSARunDefs

/-! RUN-M V15 uses CN-M1, V5 and V14 from MSARunNodes.lean:31,162,211. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF tabF_val val_bind' pure_v)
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

/-- Value of the concrete iteration from MSARunNodes.lean:220. -/
theorem repIterM_val_proof
    (H5 : ∀ (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
      (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
      (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
      (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
      {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (η : ℚ) (cmp : Bool),
      (compQM p n ceK (locC tab) hd sCard P tabs sEs lawT x t η cmp).val =
        ContactAsm.compQ tab hd p P tabs sEs x t η cmp)
    (H14 : ∀ (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
      (hT : ∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T)
      (hn : n = Fintype.card V) (t : ℕ) (m : MixRepT V d) (η : ℚ),
      (compressQSM p n ceK P 𝔗 sE lawT t m η).val = CompC.compressQS p V P 𝔗 sE t m η)
    (Hcv : U_citNM_val) (p : Prec) (n ceK : ℕ) {rt : ℕ} (tab : LocalTable d rt)
    (hd : 2 ≤ d) (sCard : ℕ) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hT : ∀ t' (i : Fin (tabs t').k) j q c ℓ T, (lawT i.val q c ℓ T).val = (tabs t').law i j q c ℓ T)
    (hk : ∀ t' t'', (tabs t').k = (tabs t'').k) (hn : n = Fintype.card V) (hS : sCard = P.S.card)
    (Lv : ℕ) (R γ ηL ηC : ℚ) (j : ℕ) :
    (repIterM p n ceK (locC tab) hd sCard P tabs sEs lawT Lv R γ ηL ηC j).val =
      MSA.repIterE (CompC.compressQS p) LOPerc.lmoPerc (ContactAsm.contactQE hd tab p) V P tabs sEs
        Lv R γ ηL ηC j := by
  have happend (m m' : MixRepT V d) : (appendMixM m m').val = m.append m' := by as_aux_lemma =>
    simp only [appendMixM, val_bind', tabF_val, pure_v, MixRepT.append]
    congr 1 <;> funext i <;> cases i using Fin.addCases <;> simp [readF]
  have hmix (x y : LPair V d Lv) : (mixPairM γ x y).val = mixPairL γ x y := by as_aux_lemma =>
    simp only [mixPairM, mixLM, val_bind', pure_v, tabF_val, readF, val_charge, happend]
    rfl
  have hlin (x : LPair V d Lv) :
      (linPairM p n ceK (locC tab) hd sCard P tabs sEs lawT x ηL).val =
        MSA.linPairE (ContactAsm.contactQE hd tab p) LOPerc.lmoPerc V P tabs sEs x ηL := by
    have hc (t : ℕ) :
        (contactQEM p n ceK (locC tab) hd sCard P tabs sEs lawT x t ηL).val =
          ContactAsm.contactQE hd tab p V P tabs sEs Lv x t ηL := by
      have h := H5 Hcv p n ceK tab hd sCard P tabs sEs lawT hT hk hn hS x t ηL
      unfold contactQEM ContactAsm.contactQE
      rw [val_bind_of (h true), val_bind_of (h false), pure_v]
    let y := MSA.linPairE (ContactAsm.contactQE hd tab p) LOPerc.lmoPerc V P tabs sEs x ηL
    have htab : (tabF (fun t : Fin Lv => do
        let oo ← contactQEM p n ceK (locC tab) hd sCard P tabs sEs lawT x t.val ηL
        let m1 ← LOPerc.lmoPercM ceK V oo.1 t.val ηL
        let m2 ← LOPerc.lmoPercM ceK V oo.2 t.val ηL
        pure (m1, m2))).val = fun t => (y.1 t, y.2 t) := by
      rw [tabF_val]
      funext t
      dsimp only [y, MSA.linPairE]
      rw [val_bind_of (hc t), val_bind_of (LOPerc.lmoPercM_val ceK V _ t ηL),
        val_bind_of (LOPerc.lmoPercM_val ceK V _ t ηL), pure_v]
    unfold linPairM
    rw [val_bind_of htab]
    rfl
  have hcompress (x : LPair V d Lv) :
      (compressPairM p n ceK P tabs sEs lawT x ηC).val =
        MSA.compressPairE (CompC.compressQS p) V P tabs sEs x ηC := by
    have hc (t : ℕ) := H14 Hcv p n ceK P (tabs t) (sEs t) lawT (hT t) hn t
    unfold compressPairM MSA.compressPairE
    rw [val_bind_of (tabF_val _), val_bind_of (tabF_val _), pure_v]
    apply Prod.ext <;> funext t <;> exact hc t _ ηC
  have hscale (x : LPair V d Lv) : (scalePairM R x).val = scalePairL R x := by rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    -- Substitute the known values before unfolding the next computation.
    rw [repIterM, MSA.repIterE, val_bind_of ih, repStepM, MSA.repStepE,
      val_bind_of (hscale _), val_bind_of (hlin _), val_bind_of (hmix _ _)]
    exact hcompress _

end CritFPTAS.MSARun
