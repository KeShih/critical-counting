import CritFPTAS.CITNMDefs
import CritFPTAS.CITNM_mkParM_val
import CritFPTAS.CITNM_citKsM_val
import CritFPTAS.engaFinal
import CritFPTAS.citnN_cuts_core
import CritFPTAS.citnN_cuts_nc
import CritFPTAS.citnN_cuts_sub
import Mathlib.Data.List.Fold

/-!
# CN-M1 `citNM_val`: the TimeM mirror of CIT-N computes CIT-N

Node CN-M1 of line `contactasm` (frozen statement `CITNMNodes.lean:25`, design log
`reports/CONTACTASM-design.md` §8). One value lemma per mirrored function of `CITNMDefs.lean`
(namespace `CritFPTAS.CITNM.NV`), assembled into `citNM_val_proof` (verbatim frozen type).

Reused: `mkParM_val` (`CITNM_mkParM_val.lean`), `citKsM_val` (`CITNM_citKsM_val.lean`),
`EngA.engAM_val`, `EngA.engAM_vals`, `EngA.N.engAM_vals_hitM/appendM/isZeroQM/ofFn2/keep/cnt`
(root), `KLA.ldlQM_val/invQM_val/sqrtLoRelM_val`, `KEnum.lettersQM_val`, `slotM_val`,
`memSM_val`, `hc_herdM_val`, `groupKL_val`, `dedupL_val`, `allL_val`, `foldlL_val`, `findL_val`,
`anyL_eqC_val`, `tabF_val`, `sumF_val`, `CITN.N.cuts_core_aget_mkArr(')`,
`CITN.N.cuts_core_vget_mkVec'`, `CITN.N.cuts_nc_cutAt`, `CITN.N.cuts_nc_aget_gArr`,
`CITN.N.cuts_sub_arrMat_mkArr`; Mathlib `List.foldl_eq_foldr`, `Fin.prod_univ_def`.
Negative searches (grep over `CritFPTAS` and `CriticalCounting`) found no complete `cStepM_val`,
`engCM_val`, `hPoolM_val`, `centresM_val`, `whitenM_val`, `cutSM_val`, `coreM_val`, `gamTM_val`
or `citNPM_val`. The versions in `CITNM_centresM_val.lean` and `CITNM_coreM_val.lean` sit in
modules with unproved holes, and `CITNMN_citNM_val.lean` does not compile.
`CITNM_citNPM_val.lean` is not used: its hypothesis `hCore` quantifies over every `nK`, and is
false for that reason.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CritFPTAS.CITNM.NV

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Charged primitives (`charge`-based, value by `rfl`) -/

theorem addN_v (a b : ℕ) : (addN a b).val = a + b := rfl
theorem subN_v (a b : ℕ) : (subN a b).val = a - b := rfl
theorem mulN_v (a b : ℕ) : (mulN a b).val = a * b := rfl
theorem castQ_v (a : ℕ) : (castQ a).val = (a : ℚ) := rfl
theorem castZ_v (a : ℤ) : (castZ a).val = (a : ℚ) := rfl
theorem ceilQ_v (x : ℚ) : (ceilQ x).val = ⌈x⌉₊ := rfl
theorem floorQ_v (x : ℚ) : (floorQ x).val = ⌊x⌋ := rfl
theorem divQ_v (a b : ℚ) : (divQ a b).val = a / b := rfl
theorem addQ_v (a b : ℚ) : (addQ a b).val = a + b := rfl
theorem subQ_v (a b : ℚ) : (subQ a b).val = a - b := rfl
theorem mulQ_v (a b : ℚ) : (mulQ a b).val = a * b := rfl
theorem readF_v {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : (readF f i).val = f i := rfl
theorem readM_v {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (i : Fin n) (j : Fin m) :
    (readM A i j).val = A i j := rfl
theorem getL_v {α : Type} (l : List α) (i : ℕ) (x : α) : (getL l i x).val = l.getD i x := rfl
theorem lengthL_v {α : Type} (l : List α) : (lengthL l).val = l.length := rfl

/-! ## The walk automaton (`CITNDefs.lean:155`–`200` vs `CITNMDefs.lean:60`–`150`) -/

theorem earlierLM_val (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (earlierLM P p c ℓ).val = earlierL P p c ℓ := by
  simp only [earlierLM, earlierL, val_bind, filterL_val, flatMapL_val, ltN_val]
  rw [List.filterMap_eq_flatMap_toList]
  have hf : ((List.finRange d).filter fun j => decide (j.val < ℓ.2.val)) =
      (List.finRange d).filter fun j => decide (j < ℓ.2) := rfl
  rw [hf]
  refine List.flatMap_congr fun j _ => ?_
  simp only [slotM_val]
  rcases P.slots c p (ℓ.1 j) with _ | u <;> rfl

theorem capIncM_val {J : ℕ} (a : Fin (J + 2)) (b : Bool) : (capIncM a b).val = capInc a b := by
  cases b
  · rfl
  · apply Fin.ext
    simp only [capIncM, Costfix.checkedM_eq, capInc, val_bind, if_true, addN_v]
    by_cases h : a.val + 1 ≤ J + 1 <;> simp [h, Nat.min_def]

theorem trkStepM_val {K : ℕ} (req : List (V × Option (MoveType V d))) (c : V)
    (mt : MoveType V d) (t : Fin (K + 2)) :
    (trkStepM req c mt t).val = trkStep req c mt t := by
  simp only [trkStepM, trkStep, val_bind, findL_val, eqC_val]
  split
  · next heq => simp [heq]
  · next heq => simp [heq]
  · next τ heq =>
    simp only [heq, val_bind, eqC_val]
    by_cases he : τ = mt
    · simp [he, capIncM_val]
    · simp [he]

theorem cStepM_val (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Letter d) : (cStepM P cs K u ℓ).val = cStep P cs K u ℓ := by
  obtain ⟨w, a, b, t⟩ := u
  cases w with
  | dead => rfl
  | dart p c =>
    simp only [cStepM, cStep, val_bind, slotM_val]
    rcases P.slots c p (ℓ.1 ℓ.2) with _ | x
    · rfl
    · simp only [val_bind, memSM_val]
      by_cases hx : x ∈ P.S
      · simp only [hx, decide_true, if_true, val_bind, earlierLM_val, trkStepM_val]
        rcases cs.xa with _ | y
        · simp only [val_bind, val_pure, anyL_eqC_val, capIncM_val]
          congr
        · simp only [val_bind, val_pure, anyL_eqC_val, capIncM_val]
          congr
      · simp [hx]

theorem cNextM_val (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cNextM P cs K u ℓ).val = (cStep P cs K u (letQ ℓ)).1 := by
  simp only [cNextM, val_bind, readF_v, cStepM_val, val_pure]

theorem cArrM_val (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cArrM P cs K u ℓ).val = (cStep P cs K u (letQ ℓ)).2.1 := by
  simp only [cArrM, val_bind, readF_v, cStepM_val, val_pure]

theorem cErsM_val (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cErsM P cs K u ℓ).val = (cStep P cs K u (letQ ℓ)).2.2.1 := by
  simp only [cErsM, val_bind, readF_v, cStepM_val, val_pure]

theorem cWtM_val (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cWtM P cs K u ℓ).val = (cStep P cs K u (letQ ℓ)).2.2.2 := by
  simp only [cWtM, val_bind, readF_v, cStepM_val, val_pure]

/-! ## Honest callbacks of a counter instance and Engine A (`CITNMDefs.lean:152`) -/

/-- A double sum of naturals dominates each term. -/
theorem le_sum2 {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℕ) (a : α) (b : β) :
    f a b ≤ ∑ x, ∑ y, f x y :=
  (Finset.single_le_sum (f := fun y => f a y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, f x y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a))

/-- The callbacks of `engCM` are honest at some price (finite state and letter types). -/
theorem cHonest (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (hfin : ∀ u, (finM u).val = fin u) :
    ∃ cI : ℕ, InstM.Honest (I := cInst P cs K s fin)
      ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
        gT V d⟩ cI := by
  let f : CSt V cs.J K → Fin (CITN.nL d) → ℕ := fun u ℓ =>
    (cNextM P cs K u ℓ).time + (cArrM P cs K u ℓ).time + (cErsM P cs K u ℓ).time +
      (cWtM P cs K u ℓ).time + (finM u).time
  have hf : ∀ u ℓ, f u ℓ ≤ ∑ x, ∑ y, f x y := le_sum2 f
  have hfin' : ∀ u, (finM u).time ≤ ∑ x, ∑ y, f x y + ∑ x, (finM x).time := fun u =>
    (Finset.single_le_sum (f := fun x => (finM x).time) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  refine ⟨∑ x, ∑ y, f x y + ∑ x, (finM x).time, ?_⟩
  refine
    { next_val := fun u ℓ => cNextM_val P cs K u ℓ
      arr_val := fun u ℓ => cArrM_val P cs K u ℓ
      ers_val := fun u ℓ => cErsM_val P cs K u ℓ
      wt_val := fun _ u ℓ => cWtM_val P cs K u ℓ
      fin_val := hfin
      next_time := fun u ℓ => ?_
      arr_time := fun u ℓ => ?_
      ers_time := fun u ℓ => ?_
      wt_time := fun _ u ℓ => ?_
      fin_time := hfin' } <;>
  · refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (hf u ℓ)
    simp only [f]
    omega

/-- **Engine A on a counter instance** computes `engA` (`EngA.engAM_val` with `cHonest`). -/
theorem engCM_val (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (hfin : ∀ u, (finM u).val = fin u) (M : ℕ)
    (start : List (Rec (CSt V cs.J K) V)) :
    (engCM P cs K s fin finM M start).val = engA (cInst P cs K s fin) M start := by
  obtain ⟨cI, hI⟩ := cHonest P cs K s fin finM hfin
  exact engAM_val (cInst P cs K s fin) _ cI hI M start

/-- The avoidance program of the plain walk (`EngA.engAM_vals`, avoidance clause). -/
theorem avoidM_wInst_val (P : DirectedProblem V d) (F : List V) (u : CSt V 0 0) (r : ℕ) :
    (avoidM (wInst P) (cNextM P wSpec 0) (cArrM P wSpec 0) (ceS V d 0 0) (gT V d)
      ((CITN.nL d : ℕ) : ℚ) F u r).val = avoid (wInst P) F u r := by
  obtain ⟨cI, hI⟩ := cHonest P wSpec 0 0 (fun _ => 0) (fun _ => pure 0) (fun _ => rfl)
  exact (engAM_vals (wInst P) _ cI hI).2.1 F u r

/-! ## Final weights (`CITNDefs.lean:218`, `:296`, `:291`, `:308` vs `CITNMDefs.lean:156`–`214`) -/

theorem cgFinM_val (θ B : ℚ) (J : ℕ) (u : CSt V J 0) : (cgFinM θ B J u).val = cgFin θ B J u := by
  obtain ⟨w, a, b, t⟩ := u
  cases w with
  | dead => rfl
  | dart p c =>
    simp only [cgFinM, cgFin, val_bind, eqN_val, leN_val]
    by_cases he : a = b
    · subst he
      by_cases hl : (a : ℕ) ≤ J
      · simp [hl, addQ_v, mulN_v, powQ_val, mulQ_v, divQ_v, pow_two]
      · simp [hl]
    · have he' : ¬ (a : ℕ) = b := fun h => he (Fin.ext h)
      simp [he, he']

theorem colFM_val (θ B : ℚ) (J N : ℕ) : (colFM θ B J N).val = colF θ B J N := by
  simp only [colFM, colF, val_bind, leN_val]
  by_cases hl : N ≤ J
  · simp [hl, addQ_v, powQ_val, divQ_v]
  · simp [hl]

theorem ygFinM_val (θ B : ℚ) (J : ℕ) (δi δk : Option (Option V × V)) (u : CSt V J 0) :
    (ygFinM (d := d) θ B J δi δk u).val = ygFin θ B J δi δk u := by
  obtain ⟨w, a, b, s⟩ := u
  simp only [ygFinM, ygFin, val_bind, eqC_val, leN_val]
  by_cases h2 : δi = δk
  · subst h2
    by_cases h1 : w.toDart = δi <;> by_cases h3 : δi.isSome <;>
      by_cases h4 : (a : ℕ) ≤ J <;> by_cases h5 : (b : ℕ) ≤ J <;>
      simp [h1, h3, h4, h5, addQ_v, addN_v, powQ_val, mulQ_v, divQ_v, pow_two]
  · simp [h2]

theorem gamFinM_val (θ B : ℚ) (J K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d)
    (last : Bool) (δa : Option (Option V × V)) (Da : List (V × MoveType V d))
    (δb : Option (Option V × V)) (nR : ℕ) (u : CSt V J K) :
    (gamFinM θ B J K pred cur y ℓ last δa Da δb nR u).val =
      gamFin θ B J K pred cur y ℓ last δa Da δb nR u := by
  obtain ⟨w, a, b, t⟩ := u
  simp only [gamFinM, gamFin, val_bind, eqC_val, eqN_val]
  by_cases he : w = CITN.WSt.dart pred cur
  · by_cases ht : t.val = nR
    · simp only [he, ht, decide_true, Bool.and_self, if_true, and_self, val_bind]
      cases last with
      | true =>
        by_cases hb : δb = some (pred, cur) <;>
          simp [hb, divQ_v, colFM_val, mulQ_v]
      | false =>
        by_cases ha : δa = some (some cur, y) <;> by_cases hb : δb = some (pred, cur) <;>
          simp [ha, hb, anyL_eqC_val, addN_v, colFM_val, mulQ_v]
    · simp [he, ht]
  · simp [he]

/-! ## Centre herding (`CITNDefs.lean:222`–`285` vs `CITNMDefs.lean:217`–`297`) -/

theorem ghatM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ)
    (D D' : List (V × MoveType V d)) : (ghatM P θ B J s MA D D').val = ghat P θ B J s MA D D' :=
  engCM_val P _ 0 s _ _ (cgFinM_val θ B J) MA _

theorem hExtendM_val (P : DirectedProblem V d) (c : HRec V d) :
    (hExtendM P c).val = hExtend P c := by
  simp only [hExtendM, hExtend, val_bind, KEnum.lettersQM_val, lengthL_v, castQ_v]
  rw [flatMapL_val]
  refine List.flatMap_congr fun ℓ _ => ?_
  simp only [val_bind, cStepM_val, EngA.N.engAM_vals_isZeroQM]
  by_cases hz : (cStep P wSpec 0 (c.u, 0, 0, 0) ℓ).2.2.2 = 0
  · simp [hz]
  · simp only [hz, decide_false, Bool.false_eq_true, if_false, val_bind, EngA.N.engAM_vals_hitM]
    by_cases hh : hit (cStep P wSpec 0 (c.u, 0, 0, 0) ℓ).2.1 c.E
    · simp [hh]
    · simp only [hh, Bool.false_eq_true, if_false, val_bind, EngA.N.engAM_vals_appendM, divQ_v,
        val_pure]
      cases c.u <;> rfl

theorem hPoolM_val (GrM : HRec V d → HRec V d → TimeM ℚ) (Gr : HRec V d → HRec V d → ℚ)
    (hGr : ∀ c c', (GrM c c').val = Gr c c') (Mc : ℕ) (cs : List (HRec V d)) :
    (hPoolM GrM Mc cs).val = hPool Gr Mc cs := by
  cases cs with
  | nil => rfl
  | cons c0 cs =>
    simp only [hPoolM, hPool, val_bind, sumL_val, val_pure, tabF_val, getL_v, divQ_v, hGr,
      hc_herdM_val, filterL_val, anyL_val, eqN_val, mapL_val, countL_val, castQ_v, mulQ_v]
    have hK : (fun i k : Fin (c0 :: cs).length =>
        ((Array.ofFn fun i : Fin (c0 :: cs).length => Array.ofFn fun k : Fin (c0 :: cs).length =>
          Gr ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)).getD i.val #[]).getD
            k.val 0) =
        fun i k => Gr ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0) :=
      funext fun i => funext fun k => EngA.N.engAM_vals_ofFn2 _ i k
    have hm : (fun a : HRec V d => a.m) = HRec.m := rfl
    rw [hK, hm]
    simp only [EngA.N.engAM_vals_keep, EngA.N.engAM_vals_cnt]

theorem hGramM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA r : ℕ) (u : WSt V)
    (c c' : HRec V d) : (hGramM P θ B J s MA r u c c').val = hGram P θ B J s MA r u c c' := by
  unfold hGramM hGram
  rw [val_bind, EngA.N.engAM_vals_appendM, val_bind, castQ_v, val_bind, avoidM_wInst_val,
    val_bind, ghatM_val, val_bind, mulQ_v, mulQ_v, pow_two]

theorem hStepM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ)
    (recs : List (HRec V d)) :
    (hStepM P θ B J s MA Mc j recs).val = hStep P θ B J s MA Mc j recs := by
  unfold hStepM hStep
  rw [val_bind, flatMapL_val]
  simp only [hExtendM_val]
  rw [val_bind, groupKL_val, val_bind, addN_v, val_bind, subN_v, flatMapL_val]
  refine List.flatMap_congr fun g _ => ?_
  exact hPoolM_val _ _ (hGramM_val P θ B J s MA _ g.1) Mc g.2

theorem hRunM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ) :
    ∀ (r j : ℕ) (recs : List (HRec V d)),
      (hRunM P θ B J s MA Mc j r recs).val = hRun P θ B J s MA Mc j r recs
  | 0, _, _ => rfl
  | r + 1, j, recs => by
    rw [hRunM, hRun, val_bind, hStepM_val, val_bind, addN_v]
    exact hRunM_val P θ B J s MA Mc r (j + 1) _

theorem centresM_val (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ) :
    (centresM P θ B J MA Mc s).val = centres P θ B J MA Mc s :=
  hRunM_val P θ B J s MA Mc s 0 _

end CritFPTAS.CITNM.NV

namespace CritFPTAS.CITNM.NV

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Nyström cut data (`CITNDefs.lean:300`–`410` vs `CITNMDefs.lean:300`–`390`) -/

/-- The mirror cut data of a pure cut (`W` read from the materialized table). -/
def cutToM (c : CutD V d) : CutDM V d := ⟨c.cs, fun k i => aget c.Wa k.val i.val⟩

theorem gEntM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (c c' : HRec V d) :
    (gEntM P θ B J s MA c c').val = gEnt P θ B J s MA c c' := by
  unfold gEntM gEnt
  rw [val_bind, engCM_val P _ 0 s _ _ (ygFinM_val θ B J _ _), val_bind, mulQ_v, mulQ_v, pow_two]
  rfl

theorem gArrM_val (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (cs : List (HRec V d)) :
    (gArrM P θ B J s MA cs).val = fun i k => aget (gArr P θ B J s MA cs) i.val k.val := by
  funext i k
  rw [CITN.N.cuts_nc_aget_gArr]
  simp only [gArrM, tabF_val, val_bind, leN_val, readF_v]
  by_cases hik : i ≤ k
  · have h' : i.val ≤ k.val := hik
    simp [h', hik, gEntM_val]
  · have h' : ¬ i.val ≤ k.val := hik
    simp [h', hik, gEntM_val]

theorem whitenM_val (m : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ) :
    (whitenM m S ρ).val = fun k i => aget (whitenArr m S ρ) k.val i.val := by
  funext k i
  simp only [whitenM, whitenArr, val_bind, KLA.ldlQM_val]
  cases h : ldlQ m S with
  | psd L D =>
    rw [CITN.N.cuts_core_aget_mkArr']
    simp only [val_bind, KLA.invQM_val, tabF_val, readF_v, readM_v, mulQ_v, ltQ_val]
    by_cases hpos : (0 : ℚ) < D k
    · simp [hpos, divQ_v, KLA.sqrtLoRelM_val]
    · simp [hpos]
  | neg _ =>
    rw [CITN.N.cuts_core_aget_mkArr']
    rfl

theorem MA2M_val (q : Par) (m : ℕ) : (MA2M q m).val = q.MA2 m := by
  simp only [MA2M, Par.MA2, val_bind, mulQ_v, castQ_v, divQ_v, addN_v, ceilQ_v, val_pure]
  congr 2
  ring

theorem cutSM_val (P : DirectedProblem V d) (q : Par) (s : ℕ) :
    (cutSM P q s).val = cutToM (cutS P q s) := by
  unfold cutSM
  simp only [val_bind, lengthL_v, MA2M_val, mulQ_v, val_pure]
  rw [centresM_val, gArrM_val]
  unfold cutToM cutS
  simp only
  congr 1
  refine (whitenM_val _ _ _).trans ?_
  refine congrArg (fun S => fun k i => aget (whitenArr _ S q.ρ) (Fin.val k) (Fin.val i)) ?_
  refine Eq.trans ?_ (CITN.N.cuts_sub_arrMat_mkArr _).symm
  funext i k
  simp only [tabF_val, val_bind, readM_v, eqN_val, readF_v, divQ_v, addQ_v, pow_two]
  by_cases hik : i = k
  · subst hik
    simp
    rfl
  · have h' : ¬ i.val = k.val := fun h => hik (Fin.ext h)
    simp [hik, h']
    rfl

theorem cut0M_eq (P : DirectedProblem V d) : cut0M P = cutToM (cut0 P) := by
  unfold cut0M cutToM cut0 rootRec
  congr 1
  funext k i
  fin_cases k
  fin_cases i
  rfl

theorem cutDM_val (P : DirectedProblem V d) (q : Par) (j : ℕ) :
    (cutDM P q j).val = cutToM (cutD P q j) := by
  unfold cutDM cutD
  simp only [val_bind, eqN_val]
  by_cases hj : j = 0
  · simp [hj, cut0M_eq]
  · simp [hj, cutSM_val]

theorem citCutsM_val (P : DirectedProblem V d) (q : Par) (h : ℕ) :
    (citCutsM P q h).val = (List.finRange h).map fun j => cutToM (cutD P q j.val) := by
  simp only [citCutsM, mapL_val, cutDM_val]

theorem cutAtM_val (P : DirectedProblem V d) (q : Par) (h j : ℕ) :
    (cutAtM P (citCutsM P q h).val j).val = cutToM (cutAt P (citCuts P q h) j) := by
  rw [cutAtM, getL_v, citCutsM_val, List.getD_eq_getElem?_getD]
  by_cases hj : j < h
  · rw [CITN.N.cuts_nc_cutAt P q hj]
    simp [hj]
  · rw [cut0M_eq]
    unfold cutAt citCuts
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [hj]

theorem finRange_map_val {α : Type} (g : ℕ → α) (n : ℕ) :
    (List.finRange n).map (fun j => g j.val) = (List.range n).map g := by
  apply List.ext_getElem <;> simp

theorem finRange_flatMap_val {α : Type} (g : ℕ → List α) (n : ℕ) :
    (List.finRange n).flatMap (fun t => g t.val) = (List.range n).flatMap g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.range_succ, List.flatMap_append, List.flatMap_append,
      List.flatMap_map]
    simp [ih, Fin.val_last]

theorem widthOfM_val (P : DirectedProblem V d) (q : Par) (h : ℕ) :
    (widthOfM P (citCutsM P q h).val h).val = widthOf P (citCuts P q h) h := by
  unfold widthOfM widthOf
  rw [val_bind, mapL_val, foldlL_val _ (fun acc m => max acc m)]
  · simp only [val_bind, cutAtM_val, lengthL_v]
    rw [List.foldl_eq_foldr]
    congr 1
    exact finRange_map_val (fun j => (cutAt P (citCuts P q h) j).cs.length) h
  · intro b a
    simp only [val_bind, leN_val, val_pure]
    by_cases hm : a ≤ b
    · simp [hm]
    · simp [hm]; omega

/-! ## Cores -/

theorem mkReqM_val (l : List (V × Option (MoveType V d))) : (mkReqM l).val = mkReq l := by
  simp only [mkReqM, mkReq, val_bind, dedupL_val, allL_val, eqC_val, apply_ite TimeM.val,
    val_pure]

theorem nReqM_val (R : List (V × Option (MoveType V d))) : (nReqM R).val = nReq R := by
  simp only [nReqM, nReq, val_bind, filterL_val, val_pure, lengthL_v]

theorem lawProdM_val {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (t : ℕ) (κ : TKey V d) :
    (lawProdM lawM t κ).val = ∏ i : Fin 𝔗.k, 𝔗.law i t κ.2.1 κ.2.2.1 κ.2.2.2.1
      ((κ.2.2.2.2.getD i.val []).map Prod.fst) := by
  unfold lawProdM
  rw [val_bind, mapL_val, foldlL_val _ (· * ·) (fun b a => rfl), Fin.prod_univ_def,
    List.prod_eq_foldl]
  simp only [List.map_map, Function.comp_def, val_bind, getL_v, mapL_val, val_pure, hL]

theorem gamTM_val (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (θ B : ℚ) (J MA t : ℕ)
    (last : Bool) (κ : TKey V d) (ca cb : HRec V d) :
    (gamTM P lawM θ B J MA t last κ ca cb).val = gamT P 𝔗 θ B J MA t last κ ca cb := by
  unfold gamTM gamT
  simp only [val_bind, slotM_val]
  rcases P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2) with _ | y
  · rfl
  · simp only [val_bind, memSM_val]
    by_cases hy : y ∈ P.S
    · simp only [hy, decide_true, if_true, val_bind]
      have hfl : (flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2).val =
          κ.2.2.2.2.flatten := by
        rw [List.flatten_eq_flatMap]
        simp only [flatMapL_val, mapL_val, val_pure, List.map_id']
        rfl
      rw [hfl, mkReqM_val]
      rcases mkReq κ.2.2.2.2.flatten with _ | R
      · rfl
      · simp only [val_bind, castQ_v, divQ_v, lawProdM_val lawM hL, mulQ_v, nReqM_val, lengthL_v]
        rw [engCM_val P _ R.length t _ _ (gamFinM_val θ B J R.length _ _ _ _ _ _ _ _ _)]
        simp only [mulQ_v, pow_two]
        rfl
    · simp [hy]

theorem rndCM_val (N : ℕ) (x : ℚ) : (rndCM N x).val = rndC N x := by
  unfold rndCM rndC
  simp only [val_bind, ltQ_val, castQ_v, mulQ_v, floorQ_v, castZ_v, divQ_v]
  by_cases h1 : (2:ℚ) < x
  · have h22 : ¬ ((2:ℚ) < -2) := by norm_num
    simp [h1, h22, min_eq_left h1.le, max_eq_right (by norm_num : (-2:ℚ) ≤ 2)]
  · by_cases h2 : x < -2
    · simp [h1, h2, min_eq_right (not_lt.mp h1), max_eq_left h2.le]
    · simp [h1, h2, min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h2)]

theorem absQM_val (x : ℚ) : (absQM x).val = |x| := by
  unfold absQM
  simp only [val_bind, ltQ_val, subQ_v]
  by_cases h : x < 0
  · simp [h, abs_of_neg h, subQ_v]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem wNormM_val (c : CutD V d) : (wNormM (cutToM c)).val = wNorm c := by
  unfold wNormM wNorm
  simp only [val_bind, sumF_val, readM_v, absQM_val, addQ_v]
  rfl

theorem MA3M_val (q : Par) (nK wa wb : ℚ) : (MA3M q nK wa wb).val = q.MA3 nK wa wb := by
  simp only [MA3M, Par.MA3, val_bind, mulQ_v, divQ_v, addN_v, ceilQ_v]
  congr 2
  ring

theorem NrM_val (q : Par) (nK : ℚ) (r : ℕ) : (NrM q nK r).val = q.Nr nK r := by
  simp only [NrM, Par.Nr, val_bind, mulQ_v, castQ_v, divQ_v, addN_v, ceilQ_v]
  congr 2
  ring

theorem wNormM_val' (c : CutD V d) :
    (wNormM (⟨c.cs, fun k i => aget c.Wa k.val i.val⟩ : CutDM V d)).val = wNorm c :=
  wNormM_val c

theorem coreM_val (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (q : Par) (h r t : ℕ)
    (κ : TKey V d) :
    (coreM P lawM q h (citCutsM P q h).val r t (citKs P sE t).length κ).val =
      coreOf P 𝔗 sE q h (citCuts P q h) r t κ := by
  unfold coreM coreOf coreArr
  simp only [Costfix.checkedM_eq, cutBoundsM_eq]
  simp only [val_bind, addN_v, eqN_val, castQ_v]
  rw [cutAtM_val P q h (t + 1), cutAtM_val P q h t]
  by_cases hl : t + 1 = h
  · simp only [hl, decide_true, if_true, val_pure, wNormM_val, MA3M_val, NrM_val]
    refine Eq.trans ?_ (CITN.N.cuts_sub_arrMat_mkArr _).symm
    funext k i
    simp only [tabF_val, val_bind, eqN_val, ltN_val]
    by_cases hi : i.val < (cutAt P (citCuts P q h) t).cs.length
    · have hi' : i.val < (cutToM (cutAt P (citCuts P q h) t)).cs.length := hi
      rw [dif_pos hi', dif_pos hi]
      by_cases hk : k.val = 0
      · simp only [hk, decide_true, if_true, val_bind, sumF_val, readF_v, readM_v, mulQ_v,
          rndCM_val, gamTM_val P lawM hL, CITN.N.cuts_core_vget_mkVec', MA3M_val, NrM_val,
          wNormM_val, val_pure]
        rfl
      · simp only [hk, decide_false, Bool.false_eq_true, if_false, val_pure]
    · have hi' : ¬ i.val < (cutToM (cutAt P (citCuts P q h) t)).cs.length := hi
      rw [dif_neg hi', dif_neg hi]
      rfl
  · simp only [hl, decide_false, Bool.false_eq_true, if_false, wNormM_val, MA3M_val, NrM_val]
    refine Eq.trans ?_ (CITN.N.cuts_sub_arrMat_mkArr _).symm
    funext k i
    simp only [tabF_val, val_bind, ltN_val]
    by_cases hk : k.val < (cutAt P (citCuts P q h) (t + 1)).cs.length
    · have hk' : k.val < (cutToM (cutAt P (citCuts P q h) (t + 1))).cs.length := hk
      by_cases hi : i.val < (cutAt P (citCuts P q h) t).cs.length
      · have hi' : i.val < (cutToM (cutAt P (citCuts P q h) t)).cs.length := hi
        rw [dif_pos hk', dif_pos hk, dif_pos hi', dif_pos hi]
        simp only [val_bind, sumF_val, readF_v, readM_v, mulQ_v, rndCM_val, tabF_val,
          gamTM_val P lawM hL, CITN.N.cuts_core_aget_mkArr', MA3M_val, NrM_val, wNormM_val]
        rfl
      · have hi' : ¬ i.val < (cutToM (cutAt P (citCuts P q h) t)).cs.length := hi
        rw [dif_pos hk', dif_pos hk, dif_neg hi', dif_neg hi]
        rfl
    · have hk' : ¬ k.val < (cutToM (cutAt P (citCuts P q h) (t + 1))).cs.length := hk
      rw [dif_neg hk', dif_neg hk]
      rfl

theorem e0M_val (r : ℕ) : (e0M r).val = CITN.e0 r := by
  unfold e0M CITN.e0
  funext p
  simp only [tabF_val, val_bind, eqN_val, val_pure]
  by_cases hp : p.val = 0 <;> simp [hp]

theorem citNPM_val (ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (q : Par) (h : ℕ) :
    (citNPM (Fintype.card V) ceK P 𝔗 sE lawM q h).val = citNP P 𝔗 sE q h := by
  have hCITNP :
      citNP P 𝔗 sE q h
        = ⟨widthOf P (citCuts P q h) h,
           (List.range h).flatMap (fun t => (citKs P sE t).map fun κ =>
             (κ, coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ)),
           CITN.e0 (widthOf P (citCuts P q h) h), CITN.e0 (widthOf P (citCuts P q h) h)⟩ := rfl
  rw [hCITNP]
  have hEnt :
      (flatMapL (fun t : Fin h => do
          let ks ← citKsM (Fintype.card V) ceK P sE t.val
          let nK ← lengthL ks
          mapL (fun κ => do
            let C ← coreM P lawM q h (citCutsM P q h).val (widthOf P (citCuts P q h) h) t.val nK κ
            pure (κ, C)) ks) (List.finRange h)).val
        = (List.range h).flatMap (fun t => (citKs P sE t).map fun κ =>
            (κ, coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ)) := by
    rw [← finRange_flatMap_val (fun t => (citKs P sE t).map fun κ =>
      (κ, coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ)), flatMapL_val]
    refine List.flatMap_congr fun t _ => ?_
    simp only [val_bind, citKsM_val, lengthL_v, mapL_val, val_pure, coreM_val P 𝔗 sE lawM hL]
    rfl
  unfold citNPM
  simp only [val_bind]
  rw [widthOfM_val, hEnt]
  simp only [e0M_val, val_pure]

end CritFPTAS.CITNM.NV

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost (sizeQ TimeM)
open CritFPTAS.KEnum CritFPTAS.CITN

variable {d : ℕ}

/-- **CN-M1 `citNM_val`** (frozen statement `CITNMNodes.lean:25`, verbatim). -/
theorem citNM_val_proof (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ) :
    (citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = citN p V P 𝔗 sE h η := by
  unfold citNM
  rw [CriticalCounting.Ising.Cost.TimeM.val_bind, mkParM_val]
  exact NV.citNPM_val ceK P 𝔗 sE lawM hL _ h

end CritFPTAS.CITNM
