import FPTASBoth.HardKron
import FPTASBoth.HardProblemRead
import Mathlib.Data.List.FinRange

/-! Raw contact term enumeration. The root term is present on the true
side at level zero even for an empty state. Missing levels on either side
otherwise contribute no terms. All five blocks retain their original
order, including zero coefficients and repeated components. -/

open CritFPTAS (LRep LPair CPRepT MixRepT Letter LocalTable)
open CritFPTAS.I4 (KMix)
open CritFPTAS.MSARun
open CritFPTAS.KEnum (lettersQ lettersQM_val)
open CritFPTAS.ContactAsm (ell0)
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL_val val_bind' pure_v castQ_v addN_v divQ_v mulQ_v)

namespace FPTASBoth.HardInput.Store.Terms
open Kron (Spec spec)

variable {n d r : ℕ}

def rootMix : Mix := [(1,(1,[],[1],[1]))]

def slice (x : State) (c : Bool) (s : ℕ) : Mix :=
  if c && decide (s = 0) then rootMix else (if c then x.1 else x.2).getD s []

def block (x : State) (s : ℕ) (f : Bool → ℚ × Comp → Spec) : List Spec :=
  [true,false].flatMap fun c => (slice x c s).map (f c)

def make (k h s₀ : ℕ) (ℓ : Letter d) (step : Bool) (sel : Bool → SpecSel d)
    (factor : Bool → ℚ) (c : Bool) (p : ℚ × Comp) : Spec :=
  ((k,h),p.2,(s₀,Keys.packLetter ℓ,step),Local.select (sel c),factor c * p.1)

def gammaA (d card : ℕ) (cmp : Bool) (t : ℕ) : ℚ :=
  if decide (t < card) && (!cmp || !decide (t = 0)) then -2 / (d.factorial : ℚ) else 0

def gammaB (d card t : ℕ) : ℚ :=
  if decide (1 ≤ t) && decide (t - 1 < card) then -2 / (d.factorial : ℚ) else 0

def enumerate (tab : LocalTable d r) (hd : 2 ≤ d) (card : ℕ) (x : State)
    (t : ℕ) (cmp : Bool) : List Spec :=
  let a := gammaA d card cmp t
  let ak := a * (locC tab).kmax
  let bk := gammaB d card t * (locC tab).kmax
  let u := t - 1
  block x t (make t t t (ell0 hd) false (fun _ => .zero) (fun c => a * (locC tab).q0 cmp c)) ++
  block x t (make t (t+1) t (ell0 hd) false SpecSel.a1 (fun _ => ak)) ++
  (lettersQ d).flatMap (fun ℓ =>
    block x (t+1) (make (t+1) (t+1) t ℓ true (SpecSel.a2 ℓ) (fun _ => ak))) ++
  block x u (make u t u (ell0 hd) false SpecSel.b0 (fun _ => bk)) ++
  (lettersQ d).flatMap (fun ℓ =>
    block x (u+1) (make (u+1) t u ℓ true (SpecSel.b1 ℓ) (fun _ => bk)))

def accuracy (η : ℚ) (ts : List Spec) : ℚ :=
  Block.tolerance η (ts.map fun p => p.2.2.2.2)

theorem level_eq (x : LRep (Fin n) d n) (s : ℕ) :
    (levels x).getD s [] = mix (if h : s < n then x ⟨s,h⟩ else MixRepT.zero) := by
  by_cases hs : s < n
  · rw [dif_pos hs, levels, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_ofFn]
  · have hle : (levels x).length ≤ s := by simpa [levels] using not_lt.mp hs
    rw [dif_neg hs, List.getD_eq_default _ _ hle] <;> simp [mix,MixRepT.zero]

theorem slice_eq (x : LPair (Fin n) d n) (c : Bool) (s : ℕ) :
    slice (state x) c s = mix (KMix x c s) := by
  have hr : rootMix = mix (MixRepT.single 1 (CPRepT.rootRep : CPRepT (Fin n) d)) := by
    simp [rootMix,mix,comp,MixRepT.single,CPRepT.rootRep,List.ofFn_succ]
  cases c <;> by_cases hs : s = 0 <;> simp [slice,state,KMix,hs,hr] <;> exact level_eq _ _

theorem block_eq (x : LPair (Fin n) d n) (s : ℕ) (f : Bool → ℚ × Comp → Spec) :
    block (state x) s f = [true,false].flatMap fun c =>
      List.ofFn fun j : Fin (KMix x c s).len =>
        f c ((KMix x c s).coef j,comp ((KMix x c s).comp j)) := by
  simp only [block, slice_eq, mix, map_array]

theorem kMixM_value {V : Type} {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) :
    (kMixM x c s).val = KMix x c s := by
  cases c <;> by_cases hs : s < Lv <;>
    simp [kMixM, CritFPTAS.Costfix.checkedM_eq, eqN, KMix, hs, readF, apply_ite TimeM.val]

theorem blockM_spec (x : LPair (Fin n) d n) (s : ℕ)
    (f : Bool → CPRepT (Fin n) d → ℚ → TimeM (TSpec (Fin n) d)) :
    (blockM x s f).val.map spec = [true,false].flatMap fun c =>
      List.ofFn fun j : Fin (KMix x c s).len =>
        spec (f c ((KMix x c s).comp j) ((KMix x c s).coef j)).val := by
  rw [blockM, flatMapL_val, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [val_bind', kMixM_value]
  simp only [val_bind', mapL_val, pure_v, readF, val_charge, List.finRange, map_array] <;> rfl

theorem gamAM_value (d card : ℕ) (cmp : Bool) (t : ℕ) :
    (gamAM d card cmp t).val = gammaA d card cmp t := by
  have gate (b : Bool) : (if b then (castQ d.factorial >>= fun f => divQ (-2) f)
      else pure 0 : TimeM ℚ).val = (if b then -2 / (d.factorial : ℚ) else 0) := by
    cases b <;> rfl
  exact gate (decide (t < card) && (!cmp || !decide (t = 0)))

theorem gamBM_value (d card t : ℕ) :
    (gamBM d card t).val = gammaB d card t := by
  have gate (b : Bool) : (if b then (castQ d.factorial >>= fun f => divQ (-2) f)
      else pure 0 : TimeM ℚ).val = (if b then -2 / (d.factorial : ℚ) else 0) := by
    cases b <;> rfl
  exact gate (decide (1 ≤ t) && decide (t - 1 < card))

set_option maxHeartbeats 1200000 in
theorem enumerate_eq (tab : LocalTable d r) (hd : 2 ≤ d) (card : ℕ) (x : LPair (Fin n) d n)
    (t : ℕ) (cmp : Bool) :
    enumerate tab hd card (state x) t cmp =
      (termSpecsM (locC tab) hd card x t cmp).val.map spec := by
  simp only [enumerate, termSpecsM, val_bind', gamAM_value, gamBM_value, addN_v, subN,
    mulQ_v, val_charge, lettersQM_val, catM, flatMapL_val, pure_v, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.map_flatMap, List.append_assoc,
    block_eq, blockM_spec] <;> rfl

theorem accuracy_eq (η : ℚ) (ts : List (TSpec (Fin n) d)) :
    accuracy η (ts.map spec) = (Block.toleranceM η ts).val := by
  rw [accuracy, List.map_map, ← Block.toleranceM_eq] <;> rfl

#print axioms slice_eq
#print axioms enumerate_eq
#print axioms accuracy_eq
end FPTASBoth.HardInput.Store.Terms
