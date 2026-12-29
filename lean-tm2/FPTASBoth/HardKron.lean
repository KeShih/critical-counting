import FPTASBoth.HardKronRun

/-! Uniform composition over the list of actual joint terms.
The jobs consist of the raw scheduling data and the corresponding
unknown CIT objectives. They are not enumerated by this module. -/

open Turing.MultiTapeTM
open CritFPTAS (ObjRepT LocalTable LPair)
open CritFPTAS.MSARun (TSpec locC termSpecsM objSumLM compQM)
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (val_bind')

namespace FPTASBoth.HardInput.Store.Kron
variable {n d r : ℕ}

def aggregate (tab : LocalTable d r) (xs : List (Request × Obj)) : Obj :=
  Block.sumObj (xs.map fun p => finish tab p.1 p.2)

theorem aggregate_poly (tab : LocalTable d r) :
    ComputableInPolyTime (aggregate tab) (encList (encProd encRequest encObj)) encObj :=
  Block.sumObj_poly (ComputableInPolyTime.map (finish_machine tab))

def jobs (r : ℕ) (c : Context n d) (t : ℕ) (cmp : Bool)
    (ts : List (TSpec (Fin n) d)) (δ : ℚ) : List (Request × Obj) :=
  ts.map fun s => (actual c.P c.tabs t cmp s, obj (citCall r c t s δ).val)

def componentM (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)
    (ts : List (TSpec (Fin n) d)) (δ : ℚ) : TimeM (ObjRepT (Fin n) d) := do
  let os ← mapL (fun s => call tab c t cmp s δ) ts
  objSumLM os

section Spec
variable (tab : LocalTable d r) (c : Context n d) (t : ℕ) (cmp : Bool)

theorem componentM_eq (ts : List (TSpec (Fin n) d)) (δ : ℚ) :
    aggregate tab (jobs r c t cmp ts δ) = obj (componentM tab c t cmp ts δ).val := by
  rw [componentM, val_bind', mapL_val, ← Block.sumM_eq]
  simp only [aggregate, jobs, List.map_map, Function.comp_def, call_eq tab c t cmp]

theorem member_budget {ts : List (TSpec (Fin n) d)} {s : TSpec (Fin n) d} (hs : s ∈ ts)
    (δ : ℚ) :
    (citCall r c t s δ).time ≤ (componentM tab c t cmp ts δ).time := by
  have h : (call tab c t cmp s δ).time ≤ (ts.map fun z => (call tab c t cmp z δ).time).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  rw [componentM, time_bind, mapL_time]
  exact (cit_le tab c t cmp s δ).trans (h.trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))

variable {Lv : ℕ} (hd : 2 ≤ d) (sCard : ℕ) (x : LPair (Fin n) d Lv) (η : ℚ)

/-- A statement about compQM itself, using the actual term list, common
accuracy and stored ball table. It includes the zero-term case. -/
theorem compQM_eq :
    let ts := (termSpecsM (locC tab) hd sCard x t cmp).val
    let δ := Block.tolerance η (ts.map fun s => s.σ)
    aggregate tab (jobs r c t cmp ts δ) =
      obj (compQM c.p c.count c.ceK (locC tab) hd sCard c.P c.tabs c.sEs
        c.law x t η cmp c.balls).val := by
  dsimp only
  simp only [componentM_eq, Block.toleranceM_eq, Block.toleranceM, componentM,
    compQM, val_bind', call]

theorem compQM_cit_budget {s : TSpec (Fin n) d}
    (hs : s ∈ (termSpecsM (locC tab) hd sCard x t cmp).val) :
    let ts := (termSpecsM (locC tab) hd sCard x t cmp).val
    let δ := Block.tolerance η (ts.map fun z => z.σ)
    (citCall r c t s δ).time ≤
      (compQM c.p c.count c.ceK (locC tab) hd sCard c.P c.tabs c.sEs
        c.law x t η cmp c.balls).time := by
  dsimp only
  rw [Block.toleranceM_eq]
  refine (member_budget tab c t cmp hs _).trans ?_
  rw [compQM, time_bind, time_bind, time_bind, time_bind]
  exact (Nat.le_add_left _ _).trans
    ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

end Spec

/-- The raw scheduler inputs for an actual run require no extra
counter. Both trial counts are constants of the fixed degree. -/
theorem request_tabsR {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {size : E → ℕ}
    (K : CritFPTAS.MSA.MSAConsts d) {P : ∀ x, CritFPTAS.DirectedProblem (Fin (size x)) d}
    (N : E → ℕ) (ε : E → ℚ) {t : E → ℕ} {cmp : E → Bool}
    {s : ∀ x, TSpec (Fin (size x)) d}
    (hg : Realize e ρ Problem.encRaw (fun x => Problem.pack (P x)))
    (hb : Realize e ρ encBool cmp) (ht : Realize e ρ encUnary t)
    (hs : Realize e ρ encSpec (fun x => spec (s x))) :
    Realize e ρ encRequest (fun x => actual (P x)
      (CritFPTAS.MSARun.tabsR K (Fin (size x)) (P x) (N x) (ε x)) (t x) (cmp x) (s x)) := by
  have hk := Realize.const ρ e encUnary (Keys.trials d)
  simp only [actual_tabsR]
  exact ((hg.pair hb).pair (hk.pair (hk.pair ht))).pair hs

#print axioms aggregate_poly
#print axioms compQM_eq
#print axioms compQM_cit_budget
#print axioms request_tabsR
end FPTASBoth.HardInput.Store.Kron
