import CriticalCounting.Walks.Cost.IsingBaseCompress
import CriticalCounting.Walks.Cost.IsingBaseListsTime

/-!
# Walks/Cost/IsingTable: mirrors of the table of signed lists (§2.1), values

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1:

> At level `h = |S|` store one mixture per dart and turn. … 1. At `h = N` use the singleton
> `(a,+1)` multiplied by `r_a` for `F_a`. … 2. For `h = N−1, …, 1` start each `U_ab` at the empty
> list and iterate (2.4) for `J` steps. At each iteration pair a list for `F_b` at level `h+1` with
> a list from the preceding iterate … Retain first occurrences and compress to `M` lists.
> 3. Mix the final lists for `U_ab` with weights `Q_ab` … This gives `F_a`.

This file gives the monadic mirrors (cost model `Ising/Cost/TimeM.lean`) of the table of
`Walks/Ising/Table.lean`, for a generic rational turn network `N` with costed oracles
`o : NetOps V D` (`o.Computes N`), and their **value theorems**:

* `iterUM o ds x b₀ h M a b Fb j` mirrors `Table.iterU` (one `spliceM` and one `compressM` per
  iteration; `iterUM_val`);
* `uM o ds x b₀ h M J T a b`: look up `F_b` at level `h + 1` in the stored level `T` (`fetchM`, a
  linear scan with the dart-equality oracle) and run the `J` iterations (`uM_val`);
* `levelM`: one stored level from the next one (`assembleM` for every listed dart);
  `topLevelM`: the top level (`topM` for every listed dart);
* `tblAuxM … fuel h`: the stored table from level `h` up, with fuel `fuel ≥ nV − h`
  (`tblAuxM_val`: equal to `Table.tblStored N x b₀ M J ds h` when `nV = card V`); every level
  compares `nV ≤ h` with a charged `leN`.

The time bounds are in `IsingTableTime.lean`.

## Deviations

* The recursion of `Table.tblStored` on `card V − h` is mirrored with an explicit fuel argument
  (structural recursion); the number `nV = card V` of vertices is an argument (computed once by
  the caller).  With fuel `≥ nV − h` the value is exactly `tblStored`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-! ## Mirrors -/

/-- **Step 2**: the iterates of the pair-splice for the turn `(a, b)` at level `h`. -/
def iterUM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (a b : D) (Fb : Mix D) :
    ℕ → TimeM (Mix D)
  | 0 => charge [(1, [])] 1
  | j + 1 => do
    let it ← iterUM o ds x b₀ h M a b Fb j
    let sp ← spliceM o a b Fb it
    compressM o ds x b₀ h M sp

/-- The continuation family of step 3 at level `h`: look up `F_b` in the stored level `T` and run
the `J` iterations of step 2. -/
def uM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h M J : ℕ) (T : List (D × Mix D))
    (a b : D) : TimeM (Mix D) := do
  let Fb ← fetchM o.eqD [] T b
  iterUM o ds x b₀ h M a b Fb J

/-- **One stored level** (`h < card V`) from the stored level `h + 1`. -/
def levelM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h M J : ℕ) (T : List (D × Mix D)) :
    TimeM (List (D × Mix D)) :=
  mapL (fun a => do
    let F ← assembleM o ds a (uM o ds x b₀ h M J T a)
    pure (a, F)) ds

/-- **The top level** (`h ≥ card V`, step 1). -/
def topLevelM (o : NetOps V D) (ds : List D) : TimeM (List (D × Mix D)) :=
  mapL (fun a => do
    let F ← topM o a
    pure (a, F)) ds

/-- **The stored table** from level `h` up (fuel `≥ nV − h`). -/
def tblAuxM (o : NetOps V D) (nV : ℕ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) :
    ℕ → ℕ → TimeM (List (D × Mix D))
  | 0, h => do
    let _ ← leN nV h
    topLevelM o ds
  | fuel + 1, h => do
    let c ← leN nV h
    if c then topLevelM o ds else do
      let T ← tblAuxM o nV x b₀ M J ds fuel (h + 1)
      levelM o ds x b₀ h M J T

/-! ## Values -/

section Values

variable [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ}

theorem iterUM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h M : ℕ) (a b : D) (Fb : Mix D) (j : ℕ) :
    (iterUM o ds x b₀ h M a b Fb j).val = iterU N ds x b₀ h M a b Fb j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterUM, val_bind, ih, spliceM_val hN, compressM_val hN hnd hds, iterU]

theorem uM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h M J : ℕ) (T : List (D × Mix D)) (a b : D) :
    (uM o ds x b₀ h M J T a b).val = iterU N ds x b₀ h M a b (fetch [] T b) J := by
  simp only [uM, val_bind, fetchM_val hN.eqD, iterUM_val hN hnd hds]

theorem levelM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    (x : V) (b₀ : D) (h M J : ℕ) (T : List (D × Mix D)) :
    (levelM o ds x b₀ h M J T).val =
      ds.map fun a => (a, assemble N ds a fun b => iterU N ds x b₀ h M a b (fetch [] T b) J) := by
  simp only [levelM, mapL_val, val_bind, assembleM_val hN, val_pure]
  refine List.map_congr_left fun a _ => ?_
  congr 2
  funext b
  exact uM_val hN hnd hds x b₀ h M J T a b

theorem topLevelM_val (hN : o.Computes N) (ds : List D) :
    (topLevelM o ds).val = ds.map fun a => (a, top N a) := by
  simp only [topLevelM, mapL_val, val_bind, topM_val hN, val_pure]

variable [Fintype V]

/-- **Value of the stored table mirror.** -/
theorem tblAuxM_val (hN : o.Computes N) {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    {nV : ℕ} (hnV : nV = Fintype.card V) (x : V) (b₀ : D) (M J : ℕ) :
    ∀ fuel h, nV - h ≤ fuel →
      (tblAuxM o nV x b₀ M J ds fuel h).val = tblStored N x b₀ M J ds h := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hf
    rw [tblStored, if_pos (by omega)]
    simp only [tblAuxM, val_bind, topLevelM_val hN]
  | succ fuel ih =>
    intro h hf
    by_cases hc : nV ≤ h
    · rw [tblStored, if_pos (by omega)]
      simp only [tblAuxM, val_bind, leN_val, hc, decide_true, if_true, topLevelM_val hN]
    · rw [tblStored, if_neg (by omega)]
      simp only [tblAuxM, val_bind, leN_val, hc, decide_false, Bool.false_eq_true, if_false]
      rw [levelM_val hN hnd hds, ih (h + 1) (by omega)]

end Values

end IsingRun

end CriticalCounting.Walks.Cost
