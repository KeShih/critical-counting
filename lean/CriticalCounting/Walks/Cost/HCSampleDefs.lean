import CriticalCounting.Walks.Cost.HCMarkov
import CriticalCounting.Walks.Cost.HCHerd
import CriticalCounting.Walks.HardCore.Sample

/-!
# Walks/Cost/HCSampleDefs: monadic mirror of the sample construction `ν_t` (values)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 252–270):

> Construct a separate sample for each final depth `t`. Put `k = 4l`. … Process prefixes from
> left to right, keeping lists conditional on their current dart in the nominal chain. Keep the
> exact mass of each dart … To advance, mix lists by the corresponding reverse transition
> probabilities and append the new dart. Skip zero-mass darts. Compress by Lemma 1.1, or keep the
> mixture unchanged when it has at most `M` terms. At step `s` all unconditional weights have
> denominator dividing `M d^s` … At the end discard dead paths without renormalizing.

Monadic mirrors, each with its value theorem (the time bounds are in `HCSample.lean`):
`advRawM` (`= advRaw`), `advanceM` (`= advance`), `hc_massM` (`= mass`), `compressRowM`
(`= compressRow`, with the Gram matrix of the row tabulated once by a monadic entry function and
the greedy `hc_herdM` of `HCHerd.lean`), `stepRowsM` (`= stepRows`), `runRowsM` (`= runRows`),
`sampleKM` (`= sampleK`) and **`sampleM` (`= sample`)**.

## Cost conventions

As in `HCRun.lean` (graph primitives `gU V d`) and `HCBase.lean`; appending a letter to a prefix
(`Fin.snoc`) copies the word and is charged `s + 2` at depth `s`; reading item `i` of a list is
charged `i + 1`; the Gram entry `(i, j)` of a row is computed by `gramCM` (`HCMarkov.lean`) and
stored in a table.

## Deviations

None beyond the evaluation order (tabulated Gram matrix and centered Gram matrix).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Sample

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
variable (P : PortNumbering G d)

/-- The new items of one row and one slot (`[]` for a missing move). -/
def slotItemsM {s : ℕ} (aL : Dart V d × List (Item d s)) (k : Fin d) :
    TimeM (List (Dart V d × Item d (s + 1))) := do
  let o ← nomCM P aL.1 k
  match o with
  | none => charge [] 1
  | some b => mapL (fun wc => do
      let c ← divQ wc.2 d
      charge (b, ((Fin.snoc wc.1 k : Word d (s + 1)), c)) (s + 2)) aL.2

theorem slotItemsM_val {s : ℕ} (aL : Dart V d × List (Item d s)) (k : Fin d) :
    (slotItemsM P aL k).val = (nomC P aL.1 k).elim [] fun b =>
      aL.2.map fun wc => (b, ((Fin.snoc wc.1 k : Word d (s + 1)), wc.2 / (d : ℚ))) := by
  simp only [slotItemsM, val_bind, nomCM_val]
  rcases nomC P aL.1 k with _ | b
  · rfl
  · simp [divQ]

/-- `advRaw`: append every slot to every prefix. -/
def advRawM {s : ℕ} (R : Rows V d s) : TimeM (List (Dart V d × Item d (s + 1))) :=
  flatMapL (fun aL => flatMapL (slotItemsM P aL) (List.finRange d)) R

@[simp] theorem advRawM_val {s : ℕ} (R : Rows V d s) : (advRawM P R).val = advRaw P R := by
  simp [advRawM, slotItemsM_val, advRaw]

/-- `advance`: advance and regroup by the new dart. -/
def advanceM {s : ℕ} (R : Rows V d s) : TimeM (Rows V d (s + 1)) := do
  let l ← advRawM P R
  groupKL (gU V d) l

@[simp] theorem advanceM_val {s : ℕ} (R : Rows V d s) : (advanceM P R).val = advance P R := by
  simp [advanceM, groupKL_val, advance, groupK]

/-- `mass`: the total weight of a list of items. -/
def hc_massM {s : ℕ} (L : List (Item d s)) : TimeM ℚ := sumL (fun wc => pure wc.2) L

@[simp] theorem hc_massM_val {s : ℕ} (L : List (Item d s)) : (hc_massM L).val = mass L := by
  simp [hc_massM, mass]

/-- **Compression by Lemma 1.1** (`compressRow`), with a monadic Gram entry `KM`. -/
def compressRowM {s : ℕ} (M : ℕ) (KM : Word d s → Word d s → TimeM ℚ) (L : List (Item d s)) :
    TimeM (List (Item d s) × Bool) := do
  let len ← lengthL L
  let c ← leN len M
  if c then pure (L, true) else do
    let m ← hc_massM L
    let w ← tabF fun i : Fin L.length => do
      let x ← readF (fun i : Fin L.length => L[i].2) i
      divQ x m
    let Kt ← tabF fun i : Fin L.length => tabF fun j : Fin L.length => do
      let a ← readF (fun i : Fin L.length => L[i].1) i
      let b ← readF (fun i : Fin L.length => L[i].1) j
      KM a b
    let idx ← hc_herdM M w Kt
    let out ← mapL (fun i : Fin L.length => do
      let q ← divQ m M
      charge (L[i].1, q) (i.val + 1)) idx
    pure (out, false)

theorem compressRowM_val {s : ℕ} (M : ℕ) (KM : Word d s → Word d s → TimeM ℚ)
    (K : Word d s → Word d s → ℚ) (hK : ∀ a b, (KM a b).val = K a b) (L : List (Item d s)) :
    (compressRowM M KM L).val = compressRow M K L := by
  unfold compressRowM compressRow
  simp only [val_bind, lengthL, val_charge, leN_val]
  by_cases h : L.length ≤ M
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, val_bind, hc_massM_val, tabF_val,
      readF, val_charge, divQ, hK, hc_herdM_val, mapL_val, val_pure]

/-- One step: advance, then compress every row with the Gram matrix (3.7) of its dart. -/
def stepRowsM (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) {s : ℕ} (R : Rows V d s) :
    TimeM (Rows V d (s + 1) × Bool) := do
  let A ← advanceM P R
  let r ← subN t (s + 1)
  let C ← mapL (fun bL => do
    let c ← compressRowM M (gramCM P s0 k J0 bL.1 r) bL.2
    pure (bL.1, c)) A
  let b ← allL (fun x => pure x.2.2) C
  let R' ← mapL (fun x => pure (x.1, x.2.1)) C
  pure (R', b)

@[simp] theorem stepRowsM_val (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) {s : ℕ}
    (R : Rows V d s) : (stepRowsM P s0 t k J0 M R).val = stepRows P s0 t k J0 M R := by
  simp only [stepRowsM, val_bind, advanceM_val, subN, val_charge, mapL_val, allL_val, val_pure,
    stepRows]
  have e : ∀ bL : Dart V d × List (Item d (s + 1)),
      (compressRowM M (gramCM P s0 k J0 bL.1 (t - (s + 1))) bL.2).val =
        compressRow M (gramC P s0 k J0 bL.1 (t - (s + 1))) bL.2 :=
    fun bL => compressRowM_val M _ _ (fun a b => gramCM_val P s0 k J0 bL.1 _ a b) bL.2
  simp only [e, List.map_map]

/-- The rows after `s` steps and the flag. -/
def runRowsM (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) : (s : ℕ) → TimeM (Rows V d s × Bool)
  | 0 => pure (initRows s0, true)
  | s + 1 => do
    let p ← runRowsM s0 t k J0 M s
    let q ← stepRowsM P s0 t k J0 M p.1
    pure (q.1, p.2 && q.2)

@[simp] theorem runRowsM_val (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) :
    ∀ s, (runRowsM P s0 t k J0 M s).val = runRows P s0 t k J0 M s
  | 0 => rfl
  | s + 1 => by simp [runRowsM, runRowsM_val s0 t k J0 M s, runRows]

/-- The sample at final depth `t` with parameters `k`, `J₀`, `M`. -/
def sampleKM (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) :
    TimeM (List (Word d t × ℚ) × Bool) := do
  let p ← runRowsM P s0 t k J0 M t
  let out ← flatMapL (fun bL => filterL (fun wc => do
    let o ← runCM P s0 t wc.1
    pure o.isSome) bL.2) p.1
  pure (out, p.2)

@[simp] theorem sampleKM_val (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) :
    (sampleKM P s0 t k J0 M).val = sampleK P s0 t k J0 M := by
  simp [sampleKM, sampleK]

/-- **The sample `ν_t`** (`k = 4l`, `J₀ = 2^d B_k(H + 1)`). -/
def sampleM (s0 : HState V d) (t l H M : ℕ) : TimeM (List (Word d t × ℚ) × Bool) := do
  let k ← mulN 4 l
  let J ← J0M d k H
  let Jq ← castQ J
  sampleKM P s0 t k Jq M

@[simp] theorem sampleM_val (s0 : HState V d) (t l H M : ℕ) :
    (sampleM P s0 t l H M).val = sample P s0 t l H M := by
  simp [sampleM, mulN, castQ, sample]

end CriticalCounting.Walks.Cost
