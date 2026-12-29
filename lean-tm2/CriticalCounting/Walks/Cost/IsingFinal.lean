import CriticalCounting.Walks.Cost.IsingNet
import CriticalCounting.Walks.Cost.IsingTable
import CriticalCounting.Walks.Cost.IsingParams

/-!
# Walks/Cost/IsingFinal: the Ising algorithm in `TimeM`, value theorem

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, first
paragraph and §2.2, last paragraphs:

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new edge
> is `1 + t_e E_before[σ_u σ_v] ∈ [1 − 1/d, 1 + 1/d]`. …
> Clip each ratio to the original interval and multiply.

and Theorem 1.1(1): "For rational `|t_e| ≤ 1/d` of either sign, the time for `Z_I` is polynomial
in the input length and `1/ε`."

This file assembles the monadic mirror `isingAlgM G Δ ε` of `Final.isingAlg G Δ ε`
(`Walks/Ising/FinalDefs.lean`) from the mirrors of the oracle (`IsingNet.lean`), the table
(`IsingTable.lean`) and the parameters (`IsingParams.lean`):

* `validM` checks `3 ≤ Δ ∧ G.Fits Δ`; its result is `certify`d, so the branch is taken on the
  computed Boolean and the proof `G.Fits Δ` needed by the oracle is extracted from it;
* `paramsM` computes `(M, J)`, `dartListM` the dart list, `mulN n Δ` the number `nV = n Δ` of
  ports;
* for every edge `k` (`finRangeM m`): `insHatM` builds the stored table of `rawNet G ok k` (the
  oracle `rawOps ok k`) from level `nV` down to level `1` (`tblAuxM` with fuel `nV − 1`), looks up
  `F̂_{b₀}` and returns `1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}` (`ansQM`, `mansQM`); `clipM` clips;
* `prodM` multiplies the clipped ratios (in the order of `List.prod`).

**`isingAlgM_val`**: `(isingAlgM G Δ ε).val = Final.isingAlg G Δ ε`, so the accuracy theorem
`Final.isingAlg_correct` applies verbatim to the value of the mirror.

## Deviations

* The singleton frozen set `{x}` of the answer is tested with the vertex-equality oracle.
* `clipM` computes `min` and `max` by one charged comparison each (`min_def`, `max_def`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table CriticalCounting.Walks.Ising.Final
open CriticalCounting.Ising CriticalCounting.Ising.Proposal
open IsingNet

/-! ## Answers -/

section Answers

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-- The answer of a signed list to the singleton `{x}`, at the coordinate `e`. -/
def ansQM (o : NetOps V D) (x : V) (e : D) : SList D → TimeM ℚ
  | [] => charge 0 1
  | (a, σ) :: L => do
    let v ← o.head a
    let hit ← o.eqV v x
    if hit then do
      let same ← o.eqD e a
      if same then charge (sgnK σ) 1 else charge 0 1
    else do
      let r ← ansQM o x e L
      charge r 1

/-- The answer of a mixture to the singleton `{x}`, at the coordinate `e`. -/
def mansQM (o : NetOps V D) (F : Mix D) (x : V) (e : D) : TimeM ℚ :=
  sumL (fun p => do
    let s ← ansQM o x e p.2
    mulQ p.1 s) F

variable {o : NetOps V D} {N : TurnNet V D ℚ}

theorem ansQM_val (hN : o.Computes N) (x : V) (e : D) (L : SList D) :
    (ansQM o x e L).val = ansQ N L {x} e := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [ansQM, ansQ, val_bind, hN.head, hN.eqV, hN.eqD, val_ite, val_charge, ih,
      decide_eq_true_eq, Finset.mem_singleton]

theorem mansQM_val (hN : o.Computes N) (F : Mix D) (x : V) (e : D) :
    (mansQM o F x e).val = mansQ N F {x} e := by
  simp only [mansQM, sumL_val, val_bind, ansQM_val hN, mulQ_val, mansQ]

end Answers

/-! ## Clipping and the product -/

/-- `clip d r = max (1 − 1/d) (min (1 + 1/d) r)`. -/
def clipM (d : ℕ) (r : ℚ) : TimeM ℚ := do
  let dq ← castQ d
  let inv ← divQ 1 dq
  let lo ← subQ 1 inv
  let hi ← addQ 1 inv
  let b₁ ← leQ hi r
  let mn := if b₁ then hi else r
  let b₂ ← leQ lo mn
  pure (if b₂ then mn else lo)

theorem clipM_val (d : ℕ) (r : ℚ) : (clipM d r).val = clip d r := by
  simp only [clipM, val_bind, castQ, divQ_val, subQ_val, addQ_val, leQ_val, val_charge, val_pure,
    clip, min_def, max_def, decide_eq_true_eq]

/-- The product of a list of rationals, in the order of `List.prod`. -/
def prodM : List ℚ → TimeM ℚ
  | [] => pure 1
  | a :: l => do
    let r ← prodM l
    mulQ a r

theorem prodM_val (l : List ℚ) : (prodM l).val = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [prodM, ih]

/-! ## One insertion and the algorithm -/

variable {n m Δ : ℕ}

/-- **One insertion**: the stored table of `rawNet G ok k` from level `nV` down to `1`, the
answer of `F̂_{b₀}` to `{x}` at `c₀`, and `1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}`. -/
def insHatM (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 2 ≤ Δ) (M J : ℕ)
    (ds : List (XDart (Fin n) (Fin m) Δ)) (nV : ℕ) (k : Fin m) : TimeM ℚ := do
  let u ← readF G.fst k
  let fuel ← subN nV 1
  let T ← tblAuxM (rawOps ok k) nV (u, ⟨0, by omega⟩) (Sum.inl (u, ⟨0, by omega⟩), true) M J ds
    fuel 1
  let F ← fetchM (rawOps ok k).eqD [] T (Sum.inl (u, ⟨0, by omega⟩), true)
  let q ← (rawOps ok k).Q (Sum.inr k, false) (Sum.inl (u, ⟨0, by omega⟩), true)
  let a ← mansQM (rawOps ok k) F (u, ⟨0, by omega⟩) (Sum.inr k, false)
  let y ← mulQ q a
  addQ 1 y

theorem insHatM_val (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 2 ≤ Δ) (M J : ℕ)
    (k : Fin m) : (insHatM G ok hΔ M J (dartList n m Δ) (n * Δ) k).val = insHat G ok hΔ M J k := by
  have hN := rawOps_computes ok k
  have hT := tblAuxM_val (o := rawOps ok k) hN (nodup_dartList n m Δ) mem_dartList
    (nV := n * Δ) (by simp) (insPort G hΔ k) (insDep G hΔ k) M J (n * Δ - 1) 1 (by omega)
  simp only [insHatM, val_bind, readF, val_charge, subN]
  change (addQ 1 (mulQ ((rawOps ok k).Q (insArr k) (insDep G hΔ k)).val
    (mansQM (rawOps ok k) (fetchM (rawOps ok k).eqD []
      (tblAuxM (rawOps ok k) (n * Δ) (insPort G hΔ k) (insDep G hΔ k) M J (dartList n m Δ)
        (n * Δ - 1) 1).val (insDep G hΔ k)).val (insPort G hΔ k) (insArr k)).val).val).val = _
  rw [hT, fetchM_val hN.eqD, mansQM_val hN, hN.Q]
  rfl

/-- The algorithm on valid input (`3 ≤ Δ`, `G.Fits Δ`). -/
def runM (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ) (ε : ℚ) : TimeM ℚ := do
  let MJ ← paramsM n m Δ ε
  let ds ← dartListM n m Δ
  let nV ← mulN n Δ
  let d ← subN Δ 1
  let ks ← finRangeM m
  let rs ← mapL (fun k => do
      let r ← insHatM G ok (by omega) MJ.1 MJ.2 ds nV k
      clipM d r) ks
  prodM rs

theorem runM_val (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ) (ε : ℚ) :
    (runM G ok hΔ ε).val =
      ((List.finRange m).map fun k =>
        clip (Δ - 1) (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k)).prod := by
  unfold runM
  simp only [val_bind]
  rw [prodM_val, mapL_val]
  congr 1
  have h1 : (paramsM n m Δ ε).val = (Mpar n m Δ ε, Jpar n m Δ ε) := paramsM_val n m Δ ε
  have h2 : (dartListM n m Δ).val = dartList n m Δ := dartListM_val n m Δ
  have h3 : (mulN n Δ).val = n * Δ := rfl
  have h4 : (subN Δ 1).val = Δ - 1 := rfl
  have h5 : (finRangeM m).val = List.finRange m := rfl
  rw [h1, h2, h3, h4, h5]
  refine List.map_congr_left fun k _ => ?_
  simp only [val_bind, clipM_val, insHatM_val]

/-- The proof extracted from a successful certified input check. -/
theorem valid_of_check {G : QMultigraph (Fin n) (Fin m)} {Δ : ℕ}
    (chk : {b : Bool // b = decide (3 ≤ Δ ∧ G.Fits Δ)}) (hb : chk.1 = true) :
    3 ≤ Δ ∧ G.Fits Δ := of_decide_eq_true (chk.2 ▸ hb)

/-- **The Ising algorithm in `TimeM`** (mirror of `Final.isingAlg`). -/
def isingAlgM (G : QMultigraph (Fin n) (Fin m)) (Δ : ℕ) (ε : ℚ) : TimeM ℚ := do
  let chk ← certify (validM G Δ) (P := fun b => b = decide (3 ≤ Δ ∧ G.Fits Δ)) (validM_val G Δ)
  if hb : chk.1 = true then runM G (valid_of_check chk hb).2 (valid_of_check chk hb).1 ε
  else pure 0

/-- **Value of the mirror**: it computes `Final.isingAlg`. -/
theorem isingAlgM_val (G : QMultigraph (Fin n) (Fin m)) (Δ : ℕ) (ε : ℚ) :
    (isingAlgM G Δ ε).val = isingAlg G Δ ε := by
  unfold isingAlgM isingAlg
  simp only [val_bind]
  by_cases h : 3 ≤ Δ ∧ G.Fits Δ
  · have hb : (certify (validM G Δ) (P := fun b => b = decide (3 ≤ Δ ∧ G.Fits Δ))
        (validM_val G Δ)).val.1 = true := by
      simp only [val_certify, validM_val, decide_eq_true_eq]; exact h
    rw [dif_pos hb, dif_pos h, runM_val]
  · have hb : ¬ (certify (validM G Δ) (P := fun b => b = decide (3 ≤ Δ ∧ G.Fits Δ))
        (validM_val G Δ)).val.1 = true := by
      simp only [val_certify, validM_val, decide_eq_true_eq]; exact h
    rw [dif_neg hb, dif_neg h]
    rfl

end IsingRun

end CriticalCounting.Walks.Cost
