import CritFPTAS.LOPercLemmas

/-!
# loperc node M1 `lmoPercM_val` (value of the TimeM mirror of LMO-PERC)

Frozen statement: `LOPercNodes.lean:449` (`CritFPTAS.LOPerc.lmoPercM_val`, node M1; skeleton
sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §4, §12.  `may_assume`: M1a `mergeM_val`, M1b
`prmOfM_val`, M1c `hsPtM_val`, M1g `hfPtM_val`, M1h `outRepAtM_val`, taken below as explicit
hypotheses `H_<node>` whose types are verbatim the frozen statements (`LOPercNodes.lean:491, 497,
503, 534, 543`), i.e. the types of the frozen constants (section variables
`{V : Type} [DecidableEq V] {d : ℕ}` made explicit as implicit binders).

Source: COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`".

## Proof

`lmoPercM` is the `do` block `mergeM → prmOfM → vsM → hsPtM → hfPtM → outRepAtM → pure single`;
`lmoPerc` is `single 1 (outRep o' t (prmOf o' t η₀))` with `o' = merge o`, and
`outRep o' t P = outRepAt o' t P (hfPt o' t P)`.

* `val_bind`, `val_pure` reduce the value of the `do` block to the nested values (`lmoPercM_val_eq`,
  the composite form).
* The core (`lmoPercM_val_core`) is proved for an arbitrary objective `o'` in place of the merged
  one, so that the dependent occurrences of the merged objective in the types (`Pt o' t`, the
  stacked cores `Fin t → Matrix (Fin o'.r) (Fin (nH o')) ℚ`) never need a dependent rewrite:
  rewrite in order with the third conjunct of `prmOfM_val`, `vsM_val` (proved, `LOPercLemmas`),
  `hsPtM_val`, the second conjunct of `hfPtM_val`, the last conjunct of `outRepAtM_val`; then
  `outRep` is unfolded (`rfl` on `outRep` only; no `rfl` on the parameter record).
* The merged objective is then substituted by `mergeM_val`.

Reused: `CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_pure` (old project), `vsM_val`
(`LOPercLemmas`, proved).  No hypothesis beyond the five `may_assume` frozen statements; no source
input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The value of the `do` block of `lmoPercM`**, as nested values (`val_bind`, `val_pure`). -/
theorem lmoPercMval_eq (ce : ℕ) (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ)
    (η₀ : ℚ) :
    (lmoPercM ce V o t η₀).val =
      (fun o' : ObjRepT V d => MixRepT.single 1
        (outRepAtM o' t (prmOfM o' t η₀).val (vsM o' t).val
          (hsPtM o' t (prmOfM o' t η₀).val.ε).val
          (hfPtM o' t (prmOfM o' t η₀).val (vsM o' t).val
            (hsPtM o' t (prmOfM o' t η₀).val.ε).val).val).val) (mergeM ce o).val := by
  unfold lmoPercM
  simp only [val_bind, val_pure]

/-- **The core of M1 at an arbitrary objective `o'`** (the merged objective abstracted), from the
value sub-nodes M1b, M1c, M1g, M1h (hypotheses, verbatim the frozen statements) and `vsM_val`. -/
theorem lmoPercMval_core
    (H_prmOfM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ),
      (cOM o).val = cO o ∧ (∀ cn m r N : ℕ, (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀) ∧
        (prmOfM o t η₀).val = prmOf o t η₀)
    (H_hsPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε : ℚ),
      (hsPtM o t ε).val = hsPt o t ε)
    (H_hfPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm),
      (CriticalCounting.Walks.Cost.bisectM (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε))
          P.nb 0 P.Hb).val = bisIdx o t P ∧
        (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).val = hfPt o t P)
    (H_outRepAtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm)
      (Hf : Pt o t),
      (hoPtM o t P (hsPt o t P.ε) Hf).val = hoPt o t P Hf ∧
        (∀ F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ,
          (zcM o t (fun j => vmat o j) F).val = zcoord o t F) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r),
          (zvecM o t s (zcoord o t F) j q).val = zvec o t s F j q) ∧
        (∀ (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin t) (a : Fin (nH o)),
          (yvecM o t F j a).val = yvec o t F j a) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)),
          (pmatM (fun q => zvec o t s F j q)).val = pmat o t s F j) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length),
          (mEntM o t (fun j a => yvec o t F j a) (fun j => pmat o t s F j) i).val = mEnt o t s F i) ∧
        (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).val = outRepAt o t P Hf)
    (o' : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    MixRepT.single 1
        (outRepAtM o' t (prmOfM o' t η₀).val (vsM o' t).val
          (hsPtM o' t (prmOfM o' t η₀).val.ε).val
          (hfPtM o' t (prmOfM o' t η₀).val (vsM o' t).val
            (hsPtM o' t (prmOfM o' t η₀).val.ε).val).val).val =
      MixRepT.single 1 (outRep o' t (prmOf o' t η₀)) := by
  rw [(H_prmOfM_val o' t η₀).2.2, vsM_val, H_hsPtM_val, (H_hfPtM_val o' t (prmOf o' t η₀)).2,
    (H_outRepAtM_val o' t (prmOf o' t η₀) (hfPt o' t (prmOf o' t η₀))).2.2.2.2.2.2]
  unfold outRep
  rfl

/-- **[PROVED from M1a, M1b, M1c, M1g, M1h] M1. Value of the mirror** (COMPUTABLE-SIMPLIFIED §3
Step 4: "`lmoPercM_val`").  The conclusion is verbatim the frozen statement
`LOPercNodes.lean:449`; `H_mergeM_val`, `H_prmOfM_val`, `H_hsPtM_val`, `H_hfPtM_val`,
`H_outRepAtM_val` are verbatim the frozen statements M1a, M1b, M1c, M1g, M1h
(`LOPercNodes.lean:491, 497, 503, 534, 543`). -/
theorem lmoPercM_val_proof
    (H_mergeM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (ce : ℕ) (o : ObjRepT V d),
      (mergeM ce o).val = LOT.ObjMerge.merge o)
    (H_prmOfM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ),
      (cOM o).val = cO o ∧ (∀ cn m r N : ℕ, (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀) ∧
        (prmOfM o t η₀).val = prmOf o t η₀)
    (H_hsPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε : ℚ),
      (hsPtM o t ε).val = hsPt o t ε)
    (H_hfPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm),
      (CriticalCounting.Walks.Cost.bisectM (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε))
          P.nb 0 P.Hb).val = bisIdx o t P ∧
        (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).val = hfPt o t P)
    (H_outRepAtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm)
      (Hf : Pt o t),
      (hoPtM o t P (hsPt o t P.ε) Hf).val = hoPt o t P Hf ∧
        (∀ F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ,
          (zcM o t (fun j => vmat o j) F).val = zcoord o t F) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r),
          (zvecM o t s (zcoord o t F) j q).val = zvec o t s F j q) ∧
        (∀ (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin t) (a : Fin (nH o)),
          (yvecM o t F j a).val = yvec o t F j a) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)),
          (pmatM (fun q => zvec o t s F j q)).val = pmat o t s F j) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length),
          (mEntM o t (fun j a => yvec o t F j a) (fun j => pmat o t s F j) i).val = mEnt o t s F i) ∧
        (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).val = outRepAt o t P Hf)
    (ce : ℕ) (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ)
    (η₀ : ℚ) : (lmoPercM ce V o t η₀).val = lmoPerc V o t η₀ := by
  rw [lmoPercMval_eq, H_mergeM_val ce o]
  exact lmoPercMval_core H_prmOfM_val H_hsPtM_val H_hfPtM_val H_outRepAtM_val
    (LOT.ObjMerge.merge o) t η₀

end Obj

end CritFPTAS.LOPerc.N
