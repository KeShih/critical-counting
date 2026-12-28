import CritFPTAS.LOPercLemmas

/-!
# loperc node M1g `hfPtM_val` (value of the value search)

Frozen statement: `LOPercNodes.lean:534` (`CritFPTAS.LOPerc.hfPtM_val`, v1 sub-node of M1, M2d;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §8.  `may_assume`: `relaxQM_val` (M1f,
`LOPercNodes.lean:526`), taken below as the explicit hypothesis `H_relaxQM_val`, copied verbatim
from its frozen statement (universally closed over the section variables, as in
`lopercN_lmoPercM_val.lean`).

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the value search `bisTest`, `bisIdx`,
`hfPt` (`LOPercDefs.lean` §6) and its mirrors `bisTestM`, `hfPtM` (`LOPercMirror.lean` §6).

## Proof

* `bisTestM_val'`: `bisTestM` is `castQ k`, `mulQ kq P.δb`, `relaxQM …`, then a `match` on
  `some _ / none` returning `pure true / pure false`.  Strip the binds (`val_bind`, `val_charge`),
  rewrite the relaxation by `H_relaxQM_val`, and case on the `Option` (`Option.isSome`).
* first conjunct: `bisectM_val` (previous project) turns the mirror into
  `bisect (fun j => (bisTestM … j).val)`; `bisTestM_val'` and `funext` give `bisect (bisTest o t P)`,
  which is `bisIdx o t P` by definition.
* second conjunct: strip the binds of `hfPtM`, rewrite the bisection index by the first conjunct
  and the relaxation by `H_relaxQM_val`, and case on the `Option`.

Reused: `CriticalCounting.Walks.Cost.bisectM_val` (previous project, `Walks/Cost/HCPoly.lean:362`),
`CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_pure`, `val_charge`, `castQ`, `mulQ`
(`Ising/Cost/TimeM.lean`).

No hypothesis beyond the frozen statements (`relaxQM_val` is the allowed `may_assume` node); no
source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] Value of one bisection test** (helper of M1g): the mirror `bisTestM` on the stored
cores computes `bisTest`, given the value of the relaxation mirror (`relaxQM_val`, M1f). -/
theorem bisTestM_val'
    (H_relaxQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ)
      (ε θ' ρ : ℚ) (Ng : ℕ), ∀ (k : ℕ) (H : Pt o t),
        (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).val = relaxQ o t ε θ' ρ Ng k H)
    (o : ObjRepT V d) (t : ℕ) (P : LPrm) (k : ℕ) :
    (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε) k).val = bisTest o t P k := by
  unfold bisTestM bisTest
  simp only [val_bind, castQ, mulQ, val_charge]
  rw [H_relaxQM_val]
  cases relaxQ o t P.ε ((k : ℚ) * P.δb) P.ρ P.Ng P.K (hsPt o t P.ε) <;> rfl

/-- **[PROVED] M1g. Value of the value search** (frozen statement `hfPtM_val`,
`LOPercNodes.lean:534`; COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`"; `bisectM_val` of the old
project, M1f), from M1f `relaxQM_val` (the allowed `may_assume` node, verbatim). -/
theorem hfPtM_val_proof
    (H_relaxQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ)
      (ε θ' ρ : ℚ) (Ng : ℕ), ∀ (k : ℕ) (H : Pt o t),
        (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).val = relaxQ o t ε θ' ρ Ng k H)
    (o : ObjRepT V d) (t : ℕ) (P : LPrm) :
    (CriticalCounting.Walks.Cost.bisectM (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε))
        P.nb 0 P.Hb).val = bisIdx o t P ∧
      (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).val = hfPt o t P := by
  have hb : (CriticalCounting.Walks.Cost.bisectM
      (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε)) P.nb 0 P.Hb).val = bisIdx o t P := by
    rw [CriticalCounting.Walks.Cost.bisectM_val]
    unfold bisIdx
    congr 1
    funext k
    exact bisTestM_val' H_relaxQM_val o t P k
  refine ⟨hb, ?_⟩
  unfold hfPtM hfPt
  simp only [val_bind, castQ, mulQ, val_charge]
  rw [hb, H_relaxQM_val]
  cases relaxQ o t P.ε ((bisIdx o t P : ℚ) * P.δb) P.ρ P.Ng P.K (hsPt o t P.ε) <;> rfl

end Obj

end CritFPTAS.LOPerc.N
