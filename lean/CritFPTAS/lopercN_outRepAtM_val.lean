import CritFPTAS.LOPercLemmas

/-!
# loperc node M1h `outRepAtM_val` (value of the extraction mirror and its pieces)

Frozen statement: `LOPercNodes.lean:543` (`CritFPTAS.LOPerc.outRepAtM_val`, v1 sub-node of M1, M2e;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §8, §12.2.  `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the mixing `H° = (1−λ)H_f + λH^s`
(learner.md §5.3 step 2) and the extraction of learner.md Lemma 9 (`hoPt`, `zcoord`, `zvec`,
`yvec`, `pmat`, `mEnt`, `outRepAt`, `LOPercDefs.lean`) and their mirrors (`hoPtM`, `zcM`, `zvecM`,
`yvecM`, `pmatM`, `mEntM`, `outRepAtM`, `LOPercMirror.lean`).

## Proof

The seven conjuncts are proved in order as the helper lemmas `N.M1h.hoPtM_val'`, `zcM_val'`,
`zvecM_val'`, `yvecM_val'`, `pmatM_val'`, `mEntM_val'` (sub-namespace `M1h`, so that no name clashes
with the parallel node files at integration), and the last conjunct (`outRepAtM`) is proved from
the first six.  Every helper strips the binds (`val_bind`), rewrites the tables by
`tabM_val` (by `erw` where a table is elaborated at a `Matrix` type), the priced primitives by their
values (`val_charge`, `eqN_val`) and compares cell by cell:

* `hoPtM`: `subQ`, then three tables, the cell `mulQ`/`mulQ`/`addQ`.
* `zcM`: `cases j using Fin.cases` (block `0` is the zero table, block `j'+1` the sum).
* `zvecM`, `yvecM`: `funext α`, a case split on the block test (`decide_eq_true_eq`, `if_pos`,
  `if_neg`), `generalize` of the `finSumFinEquiv.symm` scrutinee (it occurs on both sides) and
  `cases`; in the noise branch the three inner tests are decided one at a time by `simp only`
  (deciding `q' = q` first, before `q' = r` may rewrite `q'`).
* `pmatM`: `ghatM_val` stated at `ghat` (so that `invQM_val` matches at the `Matrix` type),
  `invQM_val`, two tables, `sumF_val`.
* `mEntM`: `rw [val_bind, val_bind]` (after eliminating the certified test), the value of `readF` by
  `rw` (so that the `Decidable` instance of the `dite` is rewritten too), then the same `dite` on
  both sides by `erw [dif_pos h]`/`erw [dif_neg h]` (`erw`: the branch is a `Matrix`-typed table):
  two tables and `sumF_val`, or `zeroMatM_val`.
* `outRepAtM`: stepwise, one bind at a time, by `val_bind_of` (a bind whose first computation has
  a known value): the values of the stored tables (`hoPtM_val'`, `facsM_val`, `zcM_val'`, and the
  local `hZh`, `hZ0`, `hYv`, `hPm` from `tabM_val` and the helpers), then `sumF_val`, `sqrtHiM_val`,
  `uvecM_val`, `mapL_val`; the entries by `hent` (`readF`, `mEntM_val'`, `certEntM_val`) and the
  readout by `simp only [.., wvec]`.  (A single `simp only [val_bind, ..]` over the whole mirror
  elaborates, but its kernel check times out: `val_bind` substitutes the unevaluated computations
  into every later use, so the checked terms grow; with 10⁶ heartbeats it exceeded the 6 GB compile
  cap.  The stepwise form substitutes only the values.)

Reused: `CritFPTAS.LOPerc.facsM_val`, `ghatM_val`, `certEntM_val`, `uvecM_val`
(`LOPercLemmas.lean`); `CritFPTAS.KLA.invQM_val`, `sqrtHiM_val`, `zeroMatM_val` (`KLAMirror.lean`);
`CriticalCounting.Walks.Solve.tabM_val`, `readM_val`, `readV_val` (previous project,
`Walks/SolveCost.lean`); `CriticalCounting.Walks.Cost.sumF_val` (`Walks/Cost/HCBase.lean`);
`CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_pure`, `val_charge`, `eqN_val`, `mapL_val` and
the definitions `addQ`, `subQ`, `mulQ`, `divQ`, `readF` (`Ising/Cost/TimeM.lean`); core/Mathlib
`decide_eq_true_eq`, `decide_true`, `decide_false`, `Bool.false_eq_true`, `Fin.cases_zero`,
`Fin.cases_succ`, `List.map_congr_left`, `dif_pos`, `dif_neg`; the proof pattern of `hsPtM_val`,
`vsM_val`, `facsM_val`, `uvecM_val`.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)
open CriticalCounting.Walks.Cost (sumF sumF_val)

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

namespace M1h

/-- Value of the mixing mirror (first conjunct of M1h). -/
theorem hoPtM_val' (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) :
    (hoPtM o t P (hsPt o t P.ε) Hf).val = hoPt o t P Hf := by
  unfold hoPtM
  simp only [val_bind, subQ, val_charge]
  erw [tabM_val]
  funext j a b
  erw [tabM_val]
  dsimp only
  erw [tabM_val]
  simp only [val_bind, readV_val, readM_val, mulQ, addQ, val_charge]
  rfl

/-- Value of the stored `Z` coordinates (second conjunct of M1h). -/
theorem zcM_val' (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    (zcM o t (fun j => vmat o j) F).val = zcoord o t F := by
  unfold zcM
  rw [tabM_val]
  funext j k q
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, tabM_val, val_pure]
    simp [zcoord]
  | succ j' =>
    simp only [Fin.cases_succ, tabM_val, sumF_val, val_bind, readV_val, readM_val, mulQ,
      val_charge]
    simp [zcoord]

/-- Value of the extended-aggregate mirror (third conjunct of M1h). -/
theorem zvecM_val' (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r) :
    (zvecM o t s (zcoord o t F) j q).val = zvec o t s F j q := by
  unfold zvecM
  rw [tabM_val]
  funext α
  simp only [val_bind, eqN_val, decide_eq_true_eq]
  unfold zvec
  by_cases hb : (finProdFinEquiv.symm α).1 = j
  · have hb' : ((finProdFinEquiv.symm α).1 : ℕ) = j := congrArg Fin.val hb
    rw [if_pos hb, if_pos hb']
    generalize finSumFinEquiv.symm (finProdFinEquiv.symm α).2 = x
    cases x with
    | inl k => simp only [val_bind, readV_val]
    | inr q' =>
      simp only [val_bind, eqN_val]
      by_cases h1 : (q' : ℕ) = q
      · simp only [h1, decide_true, ↓reduceIte, val_pure]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, eqN_val]
        by_cases h2 : (q' : ℕ) = o.r
        · by_cases h3 : (j : ℕ) = 0
          · simp only [h2, h3, decide_true, ↓reduceIte, val_bind, eqN_val,
              readV_val]
          · simp only [h2, h3, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, val_bind, eqN_val, val_pure]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, val_pure]
  · have hb' : ((finProdFinEquiv.symm α).1 : ℕ) ≠ j := fun h => hb (Fin.ext h)
    rw [if_neg hb, if_neg hb', val_pure]

/-- Value of the image mirror (fourth conjunct of M1h). -/
theorem yvecM_val' (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) : (yvecM o t F j a).val = yvec o t F j a := by
  unfold yvecM
  rw [tabM_val]
  funext α
  simp only [val_bind, eqN_val, decide_eq_true_eq]
  unfold yvec
  by_cases hb : ((finProdFinEquiv.symm α).1 : ℕ) = j + 1
  · rw [if_pos hb, if_pos hb]
    generalize finSumFinEquiv.symm (finProdFinEquiv.symm α).2 = x
    cases x with
    | inl k => simp only [val_bind, readV_val, readM_val]
    | inr q' => simp only [val_pure]
  · rw [if_neg hb, if_neg hb, val_pure]

/-- Value of the `P_j` mirror (fifth conjunct of M1h). -/
theorem pmatM_val' (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) :
    (pmatM (fun q => zvec o t s F j q)).val = pmat o t s F j := by
  have hG : (ghatM (fun q => zvec o t s F j q)).val = ghat o t s F j :=
    ghatM_val (fun q => zvec o t s F j q)
  unfold pmatM
  rw [val_bind, val_bind, hG, invQM_val]
  rw [tabM_val]
  funext q β
  simp only [tabM_val, sumF_val, val_bind, readM_val, readV_val, mulQ, val_charge]
  rfl

/-- Value of the extracted-operator mirror (sixth conjunct of M1h; the v1 `ltN` does not change
the value). -/
theorem mEntM_val' (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) :
    (mEntM o t (fun j a => yvec o t F j a) (fun j => pmat o t s F j) i).val = mEnt o t s F i := by
  unfold mEntM mEnt
  erw [val_bind, Costfix.checkedM_eq, val_bind]
  rw [show (readF o.ent.get i).val = o.ent.get i from rfl]
  by_cases h : (o.ent.get i).1.1 < t
  · erw [dif_pos h, dif_pos h]
    erw [tabM_val]
    funext α
    try dsimp only
    erw [tabM_val]
    funext β
    simp only [sumF_val, val_bind, readV_val, mulQ, val_charge]
  · erw [dif_neg h, dif_neg h]
    exact zeroMatM_val _

/-- A bind whose first computation has a known value (the stepwise form of `val_bind`; keeps the
kernel check of the last conjunct small, since the value, not the computation, is substituted). -/
theorem val_bind_of {α β : Type} {m : TimeM α} {a : α} (h : m.val = a) (f : α → TimeM β) :
    (m >>= f).val = (f a).val := by rw [val_bind, h]

end M1h

open M1h in
/-- **[PROVED] M1h. Value of the extraction mirror and its pieces** (frozen statement
`outRepAtM_val`, `LOPercNodes.lean:543`; COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_val`"):
mixing, the stored aggregates `zcM`, `zvecM`, `yvecM`, `pmatM`, `mEntM` (the v1 `ltN` does not
change the value), and `outRepAtM` itself. -/
theorem outRepAtM_val_proof (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) :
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
      (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).val = outRepAt o t P Hf := by
  refine ⟨hoPtM_val' o t P Hf, fun F => zcM_val' o t F, fun s F j q => zvecM_val' o t s F j q,
    fun F j a => yvecM_val' o t F j a, fun s F j => pmatM_val' o t s F j,
    fun s F i => mEntM_val' o t s F i, ?_⟩
  have hF : (facsM o t P (hoPt o t P Hf)).val = facs o t P Hf := facsM_val o t P _
  have hZh : (tabM (t + 1) (fun j => tabM o.r (fun q =>
      zvecM o t P.σ (zcoord o t (facs o t P Hf)) j q) (fun _ => 0)) (fun _ _ => 0)).val =
      fun j q => zvec o t P.σ (facs o t P Hf) j q := by
    rw [tabM_val]; funext j; rw [tabM_val]; funext q; exact zvecM_val' o t P.σ _ j q
  have hZ0 : (tabM o.r (fun q => zvecM o t 0 (zcoord o t (facs o t P Hf)) (Fin.last t) q)
      (fun _ => 0)).val = fun q => zvec o t 0 (facs o t P Hf) (Fin.last t) q := by
    rw [tabM_val]; funext q; exact zvecM_val' o t 0 _ _ q
  have hYv : (tabM t (fun j => tabM (nH o) (fun a => yvecM o t (facs o t P Hf) j a) (fun _ => 0))
      (fun _ _ => 0)).val = fun j a => yvec o t (facs o t P Hf) j a := by
    rw [tabM_val]; funext j; rw [tabM_val]; funext a; exact yvecM_val' o t _ j a
  have hPm : (tabM (t + 1) (fun j => readV (fun j q => zvec o t P.σ (facs o t P Hf) j q) j >>=
      fun Zj => pmatM Zj) (fun _ _ => 0)).val = fun j => pmat o t P.σ (facs o t P Hf) j := by
    rw [tabM_val]; funext j; rw [val_bind]; exact pmatM_val' o t P.σ _ j
  have hent : ∀ i : Fin o.ent.length,
      (readF o.ent.get i >>= fun e =>
        mEntM o t (fun j a => yvec o t (facs o t P Hf) j a)
          (fun j => pmat o t P.σ (facs o t P Hf) j) i >>= fun A => certEntM e.1 A).val =
        certEnt (o.ent.get i).1 (mEnt o t P.σ (facs o t P Hf) i) := by
    intro i
    rw [val_bind_of (show (readF o.ent.get i).val = o.ent.get i from rfl),
      val_bind_of (mEntM_val' o t P.σ (facs o t P Hf) i)]
    exact certEntM_val _ _
  unfold outRepAtM
  rw [val_bind_of (hoPtM_val' o t P Hf)]
  rw [val_bind_of hF]
  rw [val_bind_of (zcM_val' o t (facs o t P Hf))]
  rw [val_bind_of hZh]
  rw [val_bind_of hZ0]
  rw [val_bind_of hYv]
  rw [val_bind_of hPm]
  rw [val_bind_of (tabM_val _ _ _)]
  rw [val_bind_of (sumF_val _)]
  rw [val_bind_of (sqrtHiM_val _ _)]
  rw [val_bind_of (tabM_val _ _ _)]
  rw [val_bind_of (uvecM_val o t)]
  rw [val_bind_of (mapL_val _ _)]
  rw [val_pure]
  unfold outRepAt
  dsimp only
  congr 1
  · exact List.map_congr_left (fun i _ => hent i)
  · funext α
    simp only [val_bind, readV_val, divQ, val_charge, sumF_val, mulQ, wvec]

end Obj

end CritFPTAS.LOPerc.N
