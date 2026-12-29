import CritFPTAS.LOPercLemmas

/-!
# loperc node M1d `sepQM_val` (value of the separation mirror and its pieces)

Frozen statement: `LOPercNodes.lean:509` (`CritFPTAS.LOPerc.sepQM_val`, v1 sub-node of M1f, M2c1;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copies in `frozen/loperc/` and
`formalization/frozen-snapshots/loperc/`); design report `formalization/reports/LOPERC-design.md`
§4, §8.  `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §3 Step 4 ("`lmoPercM_val`"); the separation oracle `sepQ` of
learner.md Lemma 8 (`LOPercDefs.lean` §3) and its mirror `sepQM` (`LOPercMirror.lean` §3).

## Proof

* `[G_0, …, G_t]`: `gListM` is `g0M` consed onto `mapL` over `List.finRange t`; `mapL_val`,
  `congrVM_val` and `List.getD` of the cons list give `gq` (`dif_pos` for `j + 1 ≤ t`).
* `sqM`, `valqM`: as the proved leaf lemmas of `LOPercLemmas` §4 (`tabM_val`, `sumF_val`, …).
* `sepQM`: peel the binds, rewrite every stored table by `tabM_val` and every K-LA call by
  `symQM_val`, `ldlQM_val`; the `G_j` read by `getL` is `gq` (part 1), so the constraint matrices are
  `smat` and the `ldlQ` results are `resP`, `resB`; the value test is `indV`; the indicator sum is
  that of `sepQ`; the cut entry (`cutEntM_val`) is `cutP + cutB + iv · cutV` (`blkOuter` via
  `Fin.val_inj` on the `divNat` tests).
* **Kernel note.**  The mirror's `do` blocks contain join points (`let x ← if …`), which the
  elaborator inlines in both branches.  With the definitional (`rfl`) lemmas `val_bind`,
  `readV_val`, `ltQ_val`, … `simp` leaves defeq checks of whole nested programs to the kernel, which
  then compares the monadic terms themselves (times included) before projecting, and runs out of
  heartbeats (and past the 6 GB memory limit with a larger budget).  The `pv_*` lemmas below state
  the same facts with non-`rfl` proofs, so `simp` records explicit congruence proofs; the whole file
  then checks in seconds.

Reused: `CriticalCounting.Walks.Solve.tabM_val`, `readV_val`, `readM_val` (previous project,
`Walks/SolveCost.lean`); `CriticalCounting.Walks.Cost.sumF_val` (`Walks/Cost/HCBase.lean`);
`CriticalCounting.Ising.Cost.TimeM.val_bind`, `val_pure`, `val_charge`, `eqN_val`, `mapL_val`,
`addQ`, `subQ`, `mulQ`, `ltQ`, `getL` (`Ising/Cost/TimeM.lean`); `CritFPTAS.KLA.ldlQM_val`
(`KLAMirror`); `LOPerc.symQM_val`, `negIndM_val`, `negVecM_val`, `congrVM_val`, `vtqM_val`
(`LOPercLemmas`); Mathlib/core `List.getD_cons_succ`, `List.getD_eq_getElem?_getD`,
`List.getElem?_map`, `List.getElem?_eq_getElem`, `List.getElem_finRange`, `Finset.sum_congr`,
`mul_ite`, `Fin.val_inj`.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)
open CriticalCounting.Walks.Cost (sumF sumF_val)

namespace M1d

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- `G_0 = f fᵀ`: value of the stored table `g0M`. -/
theorem g0M_val (o : ObjRepT V d) : (g0M o).val = fun p p' => o.f p * o.f p' := by
  simp only [g0M, tabM_val, val_bind, readV_val, mulQ, val_charge]; rfl

/-- The stored list `[G_0, G_1, …, G_t]` (each `G_{j+1}` by `congrVM_val`). -/
theorem gListM_val (o : ObjRepT V d) (t : ℕ) (H : Pt o t) :
    (gListM o t (fun j => vmat o j) H).val =
      (((fun p p' => o.f p * o.f p' : Matrix (Fin o.r) (Fin o.r) ℚ)) ::
        (List.finRange t).map (fun j : Fin t => congrV o j (H j)) :
        List (Matrix (Fin o.r) (Fin o.r) ℚ)) := by
  simp only [gListM, val_bind, val_pure, mapL_val, readV_val, congrVM_val, g0M_val]

/-- Position `k + 1` of `a :: map g (finRange t)` is `g k` (`k < t`). -/
theorem getD_cons_map_finRange {β : Type} {t : ℕ} (a : β) (g : Fin t → β) (dflt : β) (k : ℕ)
    (hk : k < t) : (a :: (List.finRange t).map g).getD (k + 1) dflt = g ⟨k, hk⟩ := by
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]
  rfl

/-- Part 1 of M1d: reading `G_j` (`j ≤ t`) from the stored list gives `gq o t H j`. -/
theorem getD_gList (o : ObjRepT V d) (t : ℕ) (H : Pt o t) (j : ℕ) (hj : j ≤ t) :
    ((gListM o t (fun j => vmat o j) H).val).getD j 0 = gq o t H j := by
  simp only [gListM, val_bind, val_pure, mapL_val, readV_val, congrVM_val]
  cases j with
  | zero => exact g0M_val o
  | succ k =>
    have hk : k < t := hj
    exact (getD_cons_map_finRange _ _ _ k hk).trans (by simp only [gq, dif_pos hk])

/-- Part 2 of M1d: value of `sqM` (`S = G_j + εI − H_j[i,i]`). -/
theorem sqM_val (o : ObjRepT V d) (ε : ℚ) (Gj : Matrix (Fin o.r) (Fin o.r) ℚ)
    (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) : (sqM o ε Gj Hj i).val =
      fun q q' => Gj q q' + (if (q : ℕ) = q' then ε else 0) - blk o Hj i q q' := by
  simp only [sqM, tabM_val, val_bind, readM_val, eqN_val, addQ, subQ]
  funext q q'
  by_cases h : (q : ℕ) = q' <;> simp [h, blk]

/-- Part 3 of M1d: value of `valqM` (`eᵀ G_t e`). -/
theorem valqM_val (o : ObjRepT V d) (Gt : Matrix (Fin o.r) (Fin o.r) ℚ) :
    (valqM o Gt).val = ∑ p, o.e p * ∑ p', Gt p p' * o.e p' := by
  simp only [valqM, sumF_val, val_bind, readV_val, readM_val, mulQ, val_charge]

/-- Value of a `Prop`-`if` of two programs. -/
theorem pv_ite {α : Type} (p : Prop) [Decidable p] (a b : TimeM α) :
    (if p then a else b).val = if p then a.val else b.val := by
  split_ifs <;> rfl

/-! Propositional (non-`rfl`) versions of the definitional value lemmas: `simp` then records
explicit congruence proofs instead of leaving defeq checks of large monadic terms to the kernel. -/

theorem pv_bind {α β : Type} (m : TimeM α) (f : α → TimeM β) : (m >>= f).val = (f m.val).val := by
  cases m; exact congrArg id rfl
theorem pv_pure {α : Type} (a : α) : (pure a : TimeM α).val = a := congrArg id rfl
theorem pv_readV {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) : (readV v i).val = v i :=
  congrArg id rfl
theorem pv_ltQ (a b : ℚ) : (ltQ a b).val = decide (a < b) := congrArg id rfl
theorem pv_eqN (a b : ℕ) : (eqN a b).val = decide (a = b) := congrArg id rfl
theorem pv_addQ (a b : ℚ) : (addQ a b).val = a + b := congrArg id rfl
theorem pv_subQ (a b : ℚ) : (subQ a b).val = a - b := congrArg id rfl
theorem pv_mulQ (a b : ℚ) : (mulQ a b).val = a * b := congrArg id rfl
theorem pv_getL {α : Type} (l : List α) (i : ℕ) (dflt : α) : (getL l i dflt).val = l.getD i dflt :=
  congrArg id rfl

/-- Value of one entry `(j', x, y)` of the summed cut, for arbitrary stored inputs. -/
theorem cutEntM_val (o : ObjRepT V d) (t : ℕ) (yp : Fin t → Fin (nH o) → ℚ)
    (yb : Fin t → Fin o.ent.length → Fin o.r → ℚ)
    (vb : Fin t → Fin t → Fin o.ent.length → Fin (nH o) → ℚ) (ve : Fin t → Fin (nH o) → ℚ)
    (iv : ℚ) (j' : Fin t) (x y : Fin (nH o)) :
    (cutEntM o t yp yb vb ve iv j' x y).val =
      (∑ j : Fin t, if (j' : ℕ) = j then yp j x * yp j y else (0 : ℚ)) +
        (∑ j : Fin t, ∑ i : Fin o.ent.length,
          ((if (j' : ℕ) + 1 = j then vb j' j i x * vb j' j i y else (0 : ℚ)) -
            (if (j' : ℕ) = j then
              (if x.divNat = i ∧ y.divNat = i then yb j i x.modNat * yb j i y.modNat else (0 : ℚ))
              else (0 : ℚ)))) +
        iv * (if (j' : ℕ) + 1 = t then ve j' x * ve j' y else (0 : ℚ)) := by
  unfold cutEntM
  simp only [pv_bind, sumF_val, pv_eqN, pv_ite, pv_pure, pv_readV, pv_mulQ, pv_subQ, pv_addQ,
    decide_eq_true_eq]
  rw [mul_ite]
  split_ifs with h3
  all_goals
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_inj]
    by_cases h1 : (j' : ℕ) + 1 = j <;> by_cases h2 : j' = j <;>
      by_cases hx : x.divNat = i <;> by_cases hy : y.divNat = i <;>
      simp [h1, h2, hx, hy]

/-- `sqM` on the stored `G_j` and `H_j` is `smat`. -/
theorem sqM_smat (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (H : Pt o t) (j : Fin t) (i : Fin o.ent.length) :
    (sqM o ε (gq o t H j) (H j) i).val = smat o t ε H j i :=
  sqM_val o ε _ _ i

/-- Part 4 of M1d: value of `sepQM` on the stored stacked cores. -/
theorem sepQM_main (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) :
    (sepQM o t ε θ' (fun j => vmat o j) H).val = sepQ o t ε θ' H := by
  have hG : ∀ j : Fin t, ((gListM o t (fun j => vmat o j) H).val).getD j.val 0 = gq o t H j :=
    fun j => getD_gList o t H j j.isLt.le
  have hGt := getD_gList o t H t le_rfl
  have hvq : (∑ p, o.e p * ∑ p', gq o t H t p p' * o.e p') = valq o t H := rfl
  unfold sepQM
  simp only [pv_bind]
  generalize (gListM o t (fun j => vmat o j) H).val = Gl at hG hGt
  simp only [pv_getL, hG, hGt, tabM_val, pv_bind, pv_readV, symQM_val, ldlQM_val, sqM_smat,
    valqM_val, pv_ltQ, hvq]
  by_cases hlt : valq o t H < θ'
  all_goals
    simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, pv_bind, pv_pure,
      sumF_val, pv_readV, negIndM_val, pv_addQ, pv_ltQ, pv_ite, decide_eq_true_eq]
    simp only [sepQ, resP, resB, indV, hlt, ↓reduceIte]
    split_ifs with hpos
    · simp only [tabM_val, pv_bind, pv_readV, negVecM_val, vtqM_val, cutEntM_val, cutP, cutB, cutV,
        outerQ, blkOuter]
    · exact pv_pure _

end M1d

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] (v1, sub-node of M1f, M2c1) M1d. Value of the separation mirror and its pieces**
(frozen statement `sepQM_val`, `LOPercNodes.lean:509`; COMPUTABLE-SIMPLIFIED §3 Step 4:
"`lmoPercM_val`"): the stored list `[G_0, …, G_t]`, `sqM`, `valqM`, and `sepQM` itself, on the
stored stacked cores `fun j => vmat o j` (`vsM_val`). -/
theorem sepQM_val_proof (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) :
    (∀ j : ℕ, j ≤ t → ((gListM o t (fun j => vmat o j) H).val).getD j 0 = gq o t H j) ∧
      (∀ (Gj : Matrix (Fin o.r) (Fin o.r) ℚ) (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
        (i : Fin o.ent.length), (sqM o ε Gj Hj i).val =
          fun q q' => Gj q q' + (if (q : ℕ) = q' then ε else 0) - blk o Hj i q q') ∧
      (∀ Gt : Matrix (Fin o.r) (Fin o.r) ℚ,
        (valqM o Gt).val = ∑ p, o.e p * ∑ p', Gt p p' * o.e p') ∧
      (sepQM o t ε θ' (fun j => vmat o j) H).val = sepQ o t ε θ' H :=
  ⟨M1d.getD_gList o t H, M1d.sqM_val o ε, M1d.valqM_val o, M1d.sepQM_main o t ε θ' H⟩

end Obj

end CritFPTAS.LOPerc.N
