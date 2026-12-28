import CritFPTAS.CITNMDefs
import CriticalCounting.Walks.Cost.HCPoly

/-!
# CN-M2c: time bounds for `gamTM`, `lawProdM`, `mkReqM`, `nReqM`, `rndCM`, `absQM`, `wNormM`,
`MA3M`, `NrM` (CITNMDefs.lean:394-497)

Obligation `contactasm`, node `CN-M2c coreM_time_le (bundle: gamTM, lawProdM, mkReqM, nReqM,
rndCM, absQM, wNormM, MA3M, NrM time bounds)` (new sub-statement, `CITNM_coreM_time_le.lean`;
design log `reports/CONTACTASM-design.md` §"CN-M2c"). None of these nine `_time_le` lemmas, nor
`centresM_time_le`/`engCM_time_le` (the `may_assume` `CN-M2a`), exist anywhere in `CritFPTAS` or
`CriticalCounting` (negative search: `grep -rn "mkReqM_time_le\|nReqM_time_le\|rndCM_time_le\|
absQM_time_le\|wNormM_time_le\|MA3M_time_le\|NrM_time_le\|lawProdM_time_le\|gamTM_time_le\|
centresM_time_le\|engCM_time_le" lean/CritFPTAS` before this file: empty). All nine statements
below are therefore stated fresh (no frozen target), in the same spirit as the root's own
`_time_le` lemmas (`EngAKernel.lean`, `KEnum2Final.lean`, `lopercFinal.lean:962`), with explicit
hypotheses standing in for facts (a size bound on the law's values, a grid bound on a cut's
whitening matrix, the `CN-M2a` bound on `engCM`) that the caller must supply, exactly as
`sumL_time_le`/`sumF_time_grid` (`HCBase.lean`) already require a grid bound from their callers.

**Reuse** (exact names, all reused verbatim, no modification): `TimeM`'s primitive time/val
lemmas (`time_bind`, `time_charge`, `val_charge`, `time_pure`, `val_pure`) and size lemmas
(`sizeQ_natCast`, `sizeQ_mul_le`, `sizeQ_div_le`, `sizeQ_neg`, `sizeQ_one`, `size_one`,
`size_ceil_le`) from `TimeM.lean`; `allL_time_le`, `filterL_time_le`, `dedupL_time_le`,
`mapL_time`, `mapL_time_le_mem`, `List.Sublist.length_le`, `List.dedup_sublist`,
`List.length_filter_le` (`HCBase.lean`/Mathlib) for `mkReqM_time_le`/`nReqM_time_le`;
`size_floor_le`, `sizeQ_intCast` (`HCPoly.lean`, reused for `rndCM_time_le`'s `floorQ`/`castZ`
step, exactly as `roundDownM_time_le` already does); `sumF_time_grid`, `OnGrid.sizeQ_le`,
`OnGrid.neg`, `OnGrid.list_sum`, `gsz` (`HCBase.lean`) for `wNormM_time_le`; `readM` (`SolveCost
.lean`). **Negative search** for a left-fold analogue of `prodL_time_le` (`TimeM.lean:411`, a
`foldr`): none (`grep -rn "foldlL.*mulQ\|foldl.*prodL\|prodL.*foldl"`), so `foldlL_mulQ_time_le`
below redoes `prodL_time_le`'s induction for `foldlL`'s accumulator order.

## Status

Six of the nine are unconditional (`mkReqM_time_le`, `nReqM_time_le`, `absQM_time_le`,
`rndCM_time_le`, `MA3M_time_le`, `NrM_time_le`), plus the helper `foldlL_mulQ_time_le` and
`lawProdM_time_le` (conditional on `LawHonest` and an explicit law-value size bound `S`), plus
`wNormM_time_le` (conditional on a grid bound `(D, B)` on `cd.W`'s entries) — **no `sorry`**.

`gamTM_time_le` is proved using `hEngC` and the law bounds. New size lemmas for the left-fold
product, together with `DampQ.N.sizeQ_engAM_val_le`, control its final multiplication. All
declarations in this module are sorry-free.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## `mkReqM`, `nReqM` -/

/-- Time bound for `mkReqM` (CITNMDefs.lean:394): dedup at price `ceT`, then an `R.length²`
double `allL` scan at price `gT + ceT` per comparison, `R := l.dedup`. -/
theorem mkReqM_time_le (l : List (V × Option (MoveType V d))) :
    (mkReqM l).time ≤
      (l.length + 1) ^ 2 * (ceT V d + 2) +
        (l.length * (l.length * (gT V d + ceT V d + 1) + 1 + 1) + 1) := by
  classical
  unfold mkReqM
  simp only [time_bind]
  set R := (dedupL (ceT V d) l).val with hRdef
  have hRlen : R.length ≤ l.length := by
    rw [hRdef, dedupL_val]
    exact List.Sublist.length_le (List.dedup_sublist l)
  have hinner : ∀ x : V × Option (MoveType V d),
      (allL (fun y => do
        let a ← eqC (gT V d) x.1 y.1
        let b ← eqC (ceT V d) x y
        pure (!a || b)) R).time ≤ l.length * (gT V d + ceT V d + 1) + 1 := by
    intro x
    have h := allL_time_le (fun y : V × Option (MoveType V d) => do
      let a ← eqC (gT V d) x.1 y.1
      let b ← eqC (ceT V d) x y
      pure (!a || b)) (c := gT V d + ceT V d) (fun y => by
        simp [time_bind, eqC_time]) R
    have h2 : R.length * (gT V d + ceT V d + 1) + 1 ≤
        l.length * (gT V d + ceT V d + 1) + 1 := by
      have := Nat.mul_le_mul_right (gT V d + ceT V d + 1) hRlen
      omega
    omega
  have houter := allL_time_le (fun x : V × Option (MoveType V d) => allL (fun y => do
    let a ← eqC (gT V d) x.1 y.1
    let b ← eqC (ceT V d) x y
    pure (!a || b)) R) (c := l.length * (gT V d + ceT V d + 1) + 1) hinner R
  have houter2 : R.length * (l.length * (gT V d + ceT V d + 1) + 1 + 1) + 1 ≤
      l.length * (l.length * (gT V d + ceT V d + 1) + 1 + 1) + 1 := by
    have := Nat.mul_le_mul_right (l.length * (gT V d + ceT V d + 1) + 1 + 1) hRlen
    omega
  have hdedup := dedupL_time_le (ceT V d) l
  split
  · simp only [time_pure]
    omega
  · simp only [time_pure]
    omega

/-- Time bound for `nReqM` (CITNMDefs.lean:404): one `filterL` (free predicate) then `lengthL`. -/
theorem nReqM_time_le (R : List (V × Option (MoveType V d))) :
    (nReqM R).time ≤ (R.length + 1) + (R.length + 1) := by
  unfold nReqM
  simp only [time_bind, filterL_val, val_pure]
  have h1 := filterL_time_le (fun x : V × Option (MoveType V d) => (pure x.2.isSome : TimeM Bool))
    (c := 0) (fun x => by simp [time_pure]) R
  have h2 : (lengthL (R.filter fun x => x.2.isSome)).time ≤ R.length + 1 := by
    show (R.filter fun x => x.2.isSome).length + 1 ≤ R.length + 1
    have := List.length_filter_le (fun x : V × Option (MoveType V d) => x.2.isSome) R
    omega
  omega

/-! ## `absQM`, `rndCM` -/

/-- Time bound for `absQM` (CITNMDefs.lean:462): one `ltQ` plus one `subQ`/`pure` branch. -/
theorem absQM_time_le (x : ℚ) : (absQM x).time ≤ 2 * (sizeQ x + 2) ^ 2 := by
  unfold absQM
  simp only [time_bind, ltQ, time_charge]
  have h0 : sizeQ (0 : ℚ) = 1 := by
    have := sizeQ_natCast 0
    simpa using this
  split
  · show (sizeQ x + sizeQ (0:ℚ) + 1) ^ 2 + (subQ 0 x).time ≤ 2 * (sizeQ x + 2) ^ 2
    show (sizeQ x + sizeQ (0:ℚ) + 1) ^ 2 + (sizeQ (0:ℚ) + sizeQ x + 1) ^ 2 ≤ _
    rw [h0]; nlinarith [sq_nonneg (sizeQ x)]
  · show (sizeQ x + sizeQ (0:ℚ) + 1) ^ 2 + (pure x : TimeM ℚ).time ≤ 2 * (sizeQ x + 2) ^ 2
    simp only [time_pure]; rw [h0]; nlinarith [sq_nonneg (sizeQ x)]

theorem sizeQ_two : sizeQ (2 : ℚ) = 3 := by
  have h : ((2:ℕ):ℚ) = (2:ℚ) := by norm_num
  rw [← h, sizeQ_natCast]
  decide

theorem sizeQ_neg_two : sizeQ (-2 : ℚ) = 3 := by
  have := sizeQ_neg (2 : ℚ)
  rw [sizeQ_two] at this
  simpa using this

/-- Time bound for `rndCM` (CITNMDefs.lean:450): clamp `x` into `[-2,2]`, multiply by `N`,
floor, divide by `N`. Every intermediate size grows by at most an additive constant on top of
`sizeQ x` and `2 * Nat.size N`. -/
theorem rndCM_time_le (N : ℕ) (x : ℚ) :
    (rndCM N x).time ≤ 10 * (sizeQ x + 2 * Nat.size N + 20) ^ 2 := by
  unfold rndCM
  simp only [time_bind, mulQ, floorQ, castZ, divQ, val_charge, time_charge]
  set B : ℕ := sizeQ x + 2 * Nat.size N + 20 with hBdef
  set y : ℚ := if (ltQ 2 x).val then 2 else x with hydef
  have hy : sizeQ y ≤ sizeQ x + 3 := by
    rw [hydef]; split
    · rw [sizeQ_two]; omega
    · omega
  set z : ℚ := if (ltQ y (-2)).val then (-2 : ℚ) else y with hzdef
  have hz : sizeQ z ≤ sizeQ x + 6 := by
    rw [hzdef]; split
    · rw [sizeQ_neg_two]; omega
    · omega
  have hNq : sizeQ ((castQ N).val) ≤ Nat.size N + 1 := by
    simp only [castQ, val_charge]
    rw [sizeQ_natCast]
  set zN : ℚ := z * (castQ N).val with hzNdef
  have hzN : sizeQ zN ≤ sizeQ x + Nat.size N + 7 := by
    rw [hzNdef]
    have := sizeQ_mul_le z (castQ N).val
    omega
  have hf : Nat.size (⌊zN⌋).natAbs ≤ sizeQ x + Nat.size N + 8 := by
    have := size_floor_le zN
    omega
  have hfq : sizeQ (((⌊zN⌋ : ℤ) : ℚ)) ≤ sizeQ x + Nat.size N + 9 := by
    rw [sizeQ_intCast]; omega
  have t1 : (ltQ 2 x).time ≤ B ^ 2 := by
    show (sizeQ (2:ℚ) + sizeQ x + 1) ^ 2 ≤ B ^ 2
    rw [sizeQ_two]
    exact Nat.pow_le_pow_left (by omega) 2
  have t2 : (ltQ y (-2)).time ≤ B ^ 2 := by
    show (sizeQ y + sizeQ (-2:ℚ) + 1) ^ 2 ≤ B ^ 2
    rw [sizeQ_neg_two]
    exact Nat.pow_le_pow_left (by omega) 2
  have t3 : (castQ N).time ≤ B ^ 2 := by
    show Nat.size N + 1 ≤ B ^ 2
    have h1 : 1 ≤ B := by omega
    nlinarith
  have t4 : (sizeQ z + sizeQ (castQ N).val + 1) ^ 2 ≤ B ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have t5 : (sizeQ zN + 1) ^ 2 ≤ B ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have t6 : (⌊zN⌋ : ℤ).natAbs.size + 1 ≤ B ^ 2 := by
    have h1 : 1 ≤ B := by omega
    nlinarith
  have t7 : (sizeQ (((⌊zN⌋ : ℤ) : ℚ)) + sizeQ (castQ N).val + 1) ^ 2 ≤ B ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-! ## `MA3M`, `NrM` -/

theorem sizeQ_four : sizeQ (4 : ℚ) = 4 := by
  have h : ((4:ℕ):ℚ) = (4:ℚ) := by norm_num
  rw [← h, sizeQ_natCast]
  decide

/-- Time bound for `MA3M` (CITNMDefs.lean:474): a fixed-length chain of `mulQ`/`divQ`/`ceilQ`/
`addN` calls; every size grows by an additive constant over the sum of the inputs' sizes. -/
theorem MA3M_time_le (q : Par) (nK wa wb : ℚ) :
    (MA3M q nK wa wb).time ≤
      10 * (2 * (sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + sizeQ q.hh + sizeQ q.ζ + 20)
        + 2) ^ 2 := by
  unfold MA3M
  simp only [time_bind, mulQ, divQ, ceilQ, val_charge, time_charge]
  set T : ℕ := sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + sizeQ q.hh + sizeQ q.ζ + 20
    with hTdef
  set a : ℚ := 4 * nK with hadef
  have ha : sizeQ a ≤ sizeQ nK + 4 := by
    rw [hadef]
    have := sizeQ_mul_le (4:ℚ) nK
    rw [sizeQ_four] at this; omega
  set b : ℚ := a * wa with hbdef
  have hb : sizeQ b ≤ sizeQ nK + sizeQ wa + 4 := by
    rw [hbdef]
    have := sizeQ_mul_le a wa
    omega
  set c : ℚ := b * wb with hcdef
  have hc : sizeQ c ≤ sizeQ nK + sizeQ wa + sizeQ wb + 4 := by
    rw [hcdef]
    have := sizeQ_mul_le b wb
    omega
  set B2 : ℚ := q.B * q.B with hB2def
  have hB2 : sizeQ B2 ≤ 2 * sizeQ q.B := by
    rw [hB2def]
    have := sizeQ_mul_le q.B q.B
    omega
  set e : ℚ := c * B2 with hedef
  have he : sizeQ e ≤ sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + 4 := by
    rw [hedef]
    have := sizeQ_mul_le c B2
    omega
  set f : ℚ := e * q.hh with hfdef
  have hf : sizeQ f ≤ sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + sizeQ q.hh + 4 := by
    rw [hfdef]
    have := sizeQ_mul_le e q.hh
    omega
  set g : ℚ := f / q.ζ with hgdef
  have hg : sizeQ g ≤
      sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + sizeQ q.hh + sizeQ q.ζ + 4 := by
    rw [hgdef]
    have := sizeQ_div_le f q.ζ
    omega
  set g2 : ℚ := g * g with hg2def
  have hg2 : sizeQ g2 ≤
      2 * (sizeQ nK + sizeQ wa + sizeQ wb + 2 * sizeQ q.B + sizeQ q.hh + sizeQ q.ζ + 4) := by
    rw [hg2def]
    have := sizeQ_mul_le g g
    omega
  have hk : Nat.size ⌈g2⌉₊ ≤ sizeQ g2 + 1 := size_ceil_le g2
  clear_value a b c B2 e f g g2
  set B' : ℕ := 2 * T + 2 with hB'def
  have t1 : (sizeQ (4:ℚ) + sizeQ nK + 1) ^ 2 ≤ B' ^ 2 := by
    rw [sizeQ_four]; exact Nat.pow_le_pow_left (by omega) 2
  have t2 : (sizeQ a + sizeQ wa + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t3 : (sizeQ b + sizeQ wb + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t4 : (sizeQ q.B + sizeQ q.B + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t5 : (sizeQ c + sizeQ B2 + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t6 : (sizeQ e + sizeQ q.hh + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t7 : (sizeQ f + sizeQ q.ζ + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t8 : (sizeQ g + sizeQ g + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t9 : (sizeQ g2 + 1) ^ 2 ≤ B' ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have t10 : (addN ⌈g2⌉₊ 1).time ≤ B' ^ 2 := by
    show sizeN ⌈g2⌉₊ + sizeN 1 + 1 ≤ B' ^ 2
    have h1 : sizeN 1 = 1 := size_one
    have h2 : 1 ≤ B' := by omega
    have hsq : B' ≤ B' ^ 2 := by
      have := Nat.mul_le_mul_left B' h2; simpa [pow_two] using this
    unfold sizeN at *
    omega
  omega

/-- Time bound for `NrM` (CITNMDefs.lean:487): a fixed-length chain of `mulQ`/`divQ`/`ceilQ`/
`addN` calls on `4·nK`, `r²`, `q.ζ`. -/
theorem NrM_time_le (q : Par) (nK : ℚ) (r : ℕ) :
    (NrM q nK r).time ≤
      10 * (2 * (sizeQ nK + 2 * (Nat.size r + 1) + sizeQ q.ζ + 20) + 2) ^ 2 := by
  unfold NrM
  simp only [time_bind, mulQ, divQ, ceilQ, castQ, val_charge, time_charge]
  set T : ℕ := sizeQ nK + 2 * (Nat.size r + 1) + sizeQ q.ζ + 20 with hTdef
  set a : ℚ := 4 * nK with hadef
  have ha : sizeQ a ≤ sizeQ nK + 4 := by
    rw [hadef]; have := sizeQ_mul_le (4:ℚ) nK; rw [sizeQ_four] at this; omega
  have hrq : sizeQ ((r:ℚ)) ≤ Nat.size r + 1 := by
    have := sizeQ_natCast r; omega
  set r2 : ℚ := (r:ℚ) * (r:ℚ) with hr2def
  have hr2 : sizeQ r2 ≤ 2 * (Nat.size r + 1) := by
    rw [hr2def]; have := sizeQ_mul_le ((r:ℕ):ℚ) ((r:ℕ):ℚ); omega
  set b : ℚ := a * r2 with hbdef
  have hb : sizeQ b ≤ sizeQ nK + 2 * (Nat.size r + 1) + 4 := by
    rw [hbdef]; have := sizeQ_mul_le a r2; omega
  set c : ℚ := b / q.ζ with hcdef
  have hc : sizeQ c ≤ sizeQ nK + 2 * (Nat.size r + 1) + sizeQ q.ζ + 4 := by
    rw [hcdef]; have := sizeQ_div_le b q.ζ; omega
  have hk : Nat.size ⌈c⌉₊ ≤ sizeQ c + 1 := size_ceil_le c
  clear_value a r2 b c
  set B' : ℕ := 2 * T + 2 with hB'def
  have t1 : (sizeQ (4:ℚ) + sizeQ nK + 1) ^ 2 ≤ B' ^ 2 := by
    rw [sizeQ_four]; exact Nat.pow_le_pow_left (by omega) 2
  have hsizeN : sizeN r = Nat.size r := rfl
  have t2 : sizeN r + 1 ≤ B' ^ 2 := by
    have h2 : 1 ≤ B' := by omega
    have hsq : B' ≤ B' ^ 2 := by
      have := Nat.mul_le_mul_left B' h2; simpa [pow_two] using this
    omega
  have t3 : (sizeQ ((r:ℚ)) + sizeQ ((r:ℚ)) + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t4 : (sizeQ a + sizeQ r2 + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t5 : (sizeQ b + sizeQ q.ζ + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t6 : (sizeQ c + 1) ^ 2 ≤ B' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t7 : (addN ⌈c⌉₊ 1).time ≤ B' ^ 2 := by
    show sizeN ⌈c⌉₊ + sizeN 1 + 1 ≤ B' ^ 2
    have h1 : sizeN 1 = 1 := size_one
    have h2 : 1 ≤ B' := by omega
    have hsq : B' ≤ B' ^ 2 := by
      have := Nat.mul_le_mul_left B' h2; simpa [pow_two] using this
    unfold sizeN at *
    omega
  omega

/-! ## `lawProdM` (via a left-fold `mulQ` accumulation lemma) -/

/-- Left-fold accumulation `foldlL (mulQ)`, as used by `lawProdM`: the accumulator's size grows
by at most `S` at each of the `l.length` steps, so the per-step `mulQ` price is at most
`(Sacc + l.length * S + S + 2)²`. Redoes `prodL_time_le`'s induction (`TimeM.lean:411`) for the
`foldl` accumulation order; no existing `foldl`/`prodL` analogue (negative search, see above). -/
theorem foldlL_mulQ_time_le (l : List ℚ) (acc0 : ℚ) {Sacc S : ℕ}
    (hacc : sizeQ acc0 ≤ Sacc) (hs : ∀ x ∈ l, sizeQ x ≤ S) :
    (foldlL (fun acc x => mulQ acc x) acc0 l).time ≤
      l.length * (Sacc + l.length * S + S + 2) ^ 2 + l.length + 1 := by
  induction l generalizing acc0 Sacc with
  | nil => simp [foldlL]
  | cons a l ih =>
    have h1 : sizeQ a ≤ S := hs a List.mem_cons_self
    have h2 : ∀ x ∈ l, sizeQ x ≤ S := fun x hx => hs x (List.mem_cons_of_mem a hx)
    have hacc' : sizeQ ((mulQ acc0 a).val) ≤ Sacc + S := by
      show sizeQ (acc0 * a) ≤ Sacc + S
      have := sizeQ_mul_le acc0 a
      omega
    have ihb := ih ((mulQ acc0 a).val) hacc' h2
    simp only [foldlL, time_bind, time_charge]
    have hmul : (mulQ acc0 a).time ≤ (Sacc + (a :: l).length * S + S + 2) ^ 2 := by
      show (sizeQ acc0 + sizeQ a + 1) ^ 2 ≤ (Sacc + (a :: l).length * S + S + 2) ^ 2
      exact Nat.pow_le_pow_left (by simp; omega) 2
    have hrest : l.length * (Sacc + S + l.length * S + S + 2) ^ 2 + l.length + 1 ≤
        l.length * (Sacc + (a :: l).length * S + S + 2) ^ 2 + l.length + 1 := by
      have hle : Sacc + S + l.length * S + S + 2 ≤ Sacc + (a :: l).length * S + S + 2 := by
        simp [List.length_cons]; ring_nf; omega
      have := Nat.pow_le_pow_left hle 2
      have := Nat.mul_le_mul_left l.length this
      omega
    calc (mulQ acc0 a).time + ((foldlL (fun acc x => mulQ acc x) ((mulQ acc0 a).val) l).time + 1)
        ≤ (Sacc + (a :: l).length * S + S + 2) ^ 2 +
            ((l.length * (Sacc + S + l.length * S + S + 2) ^ 2 + l.length + 1) + 1) := by
          omega
      _ ≤ (a :: l).length * (Sacc + (a :: l).length * S + S + 2) ^ 2 + (a :: l).length + 1 := by
          have : (a :: l).length = l.length + 1 := List.length_cons
          rw [this]
          have h3 := hrest
          nlinarith

/-- The value size of the left-fold product, companion to `foldlL_mulQ_time_le`. -/
theorem foldlL_mulQ_size_le (l : List ℚ) (acc0 : ℚ) {Sacc S : ℕ}
    (hacc : sizeQ acc0 ≤ Sacc) (hs : ∀ x ∈ l, sizeQ x ≤ S) :
    sizeQ (foldlL (fun acc x => mulQ acc x) acc0 l).val ≤ Sacc + l.length * S := by
  induction l generalizing acc0 Sacc with
  | nil => simpa [foldlL] using hacc
  | cons a l ih =>
    have ha : sizeQ a ≤ S := hs a List.mem_cons_self
    have hacc' : sizeQ ((mulQ acc0 a).val) ≤ Sacc + S := by
      have h := sizeQ_mul_le acc0 a
      exact h.trans (by omega)
    have hrec := ih ((mulQ acc0 a).val) hacc'
      (fun x hx => hs x (List.mem_cons_of_mem a hx))
    simp only [foldlL, val_bind, val_charge, List.length_cons]
    exact hrec.trans (by rw [Nat.succ_mul]; omega)

/-- The law product has size at most the sum of the sizes of its factors. -/
theorem lawProdM_size_le {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ) (κ : TKey V d)
    {S : ℕ} (hS : ∀ i j p c ℓ T, sizeQ (lawM i j p c ℓ T).val ≤ S) :
    sizeQ (lawProdM lawM t κ).val ≤ 𝔗.k * S + 2 := by
  simp only [lawProdM, val_bind]
  have hs : ∀ x ∈ (mapL (fun i : Fin 𝔗.k => do
      let o ← getL κ.2.2.2.2 i.val []
      let T ← mapL (fun e => pure e.1) o
      lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T) (List.finRange 𝔗.k)).val, sizeQ x ≤ S := by
    intro x hx
    rw [mapL_val] at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact hS i t κ.2.1 κ.2.2.1 κ.2.2.2.1 _
  have h := foldlL_mulQ_size_le _ (1 : ℚ) (Sacc := 2) (S := S) (le_of_eq sizeQ_one) hs
  have hlen : (mapL (fun i : Fin 𝔗.k => do
      let o ← getL κ.2.2.2.2 i.val []
      let T ← mapL (fun e => pure e.1) o
      lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T) (List.finRange 𝔗.k)).val.length = 𝔗.k := by
    rw [mapL_val, List.length_map, List.length_finRange]
  rw [hlen] at h
  omega

/-- Time bound for `lawProdM` (CITNMDefs.lean:410): `𝔗.k` honest law calls at price `cL`
(`LawHonest`), each preceded by reading the key's `i`-th report (length `≤ N`), then a left-fold
product of `𝔗.k` factors of size `≤ S`. The size bound `S` on the law's values and the length
bound `N` on the key's reports are explicit hypotheses, not derivable from `LawHonest` alone
(which bounds only time, never size) — a caller instantiating `κ` from `citKsM`/
`effKeysAtListM` supplies `N` from the root `SuppEnum` bound
(`∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N`, CITN-design.md §12.1 S3) and `S` from whatever grid
the actual `𝔗.law` values live on. -/
theorem lawProdM_time_le {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) {cL N S : ℕ}
    (hL : LawHonest 𝔗 lawM cL) (t : ℕ) (κ : TKey V d)
    (hN : ∀ i : Fin 𝔗.k, (κ.2.2.2.2.getD i.val []).length ≤ N)
    (hS : ∀ i j p c ℓ T, sizeQ (lawM i j p c ℓ T).val ≤ S) :
    (lawProdM lawM t κ).time ≤
      𝔗.k * (𝔗.k + (N + 1) + cL + 1) + 1 +
        (𝔗.k * (2 + 𝔗.k * S + S + 2) ^ 2 + 𝔗.k + 1) := by
  unfold lawProdM
  simp only [time_bind]
  have hinner : ∀ i : Fin 𝔗.k,
      ((do
        let o ← getL κ.2.2.2.2 i.val []
        let T ← mapL (fun e => pure e.1) o
        lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T : TimeM ℚ)).time ≤ 𝔗.k + (N + 1) + cL := by
    intro i
    simp only [time_bind, getL, time_charge, val_charge]
    have hg : i.val + 1 ≤ 𝔗.k := i.isLt
    have hm : (mapL (fun e : V × Option (MoveType V d) => (pure e.1 : TimeM V))
        (κ.2.2.2.2.getD i.val [])).time ≤ (κ.2.2.2.2.getD i.val []).length + 1 := by
      rw [mapL_time]; simp
    have hmN := hN i
    have hlaw := (hL i t κ.2.1 κ.2.2.1 κ.2.2.2.1
      (mapL (fun e : V × Option (MoveType V d) => (pure e.1 : TimeM V))
        (κ.2.2.2.2.getD i.val [])).val).2
    omega
  have houter := mapL_time_le_mem (fun i : Fin 𝔗.k => (do
    let o ← getL κ.2.2.2.2 i.val []
    let T ← mapL (fun e => pure e.1) o
    lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T : TimeM ℚ)) (List.finRange 𝔗.k)
    (c := 𝔗.k + (N + 1) + cL) (fun i _ => hinner i)
  rw [List.length_finRange] at houter
  set xs : List ℚ := (mapL (fun i : Fin 𝔗.k => (do
    let o ← getL κ.2.2.2.2 i.val []
    let T ← mapL (fun e => pure e.1) o
    lawM i t κ.2.1 κ.2.2.1 κ.2.2.2.1 T : TimeM ℚ)) (List.finRange 𝔗.k)).val with hxsdef
  have hxslen : xs.length = 𝔗.k := by
    rw [hxsdef, mapL_val, List.length_map, List.length_finRange]
  have hxssize : ∀ x ∈ xs, sizeQ x ≤ S := by
    intro x hx
    rw [hxsdef, mapL_val] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hS i t κ.2.1 κ.2.2.1 κ.2.2.2.1 _
  have hfold := foldlL_mulQ_time_le xs (1 : ℚ) (Sacc := 2) (S := S)
    (le_of_eq sizeQ_one) hxssize
  rw [hxslen] at hfold
  omega

/-! ## `wNormM` -/

/-- Time bound for `wNormM` (CITNMDefs.lean:467): a double `sumF` of `|cd.W k i|` over a grid
`(D, B)` carrying every entry of `cd.W`, plus one `addQ · 1`. The grid hypothesis `hgrid` plays
the role a caller (e.g. `whitenM`'s or `coreM`'s invariant) supplies about the entries of a
whitening matrix; no `OnGrid` bound on `CutDM.W` is derivable from the type `CutDM` alone. -/
theorem wNormM_time_le (cd : CutDM V d) (D B : ℕ) (hD : 0 < D)
    (hgrid : ∀ k i : Fin cd.cs.length, OnGrid D B (cd.W k i)) :
    ∃ C : ℕ, (wNormM cd).time ≤ C := by
  set n := cd.cs.length with hndef
  set cIn : ℕ := (2 * n + 2) + 2 * (gsz D B + 2) ^ 2 with hcIndef
  have hrow : ∀ k : Fin n,
      (sumF (fun i : Fin n => (readM cd.W k i) >>= absQM)).time ≤
        n * (cIn + (2 * gsz D (n * B) + 1) ^ 2) := by
    intro k
    set ff : Fin n → TimeM ℚ := fun i => (readM cd.W k i) >>= absQM with hffdef
    show (sumF ff).time ≤ n * (cIn + (2 * gsz D (n * B) + 1) ^ 2)
    refine sumF_time_grid ff hD ?_ ?_
    · intro i
      show ((readM cd.W k i) >>= absQM).time ≤ cIn
      simp only [time_bind, readM, time_charge, val_charge]
      have h1 : i.val + k.val + 2 ≤ 2 * n + 2 := by
        have hk := k.isLt; have hi := i.isLt; omega
      have h2 := absQM_time_le (cd.W k i)
      have h3 : sizeQ (cd.W k i) ≤ gsz D B := (hgrid k i).sizeQ_le hD
      have h4 : 2 * (sizeQ (cd.W k i) + 2) ^ 2 ≤ 2 * (gsz D B + 2) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
      omega
    · intro i
      have hval : (ff i).val = |cd.W k i| := by
        rw [hffdef]
        show ((readM cd.W k i) >>= absQM).val = |cd.W k i|
        simp only [val_bind, readM, val_charge]
        unfold absQM
        simp only [val_bind, ltQ, val_charge]
        by_cases h : cd.W k i < 0
        · simp only [h, decide_true, if_true]
          show (0:ℚ) - cd.W k i = |cd.W k i|
          rw [abs_of_neg h]; ring
        · simp only [h, decide_false]
          show cd.W k i = |cd.W k i|
          rw [abs_of_nonneg (not_lt.mp h)]
      rw [hval]
      rcases abs_choice (cd.W k i) with h | h
      · rw [h]; exact hgrid k i
      · rw [h]; exact (hgrid k i).neg
  have hrowval : ∀ k : Fin n,
      OnGrid D (n * B) (sumF (fun i : Fin n => (readM cd.W k i) >>= absQM)).val := by
    intro k
    set ff : Fin n → TimeM ℚ := fun i => (readM cd.W k i) >>= absQM with hffdef
    show OnGrid D (n * B) (sumF ff).val
    have hgF : ∀ x ∈ (List.finRange n).map (fun i => (ff i).val), OnGrid D B x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      have hval : (ff i).val = |cd.W k i| := by
        rw [hffdef]
        show ((readM cd.W k i) >>= absQM).val = |cd.W k i|
        simp only [val_bind, readM, val_charge]
        unfold absQM
        simp only [val_bind, ltQ, val_charge]
        by_cases h : cd.W k i < 0
        · simp only [h, decide_true, if_true]
          show (0:ℚ) - cd.W k i = |cd.W k i|
          rw [abs_of_neg h]; ring
        · simp only [h, decide_false]
          show cd.W k i = |cd.W k i|
          rw [abs_of_nonneg (not_lt.mp h)]
      rw [hval]
      rcases abs_choice (cd.W k i) with h | h
      · rw [h]; exact hgrid k i
      · rw [h]; exact (hgrid k i).neg
    have := OnGrid.list_sum hgF
    rw [List.length_map, List.length_finRange] at this
    have heq : (sumF ff).val = ((List.finRange n).map (fun i => (ff i).val)).sum := by
      show (sumL ff (List.finRange n)).val = _
      rw [sumL_val]
    rw [heq]; exact this
  set cOut : ℕ := n * (cIn + (2 * gsz D (n * B) + 1) ^ 2) with hcOutdef
  have hcol : (sumF (fun k : Fin n => sumF (fun i : Fin n =>
      (readM cd.W k i) >>= absQM))).time ≤
      n * (cOut + (2 * gsz D (n * (n * B)) + 1) ^ 2) := by
    set gg : Fin n → TimeM ℚ := fun k => sumF (fun i : Fin n =>
      (readM cd.W k i) >>= absQM) with hggdef
    show (sumF gg).time ≤ n * (cOut + (2 * gsz D (n * (n * B)) + 1) ^ 2)
    refine sumF_time_grid gg hD ?_ ?_
    · intro k; show (sumF (fun i : Fin n => (readM cd.W k i) >>= absQM)).time ≤ cOut
      exact hrow k
    · intro k; show OnGrid D (n * B) (sumF (fun i : Fin n =>
        (readM cd.W k i) >>= absQM)).val
      exact hrowval k
  have hcolval : OnGrid D (n * (n * B)) (sumF (fun k : Fin n => sumF (fun i : Fin n =>
      (readM cd.W k i) >>= absQM))).val := by
    have hgF : ∀ x ∈ (List.finRange n).map
        (fun k => (sumF (fun i : Fin n => (readM cd.W k i) >>= absQM)).val),
        OnGrid D (n * B) x := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact hrowval k
    have hsum := OnGrid.list_sum hgF
    rw [List.length_map, List.length_finRange] at hsum
    have heq : (sumF (fun k : Fin n => sumF (fun i : Fin n =>
        (readM cd.W k i) >>= absQM))).val =
        ((List.finRange n).map
          (fun k => (sumF (fun i : Fin n => (readM cd.W k i) >>= absQM)).val)).sum := by
      show (sumL (fun k : Fin n => sumF (fun i : Fin n =>
          (readM cd.W k i) >>= absQM)) (List.finRange n)).val = _
      rw [sumL_val]
    rw [heq]; exact hsum
  refine ⟨n * (cOut + (2 * gsz D (n * (n * B)) + 1) ^ 2) +
      (2 * gsz D (n * (n * B)) + 2 * sizeQ (1 : ℚ) + 3) ^ 2, ?_⟩
  show (sumF (fun k : Fin n => sumF (fun i : Fin n =>
      (readM cd.W k i) >>= absQM))).time +
      (addQ (sumF (fun k : Fin n => sumF (fun i : Fin n =>
        (readM cd.W k i) >>= absQM))).val 1).time ≤ _
  have hadd : (addQ (sumF (fun k : Fin n => sumF (fun i : Fin n =>
      (readM cd.W k i) >>= absQM))).val 1).time ≤
      (2 * gsz D (n * (n * B)) + 2 * sizeQ (1 : ℚ) + 3) ^ 2 := by
    show (sizeQ (sumF (fun k : Fin n => sumF (fun i : Fin n =>
        (readM cd.W k i) >>= absQM))).val + sizeQ (1:ℚ) + 1) ^ 2 ≤ _
    have hs := hcolval.sizeQ_le hD
    have : gsz D (n * (n * B)) + sizeQ (1:ℚ) + 1 ≤
        2 * gsz D (n * (n * B)) + 2 * sizeQ (1:ℚ) + 3 := by omega
    exact Nat.pow_le_pow_left (by omega) 2
  omega

/-! ## `gamTM` -/

/-- Time bound for `gamTM` (CITNMDefs.lean:420): one `slotM`/`memSM` membership test
(`slotM_time`/`memSM_time`, both `= gT V d` exactly), one joint-report flattening
(`flatMapL`/`mapL`), `mkReqM`, `lawProdM`, `nReqM`, three `mulQ`s and one `engCM` call.

The proof splits on the slot and request outcomes and uses `sizeQ_engAM_val_le` for the engine
result; `hEngC` is the only engine-time premise. -/
theorem gamTM_time_le (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) {cL N S EB : ℕ}
    (hL : LawHonest 𝔗 lawM cL)
    (hN : ∀ κ' : TKey V d, ∀ i : Fin 𝔗.k, (κ'.2.2.2.2.getD i.val []).length ≤ N)
    (hS : ∀ i j p c ℓ T, sizeQ (lawM i j p c ℓ T).val ≤ S)
    (hEngC : ∀ (cs : CSpec V d) (K s MA' M : ℕ) (fin : CSt V cs.J K → ℚ)
      (finM : CSt V cs.J K → TimeM ℚ) (start : List (Rec (CSt V cs.J K) V)),
      (engCM P cs K s fin finM M start).time ≤ EB)
    (θ B : ℚ) (J MA t : ℕ) (last : Bool) (κ : TKey V d) (ca cb : HRec V d) :
    ∃ C : ℕ, (gamTM P lawM θ B J MA t last κ ca cb).time ≤ C := by
  classical
  unfold gamTM
  simp only [time_bind, slotM_time, slotM_val]
  split
  · exact ⟨gT V d, by simp⟩
  · rename_i y hy
    simp only [time_bind, memSM_time, memSM_val]
    by_cases hyS : y ∈ P.S
    · simp only [hyS, decide_true, if_true, time_bind]
      generalize hfl : (flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2).val = fl
      let FT := (κ.2.2.2.2.map (fun l => l.length + 1)).sum + κ.2.2.2.2.length + 1
      let MT := (fl.length + 1) ^ 2 * (ceT V d + 2) +
        (fl.length * (fl.length * (gT V d + ceT V d + 1) + 1 + 1) + 1)
      have hflat : (flatMapL (fun l => mapL (fun x => pure x) l) κ.2.2.2.2).time = FT := by
        simp [FT, flatMapL_time, mapL_time]
      have hmk : (mkReqM fl).time ≤ MT := mkReqM_time_le fl
      split
      · refine ⟨2 * gT V d + FT + MT, ?_⟩
        simp only [time_pure]
        omega
      · rename_i R hR
        let Z := CITN.nL d + 𝔗.k * S + 2 * sizeQ B + 2 * EB + 20
        let LT := 𝔗.k * (𝔗.k + (N + 1) + cL + 1) + 1 +
          (𝔗.k * (2 + 𝔗.k * S + S + 2) ^ 2 + 𝔗.k + 1)
        have hlp : (lawProdM lawM t κ).time ≤ LT :=
          lawProdM_time_le lawM hL t κ (hN κ) hS
        have hlps : sizeQ (lawProdM lawM t κ).val ≤ 𝔗.k * S + 2 :=
          lawProdM_size_le lawM t κ hS
        have hnl : sizeQ (CITN.nL d : ℚ) ≤ CITN.nL d + 1 := by
          rw [sizeQ_natCast]
          have := size_le_self (CITN.nL d)
          omega
        have ha : sizeQ (1 / (CITN.nL d : ℚ)) ≤ CITN.nL d + 3 := by
          have h := sizeQ_div_le (1 : ℚ) (CITN.nL d : ℚ)
          rw [sizeQ_one] at h
          omega
        have hb : sizeQ ((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) ≤
            CITN.nL d + 𝔗.k * S + 5 := by
          have h := sizeQ_mul_le (1 / (CITN.nL d : ℚ)) (lawProdM lawM t κ).val
          omega
        have hB2 : sizeQ (B * B) ≤ 2 * sizeQ B := by
          have h := sizeQ_mul_le B B
          omega
        have hc : sizeQ (((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) * (B * B)) ≤
            CITN.nL d + 𝔗.k * S + 2 * sizeQ B + 5 := by
          have h := sizeQ_mul_le ((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) (B * B)
          omega
        let fin := gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D
          cb.u.toDart (nReqM R).val
        let finM := gamFinM θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D
          cb.u.toDart (nReqM R).val
        let start : List (Rec (CSt V J R.length) V) :=
          [⟨(.dart none P.root, 0, 0, 0), [], 1, 1⟩]
        have heng : (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).time ≤ EB :=
          hEngC ⟨J, ca.D, cb.D, R, some y⟩ R.length t MA MA fin finM start
        have hengs : sizeQ (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA
            start).val ≤ 2 * EB + 1 := by
          have h := DampQ.N.sizeQ_engAM_val_le (cInst P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin)
            (cNextM P ⟨J, ca.D, cb.D, R, some y⟩ R.length)
            (cArrM P ⟨J, ca.D, cb.D, R, some y⟩ R.length)
            (cErsM P ⟨J, ca.D, cb.D, R, some y⟩ R.length)
            (fun _ => cWtM P ⟨J, ca.D, cb.D, R, some y⟩ R.length) finM
            (ceS V d J R.length) (gT V d) MA start
          change sizeQ (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).val ≤
            2 * (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).time + 1 at h
          omega
        have hnr : (nReqM R).time ≤ 2 * (R.length + 1) := by
          have h := nReqM_time_le R
          omega
        have tdiv : (divQ 1 (CITN.nL d : ℚ)).time ≤ Z ^ 2 := by
          simp only [divQ, time_charge]
          apply Nat.pow_le_pow_left _ 2
          rw [sizeQ_one]
          dsimp [Z]
          omega
        have tb : (mulQ (1 / (CITN.nL d : ℚ)) (lawProdM lawM t κ).val).time ≤ Z ^ 2 := by
          simp only [mulQ, time_charge]
          exact Nat.pow_le_pow_left (by omega) 2
        have tB2 : (mulQ B B).time ≤ Z ^ 2 := by
          simp only [mulQ, time_charge]
          apply Nat.pow_le_pow_left _ 2
          dsimp [Z]
          omega
        have tc : (mulQ ((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) (B * B)).time ≤
            Z ^ 2 := by
          simp only [mulQ, time_charge]
          exact Nat.pow_le_pow_left (by omega) 2
        have tfin : (mulQ (((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) * (B * B))
            (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).val).time ≤
            Z ^ 2 := by
          simp only [mulQ, time_charge]
          exact Nat.pow_le_pow_left (by omega) 2
        refine ⟨2 * gT V d + FT + MT + LT + 5 * Z ^ 2 + Z + EB + 2 * (R.length + 1) +
          (R.length + 1), ?_⟩
        simp only [time_bind, castQ, time_charge, val_charge, lengthL, time_pure]
        change (gT V d + (gT V d + ((flatMapL (fun l => mapL (fun x => pure x) l)
          κ.2.2.2.2).time + ((mkReqM fl).time + ((Nat.size (CITN.nL d) + 1 +
          ((divQ 1 (CITN.nL d : ℚ)).time + ((lawProdM lawM t κ).time +
          ((mulQ (1 / (CITN.nL d : ℚ)) (lawProdM lawM t κ).val).time +
          ((mulQ B B).time + ((mulQ ((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val)
          (B * B)).time + ((nReqM R).time + ((R.length + 1) +
          ((engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).time +
          (mulQ (((1 / (CITN.nL d : ℚ)) * (lawProdM lawM t κ).val) * (B * B))
          (engCM P ⟨J, ca.D, cb.D, R, some y⟩ R.length t fin finM MA start).val).time))))))))))))))
          ≤ _
        have hcast : Nat.size (CITN.nL d) + 1 ≤ Z := by
          have := size_le_self (CITN.nL d)
          dsimp [Z]
          omega
        omega
    · refine ⟨2 * gT V d, ?_⟩
      simp [hyS]
      omega

end CritFPTAS.CITNM
