import CritFPTAS.LOPercLemmas

/-!
# loperc node M2c2 `stepQM_time_le` (time of one relaxation step)

Frozen statement: `LOPercNodes.lean:594` (`CritFPTAS.LOPerc.stepQM_time_le`, v1 sub-node of M2c);
design report `formalization/reports/LOPERC-design.md` §4, §12.2, §13.  `may_assume`: none.  The
two K-LA interface hypotheses `hK_sqrtM_time_le`, `hK_shrinkRoundM_time_le` are part of the frozen
statement (copied verbatim from the frozen K-LA v1 `KLANodes.lean`, report §1.3).

Source (docstring of the frozen node): "Time of one relaxation step (same source; `sqrtLoRelM`
and `shrinkRoundM` by the K-LA time bounds, interface hypotheses; the bits of `s = sqrtLoRel` by
`sizeQ_sqrtLo_le`)"; learner.md §5.3 *Cost*.

## Proof

`stepQM` is `nrm2M` (a triple `sumF`), `sqrtLoRelM n2 (1/2)`, `divQ ρ s` and an outer `tabM` over
the `t` slots whose body reads the two slots (`readV`), builds the `nH o × nH o` table
`H_j + κ a_j` (two `tabM`, per cell two `readM`, one `mulQ`, one `addQ`) and applies
`shrinkRoundM 0 Ng`.  Let `Z` bound `t`, `nH o`, `sizeQ ρ`, `Nat.size Ng` and every entry size of
`H` and `a`.  All bounds are explicit expressions in `Z` (`stepT_c0 … stepT_bTot`), with the two
interface exponents `C₁` (square root) and `C₂` (shrink-and-round) as fixed parameters:
* `nrm2M` (`stepT_nrm2M`): three nested sums by the clearing-denominator tool `sumF_time_sz` /
  `sizeQ_sumF_le` (summand `readV`, `readM`, `mulQ u u`); value size `≤ stepT_s3 Z`;
* `sqrtLoRelM n2 (1/2)` by `hK_sqrtM_time_le` at `s := stepT_s3 Z + 5` (`sizeQ (1/2) ≤ 5`);
  value `sqrtLoRel n2 (1/2) = sqrtLo n2 ((1/2)/2·n2/(n2+1))` (`rfl`), bits by `sizeQ_sqrtLo_le`,
  `sizeQ_div_le`, `sizeQ_mul_le`, `sizeQ_add_le` (a fixed number of steps);
* `divQ ρ s`: price `(sizeQ ρ + sizeQ s + 1)²`, value bits `≤ sizeQ ρ + sizeQ s`;
* the table `Y = H_j + κ a_j` (`tabM_time_le` twice), entries of size `≤ 2(Z + (sK + Z)) + 1`
  (value by `stepT_innerTab_val`, the pattern of `stepQM_innerTab_val` of node M1e);
* `shrinkRoundM 0 Ng Y` by `hK_shrinkRoundM_time_le` at `r := nH o`, `s := stepT_sY Z`
  (`sizeQ 0 = 1`, `Nat.size Ng ≤ Z`).
The binds are split by `stepT_bind_le` (time of a bind with an invariant of the intermediate
value), never by rewriting the whole mirror (the M1e kernel-timeout warning).  The closure
`stepT_P1` (copied from the private `P1` of `klakitN_valQM_time_le.lean`) gives
`stepT_bTot C₁ C₂ Z ≤ (Z + 2)^K`; with `X = o.size + t + s + 2` and `Z = X·X` (`nH o ≤ size²`),
`Z + 2 ≤ X³`, so `C = 3K`.

Reused (exact names): `CriticalCounting.Walks.Cost.sumF_time_sz`,
`CriticalCounting.Walks.Cost.sizeQ_sumF_le`, `CriticalCounting.Walks.Cost.sumSz`
(`Walks/Cost/HCLevelBase.lean`), `CriticalCounting.Walks.Solve.tabM_time_le`,
`CriticalCounting.Walks.Solve.tabM_val`, `readM_val`, `readV_val` (`Walks/SolveCost.lean`),
`CriticalCounting.Ising.Cost.sizeQ_mul_le`, `sizeQ_add_le`, `sizeQ_div_le`, `size_le_self`,
`TimeM.time_bind`, `TimeM.time_charge`, `TimeM.val_bind`, `TimeM.val_charge` (`Ising/Cost/TimeM.lean`),
`CritFPTAS.KLA.readV_time`, `CritFPTAS.KLA.readM_time` (`KLAPrimTime.lean`),
`CritFPTAS.KLA.sqrtLoRelM_val` (`KLAMirror.lean`), `CritFPTAS.KLA.sizeQ_sqrtLo_le`
(`klakitDefsLA.lean`) (the value bits of `nrm2M` come from `sizeQ_sumF_le` directly, so `nrm2M_val` is not
needed); the proof pattern and the
`P1` closure of `klakitN_valQM_time_le.lean` (copied, private there).  `CritFPTAS.LOT.r_le_size`,
`LOT.length_le_size` (`LinOracleT.lean`) are not imported by `LOPercLemmas`; their one-line proofs
are repeated as `stepT_r_le_size`, `stepT_length_le_size`.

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
open CriticalCounting.Walks.Cost (sumF sumSz sumF_time_sz sizeQ_sumF_le)

/-! ## 1. A one-variable polynomial-bound closure (pattern of `klakitN_valQM_time_le.P1`) -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
private def stepT_P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

private theorem stepT_P1.const (c : ℕ) : stepT_P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem stepT_P1.var : stepT_P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

private theorem stepT_P1.add {f g : ℕ → ℕ} (hf : stepT_P1 f) (hg : stepT_P1 g) :
    stepT_P1 (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun Z => ?_⟩
  show f Z + g Z ≤ _
  have hX : 1 ≤ Z + 2 := by omega
  have h1 : (Z + 2) ^ a ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (Z + 2) ^ b ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (Z + 2) ^ (a + b) * 2 ≤ (Z + 2) ^ (a + b) * (Z + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha Z
  have := hb Z
  omega

private theorem stepT_P1.mul {f g : ℕ → ℕ} (hf : stepT_P1 f) (hg : stepT_P1 g) :
    stepT_P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

private theorem stepT_P1.pow {f : ℕ → ℕ} (hf : stepT_P1 f) (k : ℕ) :
    stepT_P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

private theorem stepT_P1.size {f : ℕ → ℕ} (hf : stepT_P1 f) :
    stepT_P1 (fun Z => Nat.size (f Z)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun Z => (size_le_self _).trans (ha Z)⟩

/-! ## 2. The explicit bounds, as functions of the common bound `Z` -/

/-- One summand `a_jxy · a_jxy` of `nrm2M` (`readV`, `readM`, `mulQ`). -/
private def stepT_c0 (Z : ℕ) : ℕ := (Z + 1) + ((Z + Z + 2) + (Z + Z + 1) ^ 2)
/-- The inner sum (over `y`). -/
private def stepT_c1 (Z : ℕ) : ℕ := Z * (stepT_c0 Z + (2 * sumSz Z (Z + Z) + 1) ^ 2)
/-- Size of the inner sum. -/
private def stepT_s1 (Z : ℕ) : ℕ := sumSz Z (Z + Z)
/-- The middle sum (over `x`). -/
private def stepT_c2 (Z : ℕ) : ℕ := Z * (stepT_c1 Z + (2 * sumSz Z (stepT_s1 Z) + 1) ^ 2)
/-- Size of the middle sum. -/
private def stepT_s2 (Z : ℕ) : ℕ := sumSz Z (stepT_s1 Z)
/-- The outer sum (over `j`): the whole `nrm2M`. -/
private def stepT_c3 (Z : ℕ) : ℕ := Z * (stepT_c2 Z + (2 * sumSz Z (stepT_s2 Z) + 1) ^ 2)
/-- Size of `‖a‖²`. -/
private def stepT_s3 (Z : ℕ) : ℕ := sumSz Z (stepT_s2 Z)
/-- Size of `s = sqrtLoRel ‖a‖² (1/2)`. -/
private def stepT_sS (Z : ℕ) : ℕ :=
  stepT_s3 Z + 3 * ((8 + stepT_s3 Z) + (2 * (stepT_s3 Z + 2) + 1)) + 17
/-- Size of `κ = ρ / s`. -/
private def stepT_sK (Z : ℕ) : ℕ := Z + stepT_sS Z
/-- One cell of the table `H_j + κ a_j`. -/
private def stepT_cell (Z : ℕ) : ℕ :=
  (Z + Z + 2) + ((Z + Z + 2) + ((stepT_sK Z + Z + 1) ^ 2 + (Z + (stepT_sK Z + Z) + 1) ^ 2))
/-- The table `H_j + κ a_j`. -/
private def stepT_bY (Z : ℕ) : ℕ := Z * (Z * stepT_cell Z + Z + 1) + Z + 1
/-- The size parameter handed to `shrinkRoundM` (entries, `sizeQ 0`, `Nat.size Ng`). -/
private def stepT_sY (Z : ℕ) : ℕ := 2 * (Z + (stepT_sK Z + Z)) + 1 + Z + 1
/-- One slot `j` of the outer table. -/
private def stepT_bJ (C₂ Z : ℕ) : ℕ :=
  (Z + 1) + ((Z + 1) + (stepT_bY Z + (Z + stepT_sY Z + 2) ^ C₂))
/-- The whole step. -/
private def stepT_bTot (C₁ C₂ Z : ℕ) : ℕ :=
  stepT_c3 Z + ((stepT_s3 Z + 5 + 2) ^ C₁ + ((Z + stepT_sS Z + 1) ^ 2 + (Z * stepT_bJ C₂ Z + Z + 1)))

private theorem stepT_P1_bTot (C₁ C₂ : ℕ) : stepT_P1 (stepT_bTot C₁ C₂) := by
  unfold stepT_bTot stepT_bJ stepT_sY stepT_bY stepT_cell stepT_sK stepT_sS stepT_s3 stepT_c3
    stepT_s2 stepT_c2 stepT_s1 stepT_c1 stepT_c0 sumSz
  repeat' (first
    | with_reducible exact stepT_P1.var
    | with_reducible apply stepT_P1.add
    | with_reducible apply stepT_P1.mul
    | with_reducible apply stepT_P1.pow
    | with_reducible apply stepT_P1.size
    | with_reducible apply stepT_P1.const)

/-! ## 3. Generic pieces -/

/-- Time of a bind, with an invariant of the intermediate value. -/
private theorem stepT_bind_le {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ}
    (P : α → Prop) (hm : m.time ≤ a) (hP : P m.val) (hf : ∀ x, P x → (f x).time ≤ b) :
    (m >>= f).time ≤ a + b := by
  rw [TimeM.time_bind]
  exact Nat.add_le_add hm (hf _ hP)

/-- `tabM` with the length bounded by `Z`. -/
private theorem stepT_tabM_le {α : Type} {n Z c : ℕ} (f : Fin n → TimeM α) (dflt : α) (hn : n ≤ Z)
    (h : ∀ i, (f i).time ≤ c) : (tabM n f dflt).time ≤ Z * c + Z + 1 :=
  (CriticalCounting.Walks.Solve.tabM_time_le n f dflt c h).trans
    (by have := Nat.mul_le_mul_right c hn; omega)

private theorem stepT_r_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

private theorem stepT_length_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) :
    o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

private theorem stepT_sizeQ_two : sizeQ (2 : ℚ) = 3 := by decide

private theorem stepT_sizeQ_half_le : sizeQ ((1 : ℚ) / 2) ≤ 5 := by
  have := sizeQ_div_le (1 : ℚ) 2
  rw [sizeQ_one, stepT_sizeQ_two] at this
  exact this

private theorem stepT_sizeQ_quarter_le : sizeQ ((1 : ℚ) / 2 / 2) ≤ 8 := by
  have := sizeQ_div_le ((1 : ℚ) / 2) 2
  rw [stepT_sizeQ_two] at this
  have := stepT_sizeQ_half_le
  omega

/-- The bits of `s = sqrtLoRel x (1/2)` (`= sqrtLo x ((1/2)/2·x/(x+1))` by `rfl`). -/
private theorem stepT_sizeQ_sqrtLoRel_le (x : ℚ) {S : ℕ} (hx : sizeQ x ≤ S) :
    sizeQ (sqrtLoRel x (1 / 2)) ≤ S + 3 * ((8 + S) + (2 * (S + 2) + 1)) + 17 := by
  have e : sqrtLoRel x (1 / 2) = sqrtLo x ((1 : ℚ) / 2 / 2 * x / (x + 1)) := rfl
  rw [e]
  have h1 := sizeQ_sqrtLo_le x ((1 : ℚ) / 2 / 2 * x / (x + 1))
  have h2 := sizeQ_div_le ((1 : ℚ) / 2 / 2 * x) (x + 1)
  have h3 := sizeQ_mul_le ((1 : ℚ) / 2 / 2) x
  have h4 := sizeQ_add_le x 1
  rw [sizeQ_one] at h4
  have h5 := stepT_sizeQ_quarter_le
  have h6 : sizeQ ((1 : ℚ) / 2 / 2 * x / (x + 1)) ≤ (8 + S) + (2 * (S + 2) + 1) := by omega
  have h7 := Nat.mul_le_mul_left 3 h6
  omega

/-- The value of the inner table of `stepQM` (pattern of `stepQM_innerTab_val`, node M1e). -/
private theorem stepT_innerTab_val (n : ℕ) (Hj aj : Matrix (Fin n) (Fin n) ℚ) (κ : ℚ) :
    (tabM n (fun x => tabM n (fun y => do
      let h ← readM Hj x y
      let b ← readM aj x y
      let kb ← mulQ κ b
      addQ h kb) 0) (fun _ => 0)).val = fun x y => Hj x y + κ * aj x y := by
  rw [tabM_val]
  funext x
  rw [tabM_val]
  funext y
  simp only [val_bind, readM_val, mulQ, addQ, val_charge]

/-! ## 4. The pieces of `stepQM` -/

section Pieces

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **`nrm2M`**: time `≤ stepT_c3 Z`, value bits `≤ stepT_s3 Z`. -/
private theorem stepT_nrm2M (o : ObjRepT V d) (t : ℕ) (a : Pt o t) {Z : ℕ} (ht : t ≤ Z)
    (hN : nH o ≤ Z) (ha : ∀ j x y, sizeQ (a j x y) ≤ Z) :
    (nrm2M o t a).time ≤ stepT_c3 Z ∧ sizeQ (nrm2M o t a).val ≤ stepT_s3 Z := by
  -- the innermost summand
  have hc0 : ∀ (j : Fin t) (x y : Fin (nH o)),
      (do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u : TimeM ℚ).time ≤ stepT_c0 Z := by
    intro j x y
    simp only [TimeM.time_bind, readV_time, readM_time, readV_val, readM_val, mulQ, TimeM.time_charge]
    have h1 := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add (ha j x y) (ha j x y)) 1) 2
    have := j.isLt
    have := x.isLt
    have := y.isLt
    unfold stepT_c0
    omega
  have hs0 : ∀ (j : Fin t) (x y : Fin (nH o)),
      sizeQ (do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u : TimeM ℚ).val ≤ Z + Z := by
    intro j x y
    simp only [TimeM.val_bind, readV_val, readM_val, mulQ, TimeM.val_charge]
    exact (sizeQ_mul_le _ _).trans (Nat.add_le_add (ha j x y) (ha j x y))
  -- the inner sum (over `y`)
  have hc1 : ∀ (j : Fin t) (x : Fin (nH o)),
      (sumF fun y : Fin (nH o) => do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u).time ≤ stepT_c1 Z := fun j x =>
    sumF_time_sz _ hN (fun y => hc0 j x y) (fun y => hs0 j x y)
  have hs1 : ∀ (j : Fin t) (x : Fin (nH o)),
      sizeQ (sumF fun y : Fin (nH o) => do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u).val ≤ stepT_s1 Z := fun j x =>
    sizeQ_sumF_le _ (fun y => hs0 j x y) hN
  -- the middle sum (over `x`)
  have hc2 : ∀ j : Fin t,
      (sumF fun x : Fin (nH o) => sumF fun y : Fin (nH o) => do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u).time ≤ stepT_c2 Z := fun j =>
    sumF_time_sz _ hN (fun x => hc1 j x) (fun x => hs1 j x)
  have hs2 : ∀ j : Fin t,
      sizeQ (sumF fun x : Fin (nH o) => sumF fun y : Fin (nH o) => do
        let aj ← readV a j
        let u ← readM aj x y
        mulQ u u).val ≤ stepT_s2 Z := fun j =>
    sizeQ_sumF_le _ (fun x => hs1 j x) hN
  exact ⟨sumF_time_sz _ ht hc2 hs2, sizeQ_sumF_le _ hs2 ht⟩

/-- **One slot `j`** of the outer table: two `readV`, the table `H_j + κ a_j`, `shrinkRoundM`. -/
private theorem stepT_slot {C₂ : ℕ}
    (hC₂ : ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C₂)
    (o : ObjRepT V d) (t : ℕ) (Ng : ℕ) (H a : Pt o t) (κ : ℚ) {Z : ℕ} (ht : t ≤ Z)
    (hN : nH o ≤ Z) (hNg : Nat.size Ng ≤ Z) (hκ : sizeQ κ ≤ stepT_sK Z)
    (hH : ∀ j x y, sizeQ (H j x y) ≤ Z) (ha : ∀ j x y, sizeQ (a j x y) ≤ Z) (j : Fin t) :
    (do
      let Hj ← readV H j
      let aj ← readV a j
      let Y ← tabM (nH o) (fun x => tabM (nH o) (fun y => do
        let h ← readM Hj x y
        let b ← readM aj x y
        let kb ← mulQ κ b
        addQ h kb) 0) (fun _ => 0)
      shrinkRoundM 0 Ng Y : TimeM (Matrix (Fin (nH o)) (Fin (nH o)) ℚ)).time ≤
      stepT_bJ C₂ Z := by
  have hj : (j : ℕ) < Z := lt_of_lt_of_le j.isLt ht
  unfold stepT_bJ
  refine stepT_bind_le (fun Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ => ∀ x y, sizeQ (Hj x y) ≤ Z)
    (by rw [readV_time]; omega) (fun x y => hH j x y) (fun Hj hHj => ?_)
  refine stepT_bind_le (fun aj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ => ∀ x y, sizeQ (aj x y) ≤ Z)
    (by rw [readV_time]; omega) (fun x y => ha j x y) (fun aj haj => ?_)
  refine stepT_bind_le (fun Y : Matrix (Fin (nH o)) (Fin (nH o)) ℚ =>
      ∀ x y, sizeQ (Y x y) ≤ 2 * (Z + (stepT_sK Z + Z)) + 1) ?_ ?_ (fun Y hY => ?_)
  · -- the time of the table
    unfold stepT_bY
    refine stepT_tabM_le _ _ hN (fun x => ?_)
    refine stepT_tabM_le _ _ hN (fun y => ?_)
    simp only [TimeM.time_bind, readM_time, readM_val, mulQ, addQ, TimeM.time_charge, TimeM.val_charge]
    have hkb : sizeQ (κ * aj x y) ≤ stepT_sK Z + Z :=
      (sizeQ_mul_le _ _).trans (Nat.add_le_add hκ (haj x y))
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hκ (haj x y)) 1) 2
    have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hHj x y) hkb) 1) 2
    have := x.isLt
    have := y.isLt
    unfold stepT_cell
    omega
  · -- the entries of the table
    rw [stepT_innerTab_val]
    intro x y
    show sizeQ (Hj x y + κ * aj x y) ≤ _
    have hkb : sizeQ (κ * aj x y) ≤ stepT_sK Z + Z :=
      (sizeQ_mul_le _ _).trans (Nat.add_le_add hκ (haj x y))
    have := sizeQ_add_le (Hj x y) (κ * aj x y)
    have := hHj x y
    omega
  · -- shrink and round
    have hs : ∀ x y, sizeQ (Y x y) ≤ stepT_sY Z := fun x y => by
      have := hY x y; unfold stepT_sY; omega
    have h0 : sizeQ (0 : ℚ) ≤ stepT_sY Z := by rw [sizeQ_zero]; unfold stepT_sY; omega
    have hg : Nat.size Ng ≤ stepT_sY Z := by unfold stepT_sY; omega
    exact (hC₂ (nH o) (stepT_sY Z) Ng 0 Y hs h0 hg).trans
      (Nat.pow_le_pow_left (by omega) C₂)

/-- **The step, for a common bound `Z`.** -/
private theorem stepT_main {C₁ C₂ : ℕ}
    (hC₁ : ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C₁ ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C₁)
    (hC₂ : ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C₂)
    (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) {Z : ℕ} (ht : t ≤ Z)
    (hN : nH o ≤ Z) (hρ : sizeQ ρ ≤ Z) (hNg : Nat.size Ng ≤ Z)
    (hH : ∀ j x y, sizeQ (H j x y) ≤ Z) (ha : ∀ j x y, sizeQ (a j x y) ≤ Z) :
    (stepQM o t ρ Ng H a).time ≤ stepT_bTot C₁ C₂ Z := by
  obtain ⟨hnT, hnS⟩ := stepT_nrm2M o t a ht hN ha
  unfold stepQM stepT_bTot
  refine stepT_bind_le (fun n2 : ℚ => sizeQ n2 ≤ stepT_s3 Z) hnT hnS (fun n2 hn2 => ?_)
  refine stepT_bind_le (fun sv : ℚ => sizeQ sv ≤ stepT_sS Z)
    (hC₁ (stepT_s3 Z + 5) n2 (1 / 2) (by omega) (stepT_sizeQ_half_le.trans (by omega))).2
    (by rw [sqrtLoRelM_val]; exact (stepT_sizeQ_sqrtLoRel_le n2 hn2).trans (by unfold stepT_sS; omega))
    (fun sv hsv => ?_)
  refine stepT_bind_le (fun κ : ℚ => sizeQ κ ≤ stepT_sK Z)
    (by
      rw [divQ, TimeM.time_charge]
      exact Nat.pow_le_pow_left (by omega) 2)
    (by
      rw [divQ, TimeM.val_charge]
      exact (sizeQ_div_le _ _).trans (by unfold stepT_sK; omega))
    (fun κ hκ => ?_)
  exact stepT_tabM_le _ _ ht (fun j => stepT_slot hC₂ o t Ng H a κ ht hN hNg hκ hH ha j)

end Pieces

/-! ## 5. The node -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] M2c2. Time of one relaxation step** (frozen statement `stepQM_time_le`,
`LOPercNodes.lean:594`; learner.md §5.3 *Cost*; `sqrtLoRelM` and `shrinkRoundM` by the K-LA time
bounds, interface hypotheses; the bits of `s = sqrtLoRel` by `sizeQ_sqrtLo_le`). -/
theorem stepQM_time_le_proof
    (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C)
    (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ)
      (H a : Pt o t) (s : ℕ), sizeQ ρ ≤ s → Nat.size Ng ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
      (∀ j x y, sizeQ (a j x y) ≤ s) → (stepQM o t ρ Ng H a).time ≤ (o.size + t + s + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := hK_sqrtM_time_le
  obtain ⟨C₂, hC₂⟩ := hK_shrinkRoundM_time_le
  obtain ⟨K, hK⟩ := stepT_P1_bTot C₁ C₂
  refine ⟨3 * K, ?_⟩
  intro V _ o t ρ Ng H a s hρ hNg hH ha
  set X := o.size + t + s + 2 with hXdef
  have hX2 : 2 ≤ X := by omega
  have hXX : X ≤ X * X := Nat.le_mul_of_pos_left X (by omega)
  have ht : t ≤ X * X := by omega
  have hN : nH o ≤ X * X :=
    Nat.mul_le_mul ((stepT_length_le_size o).trans (by omega))
      ((stepT_r_le_size o).trans (by omega))
  have hρ' : sizeQ ρ ≤ X * X := by omega
  have hNg' : Nat.size Ng ≤ X * X := by omega
  have hH' : ∀ j x y, sizeQ (H j x y) ≤ X * X := fun j x y => by have := hH j x y; omega
  have ha' : ∀ j x y, sizeQ (a j x y) ≤ X * X := fun j x y => by have := ha j x y; omega
  have hmain := stepT_main hC₁ hC₂ o t ρ Ng H a ht hN hρ' hNg' hH' ha'
  have hZ : X * X + 2 ≤ X ^ 3 := by
    have h1 : X * X * 2 ≤ X * X * X := Nat.mul_le_mul_left _ hX2
    have h2 : 4 ≤ X * X := Nat.mul_le_mul hX2 hX2
    rw [pow_succ, pow_two]
    omega
  calc (stepQM o t ρ Ng H a).time ≤ stepT_bTot C₁ C₂ (X * X) := hmain
    _ ≤ (X * X + 2) ^ K := hK _
    _ ≤ (X ^ 3) ^ K := Nat.pow_le_pow_left hZ K
    _ = X ^ (3 * K) := by rw [← pow_mul]

end Obj

end CritFPTAS.LOPerc.N
