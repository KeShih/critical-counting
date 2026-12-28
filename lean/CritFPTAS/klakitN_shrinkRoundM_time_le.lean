import CritFPTAS.klakitDefsLA

/-!
# klakit node `shrinkRoundM_time_le` (time of shrink-and-round)

Frozen statement: `KLANodes.lean:216` (`CritFPTAS.KLA.shrinkRoundM_time_le`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (row 20).  `may_assume`: none, hence no `H_`
hypotheses.  `shrinkRoundM_time_le_proof` is the same statement under the name requested by the
round-1 task.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-LA: "`shrinkRound`"), and the
TimeM bit model "every rational operation is charged `(sizeQ a + sizeQ b + 1)²`"; docstring of the
frozen node: "Time of shrink-and-round."

## Proof

`shrinkRoundM γ N A` (KLAMirror) is `subQ 1 γ`, `castQ N`, then two nested `tabM r`; each cell is
`readM A i j`, `mulQ (1−γ) a`, `mulQ x N`, `floorQ y`, `castZ ⌊y⌋`, `divQ ⌊y⌋ N`.
* Sizes (`sizeQ (A i j), sizeQ γ, Nat.size N ≤ s`): `sizeQ 1 = 2` (`sizeQ_one`) and `sizeQ_sub_le`
  give `sizeQ (1−γ) ≤ 2s + 5`; `sizeQ_natCast` gives `sizeQ N ≤ s + 1`; `sizeQ_mul_le` gives
  `sizeQ x ≤ 3s + 5`, `sizeQ y ≤ 4s + 6`; the old `size_floor_le` (`|⌊y⌋| ≤ |num y| + 1`) gives
  `Nat.size |⌊y⌋| ≤ 4s + 7`, and `sizeQ_intCast` gives `sizeQ ⌊y⌋ ≤ 4s + 8`.
* Charges: `(s+3)²` and `s+1` outside; per cell `i + j + 2 ≤ 2r`, four squares `≤ (5s+10)²` and
  `castZ` `≤ 4s + 8 ≤ (5s+10)²`, so a cell costs at most `c = 2r + 5(5s+10)²`
  (`shrinkRoundM_time_le_cell`); `tabM_time_le` twice gives `r (r c + r + 1) + r + 1`
  (`shrinkRoundM_time_le_explicit`).
* With `t = r + s + 2`: `c ≤ 127 t²`, the total is `≤ 136 t⁴ ≤ 2⁸ t⁴ ≤ t¹²`, so `C = 12`
  (`shrinkRoundM_time_le_arith`).

Undercharges: none introduced here (the node only bounds the charges of the mirror; the mirror
itself charges every rational operation through a priced primitive).

Reused (exact names): `CritFPTAS.KLA.shrinkRoundM` (KLAMirror), `CritFPTAS.KLA.readM_time`
(KLAPrimTime; `floorQ`/`castZ` are unfolded directly, since their value is needed too and the old
`HCBase` has no `floorQ_val`/`castZ_val`), `CriticalCounting.Walks.Solve.readM_val`,
`CriticalCounting.Walks.Solve.tabM_time_le`, `CriticalCounting.Walks.Cost.size_floor_le`,
`CriticalCounting.Walks.Cost.sizeQ_intCast`, `CriticalCounting.Ising.Cost.sizeQ_one`,
`CriticalCounting.Ising.Cost.sizeQ_natCast`, `CriticalCounting.Ising.Cost.sizeQ_sub_le`,
`CriticalCounting.Ising.Cost.sizeQ_mul_le`, `CriticalCounting.Ising.Cost.sizeN`,
`CriticalCounting.Ising.Cost.TimeM.time_bind`, `CriticalCounting.Ising.Cost.TimeM.time_charge`,
`CriticalCounting.Ising.Cost.TimeM.val_charge`; the proof pattern of
`CriticalCounting.Walks.Cost.roundDownM_time_le` (the same floor/cast/divide cell).
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED]** Cost of one cell of `shrinkRoundM` (the body of the inner `tabM`). -/
theorem shrinkRoundM_time_le_cell {r : ℕ} (s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hγ : sizeQ γ ≤ s) (hN : Nat.size N ≤ s) (i j : Fin r) :
    (do
      let a ← CriticalCounting.Walks.Solve.readM A i j
      let x ← mulQ (1 - γ) a
      let y ← mulQ x (N : ℚ)
      let z ← CriticalCounting.Walks.Cost.floorQ y
      let zq ← CriticalCounting.Walks.Cost.castZ z
      divQ zq (N : ℚ) : TimeM ℚ).time ≤ 2 * r + 5 * (5 * s + 10) ^ 2 := by
  simp only [TimeM.time_bind, readM_time, mulQ, divQ, TimeM.time_charge, TimeM.val_charge,
    CriticalCounting.Walks.Solve.readM_val, CriticalCounting.Walks.Cost.floorQ,
    CriticalCounting.Walks.Cost.castZ]
  have hi := i.isLt
  have hj := j.isLt
  have ha := hA i j
  have h1 : sizeQ (1 : ℚ) = 2 := sizeQ_one
  have hg : sizeQ (1 - γ) ≤ 2 * s + 5 := (sizeQ_sub_le 1 γ).trans (by omega)
  have hNq : sizeQ (N : ℚ) ≤ s + 1 := by rw [sizeQ_natCast]; omega
  have hx : sizeQ ((1 - γ) * A i j) ≤ 3 * s + 5 := (sizeQ_mul_le _ _).trans (by omega)
  have hy : sizeQ ((1 - γ) * A i j * N) ≤ 4 * s + 6 := (sizeQ_mul_le _ _).trans (by omega)
  have hz := CriticalCounting.Walks.Cost.size_floor_le ((1 - γ) * A i j * N)
  have hzq := CriticalCounting.Walks.Cost.sizeQ_intCast ⌊(1 - γ) * A i j * N⌋
  have e1 : (sizeQ (1 - γ) + sizeQ (A i j) + 1) ^ 2 ≤ (5 * s + 10) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e2 : (sizeQ ((1 - γ) * A i j) + sizeQ (N : ℚ) + 1) ^ 2 ≤ (5 * s + 10) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e3 : (sizeQ ((1 - γ) * A i j * N) + 1) ^ 2 ≤ (5 * s + 10) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e4 : (sizeQ ((⌊(1 - γ) * A i j * N⌋ : ℤ) : ℚ) + sizeQ (N : ℚ) + 1) ^ 2 ≤
      (5 * s + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e5 : 5 * s + 10 ≤ (5 * s + 10) ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

/-- **[PROVED]** Explicit bound on the time of `shrinkRoundM`. -/
theorem shrinkRoundM_time_le_explicit {r : ℕ} (s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hγ : sizeQ γ ≤ s) (hN : Nat.size N ≤ s) :
    (shrinkRoundM γ N A).time ≤ (s + 3) ^ 2 + (s + 1) +
      (r * (r * (2 * r + 5 * (5 * s + 10) ^ 2) + r + 1) + r + 1) := by
  simp only [shrinkRoundM, TimeM.time_bind, subQ, castQ, TimeM.time_charge, TimeM.val_charge]
  have h1 : sizeQ (1 : ℚ) = 2 := sizeQ_one
  have e0 : (sizeQ (1 : ℚ) + sizeQ γ + 1) ^ 2 ≤ (s + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have eN : sizeN N + 1 ≤ s + 1 := by unfold sizeN; omega
  have hT := CriticalCounting.Walks.Solve.tabM_time_le r _ (fun _ => 0)
    (r * (2 * r + 5 * (5 * s + 10) ^ 2) + r + 1) fun i =>
      CriticalCounting.Walks.Solve.tabM_time_le r _ 0 (2 * r + 5 * (5 * s + 10) ^ 2) fun j =>
        shrinkRoundM_time_le_cell s N γ A hA hγ hN i j
  omega

/-- **[PROVED]** The arithmetic closing step: the explicit bound is at most `(r + s + 2) ^ 12`. -/
theorem shrinkRoundM_time_le_arith (r s : ℕ) :
    (s + 3) ^ 2 + (s + 1) + (r * (r * (2 * r + 5 * (5 * s + 10) ^ 2) + r + 1) + r + 1) ≤
      (r + s + 2) ^ 12 := by
  set t := r + s + 2 with ht_def
  have ht : 2 ≤ t := by omega
  have hr : r ≤ t := by omega
  have ht1 : t ≤ t ^ 2 := Nat.le_self_pow two_ne_zero _
  have ht2 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have ht0 : 1 ≤ t ^ 2 := by omega
  have hsq : (5 * s + 10) ^ 2 ≤ 25 * t ^ 2 := by
    have := Nat.pow_le_pow_left (show 5 * s + 10 ≤ 5 * t by omega) 2
    calc (5 * s + 10) ^ 2 ≤ (5 * t) ^ 2 := this
      _ = 25 * t ^ 2 := by ring
  have hc : 2 * r + 5 * (5 * s + 10) ^ 2 ≤ 127 * t ^ 2 := by omega
  have hs3 : (s + 3) ^ 2 ≤ 4 * t ^ 2 := by
    have := Nat.pow_le_pow_left (show s + 3 ≤ 2 * t by omega) 2
    calc (s + 3) ^ 2 ≤ (2 * t) ^ 2 := this
      _ = 4 * t ^ 2 := by ring
  have hrc : r * (r * (2 * r + 5 * (5 * s + 10) ^ 2) + r + 1) ≤
      t * (t * (127 * t ^ 2) + t + 1) := by gcongr
  have hpoly : t * (t * (127 * t ^ 2) + t + 1) = 127 * t ^ 4 + t ^ 2 + t := by ring
  have h256 : 2 ^ 8 ≤ t ^ 8 := Nat.pow_le_pow_left ht 8
  have hfin : 2 ^ 8 * t ^ 4 ≤ t ^ 12 := by
    calc 2 ^ 8 * t ^ 4 ≤ t ^ 8 * t ^ 4 := Nat.mul_le_mul_right _ h256
      _ = t ^ 12 := by ring
  omega

/-- **[PROVED] Time of shrink-and-round** (frozen statement `KLANodes.lean:216`, verbatim).
Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2; `C = 12`. -/
theorem shrinkRoundM_time_le :
    ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C :=
  ⟨12, fun r s N γ A hA hγ hN =>
    (shrinkRoundM_time_le_explicit s N γ A hA hγ hN).trans (shrinkRoundM_time_le_arith r s)⟩

/-- The same statement under the name requested by the round-1 task. -/
theorem shrinkRoundM_time_le_proof :
    ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C :=
  shrinkRoundM_time_le

end CritFPTAS.KLA.N
