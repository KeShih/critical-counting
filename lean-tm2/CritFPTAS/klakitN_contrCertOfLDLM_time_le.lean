import CritFPTAS.klakitDefsLA

/-!
# klakit node `contrCertOfLDLM_time_le` (time of the contraction-certificate mirror)

Frozen statement: `KLANodes.lean:202` (`CritFPTAS.KLA.contrCertOfLDLM_time_le`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (row 18).  `may_assume` (row 18):
`ldlQM_time_inv`, `ldlInv_bits`, `gramDefect_bits`.  **Used:** `ldlQM_time_inv` and `ldlInv_bits`
only, as the explicit hypotheses `H_ldlQM_time_inv`, `H_ldlInv_bits` (frozen statements
`KLANodes.lean:40` and `:55`, verbatim).  `gramDefect_bits` is not needed: the entry sizes of
`gramDefect A` are bounded here directly (private `gramDefect_size_le`, three lines from the old
`sizeQ_sumF_le` and `sizeQ_sub_le`), since the same bound is needed anyway for the price of the
`subQ` of every cell of `gramDefectM`.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-LA: `contrCertOfLDL`), and the
TimeM bit model "every rational operation is charged `(sizeQ a + sizeQ b + 1)²`".

## Proof

`contrCertOfLDLM A = gramDefectM A >>= ldlQM r >>= (psd ↦ transposeM L; neg ↦ pure none)`.
* `gramDefectM A`: two nested `tabM` over `r` (`tabM_time_le`); a cell `(i, j)` is one `eqN i j`
  (`≤ 2r + 1`, `size_le_self`), one `sumF` of the `r` products `A k i · A k j` (each two `readM`,
  `≤ 2r` each, and one `mulQ`, `≤ (2s + 1)²`; values of size `≤ 2s` by `sizeQ_mul_le`), priced by
  the old `Walks.Cost.sumF_time_sz` (clearing denominators, `sumSz r (2s)`), and one `subQ` from `1`
  or `0` (`≤ (sumSz r (2s) + 3)²`, the sum has size `≤ sumSz r (2s)` by `sizeQ_sumF_le`).
* `ldlQM r` runs on `(gramDefectM A).val = gramDefect A` (`gramDefectM_val`), whose entries have
  size `≤ s' := 2 (sumSz r (2s) + 2) + 1` (`sizeQ_sub_le`); `H_ldlInv_bits` gives
  `LDLInv ((r + s' + 2)^{Ci}) r (gramDefect A)`, `H_ldlQM_time_inv` the time
  `≤ (r + (r + s' + 2)^{Ci} + 2)^{Ct} ≤ (r + s' + 2)^{(Ci + 2) Ct}` (`pow_compose_le`).
* `psd L D`: `transposeM L`, two nested `tabM`, one `readM` per entry (`≤ 2r`); `neg`: `pure`, `0`.
* The sum is a polynomial expression in `r`, `s`, `Nat.size r`; the private closure `PB` (copied
  from the sibling node file `klakitN_invQM_time_le.lean`, where it is private) absorbs it.

No undercharge found in `gramDefectM` / `transposeM` / `contrCertOfLDLM`: every cell is a priced
`eqN`/`readM`/`mulQ`/`subQ` or the costed `sumF` (`addQ` per summand), and `ldlQM` is charged by
its own time node.

Reused (exact names): `CriticalCounting.Walks.Solve.tabM_time_le`,
`CriticalCounting.Walks.Cost.{sumF_time_sz, sizeQ_sumF_le, sumF_val, sumSz}`,
`CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_sub_le, sizeQ_zero, sizeQ_one, size_le_self,
eqN_time, TimeM.time_bind, TimeM.time_pure}`, `CritFPTAS.KLA.{readM_time, gramDefectM_val,
pow_compose_le, LDLInv}`, the private closure `PB` of `klakitN_invQM_time_le.lean` (copied).
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)
open CriticalCounting.Walks.Cost (sumSz)

/-! ## A private polynomial-bound closure (copy of the private one of `klakitN_invQM_time_le`) -/

/-- `f n s` is at most a fixed power of `n + s + 2`. -/
private def PB (f : ℕ → ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n s, f n s ≤ (n + s + 2) ^ C

private theorem PB.mono {f g : ℕ → ℕ → ℕ} (hf : PB f) (h : ∀ n s, g n s ≤ f n s) : PB g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun n s => (h n s).trans (hC n s)⟩

private theorem PB.const (c : ℕ) : PB (fun _ _ => c) :=
  ⟨c, fun n s => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem PB.varN : PB (fun n _ => n) :=
  ⟨1, fun n s => by show n ≤ _; rw [pow_one]; omega⟩

private theorem PB.varS : PB (fun _ s => s) :=
  ⟨1, fun n s => by show s ≤ _; rw [pow_one]; omega⟩

private theorem PB.add {f g : ℕ → ℕ → ℕ} (hf : PB f) (hg : PB g) :
    PB (fun n s => f n s + g n s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun n s => ?_⟩
  show f n s + g n s ≤ _
  have hX : 1 ≤ n + s + 2 := by omega
  have h1 : (n + s + 2) ^ a ≤ (n + s + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (n + s + 2) ^ b ≤ (n + s + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (n + s + 2) ^ (a + b) * 2 ≤ (n + s + 2) ^ (a + b) * (n + s + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha n s
  have := hb n s
  omega

private theorem PB.mul {f g : ℕ → ℕ → ℕ} (hf : PB f) (hg : PB g) :
    PB (fun n s => f n s * g n s) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n s => by rw [pow_add]; exact Nat.mul_le_mul (ha n s) (hb n s)⟩

private theorem PB.pow {f : ℕ → ℕ → ℕ} (hf : PB f) (k : ℕ) : PB (fun n s => f n s ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun n s => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha n s) k⟩

private theorem PB.size {f : ℕ → ℕ → ℕ} (hf : PB f) : PB (fun n s => Nat.size (f n s)) :=
  PB.mono hf (fun _ _ => size_le_self _)

/-! ## The pieces of `contrCertOfLDLM` -/

/-- One summand `A k i · A k j` as computed by `gramDefectM`. -/
private theorem summand_time {r s : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (i j k : Fin r) :
    (do
      let a ← CriticalCounting.Walks.Solve.readM A k i
      let b ← CriticalCounting.Walks.Solve.readM A k j
      mulQ a b : TimeM ℚ).time ≤ 4 * r + (2 * s + 1) ^ 2 := by
  simp only [TimeM.time_bind, readM_time, CriticalCounting.Walks.Solve.readM_val, mulQ,
    TimeM.time_charge]
  have hki := hA k i
  have hkj := hA k j
  have h2 : (sizeQ (A k i) + sizeQ (A k j) + 1) ^ 2 ≤ (2 * s + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have := k.isLt
  have := i.isLt
  have := j.isLt
  omega

/-- The value of one summand has size `≤ 2s`. -/
private theorem summand_size {r s : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (i j k : Fin r) :
    sizeQ (do
      let a ← CriticalCounting.Walks.Solve.readM A k i
      let b ← CriticalCounting.Walks.Solve.readM A k j
      mulQ a b : TimeM ℚ).val ≤ 2 * s := by
  simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readM_val, mulQ, TimeM.val_charge]
  have := sizeQ_mul_le (A k i) (A k j)
  have := hA k i
  have := hA k j
  omega

/-- The sums `∑ k, A k i * A k j` have size `≤ sumSz r (2s)` (clearing denominators). -/
private theorem sum_size_le {r s : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (i j : Fin r) :
    sizeQ (∑ k, A k i * A k j) ≤ sumSz r (2 * s) := by
  have h := CriticalCounting.Walks.Cost.sizeQ_sumF_le (fun k => (do
      let a ← CriticalCounting.Walks.Solve.readM A k i
      let b ← CriticalCounting.Walks.Solve.readM A k j
      mulQ a b : TimeM ℚ)) (Nb := r) (summand_size hA i j) le_rfl
  simpa only [CriticalCounting.Walks.Cost.sumF_val, TimeM.val_bind,
    CriticalCounting.Walks.Solve.readM_val, mulQ, TimeM.val_charge] using h

/-- Entries of `gramDefect A` have size `≤ 2 (sumSz r (2s) + 2) + 1` (this replaces the
`may_assume` entry `gramDefect_bits`, which is therefore not used). -/
private theorem gramDefect_size_le {r s : ℕ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (i j : Fin r) :
    sizeQ (gramDefect A i j) ≤ 2 * (sumSz r (2 * s) + 2) + 1 := by
  have hs := sum_size_le hA i j
  unfold gramDefect
  split_ifs
  · have := sizeQ_sub_le 1 (∑ k, A k i * A k j)
    rw [sizeQ_one] at this
    omega
  · have := sizeQ_sub_le 0 (∑ k, A k i * A k j)
    rw [sizeQ_zero] at this
    omega

/-- The explicit time bound of one cell of `gramDefectM`. -/
private abbrev cellB (r s : ℕ) : ℕ :=
  (2 * r + 1) + r * ((4 * r + (2 * s + 1) ^ 2) + (2 * sumSz r (2 * s) + 1) ^ 2) + (sumSz r (2 * s) + 3) ^ 2

/-- **Time of `gramDefectM`.** -/
private theorem gramDefectM_time_le' {r s : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) :
    (gramDefectM A).time ≤ r * (r * cellB r s + r + 1) + r + 1 := by
  unfold gramDefectM
  apply CriticalCounting.Walks.Solve.tabM_time_le
  intro i
  apply CriticalCounting.Walks.Solve.tabM_time_le
  intro j
  simp only [TimeM.time_bind, eqN_time]
  have he : sizeN i.val + sizeN j.val + 1 ≤ 2 * r + 1 := by
    have := (size_le_self i.val).trans i.isLt.le
    have := (size_le_self j.val).trans j.isLt.le
    unfold sizeN
    omega
  have hsum := CriticalCounting.Walks.Cost.sumF_time_sz (fun k => (do
      let a ← CriticalCounting.Walks.Solve.readM A k i
      let b ← CriticalCounting.Walks.Solve.readM A k j
      mulQ a b : TimeM ℚ)) (Nb := r) le_rfl (summand_time hA i j) (summand_size hA i j)
  have hv := CriticalCounting.Walks.Cost.sizeQ_sumF_le (fun k => (do
      let a ← CriticalCounting.Walks.Solve.readM A k i
      let b ← CriticalCounting.Walks.Solve.readM A k j
      mulQ a b : TimeM ℚ)) (Nb := r) (summand_size hA i j) le_rfl
  have hsub : ∀ (e : Bool) (v : ℚ), sizeQ v ≤ sumSz r (2 * s) →
      (if e = true then subQ 1 v else subQ 0 v).time ≤ (sumSz r (2 * s) + 3) ^ 2 := by
    intro e v hv
    cases e
    · simp only [Bool.false_eq_true, if_false, subQ, TimeM.time_charge, sizeQ_zero]
      exact Nat.pow_le_pow_left (by omega) 2
    · simp only [if_true, subQ, TimeM.time_charge, sizeQ_one]
      exact Nat.pow_le_pow_left (by omega) 2
  have h3 := hsub (eqN i.val j.val).val _ hv
  unfold cellB
  omega

/-- **Time of `transposeM`.** -/
private theorem transposeM_time_le' {r : ℕ} (L : Matrix (Fin r) (Fin r) ℚ) :
    (transposeM L).time ≤ r * (r * (2 * r) + r + 1) + r + 1 := by
  unfold transposeM
  apply CriticalCounting.Walks.Solve.tabM_time_le
  intro i
  apply CriticalCounting.Walks.Solve.tabM_time_le
  intro j
  rw [readM_time]
  have := i.isLt
  have := j.isLt
  omega

/-- **[PROVED] Time of the certificate** (frozen statement `CritFPTAS.KLA.contrCertOfLDLM_time_le`,
`KLANodes.lean:202`, verbatim), from the frozen nodes `ldlQM_time_inv` (`KLANodes.lean:40`) and
`ldlInv_bits` (`KLANodes.lean:55`), taken verbatim as explicit hypotheses. -/
theorem contrCertOfLDLM_time_le
    (H_ldlQM_time_inv : ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLInv σ n S →
      (ldlQM n S).time ≤ (n + σ + 2) ^ C)
    (H_ldlInv_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ),
      (∀ i j, sizeQ (S i j) ≤ s) → LDLInv ((n + s + 2) ^ C) n S) :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C := by
  obtain ⟨Ct, hCt⟩ := H_ldlQM_time_inv
  obtain ⟨Ci, hCi⟩ := H_ldlInv_bits
  have hP : PB (fun r s => (r * (r * cellB r s + r + 1) + r + 1) +
      ((r + (2 * (sumSz r (2 * s) + 2) + 1) + 2) ^ ((Ci + 2) * Ct) +
        (r * (r * (2 * r) + r + 1) + r + 1))) := by
    unfold cellB sumSz
    repeat' (first
      | with_reducible exact PB.varN
      | with_reducible exact PB.varS
      | with_reducible apply PB.add
      | with_reducible apply PB.mul
      | with_reducible apply PB.pow
      | with_reducible apply PB.size
      | with_reducible apply PB.const)
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun r s A hA => le_trans ?_ (hC r s)⟩
  unfold contrCertOfLDLM
  rw [TimeM.time_bind, TimeM.time_bind]
  refine Nat.add_le_add (gramDefectM_time_le' A hA) (Nat.add_le_add ?_ ?_)
  · -- the elimination, on `gramDefect A`
    rw [gramDefectM_val]
    have hinv := hCi r (2 * (sumSz r (2 * s) + 2) + 1) (gramDefect A) (gramDefect_size_le hA)
    exact (hCt r _ (gramDefect A) hinv).trans (pow_compose_le Ct Ci r _)
  · -- the final match: a transposed copy or nothing
    generalize (ldlQM r (gramDefectM A).val).val = res
    cases res with
    | psd L D =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      exact transposeM_time_le' L
    | neg x =>
      simp only [TimeM.time_pure]
      omega

/-- The same theorem under the workflow's name `contrCertOfLDLM_time_le_proof`. -/
theorem contrCertOfLDLM_time_le_proof
    (H_ldlQM_time_inv : ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLInv σ n S →
      (ldlQM n S).time ≤ (n + σ + 2) ^ C)
    (H_ldlInv_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ),
      (∀ i j, sizeQ (S i j) ≤ s) → LDLInv ((n + s + 2) ^ C) n S) :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C :=
  contrCertOfLDLM_time_le H_ldlQM_time_inv H_ldlInv_bits

end CritFPTAS.KLA.N
