import CritFPTAS.klakitDefsLA

/-!
# klakit node `invQM_time_le` (time of the inverse mirror)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.invQM_time_le`, v0 statement unchanged in v1);
design report `formalization/reports/KLA-design.md` §12.5–§12.6 (row 7).  `may_assume`: none.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-LA: "`solveQ` reusing
`solveM`/`solve_grid`"); docstring of the frozen node: "Time of the inverse: `n` solves and two
table copies."

## Proof

`invQM n A` is one `tabM` over the columns `j` (each: `unitQM n j`, then `solveQM n A e_j`) followed
by one doubly nested `tabM` (the transposed copy, two `readV` per entry).
* `unitQM n j` is a `tabM` of `n` cells, each one `eqN k j` (cost `size k + size j + 1 ≤ 2n + 1`,
  `size_le_self`) and a `pure`: `≤ n (2n + 1) + n + 1` (`tabM_time_le`).
* `solveQM = solveM` (verbatim), and the unit vector `unitQM_val ▸ unitQ n j` has entries of size
  `≤ 2` (`sizeQ_one`, `sizeQ_zero`), so `solveQM_time_le (le_refl n)` at `s' = s + 2` (the old
  `Walks.Cost.solveM_time_nb`) gives `≤ tSolve n (s + 2)`.
* The transposed copy: per entry `readV cols j` and `readV cj i`, cost `(j + 1) + (i + 1) ≤ 2n`.
* `tSolve n (s + 2) = n · levelBound n (solSig n (s + 2))` is a polynomial expression in `n`, `s`
  and `Nat.size n ≤ n`; the private closure `PB` (bounded by a fixed power of `n + s + 2`, closed
  under constants, `n`, `s`, `+`, `*`, `^k`, `Nat.size`) absorbs it.

Reused (exact names): `CriticalCounting.Walks.Solve.tabM_time_le`, `CritFPTAS.KLA.solveQM_time_le`
(= `CriticalCounting.Walks.Cost.solveM_time_nb`), `CritFPTAS.KLA.unitQM_val`,
`CritFPTAS.KLA.readV_time`, `CriticalCounting.Ising.Cost.eqN_time`,
`CriticalCounting.Ising.Cost.size_le_self`, `CriticalCounting.Ising.Cost.sizeQ_one`,
`CriticalCounting.Ising.Cost.sizeQ_zero`, `CriticalCounting.Walks.Cost.tSolve`,
`CriticalCounting.Walks.Cost.solSig`, `CriticalCounting.Walks.Solve.levelBound`.
Negative search: no polynomial (as opposed to quasipolynomial `Walks.Cost.QP`) closure framework on
`ℕ → ℕ → ℕ` in the old project (`CritFPTAS.PolyQ` is rational-valued in `(n, N)` with `N ≥ 1`), so a
private 40-line one is written here.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-! ## A private polynomial-bound closure -/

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

/-- The one solve of the inverse is polynomial. -/
private theorem PB.tSolve : PB (fun n s => CriticalCounting.Walks.Cost.tSolve n (s + 2)) := by
  unfold CriticalCounting.Walks.Cost.tSolve CriticalCounting.Walks.Solve.levelBound
    CriticalCounting.Walks.Cost.solSig
  repeat' (first
    | with_reducible exact PB.varN
    | with_reducible exact PB.varS
    | with_reducible apply PB.add
    | with_reducible apply PB.mul
    | with_reducible apply PB.pow
    | with_reducible apply PB.size
    | with_reducible apply PB.const)

/-! ## The pieces of `invQM` -/

/-- The stored unit vector: `n` cells, each one `eqN` on indices `< n`. -/
private theorem unitQM_time_le (n : ℕ) (j : Fin n) :
    (unitQM n j).time ≤ n * (2 * n + 1) + n + 1 := by
  unfold unitQM
  apply CriticalCounting.Walks.Solve.tabM_time_le
  intro k
  have hif : ∀ b : Bool, (if b then (pure 1 : TimeM ℚ) else pure 0).time = 0 := by
    intro b; cases b <;> rfl
  rw [TimeM.time_bind, hif, eqN_time]
  have hk : sizeN k.val ≤ n := (size_le_self _).trans k.isLt.le
  have hj : sizeN j.val ≤ n := (size_le_self _).trans j.isLt.le
  omega

/-- Entries of a unit vector have size `≤ 2`. -/
private theorem sizeQ_unitQ_le (n : ℕ) (j : Fin n) (k : Fin n) : sizeQ (unitQ n j k) ≤ 2 := by
  unfold unitQ
  split_ifs <;> simp

/-- **[PROVED] Time of the inverse** (frozen statement `CritFPTAS.KLA.invQM_time_le`,
`KLANodes.lean`, verbatim). -/
theorem invQM_time_le :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (invQM n A).time ≤ (n + s + 2) ^ C := by
  have hP : PB (fun n s => (n * ((n * (2 * n + 1) + n + 1) +
      CriticalCounting.Walks.Cost.tSolve n (s + 2)) + n + 1) +
      (n * (n * (2 * n) + n + 1) + n + 1)) := by
    repeat' (first
      | with_reducible exact PB.tSolve
      | with_reducible exact PB.varN
      | with_reducible exact PB.varS
      | with_reducible apply PB.add
      | with_reducible apply PB.mul
      | with_reducible apply PB.pow
      | with_reducible apply PB.const)
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun n s A hA => le_trans ?_ (hC n s)⟩
  unfold invQM
  rw [TimeM.time_bind]
  refine Nat.add_le_add ?_ ?_
  · -- the `n` solves
    apply CriticalCounting.Walks.Solve.tabM_time_le
    intro j
    rw [TimeM.time_bind]
    refine Nat.add_le_add (unitQM_time_le n j) ?_
    rw [unitQM_val]
    exact solveQM_time_le (le_refl n) A (unitQ n j) (fun i k => (hA i k).trans (by omega))
      (fun k => (sizeQ_unitQ_le n j k).trans (by omega))
  · -- the transposed copy
    apply CriticalCounting.Walks.Solve.tabM_time_le
    intro i
    apply CriticalCounting.Walks.Solve.tabM_time_le
    intro j
    rw [TimeM.time_bind, readV_time, readV_time]
    have := i.isLt
    have := j.isLt
    omega

/-- The same theorem under the workflow's name `invQM_time_le_proof`. -/
theorem invQM_time_le_proof :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (invQM n A).time ≤ (n + s + 2) ^ C :=
  invQM_time_le

end CritFPTAS.KLA.N
