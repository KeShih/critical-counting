import CritFPTAS.klakitDefsLA

/-!
# klakit node `projRankOneM_time_le` (time of the projector-update mirror)

Frozen statement: `KLANodes.lean:143` (`CritFPTAS.KLA.projRankOneM_time_le`, v0 statement unchanged
in v1); design report `formalization/reports/KLA-design.md` §12.5–§12.6 (row 11).  `may_assume`:
none.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2 (K-PROJ row "`Q − bbᵀ/‖b‖²`",
§2); docstring of the frozen node: "Time of the projector update."

## Proof

`projRankOneM Q b` (`KLAMirror.lean`) is one `sumF` computing `nb = Σ_k b_k b_k` followed by one
doubly nested `tabM` whose cell `(i, j)` is `readM Q i j`, `readV b i`, `readV b j`,
`mulQ b_i b_j`, `divQ (b_i b_j) nb`, `subQ (Q i j) (b_i b_j / nb)`.
* Every `b_k` lies on the grid `P = ∏_l den b_l` with bound `2^s` (`self_grid`, `OnGrid.of_dvd`,
  `Finset.dvd_prod_of_mem`, `|num b_k| + 1 ≤ 2^s`), so every summand `b_k b_k` lies on the grid
  `P·P` with bound `2^s·2^s` (`OnGrid.mul`).  A summand costs `(k + 1) + (2s + 1)²`
  (`readV_time`, `mulQ`).  `sumF_time_grid` bounds the sum by
  `n·((n + (2s+1)²) + (2·gsz (P·P) (n·(2^s·2^s)) + 1)²)`.
* `P ≤ (2^s)^n` (`Finset.prod_le_prod₀`, `den < 2^{size den} ≤ 2^s`), hence
  `gsz (P·P) (n·(2^s·2^s)) ≤ gB n s := n + 2s + 2 + 4(sn + 1)` (`size_mul_le`, `Nat.size_pow`,
  `Nat.size_le`, `size_le_self`); the same `gsz` bounds `sizeQ nb` (`OnGrid.list_sum` via
  `Fin.sum_univ_def`, `OnGrid.sizeQ_le`).
* A cell costs at most `eB n s = 2n + n + n + (2s+1)² + (2s + gB + 1)² + (s + (2s + gB) + 1)²`
  (`readM_time`, `readV_time`, `sizeQ_mul_le`, `sizeQ_div_le`); `tabM_time_le` twice.
* The total `tB n s` is a polynomial expression in `n`, `s`; the private closure `PB` (adapted
  verbatim from the sibling node file `klakitN_invQM_time_le.lean`) absorbs it into
  `(n + s + 2)^C`.

Reused (exact names): `CriticalCounting.Walks.Cost.{sumF, sumF_val, sumF_time_grid, OnGrid, gsz,
OnGrid.sizeQ_le, OnGrid.of_dvd, OnGrid.mono, OnGrid.mul, OnGrid.list_sum, self_grid}`,
`CriticalCounting.Walks.Solve.{tabM, tabM_time_le, readM_val, readV_val}`,
`CritFPTAS.KLA.{projRankOneM, readM_time, readV_time}`,
`CriticalCounting.Ising.Cost.{sizeQ, mulQ, divQ, subQ, sizeQ_mul_le, sizeQ_div_le, size_mul_le,
size_le_self}`, Mathlib `Nat.size_le`, `Nat.size_pow`, `Nat.lt_size_self`,
`Finset.dvd_prod_of_mem`, `Finset.prod_le_prod₀`, `Finset.prod_pos`, `Fin.sum_univ_def`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)
open CriticalCounting.Walks.Cost (OnGrid gsz sumF sumF_val sumF_time_grid self_grid)

/-! ## A private polynomial-bound closure (adapted from `klakitN_invQM_time_le.lean`) -/

/-- `f n s` is at most a fixed power of `n + s + 2`. -/
private def PB (f : ℕ → ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n s, f n s ≤ (n + s + 2) ^ C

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

/-! ## The explicit bounds -/

/-- Size bound of the grid of `nb = Σ_k b_k b_k`. -/
private def gB (n s : ℕ) : ℕ := n + 2 * s + 2 + 4 * (s * n + 1)

/-- Cost bound of one cell of the table. -/
private def eB (n s : ℕ) : ℕ :=
  2 * n + (n + (n + ((2 * s + 1) ^ 2 + ((2 * s + gB n s + 1) ^ 2 +
    (s + (2 * s + gB n s) + 1) ^ 2))))

/-- Total cost bound of `projRankOneM`. -/
private def tB (n s : ℕ) : ℕ :=
  n * ((n + (2 * s + 1) ^ 2) + (2 * gB n s + 1) ^ 2) + (n * (n * eB n s + n + 1) + n + 1)

private theorem pb_gB : PB gB := by
  have h : PB (fun n s => n + 2 * s + 2 + 4 * (s * n + 1)) :=
    PB.add (PB.add (PB.add PB.varN (PB.mul (PB.const 2) PB.varS)) (PB.const 2))
      (PB.mul (PB.const 4) (PB.add (PB.mul PB.varS PB.varN) (PB.const 1)))
  exact h

/-- `2s + 1`. -/
private theorem pb_lin : PB (fun _ s => 2 * s + 1) :=
  PB.add (PB.mul (PB.const 2) PB.varS) (PB.const 1)

private theorem pb_eB : PB eB := by
  have t2 : PB (fun n s => 2 * s + gB n s + 1) :=
    PB.add (PB.add (PB.mul (PB.const 2) PB.varS) pb_gB) (PB.const 1)
  have t3 : PB (fun n s => s + (2 * s + gB n s) + 1) :=
    PB.add (PB.add PB.varS (PB.add (PB.mul (PB.const 2) PB.varS) pb_gB)) (PB.const 1)
  have h : PB (fun n s => 2 * n + (n + (n + ((2 * s + 1) ^ 2 + ((2 * s + gB n s + 1) ^ 2 +
      (s + (2 * s + gB n s) + 1) ^ 2))))) :=
    PB.add (PB.mul (PB.const 2) PB.varN) (PB.add PB.varN (PB.add PB.varN
      (PB.add (PB.pow pb_lin 2) (PB.add (PB.pow t2 2) (PB.pow t3 2)))))
  exact h

private theorem pb_total : PB tB := by
  have h : PB (fun n s => n * ((n + (2 * s + 1) ^ 2) + (2 * gB n s + 1) ^ 2) +
      (n * (n * eB n s + n + 1) + n + 1)) :=
    PB.add
      (PB.mul PB.varN (PB.add (PB.add PB.varN (PB.pow pb_lin 2))
        (PB.pow (PB.add (PB.mul (PB.const 2) pb_gB) (PB.const 1)) 2)))
      (PB.add (PB.add (PB.mul PB.varN (PB.add (PB.add (PB.mul PB.varN pb_eB) PB.varN)
        (PB.const 1))) PB.varN) (PB.const 1))
  exact h

/-! ## Grid facts -/

/-- Each `b_k` lies on the grid of the product of all denominators, with bound `2^s`. -/
private theorem projRankOneM_time_le_entry_grid {n s : ℕ} (b : Fin n → ℚ)
    (hb : ∀ i, sizeQ (b i) ≤ s) (k : Fin n) :
    OnGrid (∏ l, (b l).den) (2 ^ s) (b k) := by
  refine ((self_grid (b k)).of_dvd
    (Finset.dvd_prod_of_mem (fun l => (b l).den) (Finset.mem_univ k))).mono ?_
  have h1 : (b k).num.natAbs < 2 ^ Nat.size (b k).num.natAbs := Nat.lt_size_self _
  have h2 : Nat.size (b k).num.natAbs ≤ s := by
    have := hb k; unfold sizeQ at this; omega
  have h3 : 2 ^ Nat.size (b k).num.natAbs ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h2
  omega

/-- The product of all denominators is at most `(2^s)^n`. -/
private theorem projRankOneM_time_le_prod_den {n s : ℕ} (b : Fin n → ℚ)
    (hb : ∀ i, sizeQ (b i) ≤ s) : ∏ l, (b l).den ≤ (2 ^ s) ^ n := by
  have h : ∀ l ∈ (Finset.univ : Finset (Fin n)), (b l).den ≤ 2 ^ s := by
    intro l _
    have h1 : (b l).den < 2 ^ Nat.size (b l).den := Nat.lt_size_self _
    have h2 : Nat.size (b l).den ≤ s := by
      have := hb l; unfold sizeQ at this; omega
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have := Finset.prod_le_prod₀ (fun l _ => Nat.zero_le ((b l).den)) h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

/-- The size bound of the grid. -/
private theorem projRankOneM_time_le_gsz {n s P : ℕ} (hP : P ≤ (2 ^ s) ^ n) :
    gsz (P * P) (n * (2 ^ s * 2 ^ s)) ≤ gB n s := by
  unfold gsz gB
  have hPs : Nat.size P ≤ s * n + 1 := by
    rw [Nat.size_le]
    have e : (2 : ℕ) ^ (s * n + 1) = (2 ^ s) ^ n * 2 := by rw [pow_succ, pow_mul]
    have hpos : 0 < (2 ^ s) ^ n := by positivity
    rw [e]
    omega
  have h1 := size_mul_le (n * (2 ^ s * 2 ^ s)) (P * P)
  have h2 := size_mul_le n (2 ^ s * 2 ^ s)
  have h3 := size_mul_le (2 ^ s) (2 ^ s)
  have h4 := size_mul_le P P
  have h5 : Nat.size (2 ^ s) = s + 1 := Nat.size_pow
  have h6 : Nat.size n ≤ n := size_le_self n
  omega

/-- `nb = Σ_k b_k b_k` lies on the grid `P·P` with bound `n·(2^s·2^s)`. -/
private theorem projRankOneM_time_le_nb_grid {n s : ℕ} (b : Fin n → ℚ)
    (hb : ∀ i, sizeQ (b i) ≤ s) :
    OnGrid ((∏ l, (b l).den) * (∏ l, (b l).den)) (n * (2 ^ s * 2 ^ s)) (∑ k, b k * b k) := by
  rw [Fin.sum_univ_def]
  have := CriticalCounting.Walks.Cost.OnGrid.list_sum
    (l := (List.finRange n).map (fun k => b k * b k))
    (D := (∏ l, (b l).den) * (∏ l, (b l).den)) (B := 2 ^ s * 2 ^ s) (fun x hx => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact (projRankOneM_time_le_entry_grid b hb k).mul
        (projRankOneM_time_le_entry_grid b hb k))
  simpa using this

/-! ## The node -/

/-- **[PROVED] Time of the projector update** (frozen statement
`CritFPTAS.KLA.projRankOneM_time_le`, `KLANodes.lean:143`, verbatim). -/
theorem projRankOneM_time_le :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      (projRankOneM Q b).time ≤ (n + s + 2) ^ C := by
  obtain ⟨C, hC⟩ := pb_total
  refine ⟨C, fun n s Q b hQ hb => le_trans ?_ (hC n s)⟩
  have hPpos : 0 < (∏ l, (b l).den) * (∏ l, (b l).den) := by
    have : 0 < ∏ l, (b l).den := Finset.prod_pos (fun l _ => (b l).den_pos)
    positivity
  have hG := projRankOneM_time_le_gsz (projRankOneM_time_le_prod_den b hb)
  have hnb : sizeQ (∑ k, b k * b k) ≤ gB n s :=
    ((projRankOneM_time_le_nb_grid b hb).sizeQ_le hPpos).trans hG
  unfold projRankOneM tB
  rw [TimeM.time_bind]
  refine Nat.add_le_add ?_ ?_
  · -- the sum `nb`
    refine (sumF_time_grid _ (D := (∏ l, (b l).den) * (∏ l, (b l).den))
      (B := 2 ^ s * 2 ^ s) (c := n + (2 * s + 1) ^ 2) hPpos (fun k => ?_) (fun k => ?_)).trans ?_
    · simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val, mulQ,
        TimeM.time_charge]
      have h1 := hb k
      have h2 := k.isLt
      have h3 : (sizeQ (b k) + sizeQ (b k) + 1) ^ 2 ≤ (2 * s + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    · simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ, TimeM.val_charge]
      exact (projRankOneM_time_le_entry_grid b hb k).mul (projRankOneM_time_le_entry_grid b hb k)
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _)
  · -- the table
    have hnb' : sizeQ (sumF (fun k => do
        let bk ← CriticalCounting.Walks.Solve.readV b k
        mulQ bk bk)).val ≤ gB n s := by
      simpa [sumF_val, CriticalCounting.Walks.Solve.readV_val, mulQ] using hnb
    generalize (sumF (fun k => do
        let bk ← CriticalCounting.Walks.Solve.readV b k
        mulQ bk bk)).val = v at hnb' ⊢
    refine (CriticalCounting.Walks.Solve.tabM_time_le _ _ _ (n * eB n s + n + 1)
      (fun i => ?_)).trans (le_refl _)
    refine CriticalCounting.Walks.Solve.tabM_time_le _ _ _ (eB n s) (fun j => ?_)
    simp only [TimeM.time_bind, readM_time, readV_time,
      CriticalCounting.Walks.Solve.readM_val, CriticalCounting.Walks.Solve.readV_val, mulQ, divQ,
      subQ, TimeM.time_charge, TimeM.val_charge]
    have hi := i.isLt
    have hj := j.isLt
    have hbi := hb i
    have hbj := hb j
    have hq := hQ i j
    have hm : sizeQ (b i * b j) ≤ 2 * s := (sizeQ_mul_le _ _).trans (by omega)
    have hd : sizeQ (b i * b j / v) ≤ 2 * s + gB n s := (sizeQ_div_le _ _).trans (by omega)
    have e1 : (sizeQ (b i) + sizeQ (b j) + 1) ^ 2 ≤ (2 * s + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have e2 : (sizeQ (b i * b j) + sizeQ v + 1) ^ 2 ≤ (2 * s + gB n s + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have e3 : (sizeQ (Q i j) + sizeQ (b i * b j / v) + 1) ^ 2 ≤
        (s + (2 * s + gB n s) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    unfold eB
    omega

/-- The same theorem under the workflow's name `projRankOneM_time_le_proof`. -/
theorem projRankOneM_time_le_proof :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      (projRankOneM Q b).time ≤ (n + s + 2) ^ C :=
  projRankOneM_time_le

end CritFPTAS.KLA.N
