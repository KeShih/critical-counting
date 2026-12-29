import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlInv_of_lev` (v1 sub-node INV of `ldlInv_bits`)

Frozen statement: `KLANodes.lean:100` (`CritFPTAS.KLA.ldlInv_of_lev`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (row 6) and the prover log §12.10.
`may_assume`: `ldlWit_grid` (WIT), `ldlFac_bits` (FAC), each taken as an explicit hypothesis whose
type is the frozen statement verbatim.

Source: "`ldlQ_bits` (Bareiss)", COMPUTABLE-SIMPLIFIED §3 Step 2; `LDLInv` is what the time node
`ldlQM_time_inv` consumes: level entries of size `≤ σ` give `LDLInv` with a polynomial bound.

## Proof

`C := Cw + 4`, `Cw` from `H_ldlWit_grid`.  Induction on `n` with `σ` fixed; at level `n + 1` put
`Y = n + 1 + σ + 2`, `P = Y^{Cw}`, so `Y^C = Y·Y·(Y·Y·P)` and every bound below is `≤ 9·Y·Y·P`
(`ldlInv_of_lev_arith`):
* entries: the first conjunct of `LDLLev` (`σ ≤ Y^C`);
* output: `psd` by `H_ldlFac_bits` (`2σ + 2 ≤ Y^C`); `neg` by `H_ldlWit_grid` at level `n + 1`
  and `OnGrid.sizeQ_le` (`gsz D (2^k) ≤ 3k + 3` for `D ≤ 2^k`, `ldlInv_of_lev_gsz`);
* the two recursive conjuncts: the induction hypothesis and `LDLInv.mono`
  (`(n + σ + 2)^C ≤ (n + 1 + σ + 2)^C`);
* suffix sums `Σ_{l ≥ j} S0(l+1)·x'_l`, `x'` a negative direction of `schur S`: `H_ldlWit_grid`
  at `schur S` (its `LDLLev` is the third conjunct) gives `sizeQ (x' l) ≤ 3k + 3`,
  `k = (n + σ + 2)^{Cw} ≤ P`; each summand has size `≤ σ + 3k + 3` (`sizeQ_mul_le`); the old
  clearing-of-denominators lemma `Walks.Cost.sizeQ_drop_sum_le` (HCLevelBase; it puts the `n`
  summands on the grid of the product of their denominators, `OnGrid.drop_sum`, `OnGrid.sizeQ_le`)
  bounds every suffix sum by `sumSz n (σ + 3k + 3)`.  This replaces the hint's hand-made grid
  `Dr = ∏_l den S0(l+1)` (`OnGrid.mul`, `OnGrid.drop_sum`): same mechanism, already proved.

Reused (exact names): `CritFPTAS.KLA.{ldlQ, LDLRes.AllQ, LDLInv, LDLInv.mono, LDLLev}`,
`CriticalCounting.Walks.Solve.schur`, `CriticalCounting.Walks.Cost.{OnGrid, OnGrid.sizeQ_le, gsz,
sumSz, sizeQ_drop_sum_le}`, `CriticalCounting.Ising.Cost.{sizeQ, sizeQ_mul_le, size_mul_le,
size_mono}`, `Nat.size_pow`, `Nat.size_le`, `Nat.lt_two_pow_self`, `List.map_drop`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED]** The size attached to a grid `D ≤ 2^k` with magnitude bound `2^k`. -/
private theorem ldlInv_of_lev_gsz {D k : ℕ} (hD : D ≤ 2 ^ k) :
    CriticalCounting.Walks.Cost.gsz D (2 ^ k) ≤ 3 * k + 3 := by
  unfold CriticalCounting.Walks.Cost.gsz
  have e1 := size_mul_le (2 ^ k) D
  have e2 : Nat.size (2 ^ k) = k + 1 := by rw [Nat.size_pow]
  have e3 : Nat.size D ≤ Nat.size (2 ^ k) := size_mono hD
  omega

/-- **[PROVED]** A grid point of a grid `0 < D ≤ 2^k` with magnitude bound `2^k` has size
`≤ 3k + 3`. -/
private theorem ldlInv_of_lev_wit {D k : ℕ} {x : ℚ} (hD0 : 0 < D) (hD : D ≤ 2 ^ k)
    (h : CriticalCounting.Walks.Cost.OnGrid D (2 ^ k) x) : sizeQ x ≤ 3 * k + 3 :=
  (h.sizeQ_le hD0).trans (ldlInv_of_lev_gsz hD)

/-- **[PROVED]** The arithmetic of the induction step: with `Y = n + 1 + σ + 2` and
`k ≤ Y^{Cw}`, the three bounds of the step are `≤ Y^{Cw + 4}`. -/
private theorem ldlInv_of_lev_arith (n σ Cw k : ℕ) (hk : k ≤ (n + 1 + σ + 2) ^ Cw) :
    2 * σ + 2 ≤ (n + 1 + σ + 2) ^ (Cw + 4) ∧ 3 * k + 3 ≤ (n + 1 + σ + 2) ^ (Cw + 4) ∧
      CriticalCounting.Walks.Cost.sumSz n (σ + (3 * k + 3)) ≤ (n + 1 + σ + 2) ^ (Cw + 4) := by
  set Y := n + 1 + σ + 2 with hYdef
  set P := Y ^ Cw with hPdef
  have hY : 3 ≤ Y := by omega
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hpow : Y ^ (Cw + 4) = Y * Y * (Y * Y * P) := by rw [hPdef, pow_add]; ring
  rw [hpow]
  have hYY : 9 ≤ Y * Y := Nat.mul_le_mul hY hY
  have h3Y : 3 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY
  have hQ1 : Y * Y ≤ Y * Y * P := Nat.le_mul_of_pos_right _ hP
  have hQ2 : 3 * (Y * P) ≤ Y * Y * P := by
    rw [mul_assoc]; exact Nat.mul_le_mul_right (Y * P) hY
  have hQ3 : 9 * P ≤ Y * Y * P := Nat.mul_le_mul_right P hYY
  have hQ4 : 9 * (Y * Y * P) ≤ Y * Y * (Y * Y * P) := Nat.mul_le_mul_right _ hYY
  have hsn : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hnT : n * (σ + (3 * k + 3)) ≤ Y * (Y + 3 * P + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : Y * (Y + 3 * P + 3) = Y * Y + 3 * (Y * P) + 3 * Y := by ring
  refine ⟨by omega, by omega, ?_⟩
  unfold CriticalCounting.Walks.Cost.sumSz
  omega

/-- **[PROVED] (v1, sub-node INV of `ldlInv_bits`) From level entries to the full invariant**
(source: "`ldlQ_bits` (Bareiss)"; `LDLInv` is what the time node `ldlQM_time_inv` consumes):
level entries of size `≤ σ` give `LDLInv` with a polynomial bound.  Statement verbatim from
`KLANodes.lean`, preceded by the `may_assume` hypotheses `H_ldlWit_grid`, `H_ldlFac_bits`
(frozen statements verbatim). -/
theorem ldlInv_of_lev
    (H_ldlWit_grid : ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ),
      LDLLev σ n S →
      ldlQ n S = .neg x →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ C) ∧
        ∀ i, CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((n + σ + 2) ^ C)) (x i))
    (H_ldlFac_bits : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
      (D : Fin n → ℚ), LDLLev σ n S → ldlQ n S = .psd L D →
      (∀ i j, sizeQ (L i j) ≤ 2 * σ + 2) ∧ ∀ i, sizeQ (D i) ≤ 2 * σ + 2) :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLLev σ n S →
      LDLInv ((n + σ + 2) ^ C) n S := by
  obtain ⟨Cw, hW⟩ := H_ldlWit_grid
  refine ⟨Cw + 4, fun n σ => ?_⟩
  induction n with
  | zero => intro S _; trivial
  | succ n ih =>
    intro S hlev
    obtain ⟨hent, hskip, hpiv⟩ := id hlev
    obtain ⟨hb2, hb3, -⟩ := ldlInv_of_lev_arith n σ Cw _ le_rfl
    have hmono : (n + σ + 2) ^ (Cw + 4) ≤ (n + 1 + σ + 2) ^ (Cw + 4) :=
      Nat.pow_le_pow_left (by omega) _
    refine ⟨fun i j => (hent i j).trans (by omega), ?_, fun hz => (ih _ (hskip hz)).mono hmono,
      fun hp => ⟨(ih _ (hpiv hp)).mono hmono, fun x hx j => ?_⟩⟩
    · cases h : ldlQ (n + 1) S with
      | psd L D =>
        obtain ⟨hL, hD⟩ := H_ldlFac_bits (n + 1) σ S L D hlev h
        exact ⟨fun i j => (hL i j).trans hb2, fun i => (hD i).trans hb2⟩
      | neg x =>
        obtain ⟨D, hD0, hDle, hg⟩ := hW (n + 1) σ S x hlev h
        exact fun i => (ldlInv_of_lev_wit hD0 hDle (hg i)).trans hb3
    · obtain ⟨D, hD0, hDle, hg⟩ := hW n σ (schur S) x (hpiv hp) hx
      have hk : (n + σ + 2) ^ Cw ≤ (n + 1 + σ + 2) ^ Cw := Nat.pow_le_pow_left (by omega) _
      obtain ⟨-, -, hb4⟩ := ldlInv_of_lev_arith n σ Cw _ hk
      rw [List.map_drop]
      refine (CriticalCounting.Walks.Cost.sizeQ_drop_sum_le _ (S := σ + (3 * (n + σ + 2) ^ Cw + 3))
        (Nb := n) ?_ (by simp) j).trans hb4
      intro y hy
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
      exact (sizeQ_mul_le _ _).trans
        (Nat.add_le_add (hent 0 l.succ) (ldlInv_of_lev_wit hD0 hDle (hg l)))

/-- **[PROVED]** The node under the task's name (`ldlInv_of_lev_proof`): the same theorem. -/
theorem ldlInv_of_lev_proof
    (H_ldlWit_grid : ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ),
      LDLLev σ n S →
      ldlQ n S = .neg x →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ C) ∧
        ∀ i, CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((n + σ + 2) ^ C)) (x i))
    (H_ldlFac_bits : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
      (D : Fin n → ℚ), LDLLev σ n S → ldlQ n S = .psd L D →
      (∀ i j, sizeQ (L i j) ≤ 2 * σ + 2) ∧ ∀ i, sizeQ (D i) ≤ 2 * σ + 2) :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLLev σ n S →
      LDLInv ((n + σ + 2) ^ C) n S :=
  ldlInv_of_lev H_ldlWit_grid H_ldlFac_bits

end CritFPTAS.KLA.N
