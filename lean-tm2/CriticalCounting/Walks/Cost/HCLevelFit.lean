import CriticalCounting.Walks.Cost.HCLevelDefs

/-!
# Walks/Cost/HCLevelFit: time and bit sizes of the fit stage of one level

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic":

> All calculations can use rationals. Rounding each response anew bounds its bit length. …
> Clearing denominators and bounding minors gives polynomial bit length in the listed sizes for
> all solves.

The fit stage of `lvlOnM` (`HCLevelDefs.lean`) at depth `t ≤ H`, on a sample of `N ≤ Ns`
points with weights of size `≤ SW`, from an input predictor `pn` with `≤ Np` points and
coefficients of size `≤ Sc`:

* `predValM_time_le'`, `sizeQ_predVal_le`: evaluating a predictor of depth `s ≤ S` costs
  `≤ Np (cPV V d S h Sc + (2 Sq' + 1)²)`, and its value has size `≤ Sq' = sumSz Np (Sc + S + 3)`
  (clearing denominators, `HCLevelBase.lean`);
* `pullQM_time_le`: one pull costs `≤ tPull`; its value has size `≤ SqP Np Sc H`;
* `fitEntry_size`: entries of the fit system have size `≤ 2((H+3) + (6h+2) + SW) + 1`; the
  responses have size `≤ 2 sizeQ τ + 17` (HC-cost-pre's `sizeQ_evalFQ_le`); hence
  **`fit_solution_grid`**: the fit solution has one common denominator `0 < D ≤ solDen Ns sFit`
  and coefficients bounded by `solDen Ns sFit` (`HCLevelBase.solve_grid`);
* the per-table time lemmas used in `HCLevelSpec.lean`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

/-! ## Generic table bounds -/

theorem tabF2_time_le {α : Type} {s m : ℕ} (f : Fin s → Fin m → TimeM α) {c : ℕ}
    (h : ∀ k k', (f k k').time ≤ c) :
    (tabF fun k => tabF fun k' => f k k').time ≤ s * (m * (c + 1) + 2) + 1 :=
  (tabF_time_le _ (c := m * (c + 1) + 1) fun k => tabF_time_le _ (h k)).trans (by
    rw [show m * (c + 1) + 1 + 1 = m * (c + 1) + 2 by ring])

theorem sizeQ_le_two_of_mem {x : ℚ} (h : x = 0 ∨ x = 1 ∨ x = -1) : sizeQ x ≤ 2 := by
  rcases h with rfl | rfl | rfl <;> decide

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-! ## Kernel entries -/

theorem sizeQ_ker_le (h : ℕ) {t : ℕ} (w w' : Word d t) :
    sizeQ (Bker h (Sample.agreeC P st w w') : ℚ) ≤ t + 3 :=
  (sizeQ_Bker_le h _).trans (by have := agreeC_le P st w w'; omega)

/-- The cost bound of one kernel entry at depth `≤ T`. -/
def tKer (V : Type) [Fintype V] (d T h : ℕ) : ℕ :=
  (T + 1) * (2 * cRun V d T + gU V d + 2) + 2 +
    ((T + 2) * (4 * (4 * T + 12) ^ 2) + (Nat.size h + T + 2)) + (T + 3)

theorem kerEntryM_time_le' (h : ℕ) {t T : ℕ} (ht : t ≤ T) (w w' : Word d t) :
    (kerEntryM P st h w w').time ≤ tKer V d T h := by
  refine (kerEntryM_time_le P st h w w').trans ?_
  unfold tKer sizeN
  have h1 := cRun_mono V d ht
  have h2 : (t + 1) * (2 * cRun V d t + gU V d + 2) ≤ (T + 1) * (2 * cRun V d T + gU V d + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (t + 2) * (4 * (4 * t + 12) ^ 2) ≤ (T + 2) * (4 * (4 * T + 12) ^ 2) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  omega

/-! ## Predictor evaluation -/

/-- The cost bound of one term of a predictor evaluation at depth `≤ S` (coefficients of size
`≤ Sc`). -/
def cPV (V : Type) [Fintype V] (d S h Sc : ℕ) : ℕ :=
  (S + 1) * (2 * cRun V d S + gU V d + 2) + 2 +
    ((S + 2) * (4 * (4 * (S + 1) + 8) ^ 2) + (Nat.size h + Nat.size (S + 1) + 1)) + (S + 3) +
    (Sc + S + 4) ^ 2

theorem predTerm_size (h : ℕ) {s : ℕ} (w : Word d s) (q : Word d s × ℚ) {Sc : ℕ}
    (hc : sizeQ q.2 ≤ Sc) :
    sizeQ (q.2 * (Bker h (Sample.agreeC P st w q.1) : ℚ)) ≤ Sc + s + 3 :=
  (sizeQ_mul_le _ _).trans (by have := sizeQ_ker_le P st h w q.1; omega)

theorem sizeQ_predVal_le (h : ℕ) {s S : ℕ} (hs : s ≤ S) (pr : Pred d s) (w : Word d s)
    {Np Sc : ℕ} (hlen : pr.length ≤ Np) (hc : ∀ q ∈ pr, sizeQ q.2 ≤ Sc) :
    sizeQ (Alg.predVal P st h pr w) ≤ sumSz Np (Sc + S + 3) := by
  unfold Alg.predVal
  refine sizeQ_list_sum_le _ (fun x hx => ?_) (by simpa using hlen)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact (predTerm_size P st h w q (hc q hq)).trans (by omega)

theorem predValM_time_le' (h : ℕ) {s S : ℕ} (hs : s ≤ S) (pr : Pred d s) (w : Word d s)
    {Np Sc : ℕ} (hlen : pr.length ≤ Np) (hc : ∀ q ∈ pr, sizeQ q.2 ≤ Sc) :
    (predValM P st h pr w).time ≤ Np * (cPV V d S h Sc + (2 * sumSz Np (Sc + S + 3) + 1) ^ 2) := by
  unfold predValM
  refine sumL_time_sz _ pr hlen (fun q hq => ?_) (fun q hq => ?_)
  · simp only [time_bind', agreeCM_val, BkerM_val, castQ_v]
    have h1 := agreeCM_time_le P st w q.1
    have hm := agreeC_le P st w q.1
    have h2 := BkerM_time_le h (Sample.agreeC P st w q.1)
    have h3 : (castQ (Bker h (Sample.agreeC P st w q.1))).time ≤ S + 3 := by
      show sizeN _ + 1 ≤ S + 3
      have := Bker_le_two_pow h (Sample.agreeC P st w q.1)
      have h4 : Nat.size (Bker h (Sample.agreeC P st w q.1)) ≤ Sample.agreeC P st w q.1 + 1 := by
        rw [Nat.size_le]
        exact this.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      unfold sizeN; omega
    have h4 : (mulQ q.2 (Bker h (Sample.agreeC P st w q.1) : ℚ)).time ≤ (Sc + S + 4) ^ 2 := by
      show (sizeQ q.2 + sizeQ ((Bker h (Sample.agreeC P st w q.1) : ℕ) : ℚ) + 1) ^ 2 ≤ _
      have := sizeQ_ker_le P st h w q.1
      have := hc q hq
      exact Nat.pow_le_pow_left (by omega) 2
    have e1 : (s + 1) * (2 * cRun V d s + gU V d + 2) ≤ (S + 1) * (2 * cRun V d S + gU V d + 2) :=
      Nat.mul_le_mul (by omega) (by have := cRun_mono V d hs; omega)
    have e2 : (Sample.agreeC P st w q.1 + 1) * (4 * (4 * Sample.agreeC P st w q.1 + 8) ^ 2) ≤
        (S + 2) * (4 * (4 * (S + 1) + 8) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have e3 : sizeN (Sample.agreeC P st w q.1) ≤ Nat.size (S + 1) := size_mono (by omega)
    unfold cPV
    unfold sizeN at e3 h2
    omega
  · simp only [val_bind', agreeCM_val, BkerM_val, castQ_v, mulQ_v]
    exact (predTerm_size P st h w q (hc q hq)).trans (by omega)

/-! ## Pulls -/

/-- The size bound of a pull (input predictor: `≤ Np` points, coefficients of size `≤ Sc`). -/
def SqP (Np Sc H : ℕ) : ℕ := sumSz Np (Sc + (H + 1) + 3)

/-- The cost bound of one pull at depth `t ≤ H`. -/
def tPull (V : Type) [Fintype V] (d H h Np Sc : ℕ) : ℕ :=
  (H + 2) + cRun V d (H + 1) + Np * (cPV V d (H + 1) h Sc + (2 * SqP Np Sc H + 1) ^ 2)

theorem sizeQ_pull_le (h : ℕ) {t H : ℕ} (ht : t ≤ H) (pn : Pred d (t + 1)) (w : Word d t)
    (i : Fin d) {Np Sc : ℕ} (hlen : pn.length ≤ Np) (hc : ∀ q ∈ pn, sizeQ q.2 ≤ Sc) :
    sizeQ (Alg.pullQ P st h pn w i) ≤ SqP Np Sc H := by
  unfold Alg.pullQ SqP
  split_ifs
  · exact sizeQ_predVal_le P st h (S := H + 1) (by omega) pn _ hlen hc
  · rw [sizeQ_zero]; unfold sumSz; omega

theorem pullQM_time_le (h : ℕ) {t H : ℕ} (ht : t ≤ H) (pn : Pred d (t + 1)) (w : Word d t)
    (i : Fin d) {Np Sc : ℕ} (hlen : pn.length ≤ Np) (hc : ∀ q ∈ pn, sizeQ q.2 ≤ Sc) :
    (pullQM P st h pn w i).time ≤ tPull V d H h Np Sc := by
  unfold pullQM tPull
  simp only [time_bind', snocM, time_charge, val_charge]
  have h1 := (runCM_time_le P st (t + 1) (Fin.snoc w i)).trans (cRun_mono V d (by omega : t + 1 ≤ H + 1))
  have h2 := predValM_time_le' P st h (S := H + 1) (by omega) pn (Fin.snoc w i) hlen hc
  rw [runCM_val]
  rcases Sample.runC P st (t + 1) (Fin.snoc w i) with _ | s
  · simp only [time_pure]; unfold SqP; omega
  · dsimp only; unfold SqP; omega

/-! ## The fit system -/

/-- The size bound of the entries of the fit system and of the responses (`St ≥ sizeQ τ`). -/
def sFit (H h SW St : ℕ) : ℕ := 2 * ((H + 3) + (6 * h + 2 + SW)) + 1 + (2 * St + 17)

theorem sizeQ_c2_le (h : ℕ) : sizeQ ((2⁻¹ : ℚ) ^ (2 * h)) ≤ 6 * h + 2 := by
  have := sizeQ_pow_le (2⁻¹ : ℚ) (2 * h)
  have e : sizeQ (2⁻¹ : ℚ) = 3 := by unfold sizeQ; simp; decide
  rw [e] at this; omega

theorem fitEntry_size {t H : ℕ} (ht : t ≤ H) (h : ℕ) {N : ℕ} (pts : Fin N → Word d t)
    (W : Fin N → ℚ) {SW : ℕ} (hW : ∀ k, sizeQ (W k) ≤ SW) (k k' : Fin N) :
    sizeQ (Alg.fitMat (Alg.kerMat P st h pts) W h k k') ≤ 2 * ((H + 3) + (6 * h + 2 + SW)) + 1 := by
  unfold Alg.fitMat
  refine (sizeQ_add_le _ _).trans ?_
  have h1 : sizeQ (Alg.kerMat P st h pts k k') ≤ H + 3 :=
    (sizeQ_ker_le P st h (pts k) (pts k')).trans (by omega)
  have h2 : sizeQ (if k = k' then (2⁻¹ : ℚ) ^ (2 * h) / W k else 0) ≤ 6 * h + 2 + SW := by
    split_ifs
    · exact (sizeQ_div_le _ _).trans (by have := sizeQ_c2_le h; have := hW k; omega)
    · rw [sizeQ_zero]; omega
  omega

/-- **One common denominator for the fit solution** (the output predictor of a level). -/
theorem fit_solution_grid {t H : ℕ} (ht : t ≤ H) (h : ℕ) (τ : ℚ) {N Ns : ℕ} (hN : N ≤ Ns)
    (pts : Fin N → Word d t) (W : Fin N → ℚ) {SW St : ℕ} (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hτ : sizeQ τ ≤ St) (q : Fin N → Fin d → ℚ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ solDen Ns (sFit H h SW St) ∧ ∀ k,
      OnGrid D (solDen Ns (sFit H h SW St))
        (Solve.solve N (Alg.fitMat (Alg.kerMat P st h pts) W h) (fun k => evalF d τ (q k)) k) :=
  solve_grid hN _ _ (fun k k' => (fitEntry_size P st ht h pts W hW k k').trans (by unfold sFit; omega))
    (fun k => (sizeQ_evalFQ_le _ _ _).trans (by unfold sFit; omega))

/-- The size bound of the fit coefficients. -/
def Sb (Ns H h SW St : ℕ) : ℕ := gsz (solDen Ns (sFit H h SW St)) (solDen Ns (sFit H h SW St))

end CriticalCounting.Walks.Cost
